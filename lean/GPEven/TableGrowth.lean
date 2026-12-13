import GPEven.TableParams

/-!
# Paying for an increment of the truncation, GP-199 lemma 9
We keep the given prices.  Replacing c by its upper bound and factoring a
difference of squares avoids differentiating (and also covers equal levels).
-/

noncomputable section
namespace GP.Even
open GP135

namespace Slope.Params

variable (p : Params)

private theorem price_sum :
    p.β + p.u*p.α ≤ 25/48 * (1 + 2*q*p.u) := by
  have hx : p.α ≤ 25/48 * (2*q) := by
    apply le_of_sq_le_sq _ (by have := q_pos; positivity)
    rw [mul_pow,mul_pow,q_sq]
    linarith only [p.a2]
  linarith only [p.bh,mul_le_mul_of_nonneg_left hx p.up.le]

private theorem price_sq :
    2/3 * ((1-3*p.u^2)/4) ≤ p.β^2 - (p.u*p.α)^2 := by
  have hx := mul_le_mul_of_nonneg_left p.ab (sq_nonneg p.u)
  have hy := mul_le_mul_of_nonneg_left p.bq (sq_nonneg p.u)
  linarith only [hx,hy,p.bq,sq_nonneg (1-3*p.u^2)]

theorem D_gap_scaled :
    2*p.u*(p.D-1) ≤ (475 * Real.sqrt 3 / 96) * (p.β - p.u*p.α) := by
  let c := (1-3*p.u^2)/4
  let x := 2*q*p.u
  have hc : p.c ≤ c := by dsimp [c]; linarith only [p.cu]
  have hc0 := p.cp.trans hc
  have hx : x ≤ 1 := p.uq
  have hx2 : 1-x^2 = 4*c := by
    unfold x c
    rw [mul_pow,mul_pow,q_sq]
    ring
  have key : (1-x+7*p.c/6) * (p.β+p.u*p.α) ≤
      475/96 * (p.β-p.u*p.α) * (p.β+p.u*p.α) := by
    calc
      _ ≤ (1-x+7*c/6) * (25/48 * (1+x)) :=
        mul_le_mul (by linarith only [hc]) p.price_sum
          (add_nonneg p.bp (mul_nonneg p.up.le p.ap.le)) (by linarith only [hx,hc0])
      _ ≤ 475/96 * (2/3*c) := by
        linarith only [hx2,mul_le_mul_of_nonneg_left hx hc0]
      _ ≤ _ := by
        rw [mul_assoc,mul_comm (p.β-p.u*p.α),← sq_sub_sq]
        exact mul_le_mul_of_nonneg_left p.price_sq (by norm_num)
  have hj := le_of_mul_le_mul_right key (add_pos p.bpos (mul_pos p.up p.ap))
  have h := mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg 3)
  rw [root_three] at h ⊢
  have he := p.D_eq
  unfold R at he
  dsimp [x] at h
  linarith only [he,h,congrArg (p.u * ·) q_sq]

theorem D_gap :
    p.D-1 ≤ (475 * Real.sqrt 3 / 96) *
      ((p.β * (2*p.H) - p.α*p.s) / (2*p.s)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*p.u by have := p.up; positivity)
  suffices h : 2*p.u * ((p.β * (2*p.H) - p.α*p.s) / (2*p.s)) = p.β - p.u*p.α by
    rw [mul_left_comm (2*p.u),h]
    exact p.D_gap_scaled
  rw [← mul_div_assoc,div_eq_iff (by have := p.sp; positivity : 2*p.s ≠ 0)]
  linarith only [congrArg (p.β * ·) p.axis_u]

end Slope.Params

theorem PairData.D_gap {s h a b k : ℝ} (d : PairData s h a b k) :
    D s h b - 1 ≤ (475 * Real.sqrt 3 / 96) * ((b-a) / (2*s)) := by
  have he := d.params.D_gap
  have hp := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  rw [d.params_D,d.params_H] at he
  change D s h b - 1 ≤ _ * ((b / (2*alt s h) * (2 * alt s h) - a/s*s) / (2*s)) at he
  rwa [div_mul_cancel₀ _ (by positivity : 2*alt s h ≠ 0),
    div_mul_cancel₀ _ (zero_lt_one.trans_le d.s1).ne'] at he

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {i j k : L}

omit [Fintype L] [DecidableEq L] in
theorem Geom.strict_face (u : Ultra L) (hj : i ≠ j) (hl : u.d i j < u.d i k) :
    Face u i j k := by
  have e := u.tri i k j
  have h := u.tri j k i
  rw [u.symm j i] at h
  exact ⟨hj,hl.le,(le_antisymm ((le_max_iff.mp e).resolve_left (not_le.mpr hl))
    (h.trans (max_le hl.le le_rfl)))⟩

theorem Geom.D_gap (g : Geom u v) (hj : i ≠ j) (hl : u.d i j < u.d i k) :
    D (u.d i j) (u.d i k) (v.d i k) - 1 ≤
      (475 * Real.sqrt 3 / 96) * ((v.d i k-v.d i j) / (2*u.d i j)) :=
  (g.pairData (Geom.strict_face u hj hl)).D_gap

theorem Geom.D_pay (g : Geom u v) (hj : i ≠ j) (hl : u.d i j ≤ u.d i k) :
    D (u.d i j) (u.d i k) (v.d i k) - 1 ≤ ell v * (v.d i k-v.d i j) / 2 := by
  rcases hl.eq_or_lt with he|hh
  · rw [he,D_diag ((u.pos hj).trans_eq he) (g.lower i k),(g.eq_iff _ _ _).mpr he]
    simp
  apply (g.D_gap hj hh).trans
  have hm : 475 * Real.sqrt 3 / 96 ≤ ell v := by
    have hp : 12*q ≤ ell v := (g.params (Geom.strict_face u hj hh)).ep_min
    rw [Slope.root_three]
    linarith only [hp,q_pos]
  have hd := sub_nonneg.mpr ((g.order _ _ _).mpr hh.le)
  have hd₂ : (2:ℝ) ≤ 2 * u.d i j := by linarith only [g.gap hj]
  rw [mul_div_assoc (ell v)]
  exact mul_le_mul hm (div_le_div_of_nonneg_left hd (by norm_num) hd₂)
    (div_nonneg hd (by linarith only [hd₂])) ((by positivity : 0 ≤ 475 * Real.sqrt 3 / 96).trans hm)

end GP.Even
