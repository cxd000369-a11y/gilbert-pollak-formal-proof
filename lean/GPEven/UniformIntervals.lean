import GPEven.UniformPiece

/-! The two truncations have breakpoints α ≤ 1/2 ≤ β. Their middle
interval can collapse; in that case no slope is inferred on that piece. -/
noncomputable section
namespace GP.Even.Uniform
open Finset

variable {L : Type} [Fintype L] [DecidableEq L]
    {u v : Ultra L} {W : Finset L} {i j : L}

theorem interval (h : EdgeStrict u v) (hw : W.card % 2 = 0) (hne : i ≠ j) (U : Finset L)
    {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (a b c d : ℝ)
    (ha : ∀ t ∈ Set.Icc l r, max 0 (1 - slopeB u v U i j * t) = a*t+b)
    (hc : ∀ t ∈ Set.Icc l r, max 0 (1 - slopeB u v U j i * (1-t)) = c*t+d) :
    Piece (fun t => edgeF u v W ⟨i,j,t⟩ U) (u.d i j) l r := by
  let K : ℝ := Real.sqrt (ell v ^ 2 + 4)
  let q (x y : ℝ) := chi W U * ((1 - 2*bit U i)*x + (1 - 2*bit U j)*y)
  let p : ℝ := (ell v * (v.fees.p j U - v.fees.p i U) -
      (bit U j - bit U i + q a c)) / K
  let s : ℝ := (ell v * v.fees.p i U - (bit U i + q b d)) / K
  refine affine (u.pos hne) p s ?_ ?_
  · intro t ht
    simp only [edgeF,Pin.cost,edgeK,if_neg hne,ha t ht,hc t ht,p,s,K,q]
    ring
  intro hlt
  exact h hw hne ⟨hl,hlt.le.trans hr⟩ ⟨hl.trans hlt.le,hr⟩ hlt.ne U

theorem all (h : EdgeStrict u v) (hw : W.card % 2 = 0) (hne : i ≠ j) (U : Finset L) :
    Piece (fun t => edgeF u v W ⟨i,j,t⟩ U) (u.d i j) 0 1 := by
  let A := slopeB u v U i j
  let B := slopeB u v U j i
  let α := 1 / A
  let β := 1 - 1 / B
  have hA : 2 ≤ A := slopeB_lower u v U hne
  have hB : 2 ≤ B := slopeB_lower u v U hne.symm
  have pa : 0 < A := by linarith
  have pb : 0 < B := by linarith
  have hα : 0 ≤ α := div_nonneg zero_le_one pa.le
  have hβ : β ≤ 1 := sub_le_self _ (div_nonneg zero_le_one pb.le)
  have hab : α ≤ β := by
    have ha := (div_le_iff₀ pa).mpr (by linarith only [hA] : 1 ≤ (1/2:ℝ) * A)
    have hb := (div_le_iff₀ pb).mpr (by linarith only [hB] : 1 ≤ (1/2:ℝ) * B)
    exact le_trans ha (by unfold β; linarith only [hb])
  have hl {t : ℝ} (ht : α ≤ t) : max 0 (1 - A*t) = 0 := by
    apply max_eq_left
    rw [mul_comm]
    exact sub_nonpos.mpr ((div_le_iff₀ pa).mp ht)
  have hr {t : ℝ} (ht : t ≤ β) : max 0 (1 - B*(1-t)) = 0 := by
    apply max_eq_left
    rw [mul_comm]
    exact sub_nonpos.mpr ((div_le_iff₀ pb).mp (le_sub_comm.mp ht))
  apply Piece.join (m := β) _ _ (u.pos hne).le
  · apply Piece.join (m := α) _ _ (u.pos hne).le
    · refine interval h hw hne U le_rfl (hab.trans hβ) (-A) 1 0 0 ?_ ?_
      · intro t ht
        have h1 : 0 ≤ 1 - slopeB u v U i j * t := by
          rw [mul_comm]
          exact sub_nonneg.mpr ((le_div_iff₀ pa).mp ht.2)
        rw [max_eq_right h1]
        change 1 - A * t = _
        ring
      intro t ht
      rw [hr (ht.2.trans hab),zero_mul,zero_add]
    refine interval h hw hne U hα hβ 0 0 0 0 ?_ ?_
    · intro t ht; rw [hl ht.1,zero_mul,zero_add]
    intro t ht; rw [hr ht.2,zero_mul,zero_add]
  refine interval h hw hne U (hα.trans hab) le_rfl 0 0 B (1-B) ?_ ?_
  · intro t ht; rw [hl (hab.trans ht.1),zero_mul,zero_add]
  intro t ht
  have h1 : 0 ≤ 1 - slopeB u v U j i * (1-t) := by
    rw [mul_comm]
    exact sub_nonneg.mpr ((le_div_iff₀ pb).mp (sub_le_comm.mp ht.1))
  rw [max_eq_right h1]
  change 1 - B * (1-t) = _
  ring

end GP.Even.Uniform
