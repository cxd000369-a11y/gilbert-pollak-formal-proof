import GPEven.SlopeTriple

/-!
# Lemma 16. The corrected top gradient
The bound slack is split into a piece from c and a piece from |X|.
Both coefficients are strictly positive. -/
noncomputable section
namespace GP.Even.Slope
open GP135

namespace Params
variable (p : Params)

theorem top_margin_c : 0 < 9*p.T^2/16-4*p.T-4*p.c-9 := by
  linarith only [sq_nonneg (p.T-10),p.T_num,p.cq]

theorem top_margin_r {r : ℝ} (hr : r ≤ p.A) :
    0 < p.T^2*(1-5*r/4)-5*p.T := by
  have h : 5 < p.T*(1-5*r/4) := by
    rcases le_total p.s 2 with hs|hs
    · have hx : 0.70 ≤ 1-5*r/4 := by linarith only [hr,p.A_small hs]
      linarith only [mul_le_mul_of_nonneg_left hx p.Tp.le,p.T_num]
    · have hx : 0.43 ≤ 1-5*r/4 := by linarith only [hr,p.Au]
      linarith only [mul_le_mul_of_nonneg_left hx p.Tp.le,p.T_long hs]
  linarith only [mul_lt_mul_of_pos_left h p.Tp]

theorem top_horizontal {X x : ℝ} (hx : |x| ≤ 2+p.e) :
    (p.T*X-x)^2 ≤ p.T^2*|X|^2 + 5*p.T*|X| + 4 + 9*p.c := by
  have he : x^2 ≤ 4+9*p.c := by
    have h := sq_le_sq.mpr (le_trans hx (le_abs_self _))
    unfold e at h
    linarith only [h,mul_le_mul_of_nonneg_left p.cq.le p.cp]
  have hd : |X*x| ≤ |X| * 2.5 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hx,p.eh]) (abs_nonneg _)
  have hf := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs (X*x)) hd) p.Tp.le
  rw [sq_abs]
  linarith only [he,hf]

theorem top_vertical {Y y : ℝ} (hY : 3 < p.T*Y) (hmax : Y ≤ 1)
    (hy : -p.u*p.e ≤ y) (hu : y ≤ 2*p.R) :
    (p.T*Y-y)^2 ≤ p.T^2*Y^2 + 4*p.T*p.c + 4*p.c^2 := by
  rcases le_total 0 y with h|h
  · have h₀ := mul_nonneg (show 0 ≤ 2*p.T*Y-y by linarith only [hY,hu,p.Ru]) h
    linarith only [h₀,mul_nonneg p.Tp.le p.cp,sq_nonneg p.c]
  · have hv : -y ≤ 2*p.c := by
      unfold e at hy
      linarith only [hy,mul_le_mul_of_nonneg_right p.uu.le p.cp,p.cp]
    have hs := (sq_le_sq₀ (neg_nonneg.mpr h) (by linarith only [p.cp])).mpr hv
    have h₁ : p.T*Y ≤ p.T := by
      linarith only [mul_le_mul_of_nonneg_left hmax p.Tp.le]
    linarith only [hs,mul_le_mul h₁ hv (neg_nonneg.mpr h) p.Tp.le]

theorem top_ordinary {r Y : ℝ} (hr : r ≤ p.A) (hY : 0 ≤ Y)
    (hy : Y ≤ p.β*(2-r)) :
    9*p.c/16 + r - 5*r^2/4 ≤ 1-r^2-Y^2 := by
  have h₀ := sq_le_sq.mpr (le_trans (abs_of_nonneg hY).le (hy.trans (le_abs_self _)))
  rw [mul_pow] at h₀
  have h₁ : 9/16 ≤ (1-r/2)^2 := by
    linarith only [(sq_le_sq₀ (show (0:ℝ) ≤ 3/4 by norm_num)
      (show 0 ≤ 1-r/2 by linarith only [hr,p.Au])).mpr
      (show 3/4 ≤ 1-r/2 by linarith only [hr,p.Au])]
  have hm := mul_le_mul_of_nonneg_left h₁ p.cp
  unfold c at hm ⊢
  linarith only [h₀,hm]

/-- The explicit residual (3.9). -/
theorem top_margin {X Y x y : ℝ} (hr : |X| ≤ p.A) (hY : 3 < p.T*Y)
    (hy : Y ≤ p.β*(2-|X|)) (hx : |x| ≤ 2+p.e)
    (hl : -p.u*p.e ≤ y) (hu : y ≤ 2*p.R) :
    (p.T*X-x)^2 + (p.T*Y-y)^2 +
      (9*p.T^2/16-4*p.T-4*p.c-9)*p.c +
      (p.T^2*(1-5*|X|/4)-5*p.T) * |X| ≤ p.T^2+4 := by
  have hmax : Y ≤ 1 := by linarith only [hy,p.bh,mul_nonneg p.bp (abs_nonneg X)]
  have hp : 0 ≤ Y := le_of_mul_le_mul_left (by linarith only [hY]) p.Tp
  have hsq := mul_le_mul_of_nonneg_left (p.top_ordinary hr hp hy) (sq_nonneg p.T)
  linarith only [hsq,p.top_horizontal (X := X) hx,p.top_vertical hY hmax hl hu]

theorem top_sq {X Y x y : ℝ} (hr : |X| ≤ p.A) (hY : 3 < p.T*Y)
    (hy : Y ≤ p.β*(2-|X|)) (hx : |x| ≤ 2+p.e)
    (hl : -p.u*p.e ≤ y) (hu : y ≤ 2*p.R) :
    (p.T*X-x)^2 + (p.T*Y-y)^2 ≤ p.T^2+4 ∧
    ((p.T*X-x)^2 + (p.T*Y-y)^2 = p.T^2+4 →
      p.c = 0 ∧ X = 0 ∧ Y = 1 ∧ y = 0 ∧ |x| = 2) := by
  have h₀ := p.top_margin hr hY hy hx hl hu
  have hc := mul_nonneg p.top_margin_c.le p.cp
  have hx₀ := mul_nonneg (p.top_margin_r hr).le (abs_nonneg X)
  refine ⟨by linarith only [hc,hx₀,h₀], fun he => ?_⟩
  have hz : p.c = 0 := by
    by_contra hn
    linarith only [h₀,hx₀,he,mul_pos p.top_margin_c (lt_of_le_of_ne p.cp (Ne.symm hn))]
  have hh : X = 0 := by
    by_contra hn
    linarith only [h₀,hc,he,mul_pos (p.top_margin_r hr) (abs_pos.mpr hn)]
  have hmax : Y ≤ 1 := by linarith only [hy,p.bh,mul_nonneg p.bp (abs_nonneg X)]
  have hmin : 0 < 2*p.T*Y-y := by linarith only [p.Ru,hu,hY]
  have hn : 0 ≤ y := by simpa [e,hz] using hl
  have hb : |x| ≤ 2 := by simpa [e,hz] using hx
  have hs : x^2 ≤ 4 := by linarith only [sq_le_sq.mpr (le_trans hb (le_abs_self _))]
  have h₂ : p.T*Y ≤ p.T := by linarith only [mul_le_mul_of_nonneg_left hmax p.Tp.le]
  have hd := mul_nonneg hn hmin.le
  have he' := (sq_le_sq₀ (show 0 ≤ p.T*Y by linarith only [hY]) p.Tp.le).mpr h₂
  rw [hh] at he
  have hf : p.T*Y = p.T := by
    by_contra hdiff
    have hx' := (sq_lt_sq₀ (show 0 ≤ p.T*Y by linarith only [hY]) p.Tp.le).mpr
      (lt_of_le_of_ne h₂ hdiff)
    linarith only [he,hs,hd,hx']
  have h₁ : Y = 1 := mul_left_cancel₀ p.Tp.ne' (by simpa only [mul_one] using hf)
  have h₃ : y = 0 := by
    by_contra hn'
    linarith only [he,hs,he',mul_pos (lt_of_le_of_ne hn (Ne.symm hn')) hmin]
  refine ⟨hz,hh,h₁,h₃,le_antisymm hb ?_⟩
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  rw [h₁,h₃] at he
  linarith only [he]

end Params
end GP.Even.Slope
