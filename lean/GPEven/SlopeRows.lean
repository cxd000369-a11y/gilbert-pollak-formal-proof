import GPEven.SlopeOffset

/-! Verification of all six offset rows and their equality cases. -/
noncomputable section
namespace GP.Even.Slope
open GP135

namespace Offset
variable {p : Params} {g : Group p} {r v : ℝ}

theorem width (h : Offset g r v) : (g.a+g.b)/6 ≤ r ∧ r ≤ 2*p.A + 2/p.T := by
  have ht := div_pos (show (0:ℝ) < 2 by norm_num) p.Tp
  have ha := g.a0
  have hb := g.b0
  have hu := g.au
  have hv := g.bu
  cases h with
  | ordinary | top | outer => constructor <;> linarith
  | ainner k j hd | binner k j hd =>
    constructor <;> linarith only [ht,ha,hb,hu,hv,hd.k0,hd.ku]

theorem nonneg (h : Offset g r v) : 0 ≤ r := by
  linarith only [h.width.1,g.a0,g.b0]

theorem maxr (h : Offset g r v) : r < 0.902 := by
  have he : 2/p.T ≤ q/p.s := by
    apply (div_le_div_iff₀ p.Tp p.sp).mpr
    have hq : 2 ≤ p.ell*q := by linarith only [p.ell4]
    unfold Params.T
    linarith only [mul_le_mul_of_nonneg_right hq p.sp.le]
  have hu := h.width.2
  unfold Params.A at hu
  linarith only [hu,he,p.au]

theorem vanish (h : Offset g r v) (hr : r = 0) (hv : v = 0) :
    g.a = 0 ∧ g.b = 0 ∧ g.V = 0 := by
  have ha : g.a = 0 := by linarith only [h.width.1,g.a0,g.b0,hr]
  have hb : g.b = 0 := by linarith only [h.width.1,g.a0,g.b0,hr]
  refine ⟨ha,hb,?_⟩
  cases h with
  | ordinary => simpa [ha,hb] using hv
  | top w hw hu =>
    have hw' : w = 0 := by simpa [ha,hb] using hv
    linarith only [hw',g.V0,hw]
  | outer => linarith only [hr,ha,hb,div_pos (show (0:ℝ) < 2 by norm_num) p.Tp]
  | ainner k j hd | binner k j hd =>
    have hk : k = 0 := by linarith only [hr,ha,hb]
    have hj : j = 0 := by
      have hl := hd.mono
      have hz := hd.j0
      simp only [ha,hb,hk,mul_zero,sub_zero] at hl hz
      exact le_antisymm hz hl
    simpa [ha,hb,hk,hj] using hv


theorem upper (h : Offset g r v) : v < 2*(p.β-p.R/p.T) := by
  have hs (w : ℝ) (hw : w + 2*(p.R/p.T) ≤
      p.β+p.u*p.A-p.u*q/p.s+6.9/p.T+0.132) :
      w < 2*(p.β-p.R/p.T) := by
    linarith only [hw,p.small_budget,p.alow,q_lower]
  have ha := mul_le_mul_of_nonneg_left g.au p.up.le
  have hb := mul_nonneg p.up.le g.b0
  have hr : 2*(p.R/p.T) ≤ 6.9/p.T := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [p.Ru]) p.Tp.le
  cases h with
  | ordinary =>
    apply hs
    linarith only [ha,hb,g.Vu,hr]
  | top w hw hu =>
    have he : 2*(p.R/p.T) + 4*p.u/p.T ≤ 6.9/p.T := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right p.rise p.Tp.le
    apply hs
    linarith only [ha,hb,g.Vu,hu,he]
  | outer =>
    have he : 2*(p.R/p.T) + (p.R-p.u)/p.T ≤ 6.9/p.T := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [p.Ru,p.up]) p.Tp.le
    apply hs
    linarith only [ha,hb,g.Vu,he]
  | ainner k j hd =>
    apply hs
    linarith only [ha,hb,g.Vu,hr,hd.mono]
  | binner k j hd =>
    have hk := mul_nonneg p.up.le hd.k0
    rcases le_total p.s 2 with hlo|hhi
    · apply hs
      linarith only [ha,g.Vu,hr,hk,hd.small g.bu hlo]
    · have h₁ := mul_le_mul_of_nonneg_left g.bu
        (show 0 ≤ 1-2*q*p.u by linarith only [p.uq])
      have hj : j-p.u*g.b ≤ 0.34*p.A := by
        linarith only [hd.j1 hhi,h₁,mul_nonneg (mul_pos q_twice_pos p.up).le p.Ap]
      have h₂ := p.long_budget hhi
      rw [mul_div_assoc] at h₂
      linarith only [h₂,ha,hj,g.vβ,hk]

theorem lower (h : Offset g r v) : -v ≤ 0.64*r ∧ -v ≤ 0.27 := by
  have ha := mul_nonneg p.up.le g.a0
  have hb := mul_le_mul_of_nonneg_left g.bu p.up.le
  have h₁ := mul_le_mul_of_nonneg_right p.uu.le g.b0
  have h₂ : p.u*g.b ≤ 0.64*g.b := by linarith only [h₁,g.b0]
  have h₃ : p.u*g.b ≤ 0.27 := by linarith only [hb,p.uA_small]
  have hn (w t : ℝ) (hw : -w ≤ p.u*g.b) (ht : g.b ≤ t) :
      -w ≤ 0.64*t ∧ -w ≤ 0.27 :=
    ⟨by linarith only [hw,ht,h₂],le_trans hw h₃⟩
  cases h with
  | ordinary => exact hn _ _ (by linarith only [ha,g.V0]) (by linarith only [g.a0])
  | top w hw hu => exact hn _ _ (by linarith only [ha,hw,g.V0]) (by linarith only [g.a0])
  | outer =>
    have he := div_pos (show 0 < p.R-p.u by linarith only [p.Rq,p.uu,q_lower]) p.Tp
    have hf := div_pos (show (0:ℝ) < 2 by norm_num) p.Tp
    exact hn _ _ (by linarith only [ha,g.V0,he]) (by linarith only [g.a0,hf])
  | ainner k j hd =>
    have hk := mul_nonneg p.up.le hd.k0
    refine ⟨by linarith only [hd.both,h₂,g.V0],?_⟩
    rcases le_total p.s 2 with hlo|hhi
    · linarith only [hk,g.V0,hd.j0,h₁,g.au,g.bu,p.A_small hlo]
    · have h₄ := mul_le_mul_of_nonneg_left g.au
        (show 0 ≤ 1-2*q*p.u by linarith only [p.uq])
      linarith only [hk,g.V0,hd.j1 hhi,h₄,hb,p.cosA_long]
  | binner k j hd =>
    have hk := mul_nonneg p.up.le hd.k0
    have hf := mul_le_mul_of_nonneg_left hd.ku p.up.le
    have hi := mul_le_mul_of_nonneg_right p.uu.le
      (show 0 ≤ g.b-k by linarith only [hd.ku,g.b0])
    constructor
    · linarith only [ha,hf,hi,hd.jl,g.V0,g.a0,hd.ku,g.b0]
    · linarith only [ha,hd.mono,g.V0,h₃]

end Offset
end GP.Even.Slope
