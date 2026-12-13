import GPEven.SlopeRows

/-! Combining horizontal and vertical offsets. This file proves (3.14)
and the squared bound of Lemma 19. -/
noncomputable section
namespace GP.Even.Slope
open GP135

namespace Params
variable (p : Params)

def U (x : ℝ) := p.α + x / p.T
def W (y : ℝ) := p.β + y / p.T

theorem invT : 1 / p.T < 0.097 := by
  rw [div_lt_iff₀ p.Tp]
  linarith only [p.T_num]

theorem invT_long (hs : 2 ≤ p.s) : 1 / p.T < 0.029 := by
  rw [div_lt_iff₀ p.Tp]
  linarith only [p.T_long hs]

theorem margin (hs : p.s ≤ 2) :
    0.18+10.06*(1/p.T) < 1.22/p.s := by
  have h : 10.06 < 3.46*(1+2*p.s)*(1.22-0.18*p.s) := by
    linarith only [mul_nonneg (sub_nonneg.mpr p.s1) (sub_nonneg.mpr hs),p.s1]
  have he : 3.46*(1+2*p.s) ≤ p.ell := by
    have hq : 3.46 ≤ 4*q := by linarith only [q_lower]
    exact le_trans (mul_le_mul_of_nonneg_right hq (by linarith only [p.s1])) p.ell_sq
  rw [← mul_div_assoc, ← lt_sub_iff_add_lt', show 1.22 / p.s - 0.18 =
      (1.22-0.18*p.s)/p.s by have := p.sp; field_simp; ring]
  apply (div_lt_div_iff₀ p.Tp p.sp).mpr
  have hh : 10.06 < p.ell*(1.22-0.18*p.s) :=
    h.trans_le (mul_le_mul_of_nonneg_right he (by linarith only [hs]))
  unfold T
  linarith only [mul_lt_mul_of_pos_right hh p.sp]

end Params

namespace Base
variable {p : Params} {x y : ℝ} (h : Base p x y)
include h

theorem Ulo : 0.866 - 2*(1/p.T) < p.U x := by
  have hx := div_le_div_of_nonneg_right h.box.1 p.Tp.le
  unfold Params.U
  rw [show (-2:ℝ) / p.T = -2*(1/p.T) by ring] at hx
  linarith only [q_lower,p.aq,hx]
theorem Whi : p.W y < 0.5 + 2.53*(1/p.T) := by
  have hy := div_lt_div_of_pos_right h.box.2.2.2 p.Tp
  unfold Params.W
  rw [show 2.53 / p.T = 2.53*(1/p.T) by ring] at hy
  linarith only [p.bh,hy]
theorem Wlo : p.β-p.R/p.T ≤ p.W y := by
  have hy := div_le_div_of_nonneg_right h.box.2.2.1 p.Tp.le
  rw [neg_div] at hy
  unfold Params.W
  linarith only [hy]
theorem Wpos : 0 < p.W y := by
  have hR : p.R/p.T ≤ 0.25 := by
    rw [div_le_iff₀ p.Tp]
    linarith only [p.T_num,p.Ru]
  linarith only [hR,p.alow,q_lower,h.Wlo]

end Base

namespace Offset
variable {p : Params} {g : Group p} {r v x y : ℝ} (h : Offset g r v) (b : Base p x y)

include h b

theorem bal_small (hs : p.s ≤ 2) :
    0 < 2*p.U x-1.28*p.W y-(1+0.64^2)*r := by
  have hq : 0.866 / p.s ≤ q / p.s := div_le_div_of_nonneg_right q_lower.le p.sp.le
  have h₀ := div_pos zero_lt_one p.Tp
  have hw := h.width.2
  unfold Params.A at hw
  rw [show 2/p.T = 2*(1/p.T) by ring] at hw
  rw [show (0.866:ℝ) / p.s = 0.866 * (1/p.s) by ring] at hq
  have hm := p.margin hs
  rw [show 1.22 / p.s = 1.22 * (1/p.s) by ring] at hm
  have hi := div_pos zero_lt_one p.sp
  linarith only [b.Ulo,b.Whi,hm,hq,p.au,hw,h₀,hi,h.nonneg]

omit h in
theorem bal_large (hs : 2 ≤ p.s) : 1.61 < 2*p.U x ∧ 2*p.W y < 1.15 := by
  constructor <;> linarith only [b.Ulo,b.Whi,p.invT_long hs]

theorem negative (hv : v < 0) : 0 < r*(2*p.U x-r)+v*(2*p.W y-v) := by
  have hr : 0 < r := by linarith only [hv,h.lower.1]
  have hw : 0 ≤ 2*p.W y-v := by linarith only [b.Wpos,hv]
  have haux (hα : 0 < 2*p.U x-1.28*p.W y-(1+0.64^2)*r) :
      0 < r*(2*p.U x-r)+v*(2*p.W y-v) := by
    have h₁ := mul_le_mul h.lower.1
      (show 2*p.W y-v ≤ 2*p.W y+0.64*r by linarith only [h.lower.1])
      hw (by linarith only [hr])
    linarith only [h₁,mul_pos hr hα]
  rcases le_total p.s 2 with hs|hs
  · exact haux (h.bal_small b hs)
  obtain ⟨hu,hw'⟩ := bal_large b hs
  rcases le_total r 0.5 with hlo|hhi
  · exact haux (by linarith only [hu,hw',hlo])
  have h₂ := mul_le_mul h.lower.2
    (show 2*p.W y-v ≤ 1.15+0.27 by linarith only [hw',h.lower.2]) hw (by norm_num)
  have h₃ := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h.maxr.le)
  linarith only [h₂,h₃,mul_lt_mul_of_pos_left hu hr,hhi]

/-- Lemma 19, first part. Equality forces no offset in either direction. -/
theorem balance :
    0 ≤ r*(2*p.U x-r)+v*(2*p.W y-v) ∧
    (r*(2*p.U x-r)+v*(2*p.W y-v) = 0 → r = 0 ∧ v = 0) := by
  rcases lt_or_ge v 0 with hv|hv
  · have hpos := h.negative b hv
    exact ⟨hpos.le,fun he => (hpos.ne' he).elim⟩
  have hr : 0 < 2*p.U x-r := by linarith only [b.Ulo,h.maxr,p.invT]
  have hw : 0 < 2*p.W y-v := by linarith only [b.Wlo,h.upper]
  have hr₁ := mul_nonneg h.nonneg hr.le
  have hw₁ := mul_nonneg hv hw.le
  refine ⟨add_nonneg hr₁ hw₁,fun he => ?_⟩
  have hr₂ : r*(2*p.U x-r) = 0 := by linarith only [he,hr₁,hw₁]
  have hw₂ : v*(2*p.W y-v) = 0 := by linarith only [he,hr₁,hw₁]
  exact ⟨(mul_eq_zero.mp hr₂).resolve_right hr.ne',(mul_eq_zero.mp hw₂).resolve_right hw.ne'⟩

omit h b in
theorem gap_identity :
    (p.T*(-p.U x+r))^2 + (p.T*(-p.W y+v))^2 +
      p.T^2*(r*(2*p.U x-r)+v*(2*p.W y-v)) =
      (-p.T*p.α-x)^2 + (-p.T*p.β-y)^2 := by
  have hx : -p.T*p.α-x = -p.T*p.U x := by
    unfold Params.U
    rw [neg_mul,neg_mul,mul_add,mul_div_cancel₀ x p.Tp.ne']
    ring
  have hy : -p.T*p.β-y = -p.T*p.W y := by
    unfold Params.W
    rw [neg_mul,neg_mul,mul_add,mul_div_cancel₀ y p.Tp.ne']
    ring
  rw [hx,hy]
  ring

/-- Squared bound and equality information for all corrected branches. -/
theorem sq :
    (p.T*(-p.U x+r))^2 + (p.T*(-p.W y+v))^2 ≤ p.T^2+4 ∧
    ((p.T*(-p.U x+r))^2 + (p.T*(-p.W y+v))^2 = p.T^2+4 →
      r = 0 ∧ v = 0 ∧ g.a = 0 ∧ g.b = 0 ∧ g.V = 0 ∧ p.c = 0 ∧
      ((x = -1 ∧ y = 2*q) ∨ (x = 1 ∧ y = -2*q))) := by
  have id := gap_identity (p := p) (x := x) (y := y) (r := r) (v := v)
  have hz := mul_nonneg (sq_nonneg p.T) (h.balance b).1
  refine ⟨by linarith only [id,hz,b.safe.sq],fun he => ?_⟩
  have h₁ := b.safe.tight (by linarith only [id,hz,b.safe.sq,he])
  have h₂ : p.T^2*(r*(2*p.U x-r)+v*(2*p.W y-v)) = 0 := by
    linarith only [id,hz,b.safe.sq,he]
  obtain ⟨hr,hv⟩ := (h.balance b).2 ((mul_eq_zero.mp h₂).resolve_left
    (sq_pos_of_pos p.Tp).ne')
  obtain ⟨ha,hb,hw⟩ := h.vanish hr hv
  exact ⟨hr,hv,ha,hb,hw,h₁⟩

end Offset
end GP.Even.Slope
