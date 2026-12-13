import GPEven.SlopeBase

/-! Uniform estimates on the longitudinal and transverse offsets at a
base corner. They cover all six rows of (3.11), including both choices
of the earlier split at the base. -/
noncomputable section
namespace GP.Even.Slope
open GP135

namespace Params
variable (p : Params)

theorem uL : 1 ≤ 2*p.u*p.L := by
  linarith only [p.s1,p.axis_u,mul_le_mul_of_nonneg_left p.HL p.up.le]

theorem uT : 8*q*(4*p.u+1)*p.s ≤ 4*p.u*p.T := by
  have h : 4*p.u+1 ≤ 2*p.u*(1+p.s+p.L) := by
    linarith only [p.uL,mul_le_mul_of_nonneg_left p.s1 p.up.le]
  have h' : 8*q*(4*p.u+1) ≤ 4*p.u*p.ell := by
    linarith only [mul_le_mul_of_nonneg_left h q_pos.le, mul_le_mul_of_nonneg_left p.fee p.up.le]
  unfold T
  linarith only [mul_le_mul_of_nonneg_right h' p.sp.le]

theorem small_T_cost : 6.9 / p.T ≤ (4*p.u/(4*p.u+1))/p.s := by
  have hu : 0 < 4*p.u+1 := by linarith only [p.up]
  rw [div_div]
  apply (div_le_div_iff₀ p.Tp (mul_pos hu p.sp)).mpr
  have hq : (6.9 : ℝ) ≤ 8*q := by linarith only [q_lower]
  linarith only [p.uT,mul_le_mul_of_nonneg_right hq (mul_pos hu p.sp).le]

theorem rationalCost :
    4*p.u/(4*p.u+1) - 0.848*p.u < 0.292 := by
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (show 0 < 4*p.u+1 by linarith only [p.up])]
  linarith only [sq_nonneg (p.u-124/424)]

theorem small_budget : p.u*p.A-p.u*q/p.s+6.9/p.T < 0.292 := by
  have hA : p.u*p.A - p.u*q/p.s ≤ 0.451*p.u - (1.299*p.u)/p.s := by
    unfold A
    have h : 1.299*p.u/p.s ≤ (1.5*p.u)*q/p.s := div_le_div_of_nonneg_right
      (by linarith only [mul_lt_mul_of_pos_right q_lower p.up,p.up]) p.sp.le
    rw [mul_div_assoc (1.5*p.u)] at h
    rw [mul_div_assoc p.u]
    linarith only [h,mul_le_mul_of_nonneg_left p.au.le p.up.le]
  have hr : 0.451*p.u + (4*p.u/(4*p.u+1) - 1.299*p.u) / p.s < 0.292 := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ p.sp]
    have h := mul_le_mul_of_nonneg_left p.s1
      (show 0 ≤ 0.292 - 0.451*p.u by linarith only [p.uu])
    linarith only [p.rationalCost,h]
  rw [sub_div] at hr
  linarith only [hA,p.small_T_cost,hr]

theorem long_budget (hs : 2 ≤ p.s) :
    (p.u+0.34)*p.A + 2*p.R/p.T < p.β := by
  have hA : (p.u + 0.34)*p.A ≤ 0.415 - 0.397/p.s := by
    have h := mul_le_mul_of_nonneg_right
      (show p.u+0.34 ≤ 0.918 by linarith only [p.uu]) p.Ap
    unfold A at *
    have hf : 0.397/p.s ≤ 0.459*q/p.s := div_le_div_of_nonneg_right
      (by linarith only [q_lower]) p.sp.le
    rw [mul_div_assoc] at hf
    linarith only [h,p.au,hf]
  have hT : 2*p.R/p.T ≤ 0.260/p.s := by
    apply (div_le_div_iff₀ p.Tp p.sp).mpr
    linarith only [p.T_longs hs,mul_lt_mul_of_pos_right q_lower p.sp,
      mul_lt_mul_of_pos_right p.Ru p.sp,p.sp]
  have hr : 0.260 / p.s ≤ 0.397 / p.s :=
    div_le_div_of_nonneg_right (by norm_num) p.sp.le
  linarith only [hA,hT,hr,p.alow,q_lower]

theorem A_small (hs : p.s ≤ 2) : p.A < 0.2345 := by
  have h := div_le_div_of_nonneg_left q_pos.le p.sp hs
  unfold A
  linarith only [h,p.au,q_lower]

theorem uA_small : p.u*p.A < 0.27 := by
  linarith only [mul_le_mul p.uu.le p.Au.le p.Ap (by norm_num)]

theorem cosA_long : p.u*p.A + 0.34*(1-2*q*p.u)*p.A < 0.27 := by
  have h : p.u + 0.34*(1-2*q*p.u) ≤ 0.578 := by
    have hq := mul_le_mul_of_nonneg_right q_lower.le p.up.le
    linarith only [hq,p.uq,p.up,p.uu]
  linarith only [mul_le_mul_of_nonneg_right h p.Ap,p.Au]

theorem rise : 2*p.R + 4*p.u ≤ 6.9 := by
  linarith only [p.Ru,p.uu]

theorem boundAFallback : p.β+p.u*p.A-p.u*q/p.s+6.9/p.T-2*p.R/p.T <
    2*(p.β-p.R/p.T) := by
  have h := p.small_budget
  rw [show 2*p.R/p.T = 2*(p.R/p.T) by ring]
  linarith only [h,p.alow,q_lower]

end Params


/-- Bounds supplied by the split below s. They use the same pair
(k,j) of (3.5) for both horizontal and vertical offsets. -/
structure Diff (p : Params) (a k j : ℝ) : Prop where
  k0 : 0 ≤ k
  ku : k ≤ 5*a/6
  jl : 1.98*p.u*k ≤ j
  j0 : j-p.u*a ≤ 0.56*a
  j1 : 2 ≤ p.s → j-p.u*a ≤ 0.34*(1-2*q*p.u)*a
  both : j-p.u*(a+k) ≤ 0.64*(a-k)

/-- Offsets of (3.11). B exterior uses the ordinary row after changing
the base gradient. All four sign changes are explicit. -/
inductive Offset {p : Params} (g : Group p) : ℝ → ℝ → Prop
  | ordinary : Offset g (g.a+g.b) (p.u*(g.a-g.b)+g.V)
  | top (w : ℝ) (hw : g.V/6 ≤ w) (hu : w ≤ g.V+4*p.u/p.T) :
      Offset g (g.a+g.b) (p.u*(g.a-g.b)+w)
  | outer : Offset g (g.a+g.b+2/p.T) (p.u*(g.a-g.b)+g.V+(p.R-p.u)/p.T)
  | ainner (k j : ℝ) (hd : Diff p g.a k j) :
      Offset g (g.a+g.b-k) (p.u*(g.a-g.b+k)+g.V-j)
  | binner (k j : ℝ) (hd : Diff p g.b k j) :
      Offset g (g.a+g.b-k) (p.u*(g.a-g.b-k)+g.V+j)

namespace Diff
variable {p : Params} {a k j : ℝ} (h : Diff p a k j)
include h

theorem mono : p.u*k ≤ j := by linarith only [h.jl,mul_nonneg p.up.le h.k0]

theorem small (ha : a ≤ p.A) (hs : p.s ≤ 2) : j-p.u*a ≤ 0.132 := by
  linarith only [h.j0,ha,p.A_small hs]

end Diff
end GP.Even.Slope
