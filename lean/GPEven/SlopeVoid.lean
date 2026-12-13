import GPEven.SlopeBoxes
import GPEven.SlopeTriple

/-! # Lemma 15. A strict estimate for groups meeting none of A, B, C.

All estimates are stated with the factor s included in the K gradient.
The small rectangle bounds are used only for the difference of two
truncations in a single direction. -/

noncomputable section
namespace GP.Even.Slope
open GP135

theorem add_sq_bound {a b x y X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : x^2+y^2 ≤ a^2) (h₂ : X^2+Y^2 ≤ b^2) :
    (x+X)^2+(y+Y)^2 ≤ (a+b)^2 := by
  have hm := mul_le_mul h₁ h₂ (add_nonneg (sq_nonneg X) (sq_nonneg Y)) (sq_nonneg a)
  have hx : x*X+y*Y ≤ a*b := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    linarith only [hm,sq_nonneg (x*Y-y*X)]
  linarith only [h₁,h₂,hx]

theorem sub_sq_bound {a b x y X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : x^2+y^2 ≤ a^2) (h₂ : X^2+Y^2 ≤ b^2) :
    (x-X)^2+(y-Y)^2 ≤ (a+b)^2 := by
  rw [sub_eq_add_neg,sub_eq_add_neg y]
  exact add_sq_bound ha hb h₁ (by simpa only [neg_sq] using h₂)

namespace Params
variable (p : Params)

def allowance : ℝ := p.A+p.β-p.u*q/p.s

theorem sum_small : 4*p.s+1.8 ≤ (1+p.s+p.L)*(1+2*p.u) := by
  apply le_of_mul_le_mul_right _ p.lp
  have h := mul_le_mul_of_nonneg_left (p.axis_u.symm.le.trans
    (mul_le_mul_of_nonneg_left p.HL (show 0 ≤ 2*p.u by linarith only [p.up])))
    (show 0 ≤ 1+p.s+p.L by linarith only [p.s1,p.lp])
  linarith only [h,sq_nonneg (p.L-p.s-0.4),p.s1]

theorem dot_small : 5.25 + 3.8*p.s < p.T*(1-p.allowance) := by
  have h₁ := mul_le_mul_of_nonneg_right p.ell_q
    (show 0 ≤ 1+2*p.u by linarith only [p.up])
  have h₂ := mul_le_mul_of_nonneg_right p.ep_min p.sp.le
  have h₃ := mul_lt_mul_of_pos_right q_lower p.sp
  have hx : 0.5*p.s ≤ 0.049*p.T := by
    unfold T
    linarith only [h₂,h₃,p.sp]
  have hq : p.T*(q/p.s) = p.ell*q := by
    rw [T,mul_assoc,mul_div_cancel₀ _ p.sp.ne']
  have hu : p.T*(p.u*q/p.s) = p.ell*(p.u*q) := by
    rw [T,mul_assoc,mul_div_cancel₀ _ p.sp.ne']
  have ht := mul_lt_mul_of_pos_left p.au p.Tp
  have hw := mul_le_mul_of_nonneg_left p.bh p.Tp.le
  unfold allowance A
  linarith only [h₁,p.sum_small,hx,hq,hu,ht,hw,p.s1]

end Params

namespace Group
variable {p : Params} (g : Group p)

theorem pVoid : |g.xC| + |g.yN| ≤ p.allowance := by
  have hx : |g.xC| ≤ p.A := by
    unfold xC
    rw [abs_le]
    constructor <;> linarith only [g.au,g.bu,g.a0,g.b0]
  have hy : |g.yN| ≤ p.β-p.u*q/p.s := by
    unfold yN
    rw [abs_le]
    have hp := mul_nonneg p.up.le (add_nonneg g.a0 g.b0)
    constructor <;> linarith only [hp,g.sum_bound,g.Vu,g.V0,g.P0]
  unfold Params.allowance
  linarith only [hx,hy]

theorem void_sq {x y : ℝ} (h : x^2+y^2 ≤ (5.25+3.8*p.s)^2) :
    (p.T*g.xC-x)^2+(p.T*g.yN-y)^2 < p.T^2 := by
  have hp := add_nonneg (abs_nonneg g.xC) (abs_nonneg g.yN)
  have hm := mul_nonneg p.Tp.le (hp.trans g.pVoid)
  have h₁ : (p.T*g.xC)^2+(p.T*g.yN)^2 ≤ (p.T*p.allowance)^2 := by
    rw [mul_pow,mul_pow,mul_pow]
    have hh := (sq_le_sq₀ hp (hp.trans g.pVoid)).mpr g.pVoid
    have h₂ : g.xC^2+g.yN^2 ≤ p.allowance^2 := by
      linarith only [hh,sq_abs g.xC,sq_abs g.yN,mul_nonneg (abs_nonneg g.xC) (abs_nonneg g.yN)]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg p.T)]
  have hb : 0 ≤ 5.25+3.8*p.s := by linarith only [p.sp]
  refine lt_of_le_of_lt (sub_sq_bound hm hb h₁ h) ?_
  apply (sq_lt_sq₀ (add_nonneg hm hb) p.Tp.le).mpr
  linarith only [p.dot_small]

end Group
end GP.Even.Slope
