import GPEven.SlopeBalance

/-! The exceptional steep gradient 3∇x in (3.4). This branch is even
and carries no truncation. -/
noncomputable section
namespace GP.Even.Slope.Group
open GP135
variable {p : Params} (g : Group p)

def xA : ℝ := -p.α+g.a+g.b
def yA : ℝ := -p.β+p.u*(g.a-g.b)+g.V
def xC : ℝ := g.b-g.a
def yC : ℝ := 2*p.β-g.P-p.u*(g.a+g.b)-g.V
def yN : ℝ := g.V-g.P-p.u*(g.a+g.b)

theorem basic_norm : (p.T*g.xA)^2+(p.T*g.yA)^2 ≤ p.T^2 := by
  have h := Offset.ordinary (g := g)
  have he := Offset.gap_identity (p := p) (x := 0) (y := 0)
    (r := g.a+g.b) (v := p.u*(g.a-g.b)+g.V)
  have hn := mul_nonneg (sq_nonneg p.T) (h.balance Base.zero).1
  simp only [Params.U, Params.W,zero_div,add_zero] at he hn
  unfold xA yA
  linarith only [p.ab_weighted,he,hn]

theorem basic_inner : q/p.s ≤ -g.xA - p.u*g.yA := by
  have ha := mul_le_mul_of_nonneg_left g.au
    (show 0 ≤ 1+p.u^2 by positivity)
  have hb := mul_le_mul_of_nonneg_left g.bu
    (show 0 ≤ 1-p.u^2 by linarith only [p.u2])
  unfold Params.A at ha hb
  unfold xA yA
  linarith only [ha,hb,mul_le_mul_of_nonneg_left g.vβ p.up.le]

theorem steep :
    (p.T*g.xA-(-3))^2+(p.T*g.yA-(-3*p.u))^2 < p.T^2+4 := by
  have h := mul_le_mul_of_nonneg_left g.basic_inner p.Tp.le
  have he : p.T*(q/p.s) = p.ell*q := by
    rw [Params.T,mul_assoc,mul_div_cancel₀ _ p.sp.ne']
  linarith only [h,he,g.basic_norm,p.u2,p.ell4]

end GP.Even.Slope.Group
