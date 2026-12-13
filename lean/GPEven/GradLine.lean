import GPEven.GradVoid
import GPEven.RigidLocal

/-! # A barycentric segment and the actual metric on the triangle -/
noncomputable section
namespace GP.Even.Slope
open GP135

variable {s h a b k x y z X Y Z : ℝ} (d : PairData s h a b k)

def lineSpeed (p : Params) (x y z X Y Z : ℝ) : Speed :=
  ⟨((Y-X)-(y-x))/2,(Z-z)/(2*p.u)⟩

theorem speed_vert (p : Params) (x y z X Y Z : ℝ) :
    2*p.u*(lineSpeed p x y z X Y Z).Y = Z-z :=
  mul_div_cancel₀ _ (by have := p.up; positivity : 2*p.u ≠ 0)

def line (h₀ : Bary x y z) (h₁ : Bary X Y Z) : Walk d.params where
  v := lineSpeed d.params x y z X Y Z
  x := mixR x X
  y := mixR y Y
  z := mixR z Z
  bary := ⟨1,zero_lt_one,fun _ ht => h₀.mixed h₁ ht⟩
  dx := by
    apply Soon.all
    intro t
    unfold mixR
    have e := speed_vert d.params x y z X Y Z
    change _ = t*(-1*(((Y-X)-(y-x))/2) + _)
    linear_combination t/2*h₁.add - t/2*h₀.add + t/2*e
  dy := by
    apply Soon.all
    intro t
    unfold mixR
    have e := speed_vert d.params x y z X Y Z
    change _ = t*(1*(((Y-X)-(y-x))/2) + _)
    linear_combination t/2*h₁.add - t/2*h₀.add + t/2*e
  dz := by
    apply Soon.all
    intro t
    rw [mixR,mixR,speed_vert]
    ring

theorem speed_X (h₀ : Bary x y z) (h₁ : Bary X Y Z) :
    s*(line d h₀ h₁).v.X = faceDX s x y X Y := by
  change s*(((Y-X)-(y-x))/2) = _
  unfold faceDX
  ring

theorem speed_Y (h₀ : Bary x y z) (h₁ : Bary X Y Z) :
    s*(line d h₀ h₁).v.Y = faceDY s h z Z := by
  have he := congrArg (·*(line d h₀ h₁).v.Y) (Cuts.u_scale d)
  have hg : 2*d.params.u*(line d h₀ h₁).v.Y = Z-z := speed_vert d.params x y z X Y Z
  unfold faceDY
  linear_combination - he + alt s h * hg


theorem ChargeSlope.flat {mA mB mC m n : ℝ} (q : ChargeSlope s h mA mB mC m n)
    (w : Walk d.params) :
    Flat w.v (fun t => w.x t*mA+w.y t*mB+w.z t*mC) (s*m) (s*n) := by
  have hf := ((w.dx.scale mA).add (w.dy.scale mB)).add (w.dz.scale mC)
  have he : mA*(-1)+mB*1+mC*0 = s*m := by linarith only [q.base]
  have hi : mA*(-d.params.u)+mB*(-d.params.u)+mC*(2*d.params.u) = s*n := by
    linear_combination 2*d.params.u*q.rise + n*(Cuts.u_scale d)
  exact (hf.cast he hi).congr (Soon.all fun _ => by ring)

theorem line_delta (h₀ : Bary x y z) (h₁ : Bary X Y Z) {f : ℝ → ℝ} {m n : ℝ}
    (hf : Flat (line d h₀ h₁).v f m n) :
    Soon fun t => f t-f 0 = t*((m/s)*faceDX s x y X Y+(n/s)*faceDY s h z Z) := by
  have hs := d.short_pos
  apply Soon.imp hf
  intro t e
  rw [e,← speed_X d h₀ h₁,← speed_Y d h₀ h₁,← mul_assoc,div_mul_cancel₀ _ hs.ne',
    ← mul_assoc (n/s),div_mul_cancel₀ _ hs.ne']

end GP.Even.Slope
