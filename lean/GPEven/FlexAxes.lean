import GPEven.FlexDiag
import GP.MotionBalance

/-!
# Varying a pair of side directions

The vectors U and V need not be unit vectors. The parameter is the
increment in their inner product. At fixed oblique coordinates every
squared distance is affine in this parameter.
-/
noncomputable section
namespace GP.Even.Flex
open GP135 Motion Filter Topology
open scoped RealInnerProductSpace

structure Axes where
  U : Plane
  V : Plane
  det : cross U V ≠ 0

namespace Axes
variable (f : Axes)

theorem U_ne : f.U ≠ 0 := by
  intro h
  exact f.det (by rw [h]; simp [cross])

theorem V_ne : f.V ≠ 0 := by
  intro h
  exact f.det (by rw [h]; simp [cross])

def p : Plane →ₗ[ℝ] ℝ where
  toFun x := cross x f.V / cross f.U f.V
  map_add' x y := by rw [←add_div]; congr 1; simp only [cross,PiLp.add_apply]; ring
  map_smul' s x := by rw [smul_cross,mul_div_assoc]; rfl

def q : Plane →ₗ[ℝ] ℝ where
  toFun x := cross f.U x / cross f.U f.V
  map_add' x y := by rw [cross_add,add_div]
  map_smul' s x := by rw [cross_smul,mul_div_assoc]; rfl

@[simp] theorem p_U : f.p f.U = 1 := div_self f.det
@[simp] theorem q_V : f.q f.V = 1 := div_self f.det
@[simp] theorem p_V : f.p f.V = 0 := by
  change cross f.V f.V / _ = _
  rw [cross,mul_comm,sub_self,zero_div]
@[simp] theorem q_U : f.q f.U = 0 := by
  change cross f.U f.U / _ = _
  rw [cross,mul_comm,sub_self,zero_div]

theorem span (x : Plane) : f.p x • f.U + f.q x • f.V = x := by
  ext k
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change cross x f.V / cross f.U f.V * f.U k + cross f.U x / cross f.U f.V * f.V k = x k
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff f.det]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp only [cross] <;> ring

theorem nonzero {x : Plane} (hx : x ≠ 0) : f.p x ≠ 0 ∨ f.q x ≠ 0 := by
  by_contra! h
  apply hx
  rw [← f.span x,h.1,h.2,zero_smul,zero_smul,add_zero]

theorem along_U {x : Plane} (hx : f.q x = 0) : cross x f.U = 0 := by
  rw [← f.span x,hx,zero_smul,add_zero,smul_cross,cross]
  ring

theorem along_V {x : Plane} (hx : f.p x = 0) : cross x f.V = 0 := by
  rw [← f.span x,hx,zero_smul,zero_add,smul_cross,cross]
  ring

def slack (t : ℝ) := ‖f.U‖^2 * ‖f.V‖^2 - (⟪f.U,f.V⟫ + t)^2

theorem small : ∀ᶠ t in 𝓝 (0:ℝ), 0 < f.slack t := by
  have h := sq_pos_of_ne_zero f.det
  have hc : ContinuousAt f.slack 0 :=
    continuousAt_const.sub ((continuousAt_const.add continuousAt_id).pow 2)
  exact continuousAt_const.eventually_lt hc (by
    change 0 < f.slack 0
    rw [slack,add_zero,←pythagoras,add_sub_cancel_right]
    exact h)

def Y (t : ℝ) : Plane :=
  !₂[(⟪f.U,f.V⟫ + t)/‖f.U‖,Real.sqrt (f.slack t)/‖f.U‖]

def deform (t : ℝ) : Plane →ₗ[ℝ] Plane :=
  f.p.smulRight (axis ‖f.U‖) + f.q.smulRight (f.Y t)

theorem deform_apply (t : ℝ) (x : Plane) :
    f.deform t x = f.p x • axis ‖f.U‖ + f.q x • f.Y t := rfl

variable {t : ℝ}

theorem gramU : ⟪axis ‖f.U‖,axis ‖f.U‖⟫ = ⟪f.U,f.U⟫ := by
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,←dist_zero_left,axis_dist_sq]

theorem gramV (ht : 0 < f.slack t) : ⟪f.Y t,f.Y t⟫ = ⟪f.V,f.V⟫ := by
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,←dist_zero_left,Zig.dist_sq]
  simp only [PiLp.zero_apply,sub_zero]
  change ((⟪f.U,f.V⟫+t)/‖f.U‖)^2 + (Real.sqrt (f.slack t)/‖f.U‖)^2 = _
  rw [div_pow,div_pow,←add_div,Real.sq_sqrt ht.le,slack,add_sub_cancel,
    div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr f.U_ne)),mul_comm]

theorem gramUV (t : ℝ) : ⟪axis ‖f.U‖,f.Y t⟫ = ⟪f.U,f.V⟫ + t := by
  have h : ⟪axis ‖f.U‖,f.Y t⟫ = (⟪f.U,f.V⟫+t)/‖f.U‖ * ‖f.U‖ := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,Y,axis]
  rw [h,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr f.U_ne)]

theorem inner_expand (x y : Plane) :
    ⟪x,y⟫ = f.p x * (f.p y * ⟪f.U,f.U⟫ + f.q y * ⟪f.U,f.V⟫) +
      f.q x * (f.p y * ⟪f.U,f.V⟫ + f.q y * ⟪f.V,f.V⟫) := by
  calc
    _ = ⟪f.p x • f.U + f.q x • f.V, f.p y • f.U + f.q y • f.V⟫ := by rw [f.span,f.span]
    _ = _ := by
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
      rw [real_inner_comm f.V f.U]
      ring

theorem inner_deform (ht : 0 < f.slack t) (x y : Plane) :
    ⟪f.deform t x,f.deform t y⟫ =
      ⟪x,y⟫ + t * (f.p x*f.q y + f.q x*f.p y) := by
  rw [f.inner_expand x y,deform_apply,deform_apply]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (axis ‖f.U‖) (f.Y t),gramU,f.gramV ht,f.gramUV]
  ring

theorem dist_deform (ht : 0 < f.slack t) (x y : Plane) :
    dist (f.deform t x) (f.deform t y) ^ 2 =
      dist x y ^ 2 + 2*t*(f.p (x-y)*f.q (x-y)) := by
  rw [dist_eq_norm,←map_sub,←real_inner_self_eq_norm_sq,f.inner_deform ht,
    real_inner_self_eq_norm_sq,dist_eq_norm]
  ring

end Axes
end GP.Even.Flex
