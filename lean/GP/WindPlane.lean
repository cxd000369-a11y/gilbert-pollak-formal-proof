import GP.FacesBase
import Mathlib.Tactic.FieldSimp

/-!
A shear gives a horizontal coordinate nonconstant on every edge. We count
an oriented edge crossing the vertical ray down from p with a half-open
convention at the two abscissas. A vertex correction cancels in every
circulation and makes each individual term locally constant away from
its own segment, including on verticals through vertices.
-/

noncomputable section
namespace GP.Wind
open GP135 Finset Filter Topology

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}

def X (c : ℝ) : Plane →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + c • EuclideanSpace.proj 1

def Y : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1

theorem X_apply (c : ℝ) (p : Plane) : X c p = p 0 + c * p 1 := rfl
theorem Y_apply (p : Plane) : Y p = p 1 := rfl

theorem ext {c : ℝ} {p q : Plane} (h : X c p = X c q) (k : Y p = Y q) : p = q := by
  simp only [X_apply,Y_apply] at h k
  rw [k] at h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact add_right_cancel h
  · exact k

theorem shear (G : Drawing s E x) :
    ∃ c : ℝ, ∀ e ∈ E, X c (x e.1) ≠ X c (x e.2) := by
  let slope (e : L × L) := (x e.2 0 - x e.1 0) / (x e.1 1 - x e.2 1)
  obtain ⟨b,hb⟩ := (E.image slope).finite_toSet.bddAbove
  refine ⟨b+1,fun e he h => ?_⟩
  obtain ⟨ha,hd,hn⟩ := G.ends e he
  have hy : x e.1 1 ≠ x e.2 1 := fun h' => hn (G.inj ha hd (ext h h'))
  have hle : slope e ≤ b := hb (mem_image_of_mem slope he)
  have heq : slope e = b + 1 := by
    simp only [X_apply] at h
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by linarith)
  linarith

def vertical (c : ℝ) : Plane :=
  EuclideanSpace.single 0 (-c) + EuclideanSpace.single 1 1

@[simp] theorem X_vertical (c : ℝ) : X c (vertical c) = 0 := by
  simp [vertical, X_apply, PiLp.add_apply, EuclideanSpace.single_apply]
@[simp] theorem Y_vertical (c : ℝ) : Y (vertical c) = 1 := by
  simp [vertical, Y_apply, PiLp.add_apply, EuclideanSpace.single_apply]

variable {c : ℝ} {a b z : Plane}

def par (c : ℝ) (a b z : Plane) : ℝ := (X c z - X c a) / (X c b - X c a)

def height (c : ℝ) (a b z : Plane) : ℝ :=
  Y z - Y a - par c a b z * (Y b - Y a)

theorem par_cont (c : ℝ) (a b : Plane) : Continuous (par c a b) :=
  ((X c).continuous.sub continuous_const).div_const _
theorem height_cont (c : ℝ) (a b : Plane) : Continuous (height c a b) :=
  (Y.continuous.sub continuous_const).sub ((par_cont c a b).mul continuous_const)

theorem line_X (c : ℝ) (a b : Plane) (t : ℝ) :
    X c (AffineMap.lineMap a b t) = X c a + t * (X c b - X c a) := by
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
  ring

theorem line_Y (a b : Plane) (t : ℝ) :
    Y (AffineMap.lineMap a b t) = Y a + t * (Y b - Y a) := by
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
  ring

theorem par_line (hab : X c a ≠ X c b) (t : ℝ) :
    par c a b (AffineMap.lineMap a b t) = t := by
  rw [par, line_X, add_sub_cancel_left, mul_div_cancel_right₀ t (sub_ne_zero.mpr hab.symm)]

theorem height_line (hab : X c a ≠ X c b) (t : ℝ) :
    height c a b (AffineMap.lineMap a b t) = 0 := by
  rw [height, par_line hab, line_Y]
  ring

theorem line_of_height (hab : X c a ≠ X c b) (hh : height c a b z = 0) :
    AffineMap.lineMap a b (par c a b z) = z := by
  apply ext (c := c)
  · rw [line_X,par,div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
    ring
  · rw [line_Y]
    unfold height at hh
    linarith

theorem height_push (c : ℝ) (a b z : Plane) (t : ℝ) :
    height c a b (z + t • vertical c) = height c a b z + t := by
  simp only [height, par, map_add, map_smul, X_vertical, Y_vertical, smul_eq_mul,
    mul_zero, add_zero, mul_one]
  ring

theorem height_affine (c : ℝ) (a b p q : Plane) (t : ℝ) :
    height c a b (AffineMap.lineMap p q t) =
      (1-t) * height c a b p + t * height c a b q := by
  simp only [height, par, line_X, line_Y, div_eq_mul_inv]
  ring

theorem par_endpoint_a (ha : X c z = X c a) (b : Plane) : par c a b z = 0 := by
  simp [par, ha]
theorem par_endpoint_b (hab : X c a ≠ X c b) (hb : X c z = X c b) : par c a b z = 1 := by
  simp [par,hb,sub_ne_zero.mpr hab.symm]

theorem par_interior_x (hab : X c a ≠ X c b) (h : par c a b z ∈ Set.Ioo (0 : ℝ) 1) :
    (X c a < X c z ∧ X c z < X c b) ∨ (X c b < X c z ∧ X c z < X c a) := by
  obtain ⟨hp,hq⟩ := h
  simp only [par] at hp hq
  rcases lt_or_gt_of_ne hab with h|h
  · have hd := sub_pos.mpr h
    left
    constructor
    · linarith [(lt_div_iff₀ hd).mp hp]
    · linarith [(div_lt_iff₀ hd).mp hq]
  · have hd := sub_neg.mpr h
    right
    constructor
    · linarith [(div_lt_iff_of_neg hd).mp hq]
    · linarith [(lt_div_iff_of_neg hd).mp hp]

theorem par_exterior_x (hab : X c a ≠ X c b) (h : par c a b z ∉ Set.Icc (0 : ℝ) 1) :
    (X c z < X c a ∧ X c z < X c b) ∨ (X c a < X c z ∧ X c b < X c z) := by
  rw [Set.mem_Icc,not_and_or,not_le,not_le] at h
  simp only [par] at h
  rcases lt_or_gt_of_ne hab with h'|h'
  · have hd := sub_pos.mpr h'
    rcases h with hp|hp
    · left; constructor <;> linarith [(div_lt_iff₀ hd).mp hp]
    · right; constructor <;> linarith [(lt_div_iff₀ hd).mp hp]
  · have hd := sub_neg.mpr h'
    rcases h with hp|hp
    · right; constructor <;> linarith [(div_lt_iff_of_neg hd).mp hp]
    · left; constructor <;> linarith [(lt_div_iff_of_neg hd).mp hp]

end GP.Wind
