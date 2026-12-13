import GPEven.MoveSides
import GP.Faces

/-!
# A local face count without a facial walk

Take two opposite rays at a support vertex, both in the same complementary
region. Each open half plane between them containing a drawn ray contributes
at least two incident *sides* to the region. In particular a lone edge can
give both of them. The proof only uses local constancy of face membership,
and does not assume that the graph is 2-connected.
-/
noncomputable section
namespace GP.Even.Sector
open GP135 Motion Finset Filter Topology Wind Wind.Chart
open scoped RealInnerProductSpace Classical

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {D : Chart s E x} {A : Tag s E} {i : L} {q : Plane}
  {l g : Plane →ₗ[ℝ] ℝ} {r : ℝ}

/-- Direction of a drawn ray, independent of the chosen edge orientation. -/
def ray (x : L → Plane) (i : L) (e : ↥E) : Plane :=
  x e.val.1 - x i + (x e.val.2 - x i)

theorem ray_forward {e : ↥E} (he : Touch i e) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, point x e t = x i + u • ray x i e := by
  rcases he with h|h
  · exact ⟨t,ht,by simp [point,ray,h,AffineMap.lineMap_apply_module']; abel⟩
  refine ⟨1-t,⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,?_⟩
  simp only [point,ray,h,AffineMap.lineMap_apply_module]
  module

theorem ray_backward {e : ↥E} (he : Touch i e) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, point x e t = x i + u • ray x i e := by
  rcases he with h|h
  · exact ⟨u,hu,by simp [point,ray,h,AffineMap.lineMap_apply_module']; abel⟩
  refine ⟨1-u,⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩,?_⟩
  simp only [point,ray,h,AffineMap.lineMap_apply_module]
  module

theorem small_step (p v : Plane) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ Metric.ball p r := by
  have h : ContinuousAt (fun t : ℝ => p + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  apply h.eventually
  simp only [zero_smul,add_zero]
  exact Metric.ball_mem_nhds _ hr

/-- Local membership propagates along a segment avoiding the rays
carrying the selected face. Other edges need not be avoided. -/
theorem propagate
    (hv : ∀ {w}, dist w (x i) < r → w ≠ x i → OnDrawing s E x w →
      ∃ e : ↥E, Touch i e ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, point x e t = w)
    (hline : ∀ p, D.Hit A i p → 0 < l (ray x i p.1) → g (ray x i p.1) = 0)
    {p w : Plane} (hp : p ∈ Metric.ball (x i) r) (hpa : p ∈ D.carrier A)
    (hpl : l (p - x i) = 0) (hpg : 0 < g (p - x i))
    (hw : w ∈ Metric.ball (x i) r) (hwo : ¬ OnDrawing s E x w)
    (hwl : 0 < l (w - x i)) (hwg : 0 ≤ g (w - x i)) :
    w ∈ D.carrier A := by
  have hf : (p ∈ D.carrier A) = (w ∈ D.carrier A) := by
    apply segment_constant (fun z => z ∈ D.carrier A)
    intro t ht
    rcases ht.1.eq_or_lt with h0|h0
    · rw [← h0,AffineMap.lineMap_apply_zero]
      exact D.face_locally_constant hpa.1 A
    rcases ht.2.eq_or_lt with h1|h1
    · rw [h1,AffineMap.lineMap_apply_one]
      exact D.face_locally_constant hwo A
    let z := AffineMap.lineMap p w t
    have hz : z ∈ Metric.ball (x i) r := (convex_ball _ _).lineMap_mem hp hw ht
    have hid : z - x i = (1-t) • (p - x i) + t • (w - x i) := by
      simp only [z,AffineMap.lineMap_apply_module]
      module
    have hzl : 0 < l (z - x i) := by
      rw [hid,map_add,map_smul,map_smul,hpl,smul_zero,zero_add,smul_eq_mul]
      exact mul_pos h0 hwl
    have hzg : 0 < g (z - x i) := by
      rw [hid,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) hpg) (mul_nonneg h0.le hwg)
    by_cases hon : OnDrawing s E x z
    · have hne : z ≠ x i := by intro he; simp [he] at hzl
      obtain ⟨e,he,u,hu,heq⟩ := hv hz hne hon
      have hno (b : Bool) : D.side (e,b) ≠ A := by
        intro hb
        obtain ⟨v,hv',hve⟩ := ray_forward (x := x) he hu
        rw [← heq,hve,add_sub_cancel_left,map_smul,smul_eq_mul] at hzl hzg
        have hl := pos_of_mul_pos_right hzl hv'.1.le
        have hg : g (ray x i e) = 0 := hline (e,b) ⟨hb,he⟩ hl
        simp [hg] at hzg
      have hl := D.near_not_face hno hu
      rw [heq] at hl
      exact hl.mono fun _ hu' => propext (iff_of_false hu' (fun h => h.1 hon))
    exact D.face_locally_constant hon A
  exact hf.mp hpa

end GP.Even.Sector
