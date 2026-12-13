import GPEven.PassageShape
import GPEven.ZigFrame

/-!
# The explicit single-cut model in the independent language

The ordering condition specifies pairwise distances. Here it is shown
equivalent to one global Euclidean similarity of the coordinate list.
The bottleneck is computed on the actual terminal set, using all paths
allowed by the independent definition.
-/
noncomputable section
namespace GP199
open GP.Even

variable {I : Type} [Fintype I] {x : I → Plane} {r t : ℝ} {j : ℕ}

/-- A single similarity realizes the given ordered list of distances,
including the option of a reflection. -/
theorem ordered_iff_similarity {e : Fin (Fintype.card I) ≃ I}
    (hn : 2 ≤ Fintype.card I) (hr : 0 < r) (ht : 0 ≤ t) :
    ordered x e r j t ↔ ∃ f : Plane ≃ Plane,
      (∀ a b, dist (f a) (f b) = r * dist a b) ∧
      ∀ i, f (point j t i.val) = x (e i) := by
  constructor
  · intro ho
    let idx : ℕ → Fin (Fintype.card I) :=
      fun i => ⟨min i (Fintype.card I - 1),by omega⟩
    have hi (i : ℕ) (h : i ≤ Fintype.card I - 1) : (idx i).val = i := min_eq_left h
    let y := x ∘ e ∘ idx
    have hp : ∀ i ≤ Fintype.card I - 1, ∀ k ≤ Fintype.card I - 1,
        dist (y i) (y k) = r * dist (GP.Zig.point j t i) (GP.Zig.point j t k) := by
      intro i hi' k hk'
      simpa only [y,Function.comp_apply,library_point,hi i hi',hi k hk'] using ho (idx i) (idx k)
    obtain ⟨f,hf,h⟩ := GP.Zig.similarity (by omega) ht hr hp
    refine ⟨f,hf,?_⟩
    intro i
    have hle : i.val ≤ Fintype.card I - 1 := by have := i.isLt; omega
    rw [library_point,h i.val hle]
    exact congrArg (x ∘ e) (Fin.ext (hi _ hle))
  rintro ⟨f,hf,h⟩ i k
  rw [←h i,←h k,hf]

variable {X : Finset Plane} {e : Fin (Fintype.card ↥X) ≃ ↥X}

theorem ordered.actual (h : ordered Subtype.val e r j t) (hr : 0 < r) (ht : 0 ≤ t)
    (i k : Fin (Fintype.card ↥X)) :
    bottleneck X (e i) (e k) = r * prescribed j t i.val k.val := by
  rw [library_bottleneck,library_prescribed]
  exact GP.Zig.real_bottleneck e j hr ht ((library_ordered _ _ _ _ _).mp h) i k

theorem ordered.tight (h : ordered Subtype.val e r j t) (hr : 0 < r) (ht : 0 ≤ t)
    (i k : Fin (Fintype.card ↥X)) :
    dist (e i).val (e k).val = bottleneck X (e i) (e k) ↔
      i.val ≤ k.val+2 ∧ k.val ≤ i.val+2 := by
  rw [h.actual hr ht,h,library_point,library_prescribed,mul_right_inj' hr.ne']
  rcases lt_trichotomy i.val k.val with h|h|h
  · rw [GP.Zig.point_tight ht h]
    omega
  · rw [h,dist_self,GP.Zig.sep_self]
    exact iff_of_true rfl (by omega)
  rw [dist_comm,GP.Zig.sep_symm,GP.Zig.point_tight ht h]
  omega

theorem shape.actual (hs : shape X t) (ht : 0 ≤ t) :
    ∃ (e : Fin (Fintype.card ↥X) ≃ ↥X) (j : ℕ), j+1 < X.card ∧
      ordered Subtype.val e (spacing X) j t ∧
      ∀ i k, bottleneck X (e i) (e k) = spacing X * prescribed j t i.val k.val := by
  obtain ⟨e,j,hj,ho⟩ := hs
  have hn : 2 ≤ X.card := by omega
  have hr : 0 < spacing X := by
    rw [library_spacing hn,←GP.geoUltra_rho]
    exact (GP.geoUltra X).rho_pos (by simpa)
  exact ⟨e,j,hj,ho,ho.actual hr ht⟩

end GP199
