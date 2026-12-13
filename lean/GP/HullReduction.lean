import GP.HullTriangle
import GP.Faces
import Mathlib.Data.Sym.Sym2

/-!
# Count convex hull boundary vertices and missing sides first

This count has no assumptions about the ultrametric, and has no conclusion
yet about the number of strictly interior supports.
-/
noncomputable section
namespace GP
open GP135 Finset Filter Topology Hull

variable {L : Type} {s : Finset L} {x : L → Plane} {E : Finset (L × L)}
  {C : Set Plane}

/-- The missing elementary sides of the hull. The two orientations represent
the same element of Sym2. Side.gap prevents skipping collinear vertices. -/
def Hull.missing (s : Finset L) (E : Finset (L × L)) (x : L → Plane) :
    Finset (Sym2 L) := by
  classical
  exact ((s ×ˢ s).filter fun e =>
    (∃ f g, Side s x f g e.1 e.2) ∧ e ∉ E ∧ e.swap ∉ E).image (fun e => s(e.1,e.2))

theorem Hull.Saturated.no_missing (h : Saturated s E x) : (missing s E x).card = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_not_mem
  intro p hp
  obtain ⟨e,he,_⟩ := mem_image.mp hp
  obtain ⟨⟨f,g,hfg⟩,he',hr⟩ := (mem_filter.mp he).2
  exact (h hfg).elim he' hr

/-- Formula (13) in 178. If even a single elementary hull edge were missing,
the enlarged drawing would contradict the first count. Then the exterior
can be counted separately, giving the matching upper bound on the wall. -/
theorem Drawing.hull_count (G : Drawing s E x)
    (hm : 3 ≤ s.card) (hi : NoIsolates s E)
    (hC : IsConnected C) (hoff : ∀ z ∈ C, ¬ OnDrawing s E x z)
    (hsee : SeesAll s E x C)
    (hinside : ∀ z ∈ C, InsideAll s x z)
    (hsize : 2 * s.card ≤ E.card + 3) :
    (wall s x).card = 3 ∧ (missing s E x).card = 0 ∧ Saturated s E x := by
  have hs : Saturated s E x := saturated_of_count G hi hoff hsee hinside hsize
    (fun _ G' hi' hoff' hsee' => G'.face_bound hm hi' hC hoff' hsee')
  obtain ⟨z,hz⟩ := hC.nonempty
  have hin := hinside z hz
  have hk : C ⊆ region s x := fun y hy =>
    interior_subset (InsideAll.mem_interior (hinside y hy))
  have hw := G.exterior_bound hm hi hC hoff hsee hk
    (region_locally_constant hs hin.interior_nonempty) (wall_subset s x)
    (fun _ h => wall_visible h) hsize
  exact ⟨le_antisymm hw hin.wall.card,hs.no_missing,hs⟩

end GP
