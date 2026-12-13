import GP.HullReduction
import GP.HullPlaced
import GP.Faces

/-!
# The tight support graph is a genuine triangle
-/
noncomputable section
namespace GP.Drawing
open GP135 Finset Filter Topology Hull

variable {L : Type} {s : Finset L} {x : L → Plane} {E : Finset (L × L)}
  {C : Set Plane} {u : Ultra L}

/-- The side count excludes all missing segments before the exterior
count is used. In particular the three equalities refer to the original
distance lower bounds. The full label type remains unchanged. -/
theorem tight_triangle (G : Drawing s E x)
    (hm : 3 ≤ s.card) (hi : NoIsolates s E)
    (hC : IsConnected C) (hoff : ∀ z ∈ C, ¬ OnDrawing s E x z)
    (hsee : SeesAll s E x C)
    (hinside : ∀ z ∈ C, ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 → ∃ i ∈ s, l z < l (x i))
    (hsize : 2 * s.card ≤ E.card + 3) (ht : TightSet u s x E) (hsp : Spaced u s x) :
    s.card = 3 ∧ ∃ (b : Tri) (a : Fin 3 → L), (∀ i, a i ∈ s) ∧
      (∀ i ∈ s, ∃ j, a j = i) ∧ (∀ i, b i = x (a i)) ∧
      (∀ i j, dist (b i) (b j) = u.d (a i) (a j)) := by
  obtain ⟨hw,_,hs⟩ := G.hull_count hm hi hC hoff hsee hinside hsize
  obtain ⟨z,hz⟩ := hC.nonempty
  exact triangle_of_wall (hinside z hz) hs hw.le ht hsp

end GP.Drawing
