import GP.Base

/-!
Plane graphs used in the two-face count. Edges are oriented representatives:
an opposite copy would violate noCross at the common midpoint. The graph need
not be a triangulation, or even 2-connected.
-/

noncomputable section
namespace GP
open GP135

variable {L : Type}

structure Drawing (s : Finset L) (E : Finset (L × L)) (x : L → Plane) : Prop where
  inj : Set.InjOn x s
  ends : ∀ e ∈ E, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2
  clear : ∀ e ∈ E, ∀ i ∈ s, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    AffineMap.lineMap (x e.1) (x e.2) t ≠ x i
  noCross : ∀ e ∈ E, ∀ d ∈ E, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
    AffineMap.lineMap (x e.1) (x e.2) t = AffineMap.lineMap (x d.1) (x d.2) u → e = d

def OnDrawing (s : Finset L) (E : Finset (L × L)) (x : L → Plane) (z : Plane) : Prop :=
  (∃ i ∈ s, x i = z) ∨ ∃ e ∈ E, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    AffineMap.lineMap (x e.1) (x e.2) t = z

/-- Each support vertex either is a limit point, or is an endpoint of an
edge with a limit point on its open segment (a sliding leaf). -/
def SeesAll (s : Finset L) (E : Finset (L × L)) (x : L → Plane) (C : Set Plane) : Prop :=
  ∀ i ∈ s, x i ∈ closure C ∨ ∃ e ∈ E, (e.1 = i ∨ e.2 = i) ∧
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap (x e.1) (x e.2) t ∈ closure C

def NoIsolates (s : Finset L) (E : Finset (L × L)) : Prop :=
  ∀ i ∈ s, ∃ e ∈ E, e.1 = i ∨ e.2 = i

/-- Exterior points strictly separated from all the vertices by a real
linear functional. -/
def StrictOutside (s : Finset L) (x : L → Plane) : Set Plane :=
  {z | ∃ f : Plane →ₗ[ℝ] ℝ, ∀ j ∈ s, f (x j) < f z}

end GP
