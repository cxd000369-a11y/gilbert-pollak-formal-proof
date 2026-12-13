import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
## Independent statement

This file imports only mathlib. All objects used in the proposition are
spelled out here, including the length of an unordered edge. The minimum
must be attained for every finite superset, and the set of candidate
lengths for the second infimum must be nonempty and bounded below.
-/
open scoped Classical

def OrdinaryGilbertPollak : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ X.card →
    let lengths (Y : Finset (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
      {r | ∃ G : SimpleGraph ↥Y, G.IsTree ∧
        (∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun i j : Y => dist i.val j.val, fun _ _ => dist_comm _ _⟩ e) = r}
    let m (Y : Finset (EuclideanSpace ℝ (Fin 2))) := sInf (lengths Y)
    let costs := {r : ℝ | ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), X ⊆ Y ∧ m Y = r}
    (∀ Y, X ⊆ Y → IsLeast (lengths Y) (m Y)) ∧
    costs.Nonempty ∧ BddBelow costs ∧
    sInf costs ≥ (Real.sqrt 3 / 2) * m X