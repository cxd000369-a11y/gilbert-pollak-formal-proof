import GPEven.Apply
import GPEven.PathRecovery
import GPEven.Bounds
import GPEven.ZigPassage
import GPEven.ZigCoordinates
import GPEven.PassageSharp

/-! # The even theorem with equality and sharpness

All target propositions are defined in `GPEven.Problem`, which imports
only mathlib. See `GPEven.Bounds` for the inequalities on their own.
-/
noncomputable section

namespace GP.Even
open GP135 Finset

theorem norm_paths : NormPaths := by
  intro L _ _ u x hn he hu hx hS N hN
  letI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨τ,⟨hτ,hc⟩,_⟩ := u.Bstar_achieved (by omega)
  rw [← bound_achieved hτ hc] at hS
  have hs : Spaced u univ x := fun i _ j _ => hx i j
  obtain ⟨hc,r,h,heq⟩ := split_optimum hτ hn he hu hs hS hN
  rw [← heq]
  exact h.witness hu hc

theorem prescribed_result : StatementA :=
  statementA_of_normalized norm_lower norm_attain norm_paths

end GP.Even

namespace GP199

/-- All strict ancestor constraints, including nonadjacent levels. -/
theorem optimal_prices : Optimization := GP.Even.optimization

/-- Arbitrary positive ultrametrics, all finite networks, equality and count. -/
theorem theoremA : A := GP.Even.theoremA_of GP.Even.prescribed_result

/-- Euclidean terminals, the two inequalities and all equality conditions,
geometric multiplicity and the two-point convention. -/
theorem theoremE : E := GP.Even.theoremE_of GP.Even.prescribed_result

/-- Failure of every larger coefficient, separately for each even size ≥ 4. -/
theorem sharpness : Sharp := GP.Even.sharp_of_E theoremE

end GP199
