import GPEven.ZigNormalize
import GPEven.ZigSuffices
import GPEven.PathCount

/-! # From the three normalized results to Theorem A -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

/-- The other implication of the equality criterion is constructive. The
exceptional four-point multiplicity follows from a pair of distinct
reflected drawings and the upper bound on admissible orders. -/
theorem statementA_of_normalized (hl : NormLower) (ho : NormAttain) (hp : NormPaths) :
    StatementA := by
  apply reduce_to_unit
  intro L _ _ u x hn he hu hd
  have lower := hl L u x hn he hu hd
  have attain := ho L u x hn he hu hd
  have paths := hp L u x hn he hu hd
  unfold AConclusion
  dsimp only
  rw [hu,one_pow]
  refine ⟨lower,attain,⟨?_,?_⟩,?_⟩
  · intro eq
    exact extremal_of_witness hn attain (paths eq)
  · intro h
    exact le_antisymm (h.upper hn he hu) lower
  intro eq
  exact countOK_of_witness hn he attain (paths eq)

end GP.Even
