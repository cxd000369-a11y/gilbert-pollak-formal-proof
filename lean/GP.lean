import GP.Problem
import GP.Contact
import GP.Real
import GP.LayersIntegral
import GP.TightMST

/-!
# The ordinary Gilbert–Pollak inequality in the Euclidean plane

Every nonempty finite superset is tested at its own Euclidean MST.
There is no restriction on the number of auxiliary vertices.
-/
namespace GP

open GP135

/-- A bound on each particular finite competitor. -/
theorem finite_superset {X Y : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : X.Nonempty) (hXY : X ⊆ Y) : (Real.sqrt 3 / 2) * M X ≤ M Y := by
  obtain ⟨E,t,hE⟩ := M_attained (hX.mono hXY)
  obtain ⟨r,hr,_,_,_,_,hR,hT⟩ := terminal_trial hX hXY t
  have h := network (geoUltra X).fees r hr
  rw [hR,geoUltra_H_eq_M hX,hT,hE] at h
  exact h

/-- Ordinary Gilbert–Pollak inequality, with M the minimum of actual tree
lengths and S the infimum over all finite supersets. -/
theorem gilbert_pollak (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : 2 ≤ X.card) :
    S X ≥ (Real.sqrt 3 / 2) * M X := by
  apply le_S
  intro Y hXY
  exact finite_superset (Finset.card_pos.mp (by omega)) hXY

end GP

namespace GP

/-- Check the plane metric in coordinates. -/
theorem plane_distance (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt ((x 0 - y 0)^2 + (x 1 - y 1)^2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- The set used in the infimum, checked using mathlib's undirected trees. -/
theorem standard_candidates (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : X.Nonempty) :
    {m : ℝ | ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), X ⊆ Y ∧
      IsLeast {r : ℝ | ∃ G : SimpleGraph ↥Y, G.IsTree ∧ Standard.length G = r} m} =
    candidates X := by
  ext m
  constructor
  · rintro ⟨Y,hY,hm⟩
    exact ⟨Y,hY,(Standard.M_isLeast (hX.mono hY)).unique hm⟩
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨Y,hY,Standard.M_isLeast (hX.mono hY)⟩

/-- Cross-check with no reference to M, S or a custom tree predicate in the
statement. Standard.length is the direct distance sum on G.edgeFinset. -/
theorem gilbert_pollak_standard (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : 2 ≤ X.card) :
    sInf {m : ℝ | ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), X ⊆ Y ∧
      IsLeast {r : ℝ | ∃ G : SimpleGraph ↥Y, G.IsTree ∧ Standard.length G = r} m} ≥
    (Real.sqrt 3 / 2) * sInf {r : ℝ | ∃ G : SimpleGraph ↥X, G.IsTree ∧ Standard.length G = r} := by
  have hn : X.Nonempty := Finset.card_pos.mp (by omega)
  rw [standard_candidates X hn,(Standard.M_isLeast hn).csInf_eq]
  exact gilbert_pollak X hX

end GP


/-- The independent, mathlib-only formulation in GP/Problem.lean. -/
theorem GP.gilbert_pollak_library : OrdinaryGilbertPollak := by
  intro X hX
  let lengths (Y : Finset (EuclideanSpace ℝ (Fin 2))) :=
    {r : ℝ | ∃ G : SimpleGraph ↥Y, G.IsTree ∧ GP.Standard.length G = r}
  let m (Y : Finset (EuclideanSpace ℝ (Fin 2))) := sInf (lengths Y)
  let costs := {r : ℝ | ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), X ⊆ Y ∧ m Y = r}
  have hn : X.Nonempty := Finset.card_pos.mp (by omega)
  have hleast (Y) (hy : X ⊆ Y) : IsLeast (lengths Y) (GP.M Y) :=
    GP.Standard.M_isLeast (hn.mono hy)
  have hm (Y) (hy : X ⊆ Y) : m Y = GP.M Y := (hleast Y hy).csInf_eq
  have hc : costs = GP.candidates X := by
    ext r
    exact ⟨fun ⟨Y,hy,he⟩ => ⟨Y,hy,(hm Y hy).symm.trans he⟩,
      fun ⟨Y,hy,he⟩ => ⟨Y,hy,(hm Y hy).trans he⟩⟩
  change (∀ Y, X ⊆ Y → IsLeast (lengths Y) (m Y)) ∧
    costs.Nonempty ∧ BddBelow costs ∧ sInf costs ≥ (Real.sqrt 3 / 2) * m X
  refine ⟨fun Y hy => (hm Y hy).symm ▸ hleast Y hy, ?_⟩
  rw [hc, hm X (Finset.Subset.refl _)]
  exact ⟨GP.candidates_nonempty X, GP.candidates_bddBelow X, GP.gilbert_pollak X hX⟩

