import GP

/-!
Downstream audit for Sections 2 and 11. This file is outside the proof libraries.
It compares an infimum over *all* undirected tree costs on finite supersets
with the infimum over the individual minima. The comparison itself uses no
Gilbert–Pollak inequality. Independently type-check the exported proposition.
-/
open scoped Classical
noncomputable section
namespace PaperAudit

abbrev P := EuclideanSpace ℝ (Fin 2)

def lengths (Y : Finset P) : Set ℝ :=
  {r | ∃ G : SimpleGraph ↥Y, G.IsTree ∧
    (∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun i j : Y => dist i.val j.val, fun _ _ => dist_comm _ _⟩ e) = r}

def allTrees (X : Finset P) : Set ℝ :=
  {r | ∃ Y : Finset P, X ⊆ Y ∧ r ∈ lengths Y}

theorem minimum {Y : Finset P} (hY : Y.Nonempty) :
    IsLeast (lengths Y) (GP.M Y) := GP.Standard.M_isLeast hY

theorem sameCost {X : Finset P} (hX : X.Nonempty) :
    (allTrees X).Nonempty ∧ BddBelow (allTrees X) ∧ sInf (allTrees X) = GP.S X := by
  have ne : (allTrees X).Nonempty :=
    ⟨GP.M X, X, Finset.Subset.refl _, (minimum hX).1⟩
  have low : GP.S X ∈ lowerBounds (allTrees X) := by
    rintro r ⟨Y, hXY, hr⟩
    exact (GP.S_le hXY).trans ((minimum (hX.mono hXY)).2 hr)
  have bounded : BddBelow (allTrees X) := ⟨GP.S X, low⟩
  refine ⟨ne, bounded, le_antisymm ?_ (le_csInf ne low)⟩
  apply GP.le_S
  intro Y hXY
  exact csInf_le bounded ⟨Y, hXY, (minimum (hX.mono hXY)).1⟩

theorem paper (X : Finset P) (hX : 2 ≤ X.card) :
    sInf (allTrees X) ≥ Real.sqrt 3 / 2 * sInf (lengths X) := by
  have ne : X.Nonempty := Finset.card_pos.mp (by omega)
  rw [(sameCost ne).2.2, (minimum ne).csInf_eq]
  exact GP.gilbert_pollak X hX

example : OrdinaryGilbertPollak := GP.gilbert_pollak_library

#print axioms minimum
#print axioms sameCost
#print axioms paper
#check GP.S_eq_geometric_inf
#print axioms GP.gilbert_pollak_library

end PaperAudit
end
