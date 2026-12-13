import GPEven.PathUpper
import GPEven.ZigFour
import Mathlib.Data.Set.Card

/-! # Lemma 39. Exact number of geometric network sets from the recovered orders -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

variable {L : Type} [Fintype L] {u : Ultra L} {x : L → Plane}

theorem countOK_of_witness (hn : 4 ≤ Fintype.card L) (he : _root_.Even (Fintype.card L))
    (ho : (optima (univ.image x)).Nonempty)
    (hw : ∀ D ∈ optima (univ.image x), ∃ p, PathWitness u x u.rho (Fintype.card L - 1) D p) :
    countOK u (univ.image x) := by
  have hr := u.rho_pos (show 2 ≤ Fintype.card L by omega)
  obtain ⟨D,hD⟩ := ho
  obtain ⟨p,h⟩ := hw D hD
  unfold countOK
  by_cases hex : exceptionalFour u
  · rw [if_pos hex]
    have he' : _root_.Even (3+1) := ⟨2,by decide⟩
    rw [hex.1] at h hw
    obtain ⟨j,t,hm⟩ := h.model
    have hc := (hm.exceptional_iff h.toOrdering hex.1 hr).mp hex
    obtain ⟨A,B,hA,hB,hab⟩ := Zig.two_optima (P:=x ∘ p) hm.cut hm.step hc hr
      hm.placed (h.toOrdering.covers x) (h.length le_rfl he' hr hm).ge
    obtain ⟨pA,hpA⟩ := hw A hA
    obtain ⟨pB,hpB⟩ := hw B hB
    have hh : optima (univ.image x) = {A,B} := by
      ext C
      constructor
      · intro hC
        obtain ⟨pC,hpC⟩ := hw C hC
        exact ((hpC.at_most_two hpA hpB le_rfl he' hr).imp_right fun hor =>
          hor.resolve_right hab)
      rintro (rfl|h')
      · exact hA
      change C = B at h'
      exact h' ▸ hB
    rw [hh]
    exact ⟨(Set.finite_singleton B).insert A,Set.ncard_pair hab⟩
  rw [if_neg hex]
  have hc : Fintype.card L - 1 + 1 = Fintype.card L := by omega
  have hh : optima (univ.image x) = {D} := by
    ext C
    constructor
    · intro hC
      obtain ⟨pC,hpC⟩ := hw C hC
      exact hpC.unique h (by omega) (by rw [hc]; exact he) hr hc.symm hex
    intro hh
    change C = D at hh
    exact hh ▸ hD
  rw [hh]
  exact ⟨Set.finite_singleton D,Set.ncard_singleton D⟩

end GP.Even
