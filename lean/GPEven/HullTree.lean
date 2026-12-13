import GPEven.HullBody
import GP.CutTree

/-!
# Passing the two-leaf case to the inductive trial tree

When the only rod joins the two leaves, root the inductive tree at the
first endpoint. Its first child has the same point as the root, contributing
zero to length. Both nonempty groups remain distinct leaves, and the leaf
sum identity is simultaneous for every potential.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {r : Trial L}

theorem MildFull.as_tree (hm : MildFull r) (hv : r.Valid u) (ht : GTree r.V r.E) {b : Tri}
    (hin : ∀ i ∈ r.I, Inside b (r.z i)) (hon : ∀ i ∈ r.K, OnSide b (r.z i)) :
    ∃ t : GP135.Tree L, t.Partition ∧ t.Placed b ∧ t.length = r.T ∧
      ∀ g : Pot L, t.leafSum g = ∑ i ∈ r.K, g (r.B i) (r.z i) := by
  by_cases hk : 3 ≤ r.k
  · exact hv.as_tree (hm.full hk) ht hin hon
  have hk' : r.K.card = 2 := by
    change r.k = 2
    have := hm.two_le
    omega
  have hI : r.I = ∅ := card_eq_zero.mp (by have := hm.count; omega)
  have hE : r.E.card = 1 := by
    have h := hm.dim_rods hv.sub
    rw [dim_scalar,hI,card_empty] at h
    omega
  have hsub (i : ℕ) (hi : i ∈ r.V) : i ∈ r.K := by
    by_contra h
    have h' : i ∈ r.I := mem_sdiff.mpr ⟨hi,h⟩
    simp [hI] at h'
  obtain ⟨⟨i,j⟩,hij⟩ := card_eq_one.mp hE
  have hmem : (i,j) ∈ r.E := by simp [hij]
  have hne : i ≠ j := fun h => hm.pos _ hmem (congrArg r.z h)
  have hi := hsub i (hv.ends _ hmem).1
  have hj := hsub j (hv.ends _ hmem).2
  have hK : r.K = {i,j} := (eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [hk',hne])).symm
  have h2 : ∀ a : Fin (1+1), a = 0 ∨ a = 1 := by decide
  let p : Fin (1+1) → GP135.Tree L :=
    ![.leaf (r.z i) (r.B i),.leaf (r.z j) (r.B j)]
  refine ⟨.fork 1 (r.z i) p,⟨⟨?_,?_⟩,?_⟩,⟨side_inside (hon _ hi),?_⟩,?_,?_⟩
  · intro a
    rcases h2 a with rfl|rfl
    · exact hv.groups i hi
    exact hv.groups j hj
  · intro a b hab
    rcases h2 a with rfl|rfl
    · have he : b = 1 := (h2 b).resolve_left hab.symm
      subst b
      exact hv.disj i hi j hj hne
    have he : b = 0 := (h2 b).resolve_right hab.symm
    subst b
    exact hv.disj j hj i hi hne.symm
  · rw [Tree.labels,show (univ : Finset (Fin (1+1))) = {0,1} by decide]
    have hc := hv.cover
    rw [hK] at hc
    simpa [p,Tree.labels] using hc
  · intro a
    rcases h2 a with rfl|rfl
    · exact hon i hi
    exact hon j hj
  · simp [Tree.length,Fin.sum_univ_two,p,Tree.point,Trial.T,total,hij]
  intro g
  simp [Tree.leafSum,Fin.sum_univ_two,p,hK,hne]

end GP.Even
