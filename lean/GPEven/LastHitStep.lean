import GPEven.Junction
import GP.Avoid

/-!
# Moving one terminal to a later graph contact

At a leaf, the large component of the split is exactly a retargeting.
Even its group at the new mark is unchanged, by complementation in the
full original label universe. The small component is good and has
zero defect. The remaining trial is bad, with the same optimal defect.
-/
noncomputable section
namespace GP.Even.Selected
open GP135 Finset Cut MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
    {r : Trial L} {P : Pin L} {i j : ℕ}

theorem leaf (h : Selected u v W r) (hi : i ∈ r.K) (ha : Adj r.E i j) :
    neighbors r.E i = {j} := by
  obtain ⟨k,hk⟩ := card_eq_one.mp (h.full.leaf i hi)
  have hj := mem_neighbors.mpr ha
  rw [hk,mem_singleton] at hj
  exact hj.symm ▸ hk

theorem far_leaf (h : Selected u v W r) (hi : i ∈ r.K) (ha : Adj r.E i j) :
    far r i j = r.K.erase i := by
  have he := fan_marks h.tree.spanning (h.sub hi) h.sub
  rw [h.leaf hi ha,singleton_biUnion] at he
  exact he

theorem next_inner (h : Selected u v W r) (hk : 3 ≤ r.k) (hi : i ∈ r.K)
    (ha : Adj r.E i j) : j ∈ r.I := by
  refine mem_sdiff.mpr ⟨(ha.ends h.tree.spanning.valid).2,?_⟩
  intro hj
  have hh : (far r i j).card + (far r j i).card = r.K.card :=
    marks_card h.tree.spanning ha h.sub
  rw [h.far_leaf hi ha,h.far_leaf hj ha.symm] at hh
  unfold Trial.k at hk
  have := card_erase_add_one hi
  have := card_erase_add_one hj
  omega

theorem part_retarget (h : Selected u v W r) (hi : i ∈ r.K) (ha : Adj r.E i j)
    (P : Pin L) : part r i j P = r.retarget i P := by
  have hv := fan_sides h.tree.spanning (h.sub hi)
  have he := fan_limbs h.tree.spanning (h.sub hi)
  rw [h.leaf hi ha,singleton_biUnion] at hv he
  have hs : r.K \ r.K.erase i = {i} := by
    ext k
    simp only [mem_sdiff,mem_erase,mem_singleton]
    exact ⟨fun h => not_not.mp (fun hn => h.2 ⟨hn,h.1⟩),by
      rintro rfl
      exact ⟨hi,fun hh => hh.1 rfl⟩⟩
  simp only [part,h.far_leaf hi ha,hv,he,Trial.piece,insert_erase (h.sub hi),insert_erase hi,
    ←h.toValid.complement (erase_subset _ _),hs,singleton_biUnion,Function.update_eq_self,
    Trial.retarget]

theorem hit (h : Selected u v W r) (g : Geom u v) (hi : i ∈ r.K) (hj : j ∈ r.I)
    (ha : Adj r.E i j) (hp : P.Valid u r.s r.x)
    (hz : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) :
    Top u v W (r.retarget i P) ∧ defect u v W (r.retarget i P) = defect u v W r ∧
    segment ℝ (r.z i) (P.pt r.x) ⊆ KG u v r.s r.x ∧ trace (r.retarget i P) ⊆ trace r := by
  have ht := h.tree.spanning
  have small := h.smaller (part_valid h.toValid ht h.proper ha.symm hp)
    (part_lt h.toValid ht h.degree ((by decide : 2 ≤ 3).trans (h.degree _ hj)) ha.symm P)
  have hw := h.toValid.retarget i hp
  have t := total_parts ht ha hz
  have s := required_parts h.toValid g h.parity ht ha hp
  have eq := traces_parts ht ha hz
  rw [h.part_retarget hi ha] at t s eq
  have hmax := h.maxD _ hw rfl rfl W h.parity
  have he : defect u v W (r.retarget i P) = defect u v W r := by
    unfold defect at hmax ⊢
    linarith only [t,s,hmax,small.bound]
  have zero : R u v W (part r j i P) = (part r j i P).T := by
    unfold defect at he
    linarith only [he,t,s]
  have hb : Bad u v W (r.retarget i P) := by
    by_contra hn
    have hg : Good u v W (part r i j P) := by
      rw [h.part_retarget hi ha]
      exact good_iff.mpr hn
    exact good_iff.mp (good_join_parts h.toValid g h.parity ht ha hp hz hg small) h.bad
  refine ⟨h.copy hw rfl rfl rfl h.parity he hb,he,?_,Set.subset_union_left.trans eq.le⟩
  apply Set.Subset.trans _ (small.eq zero)
  rw [part_trace ht ha.symm,segment_symm]
  exact Set.subset_union_left

theorem last_step (h : Selected u v W r) (g : Geom u v) (hi : i ∈ r.K) (hj : j ∈ r.I)
    (ha : Adj r.E i j) (hp : P.Valid u r.s r.x)
    (hz : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) (hne : P.pt r.x ≠ r.z i) :
    Top u v W (r.retarget i P) ∧ defect u v W (r.retarget i P) = defect u v W r ∧
    (r.retarget i P).T < r.T ∧ segment ℝ (r.z i) (P.pt r.x) ⊆ KG u v r.s r.x ∧
    trace (r.retarget i P) ⊆ trace r := by
  obtain ⟨hw,he,hs,ht⟩ := h.hit g hi hj ha hp hz
  refine ⟨hw,he,?_,hs,ht⟩
  linarith only [r.retarget_T h.tree.spanning ha (h.full.leaf _ hi) P (segment_dist hz),
    dist_pos.mpr hne]

end GP.Even.Selected
