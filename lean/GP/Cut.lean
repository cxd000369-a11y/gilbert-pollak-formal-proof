import GP.CutFees

/-!
The cut inequality for the selected counterexample.  All comparisons with
fewer marks are justified by an explicit Trial with the missing label group.
-/

noncomputable section
namespace GP.Trial
open GP135 Finset Cut MST

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
  {r : Trial L} {f : Fees u} {P : Pin L}
  {M N V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ}

/-- The number of marks, not the number of different locations, controls
the comparison. The inserted contact always carries a nonempty group. -/
theorem Best.piece_bound (hr : r.Best f) (he : Ends V E) (hl : Linked V E)
    (hm : M ⊆ r.K) (hv : M ⊆ V) (hi : i ∈ V) (hni : i ∉ M)
    (hsmall : M.card + 1 < r.k) (hp : P.Valid u r.s r.x) :
    q * r.payable f P M ≤ total E (Function.update r.z i (P.pt r.x)) := by
  have hw := hr.toValid.piece he hl hm hv hi hni (by omega) hp
  have hn : (r.piece V E M i P).D f ≤ 0 := by
    apply le_of_not_gt
    intro hx
    have hk := hr.least _ hw hx
    rw [piece_k _ _ _ _ hni] at hk
    exact not_le.mpr hsmall hk
  rw [D,piece_R _ _ _ _ hp hni] at hn
  exact sub_nonpos.mp hn

theorem Best.limb_bound (hr : r.Best f) (t : Spanning r.V r.E)
    (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card)
    (hi : 2 ≤ (neighbors r.E i).card) (h : Adj r.E i j)
    (hp : P.Valid u r.s r.x) :
    q * r.payable f P (marks r.K r.V r.E i j) ≤
      total (limb r.V r.E i j) (Function.update r.z i (P.pt r.x)) := by
  refine hr.piece_bound (limb_ends t h) (limb_link t h) (marks_sub _ _ _ _ _)
    (inter_subset_right.trans (subset_insert _ _)) (mem_insert_self _ _) ?_ ?_ hp
  · exact fun hm => side_excl t h (mem_inter.mp hm).2
  have hsum := marks_card t h hr.sub
  have htwo := marks_two t hd h.symm hi
  unfold k
  omega

/-- A disjoint partition of far marks can only increase the total
payable amount when the cut point receives the complementary group
in each new record. -/
theorem Valid.payable_biUnion (hr : r.Valid u) (f : Fees u) (hp : P.Valid u r.s r.x)
    {S : Finset ℕ} {A : ℕ → Finset ℕ} (ha : ∀ i ∈ S, A i ⊆ r.K)
    (hd : (S : Set ℕ).PairwiseDisjoint A) :
    r.payable f P (S.biUnion A) ≤ ∑ i ∈ S, r.payable f P (A i) := by
  have hb := (P.cost_rules f hp.2.2.2).biUnion S (fun i => (A i).biUnion r.B)
    (fun i hi j hj hn => hr.group_disjoint (ha i hi) (ha j hj) (hd hi hj hn))
  unfold payable
  rw [sum_biUnion hd,biUnion_biUnion,sum_sub_distrib]
  exact sub_le_sub_left hb _

/-- This includes cuts at an existing marked node: one mark may already
sit at the cut, and all other groups are partitioned among the branches. -/
theorem Best.no_branch_contact (hr : r.Best f) (t : Spanning r.V r.E)
    (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card) (hi : i ∈ r.V)
    (hdeg : 2 ≤ (neighbors r.E i).card) :
    ¬ OnGraph u r.s r.x (r.z i) := by
  rintro ⟨P,hp,hz⟩
  have hm : r.R f ≤ r.payable f P (r.K.erase i) := by
    refine hr.toValid.merge_le f hp (erase_subset _ _) ?_
    intro a ha
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    rw [eq_of_mem_of_not_mem_erase ha hna,hz]
  have hb := hr.toValid.payable_biUnion f hp (fun j _ => marks_sub r.K r.V r.E i j)
    (disjoint_marks t i r.K Subset.rfl)
  rw [fan_marks t hi hr.sub] at hb
  have hsum : q * r.R f ≤ r.T := by
    refine (mul_le_mul_of_nonneg_left (hm.trans hb) q_pos.le).trans ?_
    rw [mul_sum, T, ← fan_total t hi r.z]
    apply sum_le_sum
    intro j hj
    have hj' := hr.limb_bound t hd hdeg (mem_neighbors.mp hj) hp
    rw [hz,Function.update_eq_self] at hj'
    exact hj'
  exact not_lt.mpr (sub_nonpos.mpr hsum) hr.bad

theorem Best.leaves (hr : r.Best f) (ht : GTree r.V r.E)
    (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card) (hk : 3 ≤ r.k) :
    ∀ i ∈ r.K, (neighbors r.E i).card = 1 := by
  intro i hi
  have hsize := card_le_card hr.sub
  unfold k at hk
  have hp := ht.degree_pos (by omega) (hr.sub hi)
  have hn : ¬ 2 ≤ (neighbors r.E i).card := by
    intro h
    exact hr.no_branch_contact ht.spanning hd (hr.sub hi) h
      ⟨r.P i,hr.pin i hi,(hr.placed i hi).symm⟩
  omega

theorem Best.avoid_inner (hr : r.Best f) (ht : GTree r.V r.E)
    (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card) (_hk : 3 ≤ r.k) :
    ∀ i ∈ r.I, ¬ OnGraph u r.s r.x (r.z i) := by
  intro i hi
  exact hr.no_branch_contact ht.spanning hd (mem_sdiff.mp hi).1
    (le_trans (by decide : 2 ≤ 3) (hd i hi))

/-- Two sides of one rod have complementary far label groups. -/
theorem Valid.payable_two (hr : r.Valid u) (f : Fees u) (hp : P.Valid u r.s r.x)
    (hd : Disjoint M N) (he : M ∪ N = r.K) :
    r.payable f P M + r.payable f P N = r.R f := by
  have hm : M ⊆ r.K := by rw [← he]; exact subset_union_left
  have hn : r.K \ M = N := by
    rw [← he]
    ext a
    constructor
    · intro ha
      exact (mem_union.mp (mem_sdiff.mp ha).1).resolve_left (mem_sdiff.mp ha).2
    intro ha
    exact mem_sdiff.mpr ⟨mem_union_right _ ha,disjoint_right.mp hd ha⟩
  have hc := (P.cost_rules f hp.2.2.2).compl (M.biUnion r.B)
  rw [← hr.complement hm,hn] at hc
  have hs := sum_union (f := r.charge f) hd
  rw [he] at hs
  change _ = f.H + ∑ a ∈ r.K, r.charge f a
  unfold payable
  linarith only [hc,hs]

/-- A contact on an inner rod gives two smaller trials. Each trial uses
the original rod on its side shortened exactly to the contact. -/
theorem Best.avoid_between (hr : r.Best f) (t : Spanning r.V r.E)
    (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card) (h : Adj r.E i j)
    (hi : i ∈ r.I) (hj : j ∈ r.I) {x : Plane}
    (hx : dist x (r.z j) + dist x (r.z i) = dist (r.z i) (r.z j)) :
    ¬ OnGraph u r.s r.x x := by
  rintro ⟨P,hp,rfl⟩
  have ha := hr.limb_bound t hd (le_trans (by decide : 2 ≤ 3) (hd i hi)) h hp
  have hb := hr.limb_bound t hd (le_trans (by decide : 2 ≤ 3) (hd j hj)) h.symm hp
  have hsum := add_le_add ha hb
  rw [← mul_add,hr.toValid.payable_two f hp (marks_disjoint t h r.K)
    (marks_cover t h hr.sub), split_total t h r.z hx] at hsum
  exact not_lt.mpr (sub_nonpos.mpr hsum) hr.bad

end GP.Trial
