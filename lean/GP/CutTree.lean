import GP.CutFees

/-!
From a tree in the trial domain to the inductive rooted tree of GP135.
Rooting at an internal node gives three children at the root, two at every
other internal node.  The construction preserves all mark sums at once.
-/
noncomputable section
namespace GP.Trial
open GP135 Finset Cut MST

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
  {r : Trial L} {b : Tri} {i j : ℕ}

private theorem reindex_sum {S : Finset ℕ} {n : ℕ} (e : Fin n ≃ ↥S)
    (f : Fin n → ℝ) (g : ℕ → ℝ) (he : ∀ l, f l = g (e l)) :
    ∑ l, f l = ∑ k ∈ S, g k :=
  (Fintype.sum_equiv e f (fun k : S => g k) he).trans (sum_finset_coe g S)

/-- The incoming rod, if present, is excluded from the length at this node. -/
def Encoded (r : Trial L) (b : Tri) (i : ℕ) (M : Finset ℕ) (E : Finset (ℕ × ℕ)) : Prop :=
  ∃ t : GP135.Tree L, t.point = r.z i ∧ t.Separated ∧ t.Placed b ∧
    t.labels = M.biUnion r.B ∧ t.length = total E r.z ∧
    ∀ g : Pot L, t.leafSum g = ∑ a ∈ M, g (r.B a) (r.z a)

theorem Valid.join (hr : r.Valid u) (ht : Spanning r.V r.E)
    (hi : Inside b (r.z i)) {S : Finset ℕ} (hs : S ⊆ neighbors r.E i) (hne : S.Nonempty)
    (hc : ∀ j ∈ S, r.Encoded b j (marks r.K r.V r.E i j)
      ((limb r.V r.E i j).erase (rod r.E i j))) :
    r.Encoded b i (S.biUnion (marks r.K r.V r.E i)) (S.biUnion (limb r.V r.E i)) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hne).ne'
  let e : Fin (n+1) ≃ ↥S := (equivFinOfCardEq hn).symm
  let c (l : Fin (n+1)) : GP135.Tree L := Classical.choose (hc _ (e l).property)
  have hc' (l : Fin (n+1)) := Classical.choose_spec (hc _ (e l).property)
  have hp (l) : (c l).point = r.z (e l) := (hc' l).1
  have hl (l) : (c l).labels = (marks r.K r.V r.E i (e l)).biUnion r.B :=
    (hc' l).2.2.2.1
  have hd := disjoint_marks ht i r.K hs
  refine ⟨.fork n (r.z i) c,rfl,⟨fun l => (hc' l).2.1,?_⟩,
    ⟨hi,fun l => (hc' l).2.2.1⟩,?_,?_,?_⟩
  · intro l m hne
    rw [hl,hl]
    apply hr.group_disjoint (marks_sub _ _ _ _ _) (marks_sub _ _ _ _ _)
    exact hd (e l).property (e m).property
      (fun h => hne (e.injective (Subtype.ext h)))
  · rw [GP135.Tree.labels,biUnion_biUnion]
    ext a
    constructor
    · intro ha
      obtain ⟨l,_,ha⟩ := mem_biUnion.mp ha
      rw [hl] at ha
      exact mem_biUnion.mpr ⟨_,(e l).property,ha⟩
    intro ha
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    obtain ⟨l,hl'⟩ := e.surjective ⟨j,hj⟩
    refine mem_biUnion.mpr ⟨l,mem_univ _,?_⟩
    rw [hl,hl']
    exact ha
  · rw [GP135.Tree.length,total,sum_biUnion (disjoint_limbs ht i hs)]
    refine reindex_sum e _ _ ?_
    intro l
    change dist (r.z i) (c l).point + (c l).length = total (limb r.V r.E i (e l)) r.z
    rw [limb_total ht (mem_neighbors.mp (hs (e l).property)),hp]
    exact congrArg (_ + ·) (hc' l).2.2.2.2.1
  · intro g
    rw [GP135.Tree.leafSum,sum_biUnion hd]
    exact reindex_sum e _ _ (fun l => (hc' l).2.2.2.2.2 g)

/-- Recursion decreases the finite set of nodes strictly beyond the
incoming rod, independently of how the tree's edge list was oriented. -/
theorem Valid.as_subtree (hr : r.Valid u) (hf : r.Full) (ht : Spanning r.V r.E)
    (hin : ∀ i ∈ r.I, Inside b (r.z i)) (hon : ∀ i ∈ r.K, OnSide b (r.z i))
    (h : Adj r.E i j) :
    r.Encoded b j (marks r.K r.V r.E i j) ((limb r.V r.E i j).erase (rod r.E i j)) := by
  suffices ∀ S : Finset ℕ, ∀ i j, Adj r.E i j → side r.V r.E i j = S →
      r.Encoded b j (marks r.K r.V r.E i j) ((limb r.V r.E i j).erase (rod r.E i j))
    from this _ _ _ h rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a v hav heq
    have ha := mem_neighbors.mpr hav.symm
    have hca := card_erase_add_one ha
    have hc := child_marks ht hav hr.sub
    have hl := child_limbs ht hav
    by_cases hv : v ∈ r.K
    · have hem : (neighbors r.E v).erase a = ∅ :=
        card_eq_zero.mp (by rw [hf.leaf v hv] at hca; omega)
      rw [hem,biUnion_empty] at hc hl
      have hv' : v ∈ marks r.K r.V r.E a v := mem_inter.mpr ⟨hv,side_self ht hav⟩
      have hM : marks r.K r.V r.E a v = {v} := by
        rw [← insert_erase hv',← hc]
        rfl
      rw [hM,← hl]
      refine ⟨.leaf (r.z v) (r.B v),rfl,hr.groups v hv,hon v hv,?_,?_,?_⟩
      · rw [GP135.Tree.labels,singleton_biUnion]
      · rw [GP135.Tree.length,total,sum_empty]
      · intro g
        rw [GP135.Tree.leafSum,sum_singleton]
    have hv' : v ∈ r.I := mem_sdiff.mpr ⟨(hav.ends ht.valid).2,hv⟩
    have hn : ((neighbors r.E v).erase a).Nonempty :=
      card_pos.mp (by rw [hf.inner v hv'] at hca; omega)
    have hnm : v ∉ marks r.K r.V r.E a v := fun hm => hv (marks_sub _ _ _ _ _ hm)
    rw [erase_eq_of_not_mem hnm] at hc
    rw [← hc,← hl]
    refine hr.join ht (hin v hv') (erase_subset _ _) hn ?_
    intro k hk
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    have hvk := mem_neighbors.mp hk
    exact ih _ (heq ▸ side_strict ht hav hvk hne) v k hvk rfl

theorem Valid.as_tree (hr : r.Valid u) (hf : r.Full) (ht : GTree r.V r.E) {b : Tri}
    (hin : ∀ i ∈ r.I, Inside b (r.z i)) (hon : ∀ i ∈ r.K, OnSide b (r.z i)) :
    ∃ t : GP135.Tree L, t.Partition ∧ t.Placed b ∧ t.length = r.T ∧
      ∀ g : Pot L, t.leafSum g = ∑ i ∈ r.K, g (r.B i) (r.z i) := by
  have hnI : 0 < r.I.card := by
    have hk := hf.many
    have he := hf.count
    omega
  obtain ⟨i,hi⟩ := card_pos.mp hnI
  obtain ⟨hiV,hiK⟩ := mem_sdiff.mp hi
  have hne := card_pos.mp (show 0 < (neighbors r.E i).card by rw [hf.inner i hi]; decide)
  have hroot := hr.join ht.spanning (hin i hi) Subset.rfl hne
    (fun _ hj => hr.as_subtree hf ht.spanning hin hon (mem_neighbors.mp hj))
  rw [fan_marks ht.spanning hiV hr.sub,erase_eq_of_not_mem hiK,fan_limbs ht.spanning hiV] at hroot
  obtain ⟨t,_,hs,hpl,hl,ht',hsum⟩ := hroot
  exact ⟨t,⟨hs,hl.trans hr.cover⟩,hpl,ht',hsum⟩

end GP.Trial
