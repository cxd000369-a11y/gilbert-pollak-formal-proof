import GP.CutBranches
import GP.Fees
import GP.Chord

/-!
The missing label group is computed in the fixed universe L, never by
changing the active support coordinates.  The operation below creates
a genuine Trial, even when no original mark was located at the cut.
-/

noncomputable section
namespace GP.Trial
open GP135 Finset Cut MST

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
  {r : Trial L} {f : Fees u} {P : Pin L}
  {M N V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ}

theorem Valid.group_disjoint (hr : r.Valid u) (hm : M ⊆ r.K) (hn : N ⊆ r.K)
    (hd : Disjoint M N) : Disjoint (M.biUnion r.B) (N.biUnion r.B) := by
  apply (disjoint_biUnion_left _ _ _).mpr
  intro i hi
  apply (disjoint_biUnion_right _ _ _).mpr
  intro j hj
  exact hr.disj i (hm hi) j (hn hj) (ne_of_mem_of_not_mem hi (disjoint_right.mp hd hj))

theorem Valid.complement (hr : r.Valid u) (hm : M ⊆ r.K) :
    (r.K \ M).biUnion r.B = univ \ M.biUnion r.B := by
  ext a
  constructor
  · intro ha
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp
      (hr.group_disjoint sdiff_subset hm sdiff_disjoint) ha⟩
  intro ha
  have hfull : a ∈ r.K.biUnion r.B := by rw [hr.cover]; exact mem_univ _
  obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hfull
  exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun h =>
    (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨i,h,hb⟩)⟩,hb⟩

theorem Valid.missing (hr : r.Valid u) (hm : M ⊆ r.K) (hsmall : M.card < r.k) :
    (univ \ M.biUnion r.B).Nonempty := by
  have hn : ¬ r.K ⊆ M := fun h => not_le.mpr hsmall (card_le_card h)
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr hn
  obtain ⟨x,hx⟩ := hr.groups j (mem_sdiff.mp hj).1
  rw [← hr.complement hm]
  exact ⟨x,mem_biUnion.mpr ⟨j,hj,hx⟩⟩

def piece (r : Trial L) (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (M : Finset ℕ)
    (i : ℕ) (P : Pin L) : Trial L :=
  { r with
    V := V
    E := E
    K := insert i M
    B := Function.update r.B i (univ \ M.biUnion r.B)
    P := Function.update r.P i P
    z := Function.update r.z i (P.pt r.x) }

theorem Valid.piece (hr : r.Valid u) (he : Ends V E) (hl : Linked V E)
    (hm : M ⊆ r.K) (hv : M ⊆ V) (hi : i ∈ V) (hni : i ∉ M)
    (hsmall : M.card < r.k) (hp : P.Valid u r.s r.x) :
    (r.piece V E M i P).Valid u := by
  have hne (a) (ha : a ∈ M) : a ≠ i := ne_of_mem_of_not_mem ha hni
  have hx (a) (ha : a ∈ M) : Disjoint (univ \ M.biUnion r.B) (r.B a) := by
    exact sdiff_disjoint.mono_right (fun _ hb => mem_biUnion.mpr ⟨a,ha,hb⟩)
  refine ⟨he,hl,insert_subset_iff.mpr ⟨hi,hv⟩,insert_nonempty _ _,?_,?_,?_,hr.spaced,?_,?_⟩
  · intro a ha
    change (Function.update r.B i (univ \ M.biUnion r.B) a).Nonempty
    rcases mem_insert.mp ha with rfl|ha
    · rw [Function.update_self]
      exact hr.missing hm hsmall
    rw [Function.update_of_ne (hne a ha)]
    exact hr.groups a (hm ha)
  · intro a ha b hb hab
    dsimp [Trial.piece]
    rcases mem_insert.mp ha with ra|ha <;> rcases mem_insert.mp hb with rb|hb
    · exact (hab (ra.trans rb.symm)).elim
    · rw [ra, Function.update_self, Function.update_of_ne (hne b hb)]
      exact hx b hb
    · rw [rb, Function.update_self, Function.update_of_ne (hne a ha)]
      exact (hx a ha).symm
    rw [Function.update_of_ne (hne a ha),Function.update_of_ne (hne b hb)]
    exact hr.disj a (hm ha) b (hm hb) hab
  · dsimp [Trial.piece]
    rw [biUnion_insert, Function.update_self]
    have hEq : M.biUnion (Function.update r.B i (univ \ M.biUnion r.B)) = M.biUnion r.B := by
      apply biUnion_congr rfl
      intro a ha
      rw [Function.update_of_ne (hne a ha)]
    rw [hEq,sdiff_union_of_subset (subset_univ _)]
  · intro a ha
    dsimp [Trial.piece]
    rcases mem_insert.mp ha with ra|ha
    · rw [ra, Function.update_self]
      exact hp
    rw [Function.update_of_ne (hne a ha)]
    exact hr.pin a (hm ha)
  · intro a ha
    dsimp [Trial.piece]
    rcases mem_insert.mp ha with ra|ha
    · rw [ra,Function.update_self,Function.update_self]
    rw [Function.update_of_ne (hne a ha),Function.update_of_ne (hne a ha)]
    exact hr.placed a (hm ha)

def charge (r : Trial L) (f : Fees u) (i : ℕ) : ℝ := (r.P i).cost f (r.B i)

def payable (r : Trial L) (f : Fees u) (P : Pin L) (M : Finset ℕ) : ℝ :=
  ∑ i ∈ M, r.charge f i - P.cost f (M.biUnion r.B)

theorem piece_k (r : Trial L) (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (P : Pin L)
    (hni : i ∉ M) : (r.piece V E M i P).k = M.card + 1 :=
  card_insert_of_not_mem hni

theorem piece_R (r : Trial L) (f : Fees u) (V : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hp : P.Valid u r.s r.x) (hni : i ∉ M) :
    (r.piece V E M i P).R f = r.payable f P M := by
  have hco := (P.cost_rules f hp.2.2.2).compl (M.biUnion r.B)
  dsimp [R,piece]
  rw [sum_insert hni, Function.update_self, Function.update_self]
  have hs : (∑ a ∈ M, (Function.update r.P i P a).cost f
      (Function.update r.B i (univ \ M.biUnion r.B) a)) = ∑ a ∈ M, r.charge f a := by
    refine sum_congr rfl ?_
    intro a ha
    have hne := ne_of_mem_of_not_mem ha hni
    rw [Function.update_of_ne hne,Function.update_of_ne hne]
    rfl
  rw [hs,payable]
  linarith only [hco]

/-- Each omitted mark is at the cut. Merging these groups there can only
increase the right-hand side. When there is no such mark, it is unchanged. -/
theorem Valid.merge_le (hr : r.Valid u) (f : Fees u) (hp : P.Valid u r.s r.x)
    (hm : M ⊆ r.K) (hz : ∀ a ∈ r.K \ M, r.z a = P.pt r.x) :
    r.R f ≤ r.payable f P M := by
  have hco := (P.cost_rules f hp.2.2.2).compl (M.biUnion r.B)
  have hsum := (P.cost_rules f hp.2.2.2).biUnion (r.K \ M) r.B
    (fun a ha b hb => hr.disj a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
  rw [hr.complement hm] at hsum
  have he : (∑ a ∈ r.K \ M, P.cost f (r.B a)) = ∑ a ∈ r.K \ M, r.charge f a := by
    refine sum_congr rfl ?_
    intro a ha
    have hma := (mem_sdiff.mp ha).1
    exact pin_cost_unique f hr.spaced hp (hr.pin a hma)
      ((hz a ha).symm.trans (hr.placed a hma)) _
  rw [he, sum_sdiff_eq_sub hm] at hsum
  change f.H + ∑ a ∈ r.K, r.charge f a ≤ _
  rw [payable]
  linarith only [hco,hsum]

/-- The least number of marks excludes even coincident marks on two
different descriptions of the same graph contact. -/
theorem Best.marks_inj (hr : r.Best f) : Set.InjOn r.z r.K := by
  intro i hi j hj he
  change i ∈ r.K at hi
  change j ∈ r.K at hj
  by_contra hne
  let M := (r.K.erase i).erase j
  have hM : M ⊆ r.K := (erase_subset _ _).trans (erase_subset _ _)
  have hn : i ∉ M := fun h => not_mem_erase i _ (mem_of_mem_erase h)
  have hsize : M.card + 1 < r.k := by
    have hje : j ∈ r.K.erase i := mem_erase.mpr ⟨Ne.symm hne,hj⟩
    dsimp [M,k]
    rw [card_erase_add_one hje]
    exact card_erase_lt_of_mem hi
  let w := r.piece r.V r.E M i (r.P i)
  have hw : w.Valid u := hr.toValid.piece hr.ends hr.link hM (hM.trans hr.sub)
    (hr.sub hi) hn (by omega) (hr.pin i hi)
  have hR : r.R f ≤ w.R f := by
    unfold w
    rw [piece_R _ _ _ _ (hr.pin i hi) hn]
    apply hr.toValid.merge_le f (hr.pin i hi) hM
    intro a ha
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    by_cases hai : a = i
    · rw [hai,hr.placed i hi]
    have haj : a = j := eq_of_mem_of_not_mem_erase (mem_erase.mpr ⟨hai,ha⟩) hna
    rw [haj,← he,hr.placed i hi]
  have hT : w.T = r.T := by
    change total r.E (Function.update r.z i ((r.P i).pt r.x)) = _
    rw [← hr.placed i hi,Function.update_eq_self]
    rfl
  have hb : 0 < w.D f := hr.bad.trans_le
    (sub_le_sub (mul_le_mul_of_nonneg_left hR q_pos.le) hT.le)
  have hk := hr.least w hw hb
  exact not_le.mpr (by exact (r.piece_k _ _ _ hn).trans_lt hsize : w.k < r.k) hk

end GP.Trial
