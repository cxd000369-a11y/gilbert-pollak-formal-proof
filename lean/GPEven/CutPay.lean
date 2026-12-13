import GPEven.PreCut
import GPEven.ExtRules

/-! §4.2. A cut keeps the same full label universe, with a new
complementary mark at the cut in each part. -/
noncomputable section
namespace GP.Even
open GP135 Finset Cut MST
variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {r : Trial L} {W : Finset L} {P : Pin L}
  {M N V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j : ℕ}

def fee (u v : Ultra L) (W : Finset L) (r : Trial L) (i : ℕ) : ℝ :=
  edgeF u v W (r.P i) (r.B i)

def due (u v : Ultra L) (W : Finset L) (r : Trial L) (P : Pin L) (M : Finset ℕ) : ℝ :=
  ∑ i ∈ M, fee u v W r i - edgeF u v W P (M.biUnion r.B)

theorem piece_R (g : Geom u v) (hw : W.card % 2 = 0)
    (hp : P.Valid u r.s r.x) (hni : i ∉ M) :
    R u v W (r.piece V E M i P) = due u v W r P M := by
  have hco := (edgeF_rules g hw hp.2.2.2).compl (M.biUnion r.B)
  dsimp [R,Trial.piece]
  rw [sum_insert hni,Function.update_self,Function.update_self]
  have hs : (∑ a ∈ M, edgeF u v W (Function.update r.P i P a)
      (Function.update r.B i (univ \ M.biUnion r.B) a)) = ∑ a ∈ M, fee u v W r a := by
    refine sum_congr rfl ?_
    intro a ha
    have hne := ne_of_mem_of_not_mem ha hni
    rw [Function.update_of_ne hne,Function.update_of_ne hne]
    rfl
  rw [hs,due]
  linarith only [hco]

theorem merge_le (hr : r.Valid u) (g : Geom u v) (hw : W.card % 2 = 0) (hp : P.Valid u r.s r.x)
    (hm : M ⊆ r.K) (hz : ∀ a ∈ r.K \ M, r.z a = P.pt r.x) :
    R u v W r ≤ due u v W r P M := by
  have hco := (edgeF_rules g hw hp.2.2.2).compl (M.biUnion r.B)
  have hsum := (edgeF_rules g hw hp.2.2.2).biUnion (r.K \ M) r.B
    (fun a ha b hb => hr.disj a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
  rw [hr.complement hm] at hsum
  have he : (∑ a ∈ r.K \ M, edgeF u v W P (r.B a)) = ∑ a ∈ r.K \ M, fee u v W r a := by
    refine sum_congr rfl ?_
    intro a ha
    have hma := (mem_sdiff.mp ha).1
    exact edgeF_pin_unique v W hr.spaced hp (hr.pin a hma)
      ((hz a ha).symm.trans (hr.placed a hma)) _
  rw [he, sum_sdiff_eq_sub hm] at hsum
  change bound v + ∑ a ∈ r.K, fee u v W r a ≤ _
  rw [due]
  linarith only [hco,hsum]

theorem due_biUnion (hr : r.Valid u) (g : Geom u v) (hw : W.card % 2 = 0) (hp : P.Valid u r.s r.x)
    {S : Finset ℕ} {A : ℕ → Finset ℕ} (ha : ∀ i ∈ S, A i ⊆ r.K)
    (hd : (S : Set ℕ).PairwiseDisjoint A) :
    due u v W r P (S.biUnion A) ≤ ∑ i ∈ S, due u v W r P (A i) := by
  have hb := (edgeF_rules g hw hp.2.2.2).biUnion S (fun i => (A i).biUnion r.B)
    (fun i hi j hj hn => hr.group_disjoint (ha i hi) (ha j hj) (hd hi hj hn))
  unfold due
  rw [sum_biUnion hd,biUnion_biUnion,sum_sub_distrib]
  exact sub_le_sub_left hb _

theorem due_two (hr : r.Valid u) (g : Geom u v) (hw : W.card % 2 = 0) (hp : P.Valid u r.s r.x)
    (hd : Disjoint M N) (he : M ∪ N = r.K) :
    due u v W r P M + due u v W r P N = R u v W r := by
  have hm : M ⊆ r.K := by rw [← he]; exact subset_union_left
  have hn : r.K \ M = N := by
    rw [← he]
    ext a
    constructor
    · intro ha
      exact (mem_union.mp (mem_sdiff.mp ha).1).resolve_left (mem_sdiff.mp ha).2
    intro ha
    exact mem_sdiff.mpr ⟨mem_union_right _ ha,disjoint_right.mp hd ha⟩
  have hc := (edgeF_rules g hw hp.2.2.2).compl (M.biUnion r.B)
  rw [← hr.complement hm,hn] at hc
  have hs := sum_union (f := fee u v W r) hd
  rw [he] at hs
  change _ = bound v + ∑ a ∈ r.K, fee u v W r a
  unfold due
  linarith only [hc,hs]

theorem Top.marks_inj (hr : Top u v W r) (g : Geom u v) : Set.InjOn r.z r.K := by
  intro i hi j hj he
  change i ∈ r.K at hi
  change j ∈ r.K at hj
  by_contra hne
  let M := (r.K.erase i).erase j
  have hM : M ⊆ r.K := (erase_subset _ _).trans (erase_subset _ _)
  have hn : i ∉ M := fun h => not_mem_erase i _ (mem_of_mem_erase h)
  have hsize : M.card + 1 < r.k := by
    have hje : j ∈ r.K.erase i := mem_erase.mpr ⟨Ne.symm hne,hj⟩
    dsimp [M,Trial.k]
    rw [card_erase_add_one hje]
    exact card_erase_lt_of_mem hi
  let w := r.piece r.V r.E M i (r.P i)
  have hw : w.Valid u := hr.toValid.piece hr.ends hr.link hM (hM.trans hr.sub)
    (hr.sub hi) hn (by omega) (hr.pin i hi)
  have hR : R u v W r ≤ R u v W w := by
    unfold w
    rw [piece_R g hr.parity (hr.pin i hi) hn]
    apply merge_le hr.toValid g hr.parity (hr.pin i hi) hM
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
  have heq : trace w = trace r := by
    change plot r.V r.E (Function.update r.z i ((r.P i).pt r.x)) = _
    rw [← hr.placed i hi,Function.update_eq_self]
    rfl
  have hd : defect u v W r ≤ defect u v W w := sub_le_sub hR hT.le
  have hb := hr.bad.transfer (w := w) (Subset.refl _) rfl heq.ge hd
  have hk := hr.least w hw W hr.parity hb
  exact not_le.mpr (by exact (r.piece_k _ _ _ hn).trans_lt hsize : w.k < r.k) hk

theorem Good.of_piece (g : Geom u v) (hw : W.card % 2 = 0)
    (hp : P.Valid u r.s r.x) (hni : i ∉ M) (h : Good u v W (r.piece V E M i P)) :
    due u v W r P M ≤ total E (Function.update r.z i (P.pt r.x)) ∧
    (total E (Function.update r.z i (P.pt r.x)) ≤ due u v W r P M →
      plot V E (Function.update r.z i (P.pt r.x)) ⊆ KG u v r.s r.x) := by
  rw [← piece_R (V := V) (E := E) g hw hp hni]
  exact ⟨h.bound,fun hl => h.eq (le_antisymm h.bound hl)⟩

end GP.Even
