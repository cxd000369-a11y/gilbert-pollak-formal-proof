import GP.Layers

/-!
# Full-label fees, potential rules and both vertex estimates

The definitions have no argument for the subset of placed vertices.  All classes,
including those whose representatives have been dropped, remain in each sum.
-/
noncomputable section
namespace GP
open GP135 Finset

variable {L : Type} [DecidableEq L]

/-- The fee of a class.  For an actual class at nonnegative height, the first
and second cases are disjoint because the class is nonempty. -/
def fee (C B : Finset L) : ℝ :=
  if Disjoint C B then 0 else if C ⊆ B then 1 else 1/2

namespace fee

variable {C A B : Finset L}

theorem of_disjoint (h : Disjoint C B) : fee C B = 0 := if_pos h

theorem of_subset (hc : C.Nonempty) (h : C ⊆ B) : fee C B = 1 := by
  obtain ⟨a,ha⟩ := hc
  have hnd : ¬Disjoint C B := not_disjoint_iff.mpr ⟨a, ha, h ha⟩
  rw [fee, if_neg hnd, if_pos h]

theorem nonneg (C B : Finset L) : 0 ≤ fee C B := by
  unfold fee
  split_ifs <;> norm_num

theorem le_one (C B : Finset L) : fee C B ≤ 1 := by
  unfold fee
  split_ifs <;> norm_num

theorem half_le (h : ¬Disjoint C B) : 1/2 ≤ fee C B := by
  rw [fee,if_neg h]
  split_ifs <;> norm_num

theorem union_of_disjoint (A : Finset L) (h : Disjoint C B) : fee C (A ∪ B) = fee C A := by
  have hd : Disjoint C (A ∪ B) ↔ Disjoint C A := by
    rw [disjoint_union_right]
    simp [h]
  have hs : C ⊆ A ∪ B ↔ C ⊆ A := by
    constructor
    · intro h' a ha
      exact (mem_union.mp (h' ha)).resolve_right (disjoint_left.mp h ha)
    · exact fun h' => h'.trans subset_union_left
  simp only [fee,hd,hs]

theorem subadd (C A B : Finset L) : fee C (A ∪ B) ≤ fee C A + fee C B := by
  by_cases ha : Disjoint C A
  · rw [union_comm,union_of_disjoint B ha,of_disjoint ha,zero_add]
  by_cases hb : Disjoint C B
  · rw [union_of_disjoint A hb,of_disjoint hb,add_zero]
  linarith only [le_one C (A ∪ B),half_le ha,half_le hb]

theorem compl [Fintype L] (hc : C.Nonempty) (B : Finset L) :
    fee C B + fee C (univ \ B) = 1 := by
  by_cases hd : Disjoint C B
  · have hsub : C ⊆ univ \ B :=
      fun x hx => mem_sdiff.mpr ⟨mem_univ x,disjoint_left.mp hd hx⟩
    rw [of_disjoint hd,of_subset hc hsub,zero_add]
  by_cases hs : C ⊆ B
  · have hdis : Disjoint C (univ \ B) :=
      disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp hx').2 (hs hx)
    rw [of_subset hc hs,of_disjoint hdis,add_zero]
  obtain ⟨a,hac,hab⟩ := not_disjoint_iff.mp hd
  obtain ⟨b,hbc,hbb⟩ := not_subset.mp hs
  have hd' : ¬Disjoint C (univ \ B) :=
    not_disjoint_iff.mpr ⟨b,hbc,mem_sdiff.mpr ⟨mem_univ _,hbb⟩⟩
  have hs' : ¬C ⊆ univ \ B := fun h => (mem_sdiff.mp (h hac)).2 hab
  rw [fee,fee,if_neg hd,if_neg hs,if_neg hd',if_neg hs']
  norm_num

end fee

namespace Ultra
variable [Fintype L] (u : Ultra L)

/-- At height h, charge every class except the one containing the label i. -/
def charge (i : L) (B : Finset L) (h : ℝ) : ℝ :=
  ∑ C ∈ (u.classes h).erase (u.cls h i), fee C B

/-- The vertex potential is the negative of the staircase integral. -/
def p (i : L) (B : Finset L) : ℝ := -u.int (u.charge i B)

theorem charge_on_interval {h t : ℝ} (ht : t ∈ Set.Ico h (u.nextLevel h))
    (i : L) (B : Finset L) : u.charge i B t = u.charge i B h := by
  rw [charge,charge,u.classes_on_interval ht,u.cls_on_interval ht]

theorem charge_of_topLevel_le {h : ℝ} (hh : u.topLevel ≤ h) (i : L) (B : Finset L) :
    u.charge i B h = 0 := by
  letI : Nonempty L := ⟨i⟩
  simp [charge,u.classes_of_topLevel_le hh,u.cls_of_topLevel_le hh]

theorem charge_add_fee (i : L) (B : Finset L) (h : ℝ) :
    u.charge i B h + fee (u.cls h i) B = ∑ C ∈ u.classes h, fee C B :=
  sum_erase_add _ (fun C => fee C B) (u.cls_mem_classes h i)

theorem charge_nonneg (i : L) (B : Finset L) (h : ℝ) : 0 ≤ u.charge i B h :=
  sum_nonneg fun C _ => fee.nonneg C B

theorem charge_empty (i : L) (h : ℝ) : u.charge i ∅ h = 0 := by simp [charge,fee]

theorem charge_singleton (i : L) (h : ℝ) : u.charge i {i} h = 0 := by
  apply sum_eq_zero
  intro C hC
  obtain ⟨hne,hc⟩ := mem_erase.mp hC
  apply fee.of_disjoint
  apply disjoint_left.mpr
  intro a ha hai
  obtain rfl := mem_singleton.mp hai
  exact hne (u.cls_eq_of_mem hc ha).symm

theorem sum_ones (i : L) (h : ℝ) :
    ∑ _C ∈ (u.classes h).erase (u.cls h i), (1 : ℝ) = u.layer h := by
  have hn : 1 ≤ (u.classes h).card := card_pos.mpr ⟨_, u.cls_mem_classes h i⟩
  simp [layer,card_erase_of_mem (u.cls_mem_classes h i),Nat.cast_sub hn]

theorem charge_full (i : L) {h : ℝ} (hh : 0 ≤ h) : u.charge i univ h = u.layer h := by
  rw [← u.sum_ones i h]
  apply sum_congr rfl
  intro C hC
  exact fee.of_subset (u.classes_nonempty hh (mem_erase.mp hC).2) (subset_univ C)

theorem charge_compl (i : L) (B : Finset L) {h : ℝ} (hh : 0 ≤ h) :
    u.charge i B h + u.charge i (univ \ B) h = u.layer h := by
  rw [charge,charge,← sum_add_distrib,← u.sum_ones i h]
  apply sum_congr rfl
  intro C hC
  exact fee.compl (u.classes_nonempty hh (mem_erase.mp hC).2) B

theorem charge_union (i : L) (A B : Finset L) (h : ℝ) :
    u.charge i (A ∪ B) h ≤ u.charge i A h + u.charge i B h := by
  rw [charge,charge,charge,← sum_add_distrib]
  exact sum_le_sum fun C _ => fee.subadd C A B

theorem p_singleton (i : L) : u.p i {i} = 0 := by
  rw [p, funext (u.charge_singleton i), u.int_zero, neg_zero]

theorem p_rules (i : L) : Rules u.H (u.p i) := by
  constructor
  · rw [p, funext (u.charge_empty i), u.int_zero, neg_zero]
  · intro B
    exact neg_nonpos.mpr (u.int_nonneg fun h _ => u.charge_nonneg i B h)
  · rw [p,H,u.int_congr (fun _ hh => u.charge_full i hh)]
  · intro B
    rw [p,p,← neg_add,← u.int_add,H]
    exact congrArg Neg.neg (u.int_congr fun _ hh => u.charge_compl i B hh)
  · intro A B _
    rw [p,p,p,← neg_add,← u.int_add]
    exact neg_le_neg (u.int_mono fun h _ => u.charge_union i A B h)

/-- All classes except the two active ones cancel, including classes for
labels without a support coordinate. -/
theorem p_sub (i j : L) (B : Finset L) :
    u.p i B - u.p j B =
      u.int (fun h => fee (u.cls h i) B - fee (u.cls h j) B) := by
  rw [p,p,neg_sub_neg,← u.int_sub]
  apply u.int_congr
  intro h _
  linarith only [u.charge_add_fee i B h,u.charge_add_fee j B h]

theorem fee_diff_le (i j : L) (B : Finset L) (h : ℝ) :
    |fee (u.cls h i) B - fee (u.cls h j) B| ≤ if h < u.d i j then (1 : ℝ) else 0 := by
  split
  · apply abs_le.mpr
    constructor <;> linarith only [fee.nonneg (u.cls h i) B, fee.nonneg (u.cls h j) B,
      fee.le_one (u.cls h i) B, fee.le_one (u.cls h j) B]
  · rename_i hh
    simp [u.cls_eq_of_le (le_of_not_gt hh)]

theorem p_diff (i j : L) (B : Finset L) : |u.p i B - u.p j B| ≤ u.d i j := by
  rw [u.p_sub,← u.int_lt i j]
  exact u.abs_int_le fun h _ => u.fee_diff_le i j B h

/-- If two vertex potentials differ, some height witnesses distinct class fees. -/
theorem exists_fee_ne {i j : L} {B : Finset L} (hne : u.p i B ≠ u.p j B) :
    ∃ h : ℝ, 0 ≤ h ∧ h < u.d i j ∧ fee (u.cls h i) B ≠ fee (u.cls h j) B := by
  by_contra! he
  apply hne
  apply sub_eq_zero.mp
  rw [u.p_sub,← u.int_zero]
  apply u.int_congr
  intro h hh
  by_cases hlt : h < u.d i j
  · exact sub_eq_zero.mpr (he h hh hlt)
  · simp [u.cls_eq_of_le (le_of_not_gt hlt)]

/-- The merged class contains a label in the group and one outside it.
This is the half-fee improvement in Lemma 2.2. -/
theorem merged_half {i j : L} {B : Finset L} (hne : u.p i B ≠ u.p j B)
    {h : ℝ} (hh : u.d i j ≤ h) : fee (u.cls h i) B = 1/2 := by
  obtain ⟨a,ha,hlt,hd⟩ := u.exists_fee_ne hne
  have hi : u.cls a i ⊆ u.cls h i := u.cls_subset (hlt.le.trans hh) i
  have hj : u.cls a j ⊆ u.cls h i := by
    rw [u.cls_eq_of_le hh]
    exact u.cls_subset (hlt.le.trans hh) j
  have hnd : ¬Disjoint (u.cls h i) B := by
    intro hs
    exact hd ((fee.of_disjoint (hs.mono_left hi)).trans (fee.of_disjoint (hs.mono_left hj)).symm)
  have hns : ¬u.cls h i ⊆ B := by
    intro hs
    have hi' := fee.of_subset ⟨i,u.self_mem_cls ha i⟩ (hi.trans hs)
    have hj' := fee.of_subset ⟨j,u.self_mem_cls ha j⟩ (hj.trans hs)
    exact hd (hi'.trans hj'.symm)
  rw [fee,if_neg hnd,if_neg hns]

theorem p_sharp (i j k : L) (B : Finset L)
    (hlt : u.d i j < u.d j k) (hne : u.p i B ≠ u.p j B) :
    |u.p i B - u.p k B| ≤ u.d i j + (u.d j k - u.d i j) / 2 := by
  let f : ℝ → ℝ := fun h => if h < u.d i j then 1 else 0
  let g : ℝ → ℝ := fun h => if h < u.d j k then 1 else 0
  have he : u.int (fun h => (f h + g h) / 2) = u.d i j + (u.d j k - u.d i j) / 2 := by
    rw [u.int_div,u.int_add,show u.int f = u.d i j from u.int_lt i j,
      show u.int g = u.d j k from u.int_lt j k]
    ring
  rw [u.p_sub,← he]
  apply u.abs_int_le
  intro h _
  dsimp [f,g]
  by_cases ha : h < u.d i j
  · rw [if_pos ha,if_pos (ha.trans hlt)]
    have hd := u.fee_diff_le i k B h
    split_ifs at hd <;> linarith only [hd]
  have hi := le_of_not_gt ha
  rw [if_neg ha]
  by_cases hb : h < u.d j k
  · rw [if_pos hb,u.merged_half hne hi]
    apply abs_le.mpr
    constructor <;> linarith only [fee.nonneg (u.cls h k) B,fee.le_one (u.cls h k) B]
  · have hik := (u.tri i k j).trans (max_le hi (le_of_not_gt hb))
    simp [hb,u.cls_eq_of_le hik]

/-- The concrete inhabitant used in Proposition P.  Its data come only from
the ultrametric on the full finite label type. -/
def fees : Fees u where
  H := u.H
  p := u.p
  rules := u.p_rules
  singleton := u.p_singleton
  diff := u.p_diff
  sharp := u.p_sharp

end Ultra

namespace Pin
variable [Fintype L] {u : Ultra L}

/-- Every group is interpolated with the same two nonnegative coefficients. -/
theorem cost_rules (P : Pin L) (f : Fees u) (ht : P.t ∈ Set.Icc (0 : ℝ) 1) :
    Rules f.H (P.cost f) := by
  have ha := f.rules P.a
  have hb := f.rules P.b
  have hl := sub_nonneg.mpr ht.2
  constructor
  · simp [cost,ha.empty,hb.empty]
  · intro B
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hl (ha.nonpos B))
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (hb.nonpos B))
  · rw [cost,ha.full,hb.full]
    ring
  · intro B
    calc
      _ = (1-P.t) * (f.p P.a B + f.p P.a (univ \ B)) +
          P.t * (f.p P.b B + f.p P.b (univ \ B)) := by unfold cost; ring
      _ = _ := by rw [ha.compl,hb.compl]; ring
  · intro A B hd
    calc
      _ = (1-P.t) * (f.p P.a A + f.p P.a B) + P.t * (f.p P.b A + f.p P.b B) := by
        unfold cost
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ha.union A B hd) hl)
        (mul_le_mul_of_nonneg_left (hb.union A B hd) ht.1)

end Pin
end GP

