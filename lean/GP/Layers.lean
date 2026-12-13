import GP.Base

/-!
# Finite threshold integration, §§1.1–1.2

The left endpoints in the partition are the *distinct* critical heights together
with zero.  The last interval has length zero.  The integral of a strict threshold
indicator is proved by telescoping consecutive levels, not by assuming an MST.
-/
noncomputable section
namespace GP.Ultra
open Finset

variable {L : Type} [Fintype L] (u : Ultra L)

@[simp] theorem mem_cls {i j : L} {h : ℝ} : j ∈ u.cls h i ↔ u.d i j ≤ h := by
  simp [cls]

theorem self_mem_cls {h : ℝ} (hh : 0 ≤ h) (i : L) : i ∈ u.cls h i := by
  rw [u.mem_cls, u.self]
  exact hh

theorem cls_subset {h t : ℝ} (ht : h ≤ t) (i : L) : u.cls h i ⊆ u.cls t i :=
  fun _ hj => (u.mem_cls).mpr (((u.mem_cls).mp hj).trans ht)

theorem cls_eq_of_le {h : ℝ} {i j : L} (hij : u.d i j ≤ h) :
    u.cls h i = u.cls h j := by
  ext k
  rw [u.mem_cls, u.mem_cls]
  constructor
  · intro hik
    exact (u.tri j k i).trans (max_le (by rw [u.symm j i]; exact hij) hik)
  · intro hjk
    exact (u.tri i k j).trans (max_le hij hjk)

theorem cls_eq_iff {h : ℝ} (hh : 0 ≤ h) (i j : L) :
    u.cls h i = u.cls h j ↔ u.d i j ≤ h := by
  refine ⟨fun he => ?_, fun hle => u.cls_eq_of_le hle⟩
  rw [← u.mem_cls, he]
  exact u.self_mem_cls hh j

theorem cls_mem_classes [DecidableEq L] (h : ℝ) (i : L) :
    u.cls h i ∈ u.classes h :=
  mem_image_of_mem _ (mem_univ i)

theorem classes_nonempty [DecidableEq L] {h : ℝ} (hh : 0 ≤ h)
    {C : Finset L} (hC : C ∈ u.classes h) : C.Nonempty := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hC
  exact ⟨i, u.self_mem_cls hh i⟩

theorem cls_eq_of_mem [DecidableEq L] {h : ℝ} {C : Finset L} {i : L}
    (hC : C ∈ u.classes h) (hi : i ∈ C) : u.cls h i = C := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hC
  exact (u.cls_eq_of_le (u.mem_cls.mp hi)).symm

theorem zero_mem_levels : (0 : ℝ) ∈ u.levels := mem_insert_self _ _

theorem d_mem_levels (i j : L) : u.d i j ∈ u.levels :=
  mem_insert_of_mem (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩)

theorem level_nonneg {h : ℝ} (hh : h ∈ u.levels) : 0 ≤ h := by
  rcases mem_insert.mp hh with rfl | h
  · exact le_rfl
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
  exact u.nonneg i j

/-- At the last level the successor is itself, so it contributes no height. -/
def nextLevel (h : ℝ) : ℝ :=
  if hn : (u.levels.filter fun r => h < r).Nonempty then
    (u.levels.filter fun r => h < r).min' hn
  else h

def gap (h : ℝ) : ℝ := u.nextLevel h - h

theorem le_nextLevel (h : ℝ) : h ≤ u.nextLevel h := by
  rw [nextLevel]
  split
  · rename_i hn
    exact le_of_lt (mem_filter.mp (min'_mem _ hn)).2
  · exact le_rfl

theorem gap_nonneg (h : ℝ) : 0 ≤ u.gap h := sub_nonneg.mpr (u.le_nextLevel h)

theorem nextLevel_mem {h : ℝ} (hh : h ∈ u.levels) : u.nextLevel h ∈ u.levels := by
  rw [nextLevel]
  split
  · rename_i hn
    exact (mem_filter.mp (min'_mem _ hn)).1
  · exact hh

theorem nextLevel_le {h a : ℝ} (ha : a ∈ u.levels) (hlt : h < a) :
    u.nextLevel h ≤ a := by
  have hm : a ∈ u.levels.filter (fun r => h < r) := mem_filter.mpr ⟨ha,hlt⟩
  rw [nextLevel, dif_pos (show (u.levels.filter (fun r => h < r)).Nonempty from ⟨a,hm⟩)]
  exact min'_le _ a hm

theorem lt_nextLevel {h a : ℝ} (ha : a ∈ u.levels) (hlt : h < a) : h < u.nextLevel h := by
  have hn : (u.levels.filter (fun r => h < r)).Nonempty := ⟨a, mem_filter.mpr ⟨ha,hlt⟩⟩
  rw [nextLevel, dif_pos hn]
  exact (mem_filter.mp (min'_mem _ hn)).2

/-- A critical value is never in the open interval between consecutive levels. -/
theorem le_iff_left {h t r : ℝ} (ht : t ∈ Set.Ico h (u.nextLevel h)) (hr : r ∈ u.levels) :
    r ≤ t ↔ r ≤ h := by
  refine ⟨fun hrt => le_of_not_gt fun hhr => ?_, fun hrh => hrh.trans ht.1⟩
  exact (not_le_of_gt ht.2) ((u.nextLevel_le hr hhr).trans hrt)

theorem cls_on_interval {h t : ℝ} (ht : t ∈ Set.Ico h (u.nextLevel h)) :
    u.cls t = u.cls h := by
  funext i
  ext j
  rw [u.mem_cls, u.mem_cls]
  exact u.le_iff_left ht (u.d_mem_levels i j)

theorem classes_on_interval [DecidableEq L] {h t : ℝ} (ht : t ∈ Set.Ico h (u.nextLevel h)) :
    u.classes t = u.classes h := by
  rw [classes, classes, u.cls_on_interval ht]

theorem layer_on_interval [DecidableEq L] {h t : ℝ} (ht : t ∈ Set.Ico h (u.nextLevel h)) :
    u.layer t = u.layer h := by
  rw [layer, layer, u.classes_on_interval ht]

def topLevel : ℝ := u.levels.max' ⟨0, u.zero_mem_levels⟩

theorem topLevel_mem : u.topLevel ∈ u.levels := max'_mem _ _

theorem le_topLevel {h : ℝ} (hh : h ∈ u.levels) : h ≤ u.topLevel := le_max' _ _ hh

theorem cls_of_topLevel_le {h : ℝ} (hh : u.topLevel ≤ h) (i : L) : u.cls h i = univ := by
  ext j
  simp [((u.le_topLevel (u.d_mem_levels i j)).trans hh)]

theorem classes_of_topLevel_le [DecidableEq L] [Nonempty L] {h : ℝ} (hh : u.topLevel ≤ h) :
    u.classes h = {univ} := by
  ext C
  simp [classes, u.cls_of_topLevel_le hh, eq_comm]

theorem layer_of_topLevel_le [DecidableEq L] [Nonempty L] {h : ℝ} (hh : u.topLevel ≤ h) :
    u.layer h = 0 := by
  simp [layer, u.classes_of_topLevel_le hh]

/-- Every height below the last level belongs to one and only one interval. -/
theorem existsUnique_interval {t : ℝ} (ht : 0 ≤ t) (htop : t < u.topLevel) :
    ∃! h, h ∈ u.levels ∧ t ∈ Set.Ico h (u.nextLevel h) := by
  let s := u.levels.filter (fun r => r ≤ t)
  have hn : s.Nonempty := ⟨0, mem_filter.mpr ⟨u.zero_mem_levels, ht⟩⟩
  let h := s.max' hn
  obtain ⟨hh, hht⟩ := mem_filter.mp (show h ∈ s from max'_mem _ hn)
  have htn : t < u.nextLevel h := by
    apply lt_of_not_ge
    intro hnt
    have hm : u.nextLevel h ∈ s := mem_filter.mpr ⟨u.nextLevel_mem hh,hnt⟩
    exact not_le_of_gt (u.lt_nextLevel u.topLevel_mem (hht.trans_lt htop)) (le_max' _ _ hm)
  refine ⟨h, ⟨hh, hht, htn⟩, ?_⟩
  rintro a ⟨ha,hI⟩
  exact le_antisymm (le_max' _ _ (mem_filter.mpr ⟨ha, hI.1⟩)) ((u.le_iff_left hI hh).mp hht)

/-- The finite staircase functional.  No integration on the tail is needed. -/
def int (f : ℝ → ℝ) : ℝ := ∑ h ∈ u.levels, u.gap h * f h

def H [DecidableEq L] : ℝ := u.int u.layer

theorem int_congr {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → f x = g x) : u.int f = u.int g :=
  sum_congr rfl fun x hx => congrArg (u.gap x * ·) (h x (u.level_nonneg hx))

theorem int_mono {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → f x ≤ g x) : u.int f ≤ u.int g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x (u.level_nonneg hx)) (u.gap_nonneg x)

theorem int_nonneg {f : ℝ → ℝ} (h : ∀ x, 0 ≤ x → 0 ≤ f x) : 0 ≤ u.int f :=
  sum_nonneg fun x hx => mul_nonneg (u.gap_nonneg x) (h x (u.level_nonneg hx))

theorem int_zero : u.int (fun _ => 0) = 0 := by simp [int]

theorem int_add (f g : ℝ → ℝ) : u.int (fun h => f h + g h) = u.int f + u.int g := by
  simp [int,mul_add,sum_add_distrib]

theorem int_sub (f g : ℝ → ℝ) : u.int (fun h => f h - g h) = u.int f - u.int g := by
  simp [int,mul_sub,sum_sub_distrib]

theorem int_neg (f : ℝ → ℝ) : u.int (fun h => -f h) = -u.int f := by
  simp [int,sum_neg_distrib]

theorem int_div (f : ℝ → ℝ) (r : ℝ) : u.int (fun h => f h / r) = u.int f / r := by
  simp [int,← mul_div_assoc, sum_div]

theorem int_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    u.int (fun h => ∑ i ∈ s, f i h) = ∑ i ∈ s, u.int (f i) := by
  simp only [int,mul_sum]
  exact sum_comm

theorem abs_int_le {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → |f x| ≤ g x) : |u.int f| ≤ u.int g := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x hx
  rw [abs_mul,abs_of_nonneg (u.gap_nonneg x)]
  exact mul_le_mul_of_nonneg_left (h x (u.level_nonneg hx)) (u.gap_nonneg x)

/-- Each level contributes the difference to the next level.  Ties already form
a single element of the finite set of heights, even when many edges share it. -/
theorem sum_gap_lt {a : ℝ} (ha : a ∈ u.levels) :
    ∑ h ∈ u.levels.filter (fun h => h < a), u.gap h = a := by
  suffices hs : ∀ s : Finset ℝ, ∀ b ∈ u.levels, s = u.levels.filter (fun h => h < b) →
      ∑ h ∈ s, u.gap h = b from hs _ a ha rfl
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro b hb hs
    by_cases hn : s.Nonempty
    · let t := s.max' hn
      have hts : t ∈ s := max'_mem _ _
      have hm (h : ℝ) : h ∈ s ↔ h ∈ u.levels ∧ h < b := by rw [hs,mem_filter]
      obtain ⟨ht,htb⟩ := (hm t).mp hts
      have he : u.nextLevel t = b := by
        apply le_antisymm (u.nextLevel_le hb htb)
        apply le_of_not_gt
        intro hnb
        have hns := (hm _).mpr ⟨u.nextLevel_mem ht,hnb⟩
        exact not_le_of_gt (u.lt_nextLevel hb htb) (le_max' _ _ hns)
      have hfilter : s.erase t = u.levels.filter (fun h => h < t) := by
        ext x
        rw [mem_erase,mem_filter]
        constructor
        · rintro ⟨hne,hxs⟩
          exact ⟨((hm x).mp hxs).1,lt_of_le_of_ne (le_max' _ _ hxs) hne⟩
        · rintro ⟨hx,hxt⟩
          exact ⟨hxt.ne,(hm x).mpr ⟨hx,hxt.trans htb⟩⟩
      rw [← sum_erase_add _ _ hts,ih _ (erase_ssubset hts) t ht hfilter,gap,he]
      ring
    · have he := not_nonempty_iff_eq_empty.mp hn
      have hb0 : b = 0 := by
        apply le_antisymm _ (u.level_nonneg hb)
        exact le_of_not_gt fun hb' => hn ⟨0, by rw [hs]; exact mem_filter.mpr ⟨u.zero_mem_levels,hb'⟩⟩
      rw [he,sum_empty,hb0]

theorem int_lt_level {a : ℝ} (ha : a ∈ u.levels) :
    u.int (fun h => if h < a then (1 : ℝ) else 0) = a := by
  simpa [int,mul_ite, sum_filter] using u.sum_gap_lt ha

theorem int_lt (i j : L) :
    u.int (fun h => if h < u.d i j then (1 : ℝ) else 0) = u.d i j :=
  u.int_lt_level (u.d_mem_levels i j)

/-- Summing a threshold count, with multiplicity, recovers the sum of lengths. -/
theorem H_eq_sum_of_layer [DecidableEq L] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, w i ∈ u.levels)
    (hl : ∀ h : ℝ, 0 ≤ h → u.layer h = ∑ i ∈ s, if h < w i then (1 : ℝ) else 0) :
    u.H = ∑ i ∈ s, w i := by
  rw [H,u.int_congr hl,u.int_sum s (fun i h => if h < w i then (1 : ℝ) else 0)]
  exact sum_congr rfl fun i hi => u.int_lt_level (hw i hi)

end GP.Ultra

