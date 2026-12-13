import GPEven.Price

/-!
# Counting thresholds, including simultaneous merges

At a positive critical height each closed class splits into its open classes.
A class not created at that height contributes one open class. Newly created
classes contribute their numbers of children independently.
-/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] (u : Ultra L)

theorem child_subset {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.children C) :
    D ⊆ C := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  intro k hk
  rw [← u.cls_node hc hi]
  exact u.mem_cls.mpr (u.mem_below.mp hk).le

omit [DecidableEq L] in
theorem below_eq_closed {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ u.levels, a < t → b ≤ t) : u.below b = u.cls a := by
  funext i
  ext j
  rw [u.mem_below,u.mem_cls]
  constructor
  · exact fun h' => le_of_not_gt fun ht => (not_lt.mpr (h _ (u.d_mem_levels _ _) ht)) h'
  exact fun h' => h'.trans_lt hab

theorem open_classes_card {r : ℝ} (hr : 0 < r) :
    (univ.image (u.below r)).card = ∑ C ∈ u.classes r, (C.image (u.below r)).card := by
  have he : univ.image (u.below r) = (u.classes r).biUnion (fun C => C.image (u.below r)) := by
    ext C
    constructor
    · intro hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      exact mem_biUnion.mpr ⟨_,u.cls_mem_classes r i,mem_image_of_mem _ (u.self_mem_cls hr.le i)⟩
    intro hc
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hc
    exact image_subset_image (subset_univ _) hm
  rw [he]
  apply card_biUnion
  intro C hc D hd hne
  apply disjoint_left.mpr
  intro E he hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,hji⟩ := mem_image.mp hf
  exact hne ((u.cls_eq_of_mem hc hi).symm.trans
    (((u.cls_eq_of_le ((u.below_eq_iff hr _ _).mp hji).le).symm).trans (u.cls_eq_of_mem hd hj)))

theorem node_of_height {r : ℝ} (hr : 0 < r) {C : Finset L} (hc : C ∈ u.classes r)
    (he : u.height C = r) : C ∈ u.nodes := by
  have ha : u.height C ∈ insert 0 ((C ×ˢ C).image (fun p => u.d p.1 p.2)) :=
    max'_mem _ _
  rcases mem_insert.mp ha with hz | hm
  · exact (hr.ne (hz.symm.trans he)).elim
  obtain ⟨⟨i,j⟩,hij,hd⟩ := mem_image.mp hm
  change u.d i j = _ at hd
  have hdist := hd.trans he
  refine u.mem_nodes.mpr ⟨i,j,mt (u.d_eq_zero_iff i j).mpr (hr.trans_eq hdist.symm).ne',?_⟩
  rw [joinNode,hdist]
  exact u.cls_eq_of_mem hc (mem_product.mp hij).1

theorem lower_class_card {r : ℝ} (hr : 0 < r) {C : Finset L} (hc : C ∈ u.classes r)
    (he : u.height C ≠ r) : (C.image (u.below r)).card = 1 := by
  obtain ⟨i,hi⟩ := u.classes_nonempty hr.le hc
  have h : C.image (u.below r) = {u.below r i} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_image_of_mem _ hi,?_⟩
    intro D hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    apply (u.below_eq_iff hr j i).mpr
    have hle : u.d j i ≤ r := by
      rw [← u.mem_cls,u.cls_eq_of_mem hc hj]
      exact hi
    exact hle.lt_of_ne fun hji => he (le_antisymm (u.height_le hr.le (by
      intro a ha b hb
      rw [← u.mem_cls,u.cls_eq_of_mem hc ha]
      exact hb)) (hji.symm.trans_le (u.d_le_height hj hi)))
  rw [h,card_singleton]


theorem classes_filter_height {r : ℝ} (hr : 0 < r) :
    (u.classes r).filter (fun C => u.height C = r) = u.nodes.filter (fun C => u.height C = r) := by
  ext C
  rw [mem_filter,mem_filter]
  constructor
  · exact fun h => ⟨u.node_of_height hr h.1 h.2,h.2⟩
  rintro ⟨hc,rfl⟩
  obtain ⟨i,hi⟩ := u.node_nonempty hc
  have hm := u.cls_mem_classes (u.height C) i
  rw [u.cls_node hc hi] at hm
  exact ⟨hm,rfl⟩

theorem layer_drop {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ t ∈ u.levels, a < t → b ≤ t) :
    u.layer a - u.layer b = ∑ C ∈ u.nodes.filter (fun C => u.height C = b),
      (((u.children C).card : ℝ) - 1) := by
  have hb := ha.trans_lt hab
  have he : (u.classes a).card =
      ∑ C ∈ u.classes b, (C.image (u.below b)).card := by
    rw [← u.open_classes_card hb, u.below_eq_closed hab h, classes]
  rw [layer,layer,sub_sub_sub_cancel_right,he, Nat.cast_sum]
  rw [show ((u.classes b).card : ℝ) = ∑ _ ∈ u.classes b, (1:ℝ) by simp]
  rw [← sum_sub_distrib,← u.classes_filter_height hb,sum_filter]
  apply sum_congr rfl
  intro C hc
  split
  · rename_i hC
    rw [children,hC]
  rename_i hC
  simp [u.lower_class_card hb hc hC]


theorem layer_nodes [Nonempty L] {h : ℝ} (hh : 0 ≤ h) :
    u.layer h = ∑ C ∈ u.nodes, if h < u.height C then (((u.children C).card : ℝ) - 1) else 0 := by
  suffices ht : ∀ S : Finset ℝ, ∀ a, 0 ≤ a → S = u.levels.filter (a < ·) →
      u.layer a = ∑ C ∈ u.nodes, if a < u.height C then (((u.children C).card : ℝ) - 1) else 0 from
    ht _ _ hh rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a ha he
    by_cases hn : S.Nonempty
    · let b := S.min' hn
      have hb : b ∈ S := min'_mem _ _
      have hmem (r : ℝ) : r ∈ S ↔ r ∈ u.levels ∧ a < r := by rw [he,mem_filter]
      obtain ⟨_,hab⟩ := (hmem b).mp hb
      have hmin (r : ℝ) (hr : r ∈ u.levels) (har : a < r) : b ≤ r :=
        min'_le _ _ ((hmem _).mpr ⟨hr,har⟩)
      have hsub : S.erase b = u.levels.filter (b < ·) := by
        ext r
        rw [mem_erase,mem_filter]
        constructor
        · rintro ⟨hne,hr⟩
          exact ⟨((hmem r).mp hr).1,(min'_le _ _ hr).lt_of_ne hne.symm⟩
        rintro ⟨hr,hbr⟩
        exact ⟨hbr.ne',(hmem r).mpr ⟨hr,hab.trans hbr⟩⟩
      have hk := ih _ (erase_ssubset hb) b (ha.trans hab.le) hsub
      have hd := u.layer_drop ha hab hmin
      rw [sub_eq_iff_eq_add] at hd
      rw [hd,hk,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro C hc
      rcases lt_trichotomy (u.height C) b with h|h|h
      · have halt : ¬ a < u.height C := fun hl => (not_le.mpr h) (hmin _ (u.height_mem hc) hl)
        simp [h.ne,halt,not_lt.mpr h.le]
      · simp [h,hab]
      simp [h.ne',h,hab.trans h]
    have htop : u.topLevel ≤ a := le_of_not_gt fun hl =>
      hn ⟨u.topLevel, by rw [he]; exact mem_filter.mpr ⟨u.topLevel_mem,hl⟩⟩
    rw [u.layer_of_topLevel_le htop]
    symm
    apply sum_eq_zero
    intro C hc
    exact if_neg (not_lt.mpr ((u.le_topLevel (u.height_mem hc)).trans htop))


theorem H_eq_cost [Nonempty L] : u.H = u.cost u.height := by
  rw [H, u.int_congr (fun h hh => u.layer_nodes hh),u.int_sum u.nodes
    (fun C h => if h < u.height C then ((u.children C).card : ℝ) - 1 else 0), cost]
  apply sum_congr rfl
  intro C hc
  have ht := u.int_lt_level (u.height_mem hc)
  conv_rhs => rw [← ht]
  rw [int,int,mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> ring

theorem multiplicities [Nonempty L] :
    ∑ C ∈ u.nodes, (((u.children C).card : ℝ) - 1) = (Fintype.card L : ℝ) - 1 := by
  have h := u.layer_nodes (le_refl 0)
  have hinj : Function.Injective (u.cls 0) := by
    intro i j he
    exact (u.d_eq_zero_iff i j).mp (le_antisymm ((u.cls_eq_iff le_rfl _ _).mp he) (u.nonneg _ _))
  rw [layer,classes,card_image_of_injective _ hinj,card_univ] at h
  rw [h]
  exact sum_congr rfl fun C hc => (if_pos (u.height_pos hc)).symm

namespace Feasible
variable {u} {τ : Finset L → ℝ} (h : u.Feasible τ)

theorem priced_H [Nonempty L] : h.priced.H = u.cost τ := by
  rw [h.priced.H_eq_cost,cost,h.priced_nodes,cost]
  exact sum_congr rfl fun C hc => by rw [h.priced_height hc,h.priced_children hc]

end Feasible
end GP.Ultra
