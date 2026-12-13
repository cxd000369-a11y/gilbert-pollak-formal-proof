import GPEven.Charge
import GPEven.MergeTree

/-! A complete description of the two-height situation. The two children
of the root need not have the same cardinality and either can be a leaf. -/

noncomputable section
namespace GP.Ultra
open Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L] (u : Ultra L)

omit [DecidableEq L] in
theorem joinNode_eq_univ_iff (i j : L) :
    u.joinNode i j = univ ↔ u.d i j = u.height univ := by
  constructor
  · intro h
    rw [← h,u.height_joinNode]
  intro h
  apply eq_univ_of_forall
  intro k
  exact u.mem_joinNode.mpr ((u.d_le_height (mem_univ i) (mem_univ k)).trans_eq h.symm)

theorem no_binary_of_equidistant {t : ℝ} (hn : 3 ≤ Fintype.card L)
    (hd : ∀ i j, i ≠ j → u.d i j = t) : ¬u.HasBinary := by
  have h : ∀ C ∈ u.nodes, u.height C = t := by
    intro C hc
    obtain ⟨i,j,hij,rfl⟩ := u.mem_nodes.mp hc
    rw [u.height_joinNode,hd i j hij]
  have hr := u.univ_node (by omega)
  have he : ∀ C ∈ u.nodes, C = univ := by
    intro C hc
    obtain ⟨i,hi⟩ := u.node_nonempty hc
    exact Subset.antisymm (subset_univ _) (u.node_subset_of_height_le hr hc
      (mem_univ i) hi (by rw [h _ hr,h _ hc]))
  rintro ⟨C,hc,hm⟩
  rw [he _ hc] at hm
  obtain ⟨D,hD,hD'⟩ := u.has_proper_node hn hm
  exact hD'.2 (he D hD).ge

theorem H_equidistant {t : ℝ} (hn : 2 ≤ Fintype.card L)
    (hd : ∀ i j, i ≠ j → u.d i j = t) : u.H = ((Fintype.card L:ℝ)-1)*t := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  rw [u.H_eq_cost,cost,← u.multiplicities,sum_mul]
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨i,j,hij,rfl⟩ := u.mem_nodes.mp hc
  rw [u.height_joinNode,hd i j hij]

theorem Bstar_unit (hn : 3 ≤ Fintype.card L) (hd : ∀ i j, i ≠ j → u.d i j = 1) :
    u.Bstar = q*((Fintype.card L : ℝ)-1) := by
  rw [(u.Bstar_eq_iff hn).mpr (u.no_binary_of_equidistant hn hd),
    u.H_equidistant (by omega) hd,mul_one]

theorem two_classes_root {A : Finset L} {t T : ℝ} (ha : A.Nonempty) (hb : (univ \ A).Nonempty)
    (hT : t < T) (hd : ∀ i j, i ≠ j → u.d i j = if (i ∈ A ↔ j ∈ A) then t else T) :
    u.height univ = T ∧ u.children univ = {A,univ \ A} ∧ (u.children univ).card = 2 := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb'⟩ := hb
  have hb := (mem_sdiff.mp hb').2
  have hab : a ≠ b := by rintro rfl; contradiction
  have hd' := hd a b hab
  rw [if_neg (fun h => hb (h.mp ha))] at hd'
  have ht := (u.pos hab).trans_eq hd'
  have he : u.height univ = T := by
    refine le_antisymm (u.height_le ht.le ?_) (hd' ▸ u.d_le_height (mem_univ a) (mem_univ b))
    intro i _ j _
    by_cases h : i = j
    · rw [h,u.self]; exact ht.le
    rw [hd i j h]
    split <;> first | exact hT.le | exact le_rfl
  have hl : ∀ i j, u.d i j < T ↔ (i ∈ A ↔ j ∈ A) := by
    intro i j
    by_cases h : i = j
    · simp [h,u.self,ht]
    rw [hd i j h]
    split <;> simp_all only [hT,lt_self_iff_false,not_false_eq_true]
  have hA : ∀ i ∈ A, u.below T i = A := by
    intro i hi
    ext j
    simp only [u.mem_below,hl,hi,true_iff]
  have hB : ∀ i ∉ A, u.below T i = univ \ A := by
    intro i hi
    ext j
    simp only [u.mem_below,hl,hi,false_iff,mem_sdiff,mem_univ,true_and]
  have hc : u.children univ = {A,univ \ A} := by
    rw [children,he]
    apply Subset.antisymm
    · intro C hC
      obtain ⟨i,_,rfl⟩ := mem_image.mp hC
      by_cases hi : i ∈ A
      · rw [hA i hi]; exact mem_insert_self _ _
      rw [hB i hi]; exact mem_insert_of_mem (mem_singleton_self _)
    exact insert_subset_iff.mpr ⟨mem_image.mpr ⟨a,mem_univ a,hA a ha⟩,
      singleton_subset_iff.mpr (mem_image.mpr ⟨b,mem_univ b,hB b hb⟩)⟩
  refine ⟨he,hc,?_⟩
  have ne : A ≠ univ \ A := fun h => hb (h.symm ▸ hb')
  rw [hc,card_pair ne]

/-- Two levels, with the root binary and all other internal clusters at height one. -/
structure BinaryRoot (T : ℝ) : Prop where
  count : 3 ≤ Fintype.card L
  large : 1 < T
  top : u.height univ = T
  arity : (u.children univ).card = 2
  below : ∀ C ∈ u.nodes, C ≠ univ → u.height C = 1

theorem binaryRoot_of_classes {A : Finset L} {T : ℝ} (hn : 3 ≤ Fintype.card L)
    (ha : A.Nonempty) (hb : (univ \ A).Nonempty) (hT : 1 < T)
    (hd : ∀ i j, i ≠ j → u.d i j = if (i ∈ A ↔ j ∈ A) then 1 else T) :
    u.BinaryRoot T := by
  obtain ⟨he,_,hm⟩ := u.two_classes_root ha hb hT hd
  refine ⟨hn,hT,he,hm,?_⟩
  intro C hc hC
  obtain ⟨i,j,hij,rfl⟩ := u.mem_nodes.mp hc
  rw [u.height_joinNode,hd i j hij]
  split
  · rfl
  rename_i h
  exact (hC ((u.joinNode_eq_univ_iff _ _).mpr ((hd i j hij).trans
    ((if_neg h).trans he.symm)))).elim

namespace BinaryRoot

variable {u} {T : ℝ} (h : u.BinaryRoot T)
include h

theorem root : univ ∈ u.nodes := u.univ_node (by have := h.count; omega)

theorem proper_child {C : Finset L} (hc : C ∈ u.nodes) (hC : C ≠ univ) :
    C ∈ u.children univ := by
  have hs : C ⊂ (univ : Finset L) := ⟨subset_univ _,fun e => hC (Subset.antisymm (subset_univ _) e)⟩
  refine (u.child_iff_maximal h.root).mpr ⟨u.node_cluster hc,hs,?_⟩
  intro E he hce heu
  by_contra hne
  have hl := u.cluster_height_lt (u.node_cluster hc) he
    ⟨hce,fun hec => hne (Subset.antisymm hec hce)⟩
  rw [h.below _ hc hC] at hl
  rcases u.cluster_iff.mp he with hm|⟨i,rfl⟩
  · rw [h.below _ hm (fun e => heu.2 e.ge)] at hl
    exact lt_irrefl _ hl
  rw [u.height_singleton] at hl
  norm_num at hl

theorem proper_count : (u.nodes.erase univ).card ≤ 2 := by
  rw [← h.arity]
  apply card_le_card
  intro C hc
  exact h.proper_child (mem_erase.mp hc).2 (mem_erase.mp hc).1

theorem ancestor_root {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.nodes)
    (hs : C ⊂ D) : D = univ := by
  by_contra hD
  have hC : C ≠ univ := fun e => hs.2 ((subset_univ _).trans e.ge)
  have hl := u.height_lt_of_ssubset hc hd hs
  rw [h.below _ hc hC,h.below _ hd hD] at hl
  exact lt_irrefl _ hl

theorem weights :
    ∑ C ∈ u.nodes.erase univ, (((u.children C).card:ℝ)-1) = (Fintype.card L:ℝ)-2 := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by have := h.count; omega)
  have hm := u.multiplicities
  rw [← sum_erase_add _ _ h.root,h.arity] at hm
  push_cast at hm
  linarith only [hm]

theorem cost_constant {τ : Finset L → ℝ} {a : ℝ}
    (ha : ∀ C ∈ u.nodes, C ≠ univ → τ C = a) :
    u.cost τ = ((Fintype.card L:ℝ)-2)*a + τ univ := by
  rw [cost,← sum_erase_add _ _ h.root,h.arity,← h.weights,sum_mul]
  push_cast
  rw [show (2:ℝ)-1=1 by norm_num,one_mul]
  refine congrArg (· + τ univ) (sum_congr rfl fun C hc => ?_)
  rw [ha C (mem_erase.mp hc).2 (mem_erase.mp hc).1]

theorem H_eq : u.H = ((Fintype.card L:ℝ)-2) + T := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by have := h.count; omega)
  rw [u.H_eq_cost,h.cost_constant h.below,h.top,mul_one]

end BinaryRoot
end GP.Ultra
