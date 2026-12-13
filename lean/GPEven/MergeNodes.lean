import GPEven.Merge

/-! The hierarchy of closed ultrametric clusters and its actual arities. -/
noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] (u : Ultra L)

theorem rho_attained (hn : 2 ≤ Fintype.card L) :
    ∃ i j, i ≠ j ∧ u.d i j = u.rho := by
  obtain ⟨a,_,b,_,hab⟩ := one_lt_card.mp (show 1 < (univ : Finset L).card by simpa)
  have hn' : (u.levels.filter (0 < ·)).Nonempty :=
    ⟨_, mem_filter.mpr ⟨u.d_mem_levels a b,u.pos hab⟩⟩
  have hm := min'_mem _ hn'
  obtain ⟨hh,hp⟩ := mem_filter.mp hm
  rcases mem_insert.mp hh with hz | hv
  · exact (hp.ne hz.symm).elim
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp hv
  change u.d i j = _ at he
  refine ⟨i,j,?_,by rw [rho, dif_pos hn']; exact he⟩
  rintro rfl
  rw [u.self] at he
  exact hp.ne he

theorem rho_pos (hn : 2 ≤ Fintype.card L) : 0 < u.rho := by
  obtain ⟨i,j,h,he⟩ := u.rho_attained hn
  exact (u.pos h).trans_eq he

theorem rho_le {i j : L} (h : i ≠ j) : u.rho ≤ u.d i j := by
  have hm : u.d i j ∈ u.levels.filter (0 < ·) := mem_filter.mpr ⟨u.d_mem_levels _ _,u.pos h⟩
  rw [rho, dif_pos (show (u.levels.filter (0 < ·)).Nonempty from ⟨_,hm⟩)]
  exact min'_le _ _ hm

omit [Fintype L] in
theorem d_eq_zero_iff (i j : L) : u.d i j = 0 ↔ i = j := by
  constructor
  · intro h
    by_contra hn
    exact (u.pos hn).ne' h
  · rintro rfl
    exact u.self i

@[simp] theorem mem_joinNode {i j k : L} : k ∈ u.joinNode i j ↔ u.d i k ≤ u.d i j :=
  u.mem_cls

theorem left_mem_joinNode (i j : L) : i ∈ u.joinNode i j :=
  u.self_mem_cls (u.nonneg _ _) _

theorem right_mem_joinNode (i j : L) : j ∈ u.joinNode i j :=
  u.mem_joinNode.mpr le_rfl

theorem joinNode_comm (i j : L) : u.joinNode i j = u.joinNode j i := by
  rw [joinNode,joinNode,u.symm j i]
  exact u.cls_eq_of_le le_rfl

theorem joinNode_subset_joinNode {i j k : L} (h : u.d i j ≤ u.d i k) :
    u.joinNode i j ⊆ u.joinNode i k := u.cls_subset h _

theorem joinNode_ssubset_joinNode {i j k : L} (h : u.d i j < u.d i k) :
    u.joinNode i j ⊂ u.joinNode i k :=
  ⟨u.joinNode_subset_joinNode h.le,fun hh => not_le.mpr h (u.mem_joinNode.mp
    (hh (u.right_mem_joinNode i k)))⟩

variable [DecidableEq L]

theorem joinNode_mem {i j : L} (h : i ≠ j) : u.joinNode i j ∈ u.nodes :=
  mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩,rfl⟩

theorem mem_nodes {C : Finset L} : C ∈ u.nodes ↔ ∃ i j, i ≠ j ∧ u.joinNode i j = C := by
  constructor
  · rintro h
    obtain ⟨⟨i,j⟩,hm,he⟩ := mem_image.mp h
    exact ⟨i,j,(mem_offDiag.mp hm).2.2,he⟩
  rintro ⟨i,j,h,rfl⟩
  exact u.joinNode_mem h

theorem two_le_node {C : Finset L} (hc : C ∈ u.nodes) : 2 ≤ C.card := by
  obtain ⟨i,j,h,rfl⟩ := u.mem_nodes.mp hc
  exact one_lt_card.mpr ⟨i,u.left_mem_joinNode i j,j,u.right_mem_joinNode i j,h⟩

theorem node_nonempty {C : Finset L} (hc : C ∈ u.nodes) : C.Nonempty :=
  card_pos.mp ((by decide : 0 < 2).trans_le (u.two_le_node hc))


omit [Fintype L] [DecidableEq L] in
theorem height_nonneg (C : Finset L) : 0 ≤ u.height C :=
  le_max' _ _ (mem_insert_self _ _)

omit [Fintype L] [DecidableEq L] in
theorem d_le_height {C : Finset L} {i j : L} (hi : i ∈ C) (hj : j ∈ C) :
    u.d i j ≤ u.height C := by
  unfold height
  apply le_max'
  apply mem_insert_of_mem
  apply mem_image.mpr
  exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

omit [Fintype L] [DecidableEq L] in
theorem height_le {C : Finset L} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ C, ∀ j ∈ C, u.d i j ≤ r) :
    u.height C ≤ r := by
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact hr
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp hz
  exact h i (mem_product.mp hm).1 j (mem_product.mp hm).2

omit [DecidableEq L] in
@[simp] theorem height_joinNode (i j : L) : u.height (u.joinNode i j) = u.d i j := by
  refine le_antisymm (u.height_le (u.nonneg _ _) ?_)
    (u.d_le_height (u.left_mem_joinNode i j) (u.right_mem_joinNode i j))
  intro a ha b hb
  exact (u.tri a b i).trans
    (max_le ((u.symm a i).trans_le (u.mem_joinNode.mp ha)) (u.mem_joinNode.mp hb))

theorem height_pos {C : Finset L} (hc : C ∈ u.nodes) : 0 < u.height C := by
  obtain ⟨i,j,h,rfl⟩ := u.mem_nodes.mp hc
  rw [u.height_joinNode]
  exact u.pos h

theorem rho_le_height {C : Finset L} (hc : C ∈ u.nodes) : u.rho ≤ u.height C := by
  obtain ⟨i,j,h,rfl⟩ := u.mem_nodes.mp hc
  rw [u.height_joinNode]
  exact u.rho_le h

theorem height_mem {C : Finset L} (hc : C ∈ u.nodes) : u.height C ∈ u.levels := by
  obtain ⟨i,j,_,rfl⟩ := u.mem_nodes.mp hc
  rw [u.height_joinNode]
  exact u.d_mem_levels i j

theorem cls_node {C : Finset L} (hc : C ∈ u.nodes) {i : L} (hi : i ∈ C) :
    u.cls (u.height C) i = C := by
  obtain ⟨a,b,_,rfl⟩ := u.mem_nodes.mp hc
  rw [u.height_joinNode]
  exact (u.cls_eq_of_le (u.mem_joinNode.mp hi)).symm

theorem node_subset_of_height_le {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.nodes)
    {i : L} (hi : i ∈ C) (hj : i ∈ D) (hle : u.height C ≤ u.height D) : C ⊆ D := by
  have h := u.cls_subset hle i
  rwa [u.cls_node hc hi, u.cls_node hd hj] at h

theorem height_lt_of_ssubset {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.nodes)
    (h : C ⊂ D) : u.height C < u.height D := by
  obtain ⟨i,hi⟩ := u.node_nonempty hc
  exact lt_of_not_ge fun he => h.2 (u.node_subset_of_height_le hd hc (h.1 hi) hi he)

theorem disjoint_of_eq_height {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.nodes)
    (he : u.height C = u.height D) (hne : C ≠ D) : Disjoint C D := by
  refine disjoint_left.mpr fun i hi hj => hne ?_
  exact Subset.antisymm (u.node_subset_of_height_le hc hd hi hj he.le)
    (u.node_subset_of_height_le hd hc hj hi he.ge)


theorem univ_node (hn : 2 ≤ Fintype.card L) : univ ∈ u.nodes := by
  obtain ⟨a,b,hne,_⟩ := u.rho_attained hn
  have hp := (u.pos hne).trans_le (u.le_topLevel (u.d_mem_levels a b))
  rcases mem_insert.mp u.topLevel_mem with hz | hv
  · exact (hp.ne' hz).elim
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp hv
  change u.d i j = _ at he
  have h : i ≠ j := fun hh => hp.ne ((u.self i).symm.trans (by rwa [← hh] at he))
  refine u.mem_nodes.mpr ⟨i,j,h,?_⟩
  exact u.cls_of_topLevel_le he.ge _

theorem height_univ (hn : 2 ≤ Fintype.card L) : u.height univ = u.topLevel := by
  apply le_antisymm (u.le_topLevel (u.height_mem (u.univ_node hn)))
  rcases mem_insert.mp u.topLevel_mem with he | hm
  · exact he.trans_le (u.height_nonneg _)
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp hm
  exact he.symm.trans_le (u.d_le_height (mem_univ i) (mem_univ j))

theorem height_univ_attained (hn : 2 ≤ Fintype.card L) :
    ∃ i j, i ≠ j ∧ u.d i j = u.height univ := by
  obtain ⟨i,j,hn,he⟩ := u.mem_nodes.mp (u.univ_node hn)
  exact ⟨i,j,hn,by rw [← he,u.height_joinNode]⟩

omit [DecidableEq L] in
@[simp] theorem mem_below {t : ℝ} {i j : L} : j ∈ u.below t i ↔ u.d i j < t := by
  simp [below]

omit [DecidableEq L] in
theorem self_mem_below {t : ℝ} (ht : 0 < t) (i : L) : i ∈ u.below t i :=
  u.mem_below.mpr ((u.self i).trans_lt ht)

omit [DecidableEq L] in
theorem below_eq_iff {t : ℝ} (ht : 0 < t) (i j : L) :
    u.below t i = u.below t j ↔ u.d i j < t := by
  constructor
  · intro h
    rw [← u.mem_below,h]
    exact u.self_mem_below ht _
  intro h
  ext k
  rw [u.mem_below,u.mem_below]
  exact ⟨fun hk => (u.tri j k i).trans_lt (max_lt ((u.symm _ _).trans_lt h) hk),
    fun hk => (u.tri i k j).trans_lt (max_lt h hk)⟩

theorem below_mem_children {C : Finset L} {i : L} (hi : i ∈ C) :
    u.below (u.height C) i ∈ u.children C :=
  mem_image_of_mem _ hi

theorem two_le_children {C : Finset L} (hc : C ∈ u.nodes) :
    2 ≤ (u.children C).card := by
  obtain ⟨i,j,hn,rfl⟩ := u.mem_nodes.mp hc
  refine one_lt_card.mpr ⟨_,u.below_mem_children (u.left_mem_joinNode i j),
    _,u.below_mem_children (u.right_mem_joinNode i j),?_⟩
  rw [u.height_joinNode]
  exact fun h => (lt_irrefl _) ((u.below_eq_iff (u.pos hn) i j).mp h)


theorem children_three {C : Finset L} (hc : C ∈ u.nodes)
    {i j k : L} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C)
    (hij : u.d i j = u.height C) (hik : u.d i k = u.height C)
    (hjk : u.d j k = u.height C) : 3 ≤ (u.children C).card := by
  let f := u.below (u.height C)
  have hf {a b : L} (he : u.d a b = u.height C) : f a ≠ f b :=
    fun eq => (lt_irrefl _) (he.symm.trans_lt ((u.below_eq_iff (u.height_pos hc) a b).mp eq))
  have hsub : ({f i,f j,f k} : Finset (Finset L)) ⊆ u.children C := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact u.below_mem_children hi
    rcases mem_insert.mp hd with rfl | hd
    · exact u.below_mem_children hj
    rw [mem_singleton.mp hd]
    exact u.below_mem_children hk
  have hn : ({f i,f j,f k} : Finset (Finset L)).card = 3 := by
    simp [hf hij,hf hik,hf hjk]
  exact hn.symm.trans_le (card_le_card hsub)

end GP.Ultra
