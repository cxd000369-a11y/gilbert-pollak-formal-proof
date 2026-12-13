import GPEven.TierCount

/-! The children used in the price problem are exactly the immediate
subclusters, and every internal node first occurs at its diameter. -/

noncomputable section
namespace GP.Ultra
open Finset

variable {L : Type} [Fintype L] (u : Ultra L)

/-- A leaf or internal cluster. -/
def Cluster (C : Finset L) : Prop := ∃ i j, u.joinNode i j = C

theorem joinNode_self (i : L) : u.joinNode i i = {i} := by
  ext k
  rw [u.mem_joinNode,u.self,mem_singleton,eq_comm,← u.d_eq_zero_iff]
  exact ⟨fun h => le_antisymm h (u.nonneg i k),fun h => h.le⟩

theorem height_singleton (i : L) : u.height {i} = 0 := by
  rw [← u.joinNode_self i,u.height_joinNode,u.self]

theorem cluster_born {C : Finset L} (hc : u.Cluster C) {i : L} (hi : i ∈ C) :
    u.cls (u.height C) i = C := by
  obtain ⟨a,b,rfl⟩ := hc
  rw [u.height_joinNode]
  exact (u.cls_eq_of_le (u.mem_joinNode.mp hi)).symm

theorem cluster_least {C : Finset L} (hc : u.Cluster C) {i j : L} (hi : i ∈ C)
    (hj : j ∈ C) : u.joinNode i j ⊆ C := by
  have h := u.cls_subset (u.d_le_height hi hj) i
  rwa [u.cluster_born hc hi] at h

theorem cluster_nested {C D : Finset L} (hc : u.Cluster C) (hd : u.Cluster D)
    {i : L} (hi : i ∈ C) (hj : i ∈ D) (hle : u.height C ≤ u.height D) : C ⊆ D := by
  have h := u.cls_subset hle i
  rwa [u.cluster_born hc hi,u.cluster_born hd hj] at h

theorem cluster_nonempty {C : Finset L} (hc : u.Cluster C) : C.Nonempty := by
  obtain ⟨i,j,rfl⟩ := hc
  exact ⟨i,u.left_mem_joinNode i j⟩

theorem cluster_height_lt {C D : Finset L} (hc : u.Cluster C) (hd : u.Cluster D)
    (hs : C ⊂ D) : u.height C < u.height D := by
  obtain ⟨i,hi⟩ := u.cluster_nonempty hc
  exact lt_of_not_ge fun he => hs.2 (u.cluster_nested hd hc (hs.1 hi) hi he)

theorem closed_cluster {t : ℝ} (ht : 0 ≤ t) (i : L) :
    u.Cluster (u.cls t i) ∧ u.height (u.cls t i) ≤ t := by
  let D := u.cls t i
  let A := D.image (u.d i)
  have ha : A.Nonempty := (show D.Nonempty from ⟨i,u.self_mem_cls ht i⟩).image _
  obtain ⟨j,hj,he⟩ := mem_image.mp (max'_mem A ha)
  have hs : u.joinNode i j = D := by
    refine Subset.antisymm (u.cls_subset (u.mem_cls.mp hj) _) ?_
    intro k hk
    exact u.mem_joinNode.mpr ((le_max' A _ (mem_image_of_mem _ hk)).trans_eq he.symm)
  refine ⟨⟨i,j,hs⟩,?_⟩
  change u.height D ≤ t
  rw [← hs,u.height_joinNode]
  exact u.mem_cls.mp hj

theorem open_cluster {t : ℝ} (ht : 0 < t) (i : L) :
    u.Cluster (u.below t i) ∧ u.height (u.below t i) < t := by
  let D := u.below t i
  let A := D.image (u.d i)
  have ha : A.Nonempty := (show D.Nonempty from ⟨i,u.self_mem_below ht i⟩).image _
  obtain ⟨j,hj,he⟩ := mem_image.mp (max'_mem A ha)
  have hs : u.joinNode i j = D := by
    refine Subset.antisymm (fun _ hk => u.mem_below.mpr
      ((u.mem_joinNode.mp hk).trans_lt (u.mem_below.mp hj))) ?_
    intro k hk
    exact u.mem_joinNode.mpr ((le_max' A _ (mem_image_of_mem _ hk)).trans_eq he.symm)
  refine ⟨⟨i,j,hs⟩,?_⟩
  change u.height D < t
  rw [← hs,u.height_joinNode]
  exact u.mem_below.mp hj

variable [DecidableEq L]

theorem node_cluster {C : Finset L} (hc : C ∈ u.nodes) : u.Cluster C := by
  obtain ⟨i,j,_,he⟩ := u.mem_nodes.mp hc
  exact ⟨i,j,he⟩

theorem cluster_iff {C : Finset L} :
    u.Cluster C ↔ C ∈ u.nodes ∨ ∃ i, C = {i} := by
  constructor
  · rintro ⟨i,j,rfl⟩
    by_cases h : i = j
    · exact Or.inr ⟨i,by rw [← h,u.joinNode_self]⟩
    exact Or.inl (u.joinNode_mem h)
  rintro (h | ⟨i,rfl⟩)
  · exact u.node_cluster h
  exact ⟨i,i,u.joinNode_self i⟩

theorem node_first_height {C : Finset L} (hc : C ∈ u.nodes) :
    IsLeast {t : ℝ | 0 ≤ t ∧ C ∈ u.classes t} (u.height C) := by
  obtain ⟨i,hi⟩ := u.node_nonempty hc
  refine ⟨⟨u.height_nonneg C,mem_image.mpr ⟨i,mem_univ i,u.cls_node hc hi⟩⟩,?_⟩
  rintro t ⟨ht,hm⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hm
  exact (u.closed_cluster ht j).2

theorem child_iff_maximal {C D : Finset L} (hc : C ∈ u.nodes) :
    D ∈ u.children C ↔ u.Cluster D ∧ D ⊂ C ∧
      ∀ E, u.Cluster E → D ⊆ E → E ⊂ C → E = D := by
  have ht := u.height_pos hc
  constructor
  · intro hd
    have hs := u.child_subset hc hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨hk,hl⟩ := u.open_cluster ht i
    refine ⟨hk,⟨hs,fun h => hl.ne (congrArg u.height (Subset.antisymm hs h))⟩,?_⟩
    intro E he hde hec
    refine Subset.antisymm ?_ hde
    intro j hj
    exact u.mem_below.mpr ((u.d_le_height (hde (u.self_mem_below ht i)) hj).trans_lt
      (u.cluster_height_lt he (u.node_cluster hc) hec))
  rintro ⟨hd,hs,hm⟩
  obtain ⟨i,hi⟩ := u.cluster_nonempty hd
  have hb := u.below_mem_children (hs.1 hi)
  obtain ⟨hk,hl⟩ := u.open_cluster ht i
  have hsub := u.child_subset hc hb
  have he := hm _ hk (fun _ hj => u.mem_below.mpr
    ((u.d_le_height hi hj).trans_lt (u.cluster_height_lt hd (u.node_cluster hc) hs)))
    ⟨hsub,fun h => hl.ne (congrArg u.height (Subset.antisymm hsub h))⟩
  exact he ▸ hb

end GP.Ultra
