import GPEven.RigidHub
import GPEven.AssembleDef
import GPEven.SubdivideMarked
import GPEven.Junction

/-! # Original optimal tree, split at contacts with the support graph

A split at an unmarked degree-two node changes neither the length nor
the geometric set. The angle and balance conditions at a junction follow
from the same minimality over all finite competing networks. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
  {r : Trial L} {i j k : ℕ} {a : L}

structure SplitTree (u v : Ultra L) (x : L → Plane) (r : Trial L) : Prop where
  many : 4 ≤ Fintype.card L
  orig : Original u x r
  optimum : r.T = S (univ.image x)
  tree : GTree r.V r.E
  inj : Set.InjOn r.z (↑r.V : Set ℕ)
  degree : ∀ i ∈ r.I, ¬ OnGraph u univ x (r.z i) → (neighbors r.E i).card = 3
  estimates : FaceEstimates u v univ
  assembly : Assembled u v x r

namespace SplitTree
variable (h : SplitTree u v x r)
include h

theorem short : Short r.K r.z r.T := h.orig.short h.optimum

theorem size : 2 ≤ r.V.card := by
  have h₀ := h.orig.card
  have h₁ := card_le_card h.orig.sub
  have h₂ := h.many
  unfold Trial.k at h₀
  omega

theorem neighbor (hi : i ∈ r.V) : (neighbors r.E i).Nonempty :=
  card_pos.mp (h.tree.degree_pos h.size hi)

theorem other (hi : i ∈ r.I) (a : ℕ) : ∃ j ∈ neighbors r.E i, j ≠ a :=
  exists_mem_ne (h.orig.no_leaf h.optimum h.tree h.inj i hi) a

theorem label (hi : i ∈ r.K) : ∃ a, r.z i = x a ∧ r.B i = {a} := by
  obtain ⟨b,hb,hc⟩ := h.orig.singleton i hi
  exact ⟨b,by rw [h.orig.placed i hi,hb,Pin.vertex_pt,h.orig.placement],hc⟩

theorem mark_of_label (hi : i ∈ r.V) (he : r.z i = x a) : i ∈ r.K := by
  obtain ⟨j,hj,_,_,hz⟩ := h.orig.mark a
  have eq := h.inj hi (h.orig.sub hj) (he.trans hz.symm)
  exact eq.symm ▸ hj

theorem onGraph (hi : i ∈ r.K) : OnGraph u univ x (r.z i) := h.orig.graph_mark hi

theorem unlabeled (hi : i ∈ r.I) (a : L) : r.z i ≠ x a :=
  fun he => (mem_sdiff.mp hi).2 (h.mark_of_label (mem_sdiff.mp hi).1 he)

theorem internal (hi : i ∈ r.V) (ho : ¬ OnGraph u univ x (r.z i)) : i ∈ r.I :=
  mem_sdiff.mpr ⟨hi,mt (h.onGraph) ho⟩

theorem balance (hi : i ∈ r.V) (ho : ¬ OnGraph u univ x (r.z i)) :
    ∑ j ∈ neighbors r.E i, (dist (r.z i) (r.z j))⁻¹ • (r.z j - r.z i) = (0 : Plane) :=
  (h.short.star h.tree h.orig.sub h.inj i hi (h.degree i (h.internal hi ho) ho).ge).2.1

theorem straight (hi : i ∈ r.I) (he : neighbors r.E i = {j,k}) (hne : j ≠ k) :
    dist (r.z j) (r.z i) + dist (r.z i) (r.z k) = dist (r.z j) (r.z k) ∧
    r.z i ∈ segment ℝ (r.z j) (r.z k) := by
  have hv := h.tree
  have hj : j ∈ neighbors r.E i := by simp [he]
  have hk : k ∈ neighbors r.E i := by simp [he]
  have hji := ne_of_mem_of_not_mem hj (hv.not_mem_neighbors i)
  have hki := ne_of_mem_of_not_mem hk (hv.not_mem_neighbors i)
  let y := Function.update r.z i (r.z j)
  have hy (b : ℕ) (hb : b ≠ i) : y b = r.z b := Function.update_of_ne hb _ _
  have hyi : y i = r.z j := Function.update_self _ _ _
  have hmin : total r.E r.z ≤ total r.E y := h.short _ _ y h.orig.sub hv.rodEnds
    h.orig.link (fun b hb => hy b (ne_of_mem_of_not_mem hb (mem_sdiff.mp hi).2))
  have hr := fixed_rest hv i
  have hr' : total (rest r.E i) y = total (rest r.E i) r.z := sum_congr rfl fun e hh =>
    congrArg₂ dist (hy _ (mem_erase.mp (hr _ hh).1).1) (hy _ (mem_erase.mp (hr _ hh).2).1)
  rw [hv.star i,hv.star i y,hr'] at hmin
  have hl := (add_le_add_iff_right _).mp hmin
  rw [he,sum_insert (by simpa using hne),sum_insert (by simpa using hne),sum_singleton,
    sum_singleton,hyi,hy _ hji,hy _ hki,dist_self,zero_add,dist_comm (r.z i) (r.z j)] at hl
  have hd := le_antisymm hl (dist_triangle _ _ _)
  have hz : r.z j ≠ r.z k := mt (h.inj (hv.neighbor_mem hj) (hv.neighbor_mem hk)) hne
  exact ⟨hd,segment_of_triangle_eq hz hd⟩


theorem reverse (he : Adj r.E i j) : remote r j i = (remote r i j)ᶜ := by
  rw [remote_compl h.orig.toValid h.tree he,compl_eq_univ_sdiff]

theorem apart (i : ℕ) {j k : ℕ} (hj : j ∈ neighbors r.E i) (hk : k ∈ neighbors r.E i)
    (hne : j ≠ k) : Disjoint (remote r i j) (remote r i k) :=
  remote_disjoint h.orig.toValid h.tree i hj hk hne

theorem incoming (he : Adj r.E i j) :
    Incoming u v univ x (r.z i) (r.z j) (remote r j i)ᶜ := by
  rw [← h.reverse he.symm]
  exact h.assembly.incoming he

theorem int_cover (hi : i ∈ r.I) : (neighbors r.E i).biUnion (remote r i) = univ := by
  obtain ⟨hv,hk⟩ := mem_sdiff.mp hi
  rw [remote_biUnion h.orig.toValid h.tree hv,erase_eq_of_not_mem hk,h.orig.cover]

theorem int_group (hi : i ∈ r.I) (a : L) : ∃ j ∈ neighbors r.E i, a ∈ remote r i j :=
  mem_biUnion.mp ((h.int_cover hi).symm ▸ mem_univ a)

theorem leaf_cover (hi : i ∈ r.K) :
    (neighbors r.E i).biUnion (remote r i) = (r.B i)ᶜ := by
  have he := h.orig.toValid.complement (singleton_subset_iff.mpr hi)
  rw [sdiff_singleton_eq_erase,singleton_biUnion] at he
  rw [remote_biUnion h.orig.toValid h.tree (h.orig.sub hi),he,compl_eq_univ_sdiff]

theorem leaf (hi : i ∈ r.K) : (neighbors r.E i).card = 1 := by
  obtain ⟨a,hz,hg⟩ := h.label hi
  apply le_antisymm _ (card_pos.mpr (h.neighbor (h.orig.sub hi)))
  refine terminal_valence_le_one h.estimates (x:=x) (T:=r.z) (R:=remote r i)
    (a:=a) ?_ (fun _ hj _ hk => h.apart i hj hk) ?_ (h.assembly.terminal h.orig hi hz)
  · intro j hj
    rw [← hz]
    exact h.incoming (mem_neighbors.mp hj).symm
  rw [h.leaf_cover hi,hg,compl_eq_univ_sdiff,sdiff_union_of_subset (subset_univ _)]

theorem only (hi : i ∈ r.K) (he : Adj r.E i j) : neighbors r.E i = {j} := by
  obtain ⟨k,hk⟩ := card_eq_one.mp (h.leaf hi)
  have hj := mem_neighbors.mpr he
  rw [hk,mem_singleton] at hj
  rwa [hj]

theorem only_eq (hi : i ∈ r.K) (hj : Adj r.E i j) (hk : Adj r.E i k) : j = k := by
  have hh := mem_neighbors.mpr hj
  rwa [h.only hi hk,mem_singleton] at hh

theorem remote_leaf (hj : j ∈ r.K) (he : Adj r.E i j) : remote r i j = r.B j := by
  have hc := h.leaf_cover hj
  rw [h.only hj he.symm,singleton_biUnion] at hc
  rw [h.reverse he.symm,hc,compl_compl]

theorem open_degree (hi : i ∈ r.I) (ho : OnGraph u univ x (r.z i)) :
    (neighbors r.E i).card = 2 :=
  open_valence h.estimates h.orig.fullSpaced ho (h.unlabeled hi)
    (T:=r.z) (R:=remote r i) (fun _ hj => h.incoming (mem_neighbors.mp hj).symm)
    (fun _ hj _ hk => h.apart i hj hk) (h.orig.no_leaf h.optimum h.tree h.inj i hi)

theorem open_pair (hi : i ∈ r.I) (ho : OnGraph u univ x (r.z i))
    (hj : Adj r.E i j) (hk : Adj r.E i k) (hne : j ≠ k) : neighbors r.E i = {j,k} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_neighbors.mpr hj) (singleton_subset_iff.mpr (mem_neighbors.mpr hk))
  rw [h.open_degree hi ho,card_pair hne]

theorem across (hi : i ∈ r.I) (ho : OnGraph u univ x (r.z i))
    (hj : Adj r.E i j) (hk : Adj r.E i k) (hne : j ≠ k) :
    remote r j i = remote r i k := by
  have hc := h.int_cover hi
  rw [h.open_pair hi ho hj hk hne,biUnion_insert,singleton_biUnion] at hc
  have hd := h.apart i (mem_neighbors.mpr hj) (mem_neighbors.mpr hk) hne
  rw [h.reverse hj]
  ext a
  rw [mem_compl]
  constructor
  · intro ha
    have he : a ∈ remote r i j ∪ remote r i k := hc.symm ▸ mem_univ _
    exact (mem_union.mp he).resolve_left ha
  exact fun ha => disjoint_right.mp hd ha

theorem opposite (he : Adj r.E i j) (ho : OnGraph u univ x (r.z j))
    (hn : ∀ a, r.z j ≠ x a) : Approach u x (r.z j) (remote r i j)ᶜ := by
  have hj : j ∈ r.I := mem_sdiff.mpr ⟨(he.ends h.tree.ends).2,by
    intro hk
    obtain ⟨a,ha,_⟩ := h.label hk
    exact hn a ha⟩
  obtain ⟨k,hk,hne⟩ := h.other hj i
  have ha := mem_neighbors.mp hk
  rw [h.across hj ho he.symm ha hne.symm]
  exact (h.incoming ha.symm).approach h.estimates

end SplitTree
end GP.Even
