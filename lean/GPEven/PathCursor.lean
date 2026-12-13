import GPEven.EqualityBipartite

/-! # Lemma 37. One oriented fork on the path

The position is measured by the number of labels on the incoming side.
The center's marked side consists of its chosen fixed leaf alone. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {r : Trial L} {m : ForkMap u v x r} {i j k : ℕ}

theorem ForkMap.fixed_mark (m : ForkMap u v x r) (hi : Hub u x r i) :
    m.fixed i ∈ r.K := by
  have hf := m.data _ hi
  exact m.split.mark_of_label (m.split.tree.neighbor_mem hf.member) hf.leaf

theorem ForkMap.singleton (m : ForkMap u v x r) (hi : Hub u x r i)
    (he : Adj r.E i j) (hj : j ∈ r.K) : remote r i j = {m.tag i j} := by
  have hm := (m.data i hi).claim (mem_neighbors.mpr he)
  obtain ⟨a,_,ha⟩ := m.split.label hj
  rw [m.split.remote_leaf hj he,ha,mem_singleton] at hm
  rw [m.split.remote_leaf hj he,ha,hm]

structure Cursor (m : ForkMap u v x r) where
  mid : ℕ
  prev : ℕ
  next : ℕ
  hub : Hub u x r mid
  comes : Adj r.E mid prev
  goes : Adj r.E mid next
  left : prev ≠ m.fixed mid
  right : next ≠ m.fixed mid
  diff : prev ≠ next

namespace Cursor

theorem enter (m : ForkMap u v x r) (hi : Hub u x r i)
    (he : Adj r.E i j) (hj : j ≠ m.fixed i) :
    ∃ c : Cursor m, c.mid = i ∧ c.prev = j := by
  have hsize : ({j,m.fixed i} : Finset ℕ).card < (neighbors r.E i).card := by
    rw [card_pair hj,m.split.hub_degree hi]
    decide
  obtain ⟨k,hk,hn⟩ := exists_mem_not_mem_of_card_lt_card hsize
  rw [mem_insert,mem_singleton,not_or] at hn
  exact ⟨⟨i,j,k,hi,he,mem_neighbors.mp hk,hj,hn.2,Ne.symm hn.1⟩,rfl,rfl⟩

theorem inhabited (m : ForkMap u v x r) : Nonempty (Cursor m) := by
  obtain ⟨i,hi⟩ := m.split.hub_exists
  obtain ⟨j,hj,hne⟩ := m.split.other (m.split.internal hi.1 hi.2) (m.fixed i)
  obtain ⟨c,_⟩ := enter m hi (mem_neighbors.mp hj) hne
  exact ⟨c⟩


variable (c : Cursor m)

def flip : Cursor m :=
  ⟨c.mid,c.next,c.prev,c.hub,c.goes,c.comes,c.right,c.left,c.diff.symm⟩

def lo : L := m.tag c.mid c.prev
def here : L := m.tag c.mid (m.fixed c.mid)
def hi : L := m.tag c.mid c.next

def near : Finset L := remote r c.mid c.prev
def far : Finset L := remote r c.mid c.next
def rank : ℕ := c.near.card

theorem data : TaggedFork u x (neighbors r.E c.mid) r.z (remote r c.mid)
    (m.fixed c.mid) (m.tag c.mid) := m.data _ c.hub

theorem prev_mem : c.prev ∈ neighbors r.E c.mid := mem_neighbors.mpr c.comes
theorem next_mem : c.next ∈ neighbors r.E c.mid := mem_neighbors.mpr c.goes
theorem side_mem : m.fixed c.mid ∈ neighbors r.E c.mid := c.data.member

theorem node : c.mid ∈ r.I := m.split.internal c.hub.1 c.hub.2
theorem side_mark : m.fixed c.mid ∈ r.K := m.fixed_mark c.hub

theorem near_mem : c.lo ∈ c.near := c.data.claim c.prev_mem
theorem far_mem : c.hi ∈ c.far := c.data.claim c.next_mem

theorem side_singleton : remote r c.mid (m.fixed c.mid) = {c.here} :=
  m.singleton c.hub (mem_neighbors.mp c.side_mem) c.side_mark

theorem side_eq : r.z (m.fixed c.mid) = x c.here := c.data.leaf

theorem tag_mark (hj : j ∈ neighbors r.E c.mid) (hk : j ∈ r.K) :
    r.z j = x (m.tag c.mid j) := by
  rcases c.data.port _ hj with he|he
  · exact he
  obtain ⟨a,ha,_⟩ := m.split.label hk
  exact False.elim (he.openPt a ha)

theorem prev_open (h : c.prev ∉ r.K) : ∀ a, r.z c.prev ≠ x a :=
  m.split.unlabeled (mem_sdiff.mpr ⟨m.split.tree.neighbor_mem c.prev_mem,h⟩)

theorem next_open (h : c.next ∉ r.K) : ∀ a, r.z c.next ≠ x a :=
  m.split.unlabeled (mem_sdiff.mpr ⟨m.split.tree.neighbor_mem c.next_mem,h⟩)


theorem neighbors_eq :
    neighbors r.E c.mid = {c.prev,m.fixed c.mid,c.next} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset c.prev_mem (insert_subset c.side_mem (singleton_subset_iff.mpr c.next_mem))
  rw [m.split.hub_degree c.hub,card_insert_of_not_mem (by simp [c.left,c.diff]),
    card_pair c.right.symm]

theorem sum_neighbors (g : ℕ → ℝ) :
    ∑ i ∈ neighbors r.E c.mid, g i = g c.prev + g (m.fixed c.mid) + g c.next := by
  rw [c.neighbors_eq,sum_insert (by simp [c.left,c.diff]),
    sum_insert (by simpa using c.right.symm),sum_singleton,add_assoc]

theorem cover : c.near ∪ {c.here} ∪ c.far = univ := by
  have hc := m.split.int_cover c.node
  rw [c.neighbors_eq,biUnion_insert,biUnion_insert,singleton_biUnion,c.side_singleton] at hc
  rw [union_assoc]
  exact hc

theorem disj : Disjoint c.near c.far :=
  m.split.apart c.mid c.prev_mem c.next_mem c.diff

theorem not_near : c.here ∉ c.near :=
  mt (c.data.owns _ c.prev_mem _ c.side_mem).mp c.left.symm

theorem not_far : c.here ∉ c.far :=
  mt (c.data.owns _ c.next_mem _ c.side_mem).mp c.right.symm

theorem far_compl : c.farᶜ = insert c.here c.near := by
  ext a
  rw [mem_compl,mem_insert]
  constructor
  · intro ha
    have he : a ∈ c.near ∪ {c.here} ∪ c.far := c.cover.symm ▸ mem_univ _
    have hm := (mem_union.mp he).resolve_right ha
    rw [mem_union,mem_singleton] at hm
    exact hm.symm
  rintro (rfl|ha)
  · exact c.not_far
  exact disjoint_left.mp c.disj ha

theorem mem_far (a : L) : a ∈ c.far ↔ a ≠ c.here ∧ a ∉ c.near := by
  rw [← not_iff_not,← mem_compl,c.far_compl,mem_insert]
  tauto

theorem rank_pos : 0 < c.rank := card_pos.mpr ⟨_,c.near_mem⟩

theorem far_pos : 0 < c.far.card := card_pos.mpr ⟨_,c.far_mem⟩

theorem count : c.rank + c.far.card + 1 = Fintype.card L := by
  have he := card_add_card_compl c.far
  rw [c.far_compl,card_insert_of_not_mem c.not_near] at he
  unfold rank
  omega

theorem rank_bound : c.rank + 2 ≤ Fintype.card L := by
  have := c.far_pos
  have := c.count
  omega

theorem near_eq (h : c.prev ∈ r.K) : c.near = {c.lo} :=
  m.singleton c.hub c.comes h

theorem far_eq (h : c.next ∈ r.K) : c.far = {c.hi} :=
  m.singleton c.hub c.goes h

theorem near_cut (hl : 1 < u.d c.lo c.here) : Separates u c.near c.lo c.here :=
  c.data.cuts _ c.prev_mem hl

theorem far_cut (hl : 1 < u.d c.hi c.here) : Separates u c.far c.hi c.here :=
  c.data.cuts _ c.next_mem hl

theorem tight :
    dist (x c.lo) (x c.here) = u.d c.lo c.here ∧
    dist (x c.lo) (x c.hi) = u.d c.lo c.hi ∧
    dist (x c.here) (x c.hi) = u.d c.here c.hi :=
  ⟨c.data.tight _ c.prev_mem _ c.side_mem,c.data.tight _ c.prev_mem _ c.next_mem,
    c.data.tight _ c.side_mem _ c.next_mem⟩

end Cursor
end GP.Even
