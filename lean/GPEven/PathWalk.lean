import GPEven.PathCursor

/-! # Traverse the forks, keeping the two sides of each cut

The set of labels on the incoming side grows by exactly one at each
transition. Thus an orientation minimizing the incoming cardinality
starts at a terminal, and continuation must reach the opposite end. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {r : Trial L} {m : ForkMap u v x r}

namespace Cursor

structure Follows (c d : Cursor m) : Prop where
  shared : c.next = d.prev
  cut : c.next ∉ r.K
  different : c.mid ≠ d.mid

variable {c d : Cursor m}

namespace Follows
variable (h : Follows c d)
include h

theorem into : Adj r.E c.next d.mid := h.shared.symm ▸ d.comes.symm
theorem internal : c.next ∈ r.I :=
  mem_sdiff.mpr ⟨m.split.tree.neighbor_mem c.next_mem,h.cut⟩


theorem far_near : d.near = c.farᶜ := by
  have he := m.split.across h.internal (m.split.graph_of_hub c.hub c.goes) c.goes.symm h.into h.different
  rw [near,← h.shared,m.split.reverse h.into,far,he]

theorem extend : d.near = insert c.here c.near := h.far_near.trans c.far_compl

theorem rank_succ : d.rank = c.rank + 1 := by
  rw [rank,rank,h.extend,card_insert_of_not_mem c.not_near]

theorem labels : c.hi = d.here ∧ c.here = d.lo := by
  have hd : Disjoint c.far d.near := by
    rw [h.far_near]
    exact disjoint_left.mpr fun _ ha hb => (mem_compl.mp hb) ha
  exact c.data.joins d.data c.next_mem d.prev_mem (congrArg r.z h.shared)
    (c.next_open h.cut) hd

theorem straight :
    dist (r.z c.mid) (r.z c.next) + dist (r.z d.prev) (r.z d.mid) =
      dist (r.z c.mid) (r.z d.mid) ∧
    r.z c.next ∈ segment ℝ (r.z c.mid) (r.z d.mid) := by
  rw [← h.shared]
  exact m.split.straight h.internal
    (m.split.open_pair h.internal (m.split.graph_of_hub c.hub c.goes) c.goes.symm h.into h.different) h.different

end Follows

theorem advance (c : Cursor m) (hn : c.next ∉ r.K) : ∃ d, Follows c d := by
  have hi : c.next ∈ r.I :=
    mem_sdiff.mpr ⟨m.split.tree.neighbor_mem c.next_mem,hn⟩
  obtain ⟨j,hj,hne⟩ := m.split.other hi c.mid
  have he := (mem_neighbors.mp hj).symm
  have hh := m.split.hub_of_graph (m.split.graph_of_hub c.hub c.goes) he.symm
  have hk := (m.fixed_mark hh)
  obtain ⟨d,hd,hd'⟩ := enter m hh he (fun e => hn (e.symm ▸ hk))
  exact ⟨d,hd'.symm,hn,by rw [hd]; exact hne.symm⟩

theorem last_iff (c : Cursor m) : c.next ∈ r.K ↔ c.rank + 2 = Fintype.card L := by
  constructor
  · intro hn
    have he := c.count
    rw [c.far_eq hn,card_singleton] at he
    omega
  intro he
  by_contra hn
  obtain ⟨d,hd⟩ := c.advance hn
  have := hd.rank_succ
  have := d.rank_bound
  omega

theorem first_exists (m : ForkMap u v x r) : ∃ c : Cursor m, c.prev ∈ r.K := by
  classical
  obtain ⟨c⟩ := inhabited m
  have he : ∃ k, ∃ c : Cursor m, c.rank = k := ⟨c.rank,c,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec he
  refine ⟨a,?_⟩
  by_contra hn
  obtain ⟨b,hb⟩ := a.flip.advance hn
  have hmin := Nat.find_min' he (show ∃ c : Cursor m, c.rank = b.flip.rank from ⟨b.flip,rfl⟩)
  have hstep := hb.rank_succ
  have hca := a.count
  have hcb := b.count
  change Nat.find he ≤ b.far.card at hmin
  change b.rank = a.far.card + 1 at hstep
  omega

end Cursor

/-- Frames are zero-indexed. Frame i is centered at terminal position
i+1 in the final ordering, and owns the labels in positions i,i+1,i+2. -/
structure Traversal (m : ForkMap u v x r) (N : ℕ) (s : ℕ → Cursor m) : Prop where
  size : Fintype.card L = N+1
  first : (s 0).prev ∈ r.K
  rank : ∀ i, i+2 ≤ N → (s i).rank = i+1
  step : ∀ i, i+3 ≤ N → (s i).Follows (s (i+1))


namespace Traversal
variable {N : ℕ} {s : ℕ → Cursor m}

theorem exists_walk (m : ForkMap u v x r) (hN : Fintype.card L = N+1) :
    ∃ s, Traversal m N s := by
  classical
  obtain ⟨a,ha⟩ := Cursor.first_exists m
  have he (c : Cursor m) : ∃ d, c.next ∉ r.K → c.Follows d := by
    by_cases hh : c.next ∈ r.K
    · exact ⟨c,fun hn => False.elim (hn hh)⟩
    obtain ⟨d,hd⟩ := c.advance hh
    exact ⟨d,fun _ => hd⟩
  choose f hf using he
  let s : ℕ → Cursor m := Nat.rec a (fun _ c => f c)
  have hs (i : ℕ) (hi : i+3 ≤ N) (hr : (s i).rank = i+1) :
      (s i).Follows (s (i+1)) := by
    apply hf
    rw [(s i).last_iff]
    omega
  have hr (i : ℕ) (hi : i+2 ≤ N) : (s i).rank = i+1 := by
    induction i with
    | zero =>
      change a.rank = 1
      rw [Cursor.rank,a.near_eq ha,card_singleton]
    | succ i ih =>
      have hh := ih (by omega)
      rw [(hs i (by omega) hh).rank_succ,hh]
  exact ⟨s,hN,ha,hr,fun i hi => hs i hi (hr i (by omega))⟩

variable (t : Traversal m N s)
include t

theorem lower : 3 ≤ N := by
  have := m.split.many
  have := t.size
  omega

theorem last : (s (N-2)).next ∈ r.K := by
  have := t.lower
  rw [(s (N-2)).last_iff,t.rank _ (by omega),t.size]
  omega

theorem near_zero : (s 0).near = {(s 0).lo} := (s 0).near_eq t.first

theorem far_last : (s (N-2)).far = {(s (N-2)).hi} := (s (N-2)).far_eq t.last

theorem index_rank {i j : ℕ} (hi : i+2 ≤ N) (hj : j+2 ≤ N)
    (he : (s i).near = (s j).near) : i = j := by
  have hh : (s i).rank = (s j).rank := congrArg card he
  rw [t.rank _ hi,t.rank _ hj] at hh
  omega

end Traversal
end GP.Even
