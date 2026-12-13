import GPEven.PathPositions

/-! # Every actual trivalent vertex is visited once -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {r : Trial L} {m : ForkMap u v x r} {N : ℕ} {s : ℕ → Cursor m} {i j : ℕ}

namespace Traversal
variable (t : Traversal m N s)
include t

theorem neighbor_leaf (hj : j ≤ N) :
    ∃ k, k+2 ≤ N ∧ ∃ a ∈ r.K, Adj r.E (s k).mid a ∧ r.z a = x (positions N s j) := by
  have hn := t.lower
  by_cases hz : j = 0
  · subst j
    exact ⟨0,by omega,_,t.first,(s 0).comes,t.mark_zero⟩
  by_cases hl : j = N
  · subst j
    exact ⟨N-2,by omega,_,t.last,(s (N-2)).goes,t.mark_last⟩
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  exact ⟨k,by omega,_,(s k).side_mark,mem_neighbors.mp (s k).side_mem,
    (s k).side_eq.trans (congrArg x (pos_here (by omega) s).symm)⟩

theorem hits (hi : Hub u x r i) : ∃ k, k+2 ≤ N ∧ (s k).mid = i := by
  have h := m.data i hi
  obtain ⟨j,hj,he⟩ := t.onto (m.tag i (m.fixed i))
  obtain ⟨k,hk,a,ha,he',hz⟩ := t.neighbor_leaf hj
  have hm := m.fixed_mark hi
  have heq := m.split.inj (m.split.orig.sub ha) (m.split.orig.sub hm)
    (hz.trans ((congrArg x he).trans h.leaf.symm))
  subst a
  exact ⟨k,hk,m.split.only_eq hm he'.symm (mem_neighbors.mp h.member).symm⟩

theorem once (hi : i+2 ≤ N) (hj : j+2 ≤ N) (he : (s i).mid = (s j).mid) :
    i = j := by
  have hp : positions N s (i+1) = positions N s (j+1) := by
    rw [pos_here hi,pos_here hj,Cursor.here,Cursor.here,he]
  exact Nat.succ.inj (t.order.inj (by omega) (by omega) hp)

theorem sum (f : ℕ → ℝ) :
    ∑ k ∈ range (N-1), f (s k).mid = ∑ i ∈ hubs u x r, f i := by
  refine sum_bij (fun k _ => (s k).mid) (fun k _ => mem_hubs.mpr (s k).hub) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    rw [mem_range] at hi hj
    exact t.once (by omega) (by omega) he
  intro i hi
  obtain ⟨k,hk,he⟩ := t.hits (mem_hubs.mp hi)
  exact ⟨k,mem_range.mpr (by omega),he⟩

theorem arms :
    (∑ k ∈ range (N-1), (dist (r.z (s k).mid) (r.z (s k).prev) +
        dist (r.z (s k).mid) (r.z (m.fixed (s k).mid)) +
        dist (r.z (s k).mid) (r.z (s k).next))) = r.T := by
  have he := t.sum (fun i => ∑ j ∈ neighbors r.E i, dist (r.z i) (r.z j))
  refine Eq.trans ?_ (he.trans m.split.hub_total)
  exact sum_congr rfl (fun k _ => ((s k).sum_neighbors (fun i =>
    dist (r.z (s k).mid) (r.z i))).symm)

end Traversal
end GP.Even
