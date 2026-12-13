import GPEven.PathLength

/-! # Recovering the geometric set of a shortest network

No vertex is lost in passing to the path notation. Conversely each of
the principal segments is either an end rod or exactly the union of the
two subrods at one open-edge contact. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {r : Trial L} {m : ForkMap u v x r} {N : ℕ} {s : ℕ → Cursor m} {i j : ℕ}

namespace Traversal
variable (t : Traversal m N s)
include t

theorem main_subset (hi : i < N) : segment ℝ (bends N s i) (bends N s (i+1)) ⊆ trace r := by
  have hn := t.lower
  by_cases h0 : i = 0
  · subst i
    rw [t.first_coord,bends_mid (by omega)]
    exact plot_adj (s 0).comes.symm
  by_cases hl : i+1 = N
  · rw [hl,show i=N-1 by omega,t.penultimate,t.last_coord]
    exact plot_adj (s (N-2)).goes
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  have he := t.step k (by omega)
  rw [bends_mid (by omega),bends_mid (by omega),← split_segment he.straight.2]
  exact Set.union_subset (plot_adj (s k).goes) (plot_adj he.into)

theorem chain_subset : Zig.chain N (x ∘ positions N s) (bends N s) ⊆ trace r := by
  rintro p (⟨i,hi,hp⟩|⟨i,hi,hp⟩)
  · exact t.main_subset hi hp
  rw [Function.comp_apply] at hp
  by_cases h0 : i = 0
  · subst i
    rw [bends_zero,segment_same,Set.mem_singleton_iff] at hp
    rw [hp,← t.mark_zero]
    exact plot_point (m.split.orig.sub t.first)
  by_cases hl : i = N
  · subst i
    rw [bends_last,segment_same,Set.mem_singleton_iff] at hp
    rw [hp,← t.mark_last]
    exact plot_point (m.split.orig.sub t.last)
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  have hk : k+2 ≤ N := by omega
  rw [bends_mid hk,pos_here hk,← (s k).side_eq] at hp
  exact plot_adj (mem_neighbors.mp (s k).side_mem) hp

theorem left_segment (hi : i+2 ≤ N) :
    segment ℝ (r.z (s i).mid) (r.z (s i).prev) ⊆
      segment ℝ (bends N s i) (bends N s (i+1)) := by
  rw [bends_mid hi,segment_symm ℝ (r.z (s i).mid)]
  cases i with
  | zero => rw [t.first_coord]
  | succ k =>
    have he := t.step k (by omega)
    rw [bends_mid (by omega),← he.shared]
    exact (convex_segment _ _).segment_subset he.straight.2 (right_mem_segment _ _ _)

theorem right_segment (hi : i+2 ≤ N) :
    segment ℝ (r.z (s i).mid) (r.z (s i).next) ⊆
      segment ℝ (bends N s (i+1)) (bends N s (i+2)) := by
  rw [bends_mid hi]
  rcases hi.eq_or_lt with hl|hl
  · rw [hl,t.last_coord,show N-2=i by omega]
  have he := t.step i (by omega)
  rw [show i+2=i+1+1 from rfl,bends_mid (by omega)]
  exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) he.straight.2

theorem arm_subset (hi : i+2 ≤ N) (hj : j ∈ neighbors r.E (s i).mid) :
    segment ℝ (r.z (s i).mid) (r.z j) ⊆ Zig.chain N (x ∘ positions N s) (bends N s) := by
  rw [(s i).neighbors_eq,mem_insert,mem_insert,mem_singleton] at hj
  intro p hp
  rcases hj with rfl|rfl|rfl
  · exact Or.inl ⟨i,by omega,t.left_segment hi hp⟩
  · right
    refine ⟨i+1,by omega,?_⟩
    rw [Function.comp_apply,pos_here hi,bends_mid hi,← (s i).side_eq]
    exact hp
  exact Or.inl ⟨i+1,by omega,t.right_segment hi hp⟩

theorem edge_subset (he : Adj r.E i j) :
    segment ℝ (r.z i) (r.z j) ⊆ Zig.chain N (x ∘ positions N s) (bends N s) := by
  rcases m.split.edge_types he with ⟨hh,_⟩|⟨hh,_⟩
  · obtain ⟨k,hk,rfl⟩ := t.hits hh
    exact t.arm_subset hk (mem_neighbors.mpr he)
  obtain ⟨k,hk,rfl⟩ := t.hits hh
  rw [segment_symm]
  exact t.arm_subset hk (mem_neighbors.mpr he.symm)

theorem image : Zig.chain N (x ∘ positions N s) (bends N s) = trace r := by
  apply Set.Subset.antisymm t.chain_subset
  intro p hp
  rcases mem_plot.mp hp with ⟨i,hi,rfl⟩|⟨e,he,hm⟩
  · obtain ⟨j,hj⟩ := m.split.neighbor hi
    exact t.edge_subset (mem_neighbors.mp hj) (left_mem_segment _ _ _)
  exact t.edge_subset (show Adj r.E e.1 e.2 from Or.inl he) hm

end Traversal
end GP.Even
