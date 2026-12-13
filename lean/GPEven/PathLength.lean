import GPEven.PathHubs

/-! # Recovering the counted length

The end main rods are single rods. Every interior main rod is split at
an unmarked bivalent point. These two subsegments add in length exactly. -/
noncomputable section
namespace GP.Even
open GP135 Finset

private theorem interleave {n : ℕ} (hn : 2 ≤ n) (f l r : ℕ → ℝ)
    (h0 : f 0 = l 0) (hl : f (n-1) = r (n-2))
    (h : ∀ i, i+3 ≤ n → f (i+1) = r i + l (i+1)) :
    ∑ i ∈ range n, f i = ∑ i ∈ range (n-1), (l i + r i) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have hm : ∑ i ∈ range k, f (i+1) = ∑ i ∈ range k, (r i + l (i+1)) :=
    sum_congr rfl (fun i hi => h i (by have := mem_range.mp hi; omega))
  have he : f (k+1) = r k := hl
  change ∑ i ∈ range (k+1+1), f i = ∑ i ∈ range (k+1), (l i + r i)
  rw [sum_range_succ f,sum_range_succ' f,hm,he,h0,sum_add_distrib,sum_add_distrib,
    sum_range_succ' l,sum_range_succ r]
  ring

private theorem trim_ends {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) (hl : f n = 0) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ range (n-1), f (i+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  rw [sum_range_succ f,hl,add_zero,sum_range_succ' f,h0,add_zero,Nat.add_sub_cancel]

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {r : Trial L} {m : ForkMap u v x r} {N : ℕ} {s : ℕ → Cursor m} {i : ℕ}

namespace Traversal
variable (t : Traversal m N s)
include t

theorem first_coord : bends N s 0 = r.z (s 0).prev :=
  (bends_zero N s).trans t.mark_zero.symm

theorem last_coord : bends N s N = r.z (s (N-2)).next :=
  (bends_last N s).trans t.mark_last.symm

theorem penultimate : bends N s (N-1) = r.z (s (N-2)).mid := by
  have hn := t.lower
  rw [show N-1=N-2+1 by omega,bends_mid (by omega)]

theorem main_length :
    ∑ i ∈ range N, dist (bends N s i) (bends N s (i+1)) =
      ∑ k ∈ range (N-1), (dist (r.z (s k).mid) (r.z (s k).prev) +
        dist (r.z (s k).mid) (r.z (s k).next)) := by
  have hn := t.lower
  refine interleave (by omega : 2 ≤ N) (fun i => dist (bends N s i) (bends N s (i+1)))
    (fun k => dist (r.z (s k).mid) (r.z (s k).prev))
    (fun k => dist (r.z (s k).mid) (r.z (s k).next)) ?_ ?_ ?_
  all_goals dsimp only
  · rw [t.first_coord,bends_mid (by omega),dist_comm]
  · rw [t.penultimate,show N-1+1=N by omega,t.last_coord]
  intro i hi
  rw [bends_mid (by omega),bends_mid (by omega),dist_comm (r.z (s (i+1)).mid)
    (r.z (s (i+1)).prev)]
  exact (t.step i hi).straight.1.symm

theorem side_length :
    ∑ i ∈ range (N+1), dist (bends N s i) ((x ∘ positions N s) i) =
      ∑ k ∈ range (N-1), dist (r.z (s k).mid) (r.z (m.fixed (s k).mid)) := by
  have hn := t.lower
  rw [trim_ends (n:=N) (by omega) _ (by rw [bends_zero,Function.comp_apply,dist_self])
    (by rw [bends_last,Function.comp_apply,dist_self])]
  apply sum_congr rfl
  intro k hk
  have hh : k+2 ≤ N := by have := mem_range.mp hk; omega
  rw [bends_mid hh,Function.comp_apply,pos_here hh,(s k).side_eq]

theorem length :
    Zig.chainLength N (x ∘ positions N s) (bends N s) = r.T := by
  rw [Zig.chainLength,t.main_length,t.side_length,← sum_add_distrib]
  refine Eq.trans ?_ t.arms
  apply sum_congr rfl
  intro k _
  ring

end Traversal
end GP.Even
