import GPEven.PathTrace

/-! # Lemma 37. Recovery of a single-cut chain from every optimal split tree

The branch count counts physical junctions. It excludes the bivalent
points added when splitting segments on the tight graph. The recovered
network has the very same geometric set and counted length. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {r : Trial L} {m : ForkMap u v x r} {N : ℕ} {s : ℕ → Cursor m}

theorem Traversal.hub_count (t : Traversal m N s) :
    (hubs u x r).card + 2 = Fintype.card L := by
  have he := t.sum (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at he
  have hc : N-1 = (hubs u x r).card := by exact_mod_cast he
  have := t.size
  have := t.lower
  omega

theorem SplitTree.recovered (h : SplitTree u v x r) (hu : u.rho = 1) (hc : TwoCover u) :
    (hubs u x r).card + 2 = Fintype.card L ∧
    ∃ p, PathWitness u x u.rho (Fintype.card L - 1) (trace r) p := by
  obtain ⟨m⟩ := h.map_exists hc
  let N := Fintype.card L - 1
  have hn : Fintype.card L = N+1 := by dsimp [N]; have := h.many; omega
  obtain ⟨s,t⟩ := Traversal.exists_walk m hn
  exact ⟨t.hub_count,positions N s,PathWitness.of_chain
    ((show 2 ≤ 3 by decide).trans t.lower) t.order hu h.orig.fullSpaced t.tight t.class_cuts
    (bends_zero N s) (bends_last N s) t.image (t.length.trans h.optimum).le⟩

theorem SplitTree.witness (h : SplitTree u v x r) (hu : u.rho = 1) (hc : TwoCover u) :
    ∃ p, PathWitness u x u.rho (Fintype.card L - 1) (trace r) p :=
  (h.recovered hu hc).2

end GP.Even
