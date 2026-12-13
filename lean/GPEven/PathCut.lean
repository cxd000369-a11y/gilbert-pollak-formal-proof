import GPEven.PathWitness
import GPEven.MergeNodes

/-! # Lemma 37. The cut along the path

If consecutive terminals are from different unit classes, the bridge
separates their whole classes. Ultrametricity then determines every entry of
the distance matrix, and the bridge is the only possible change of class.
This proof does not require a choice of names for the two classes. -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

variable {L : Type} {u : Ultra L} {x : L → Plane} {N j : ℕ} {p : ℕ → L}

def NearTriples (u : Ultra L) (x : L → Plane) (N : ℕ) (p : ℕ → L) : Prop :=
  ∀ i, i+2 ≤ N →
    dist (x (p i)) (x (p (i+1))) = u.d (p i) (p (i+1)) ∧
    dist (x (p i)) (x (p (i+2))) = u.d (p i) (p (i+2)) ∧
    dist (x (p (i+1))) (x (p (i+2))) = u.d (p (i+1)) (p (i+2))

def SplitHere (u : Ultra L) (N : ℕ) (p : ℕ → L) (j : ℕ) : Prop :=
  (∀ i ≤ j, u.d (p i) (p j) ≤ 1) ∧
  ∀ i ≤ N, j < i → u.d (p i) (p (j+1)) ≤ 1

def ClassCuts (u : Ultra L) (N : ℕ) (p : ℕ → L) : Prop :=
  ∀ j < N, 1 < u.d (p j) (p (j+1)) → SplitHere u N p j

theorem NearTriples.near (h : NearTriples u x N p) (hn : 2 ≤ N) :
    ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 →
      dist (x (p i)) (x (p k)) = u.d (p i) (p k) := by
  intro i hi k hk ha hb
  wlog hik : i ≤ k generalizing i k
  · rw [dist_comm,u.symm]
    exact this k hk i hi hb ha (by omega)
  rcases (show k=i ∨ k=i+1 ∨ k=i+2 by omega) with rfl|rfl|rfl
  · rw [dist_self,u.self]
  · by_cases ht : i+2 ≤ N
    · exact (h i ht).1
    obtain ⟨l,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by omega⟩
    exact (h l hk).2.2
  exact (h i hk).2.1

theorem SplitHere.far (h : SplitHere u N p j)
    (hl : 1 < u.d (p j) (p (j+1))) (i : ℕ) (hi : i ≤ j)
    (k : ℕ) (hk : k ≤ N) (hjk : j < k) :
    u.d (p i) (p k) = u.d (p j) (p (j+1)) := by
  have ha := h.1 i hi
  have hb := h.2 k hk hjk
  have hi' : u.d (p i) (p (j+1)) = u.d (p j) (p (j+1)) := by
    apply le_antisymm
    · exact (u.tri _ _ (p j)).trans (max_le (ha.trans hl.le) le_rfl)
    have ht := u.tri (p j) (p (j+1)) (p i)
    rw [u.symm (p j) (p i)] at ht
    exact (le_max_iff.mp ht).resolve_left (not_le_of_gt (ha.trans_lt hl))
  apply le_antisymm
  · refine (u.tri _ _ (p (j+1))).trans (max_le hi'.le ?_)
    rw [u.symm]
    exact hb.trans hl.le
  have ht := u.tri (p i) (p (j+1)) (p k)
  rw [hi'] at ht
  exact (le_max_iff.mp ht).resolve_right (not_le_of_gt (hb.trans_lt hl))

theorem SplitHere.close (h : SplitHere u N p j)
    (i : ℕ) (hi : i ≤ N) (k : ℕ) (hk : k ≤ N) (he : i ≤ j ↔ k ≤ j) :
    u.d (p i) (p k) ≤ 1 := by
  by_cases ha : i ≤ j
  · refine (u.tri _ _ (p j)).trans (max_le (h.1 i ha) ?_)
    rw [u.symm]
    exact h.1 k (he.mp ha)
  refine (u.tri _ _ (p (j+1))).trans (max_le (h.2 i hi (by omega)) ?_)
  rw [u.symm]
  exact h.2 k hk (by omega)

theorem ClassCuts.unique (h : ClassCuts u N p) (hj : j < N)
    (hl : 1 < u.d (p j) (p (j+1))) {i : ℕ} (hi : i < N)
    (ha : 1 < u.d (p i) (p (i+1))) : i = j := by
  by_contra he
  exact not_le_of_gt ha ((h _ hj hl).close i hi.le (i+1) hi (by omega))


variable [Fintype L]

theorem ClassCuts.matrix (h : ClassCuts u N p) (hn : 1 ≤ N)
    (hp : Ordering N p) (hu : u.rho = 1) :
    ∃ j < N, ∃ t ≥ 0, ∀ i ≤ N, ∀ k ≤ N, u.d (p i) (p k) = Zig.sep j t i k := by
  have low {i k : ℕ} (hi : i ≤ N) (hk : k ≤ N) (hne : i ≠ k) :
      1 ≤ u.d (p i) (p k) := hu ▸ u.rho_le (mt (hp.inj hi hk) hne)
  by_cases hl : ∃ j < N, 1 < u.d (p j) (p (j+1))
  · obtain ⟨j,hj,hh⟩ := hl
    have hc := h j hj hh
    refine ⟨j,hj,_,(Zig.root_pos hh).le,?_⟩
    intro i hi k hk
    rw [Zig.sep,Zig.gap_root hh.le]
    split_ifs with he hs
    · rw [he,u.self]
    · exact le_antisymm (hc.close i hi k hk hs) (low hi hk he)
    by_cases hai : i ≤ j
    · exact hc.far hh i hai k hk (by omega)
    rw [u.symm]
    exact hc.far hh k (by omega) i hi (by omega)
  push_neg at hl
  have hz (i : ℕ) (hi : i ≤ N) : u.d (p 0) (p i) ≤ 1 := by
    induction i with
    | zero => rw [u.self]; exact zero_le_one
    | succ i ih => exact (u.tri _ _ (p i)).trans (max_le (ih (by omega)) (hl i hi))
  refine ⟨0,hn,0,le_rfl,?_⟩
  intro i hi k hk
  rw [Zig.sep,Zig.gap_zero,ite_self]
  by_cases he : i = k
  · rw [if_pos he,he,u.self]
  rw [if_neg he]
  refine le_antisymm ((u.tri _ _ (p 0)).trans (max_le ?_ (hz k hk))) (low hi hk he)
  rw [u.symm]
  exact hz i hi

theorem PathWitness.of_chain (hn : 2 ≤ N) (hp : Ordering N p) (hu : u.rho = 1)
    (hs : Spaced u univ x) (ht : NearTriples u x N p) (hc : ClassCuts u N p)
    {D : Set Plane} {Z : ℕ → Plane} (h0 : Z 0 = x (p 0)) (hlast : Z N = x (p N))
    (hd : Zig.chain N (x ∘ p) Z = D) (hl : Zig.chainLength N (x ∘ p) Z ≤ S (univ.image x)) :
    PathWitness u x u.rho N D p := by
  obtain ⟨j,hj,t,ht',hm⟩ := hc.matrix (by omega) hp hu
  refine ⟨hp,⟨j,t,hj,ht',?_,?_⟩,Z,h0,hlast,hd,hl⟩
  · simpa only [hu,one_mul] using hm
  simpa only [hu,one_mul] using zig_glue hs ht' hm (ht.near hn)

end GP.Even
