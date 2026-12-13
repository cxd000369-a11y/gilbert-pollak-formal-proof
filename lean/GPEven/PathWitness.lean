import GPEven.PathGlue
import GPEven.ZigRealize

/-! # Single-cut order and optimal chain image

The length condition is relative to the actual infimum S on the terminal set.
For an order whose distances have been verified, the two independent projection
and realization bounds imply equality with the model length. -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

variable {N j : ℕ} {t : ℝ}

theorem sep_reverse (hj : j < N) (t : ℝ) (i : ℕ) (hi : i ≤ N) (k : ℕ) (hk : k ≤ N) :
    Zig.sep j t (N-i) (N-k) = Zig.sep (N-1-j) t i k := by
  have he : N-i = N-k ↔ i = k := by omega
  have hl : (N-i ≤ j ↔ N-k ≤ j) ↔ (i ≤ N-1-j ↔ k ≤ N-1-j) := by omega
  simp only [Zig.sep,he,hl]

theorem point_reverse_dist (hj : j < N) (ht : 0 ≤ t) :
    ∀ i ≤ N, ∀ k ≤ N, dist (Zig.point j t (N-i)) (Zig.point j t (N-k)) =
      dist (Zig.point (N-1-j) t i) (Zig.point (N-1-j) t k) := by
  let w : Ultra ℕ := {
    d := Zig.sep (N-1-j) t
    self := Zig.sep_self _ _
    symm := Zig.sep_symm _ _
    pos := fun h => lt_of_lt_of_le zero_lt_one (Zig.one_le_sep _ ht h)
    tri := Zig.sep_tri _ ht }
  let P := fun i => Zig.point j t (N-i)
  have hp : Spaced w (range (N+1)) P := by
    intro i hi k hk
    change Zig.sep (N-1-j) t i k ≤ _
    rw [← sep_reverse hj t i (Nat.le_of_lt_succ (mem_range.mp hi))
      k (Nat.le_of_lt_succ (mem_range.mp hk))]
    exact Zig.point_dist _ ht _ _
  have hq : Spaced w (range (N+1)) (Zig.point (N-1-j) t) :=
    fun i _ k _ => Zig.point_dist _ ht i k
  have near (a b c : ℕ) (ha : a ≤ b+2) (hb : b ≤ a+2) :
      dist (Zig.point c t a) (Zig.point c t b) = Zig.sep c t a b := by
    rcases lt_trichotomy a b with h|h|h
    · exact (Zig.point_tight ht h).mpr hb
    · rw [h,dist_self,Zig.sep_self]
    · rw [dist_comm,Zig.sep_symm]
      exact (Zig.point_tight ht h).mpr ha
  have h1 : ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 → dist (P i) (P k) = w.d i k :=
    fun i hi k hk ha hb => (near (N-i) (N-k) j (by omega) (by omega)).trans
      (sep_reverse hj t i hi k hk)
  have h2 : ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 →
      dist (Zig.point (N-1-j) t i) (Zig.point (N-1-j) t k) = w.d i k :=
    fun i _ k _ => near i k (N-1-j)
  exact glued (alternates_of_near hp h1) (alternates_of_near hq h2)
    (fun i hi k hk ha hb => (h1 _ hi _ hk ha hb).trans (h2 _ hi _ hk ha hb).symm)

variable {L : Type} {u : Ultra L} {x : L → Plane} {r : ℝ} {p q : ℕ → L}

structure CutModel (u : Ultra L) (x : L → Plane) (r : ℝ)
    (N : ℕ) (p : ℕ → L) (j : ℕ) (t : ℝ) : Prop where
  cut : j < N
  step : 0 ≤ t
  prescribed : ∀ i ≤ N, ∀ k ≤ N, u.d (p i) (p k) = r * Zig.sep j t i k
  placed : ∀ i ≤ N, ∀ k ≤ N,
    dist (x (p i)) (x (p k)) = r * dist (Zig.point j t i) (Zig.point j t k)

theorem CutModel.reverse (h : CutModel u x r N p j t) :
    CutModel u x r N (reversed N p) (N-1-j) t where
  cut := by have := h.cut; omega
  step := h.step
  prescribed i hi k hk := by
    rw [reversed,reversed,h.prescribed _ (Nat.sub_le _ _) _ (Nat.sub_le _ _),
      sep_reverse h.cut t i hi k hk]
  placed i hi k hk := by
    rw [reversed,reversed,h.placed _ (Nat.sub_le _ _) _ (Nat.sub_le _ _),
      point_reverse_dist h.cut h.step i hi k hk]

theorem CutModel.tight (h : CutModel u x r N p j t) (hr : 0 < r)
    (i : ℕ) (hi : i ≤ N) (k : ℕ) (hk : k ≤ N) :
    dist (x (p i)) (x (p k)) = u.d (p i) (p k) ↔ i ≤ k+2 ∧ k ≤ i+2 := by
  rw [h.prescribed _ hi _ hk,h.placed _ hi _ hk,mul_right_inj' hr.ne']
  rcases lt_trichotomy i k with hh|hh|hh
  · rw [Zig.point_tight h.step hh]
    omega
  · rw [hh,dist_self,Zig.sep_self]
    exact iff_of_true rfl (by omega)
  · rw [dist_comm,Zig.sep_symm,Zig.point_tight h.step hh]
    omega

variable [Fintype L] {D E : Set Plane}

theorem Ordering.covers (h : Ordering N p) (x : L → Plane) :
    ∀ y ∈ univ.image x, ∃ i ≤ N, (x ∘ p) i = y := by
  intro y hy
  obtain ⟨l,_,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,he⟩ := h.onto l
  exact ⟨i,hi,congrArg x he⟩

structure PathWitness (u : Ultra L) (x : L → Plane) (r : ℝ)
    (N : ℕ) (D : Set Plane) (p : ℕ → L) : Prop extends Ordering N p where
  model : ∃ j t, CutModel u x r N p j t
  path : ∃ Z, Z 0 = x (p 0) ∧ Z N = x (p N) ∧ Zig.chain N (x ∘ p) Z = D ∧
    Zig.chainLength N (x ∘ p) Z ≤ S (univ.image x)

namespace PathWitness

theorem reverse (h : PathWitness u x r N D p) :
    PathWitness u x r N D (reversed N p) where
  toOrdering := h.toOrdering.reverse
  model := by
    obtain ⟨_,_,hh⟩ := h.model
    exact ⟨_,_,hh.reverse⟩
  path := by
    obtain ⟨Z,h0,hN,hd,hl⟩ := h.path
    exact ⟨reversed N Z,by simpa [reversed] using hN,by simpa [reversed] using h0,
      (Zig.chain_reverse N (x ∘ p) Z).trans hd,
      (Zig.chainLength_reverse N (x ∘ p) Z).trans_le hl⟩

theorem square (h : PathWitness u x r N D p) (hr : 0 < r) :
    SquareOrder N (fun a b => dist (x a) (x b) = u.d a b) p := by
  obtain ⟨_,_,hh⟩ := h.model
  exact ⟨h.toOrdering,hh.tight hr⟩

theorem orient (h : PathWitness u x r N D p) (g : PathWitness u x r N E q)
    (hN : 3 ≤ N) (hr : 0 < r) : ∃ q', PathWitness u x r N E q' ∧ q' 0 = p 0 := by
  rcases (h.square hr).orient (g.square hr) hN with e|e
  · exact ⟨q,g,e⟩
  · exact ⟨_,g.reverse,e⟩

theorem length (h : PathWitness u x r N D p) (hN : 3 ≤ N)
    (he : _root_.Even (N+1)) (hr : 0 < r) (hm : CutModel u x r N p j t) :
    S (univ.image x) = r * Zig.target N t := by
  obtain ⟨Z,h0,hN',_,hl⟩ := h.path
  apply le_antisymm
  · exact Zig.S_le_target hN he hm.cut hm.step hr hm.placed (h.toOrdering.covers x)
  exact (Zig.chain_bound (P:=x ∘ p) hN he hm.cut hm.step hr hm.placed h0 hN').trans hl

theorem fixed (h : PathWitness u x r N D p) (g : PathWitness u x r N E q)
    (hN : 3 ≤ N) (he : _root_.Even (N+1)) (hr : 0 < r)
    (eq : ∀ i ≤ N, q i = p i) : D = E := by
  obtain ⟨j,t,hm⟩ := h.model
  have hs := h.length hN he hr hm
  obtain ⟨Z,h0,hN',hd,hl⟩ := h.path
  obtain ⟨W,f0,fN',fd,fl⟩ := g.path
  have hp : ∀ i ≤ N, (x ∘ q) i = (x ∘ p) i := fun i hi => congrArg x (eq i hi)
  rw [eq _ (Nat.zero_le _)] at f0
  rw [eq _ le_rfl] at fN'
  rw [Zig.chain_congr (Z:=W) (Z':=W) hp (fun _ _ => rfl)] at fd
  rw [Zig.chainLength_congr (Z:=W) (Z':=W) hp (fun _ _ => rfl)] at fl
  rw [← hd,← fd]
  exact Zig.chain_unique hN he hm.cut hm.step hr hm.placed h0 hN' f0 fN'
    (hl.trans_eq hs) (fl.trans_eq hs)

end PathWitness
end GP.Even
