import GPEven.ZigModel
import GPEven.Opt
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Geometric chain sets and counted lengths

The shape consists of a path with an attached segment at each indexed
vertex.  A path reversal leaves the covered set and the counted length
unchanged.  Connectivity is shown without non-degeneracy assumptions.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

variable {N : ℕ} {P Z P' Z' : ℕ → Plane}

theorem chain_congr (hp : ∀ i ≤ N, P i = P' i) (hz : ∀ i ≤ N, Z i = Z' i) :
    chain N P Z = chain N P' Z' := by
  ext p
  simp only [chain,Set.mem_setOf_eq]
  apply or_congr
  · apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [hz i hi.le,hz (i+1) hi]
  · apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [hz i hi,hp i hi]

theorem chainLength_congr (hp : ∀ i ≤ N, P i = P' i) (hz : ∀ i ≤ N, Z i = Z' i) :
    chainLength N P Z = chainLength N P' Z' := by
  unfold chainLength
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [hz i h.le,hz (i+1) h]
  · apply sum_congr rfl
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [hz i h,hp i h]

theorem chain_reverse (N : ℕ) (P Z : ℕ → Plane) :
    chain N (fun i => P (N-i)) (fun i => Z (N-i)) = chain N P Z := by
  ext p
  simp only [chain,Set.mem_setOf_eq]
  constructor
  · rintro (⟨i,hi,hm⟩|⟨i,_,hm⟩)
    · left
      refine ⟨N-(i+1),by omega,?_⟩
      rw [show N-(i+1)+1=N-i by omega,segment_symm]
      exact hm
    exact Or.inr ⟨N-i,by omega,hm⟩
  rintro (⟨i,hi,hm⟩|⟨i,hi,hm⟩)
  · left
    refine ⟨N-(i+1),by omega,?_⟩
    rw [show N-(N-(i+1))=i+1 by omega,show N-(N-(i+1)+1)=i by omega,segment_symm]
    exact hm
  right
  refine ⟨N-i,by omega,?_⟩
  rw [show N-(N-i)=i by omega]
  exact hm

theorem chainLength_reverse (N : ℕ) (P Z : ℕ → Plane) :
    chainLength N (fun i => P (N-i)) (fun i => Z (N-i)) = chainLength N P Z := by
  unfold chainLength
  congr 1
  · refine Eq.trans ?_ (sum_range_reflect (fun i => dist (Z i) (Z (i+1))) N)
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show N-1-i=N-(i+1) by omega,show N-(i+1)+1=N-i by omega,dist_comm]
  · simpa only [Nat.add_sub_cancel] using
      sum_range_reflect (fun i => dist (Z i) (P i)) (N+1)

theorem chain_contains {i : ℕ} (hi : i ≤ N) : P i ∈ chain N P Z :=
  Or.inr ⟨i,hi,right_mem_segment _ _ _⟩

theorem chain_vertex {i : ℕ} (hi : i ≤ N) : Z i ∈ chain N P Z :=
  Or.inr ⟨i,hi,left_mem_segment _ _ _⟩

theorem chain_succ (N : ℕ) (P Z : ℕ → Plane) :
    chain (N+1) P Z = chain N P Z ∪ segment ℝ (Z N) (Z (N+1)) ∪
      segment ℝ (Z (N+1)) (P (N+1)) := by
  ext p
  simp only [chain,Set.mem_setOf_eq,Set.mem_union]
  constructor
  · rintro (⟨i,hi,hm⟩|⟨i,hi,hm⟩)
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact Or.inl (Or.inl (Or.inl ⟨i,h,hm⟩))
      exact Or.inl (Or.inr hm)
    rcases lt_or_eq_of_le hi with h|rfl
    · exact Or.inl (Or.inl (Or.inr ⟨i,Nat.le_of_lt_succ h,hm⟩))
    exact Or.inr hm
  rintro (((⟨i,hi,hm⟩|⟨i,hi,hm⟩)|hm)|hm)
  · exact Or.inl ⟨i,by omega,hm⟩
  · exact Or.inr ⟨i,by omega,hm⟩
  · exact Or.inl ⟨N,by omega,hm⟩
  exact Or.inr ⟨N+1,le_rfl,hm⟩

theorem chain_connected (N : ℕ) (P Z : ℕ → Plane) : IsConnected (chain N P Z) := by
  have hc (x y : Plane) : IsConnected (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    have h : Continuous (fun s : ℝ => AffineMap.lineMap x y s) := by
      simp only [AffineMap.lineMap_apply_module']
      exact (continuous_id.smul continuous_const).add continuous_const
    exact (isConnected_Icc zero_le_one).image _ h.continuousOn
  induction N with
  | zero =>
    have h : chain 0 P Z = segment ℝ (Z 0) (P 0) := by ext; simp [chain]
    rw [h]
    exact hc _ _
  | succ N ih =>
    rw [chain_succ]
    refine IsConnected.union ⟨Z (N+1),Or.inr (right_mem_segment _ _ _),
      left_mem_segment _ _ _⟩ ?_ (hc _ _)
    exact IsConnected.union ⟨Z N,chain_vertex le_rfl,left_mem_segment _ _ _⟩ ih (hc _ _)

theorem chain_rep (N : ℕ) (P Z : ℕ → Plane) :
    ∃ (F : Finset (ℕ ⊕ ℕ)) (a b : (ℕ ⊕ ℕ) → Plane),
      rodUnion F a b = chain N P Z ∧
      (∑ i ∈ F, dist (a i) (b i)) = chainLength N P Z := by
  refine ⟨(range N).disjSum (range (N+1)),Sum.elim Z Z,
    Sum.elim (fun i => Z (i+1)) P,?_,?_⟩
  · ext p
    rw [mem_rodUnion]
    simp only [chain,Set.mem_setOf_eq]
    constructor
    · rintro ⟨i,hi,hm⟩
      rcases mem_disjSum.mp hi with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
      · exact Or.inl ⟨k,mem_range.mp hk,hm⟩
      exact Or.inr ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),hm⟩
    rintro (⟨i,hi,hm⟩|⟨i,hi,hm⟩)
    · exact ⟨Sum.inl i,inl_mem_disjSum.mpr (mem_range.mpr hi),hm⟩
    exact ⟨Sum.inr i,inr_mem_disjSum.mpr (mem_range.mpr (by omega)),hm⟩
  rw [sum_disj_sum]
  rfl

theorem chain_upper {X : Finset Plane} (h : ∀ p ∈ X, ∃ i ≤ N, P i = p) (Z : ℕ → Plane) :
    S X ≤ chainLength N P Z := by
  obtain ⟨F,a,b,hr,hl⟩ := chain_rep N P Z
  rw [←hl]
  apply S_le_geometric
  · rw [hr]
    exact chain_connected _ _ _
  rw [hr]
  intro p hp
  obtain ⟨i,hi,rfl⟩ := h p hp
  exact chain_contains hi

theorem chain_optimal {X : Finset Plane} (h : ∀ p ∈ X, ∃ i ≤ N, P i = p)
    (hl : chainLength N P Z = S X) : GP.Even.OptNetwork X (chain N P Z) := by
  obtain ⟨F,a,b,hr,hs⟩ := chain_rep N P Z
  refine ⟨ℕ ⊕ ℕ,F,a,b,hr,chain_connected _ _ _,?_,hs.trans hl⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := h p hp
  exact chain_contains hi

end GP.Zig
