import GPEven.ZigBranch

/-! # The positive path and its attached rods form an embedded tree -/
noncomputable section
namespace GP.Zig
open GP135 Finset

/-- The first and last side segments are the singleton endpoints by
construction. All remaining rods have positive lengths. Each intersection
is an incidence forced by the abstract chain. -/
structure Embedded (N : ℕ) (P Z : ℕ → Plane) : Prop where
  start : Z 0 = P 0
  finish : Z N = P N
  main_pos : ∀ i < N, 0 < dist (Z i) (Z (i+1))
  side_pos : ∀ i, 0 < i → i < N → 0 < dist (Z i) (P i)
  main_meet : ∀ i k, i < k → k < N → ∀ p ∈ segment ℝ (Z i) (Z (i+1)),
    p ∈ segment ℝ (Z k) (Z (k+1)) → i+1 = k ∧ p = Z k
  side_meet : ∀ i ≤ N, ∀ k ≤ N, ∀ p ∈ segment ℝ (Z i) (P i),
    p ∈ segment ℝ (Z k) (P k) → i = k
  both_meet : ∀ i < N, ∀ k ≤ N, ∀ p ∈ segment ℝ (Z i) (Z (i+1)),
    p ∈ segment ℝ (Z k) (P k) → (k = i ∨ k = i+1) ∧ p = Z k

variable {N j : ℕ} {r t : ℝ} {P Z P' : ℕ → Plane} {x y p : Plane}

theorem segment_projection (hp : p ∈ segment ℝ x y) (h : x 0 ≤ y 0) :
    x 0 ≤ p 0 ∧ p 0 ≤ y 0 := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := hp
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h hb,congrArg (fun z : ℝ => z*x 0) hs],
    by linarith only [mul_le_mul_of_nonneg_left h ha,congrArg (fun z : ℝ => z*y 0) hs]⟩

theorem segment_projection_eq (hp : p ∈ segment ℝ x y) (h : x 0 = y 0) :
    p 0 = x 0 :=
  le_antisymm ((segment_projection hp h.le).2.trans_eq h.symm) (segment_projection hp h.le).1

theorem segment_ends (hp : p ∈ segment ℝ x y) (h : x 0 < y 0) :
    (p 0 = x 0 → p = x) ∧ (p 0 = y 0 → p = y) := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := hp
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor
  · intro e
    have eb : b = 0 := by
      apply mul_right_cancel₀ (sub_pos.mpr h).ne'
      linarith only [e,congrArg (fun z : ℝ => z * x 0) hs]
    simp [eb,show a = 1 by linarith]
  · intro e
    have ea : a = 0 := by
      apply mul_right_cancel₀ (sub_pos.mpr h).ne'
      linarith only [e,congrArg (fun z : ℝ => z * y 0) hs]
    simp [ea,show b = 1 by linarith]

theorem Embedded.of_vertical (h₀ : Z 0 = P 0) (hn : Z N = P N)
    (hr : StrictMono (fun i => Z i 0)) (hx : ∀ i, Z i 0 = P i 0)
    (hs : ∀ i, 0 < i → i < N → 0 < dist (Z i) (P i)) :
    Embedded N P Z where
  start := h₀
  finish := hn
  main_pos i _ := dist_pos.mpr (fun e => (hr (Nat.lt_succ_self i)).ne
    (congrArg (fun p : Plane => p 0) e))
  side_pos := hs
  main_meet i k hik _ p hp hq := by
    have hi := hr (Nat.lt_succ_self i)
    have hk := hr (Nat.lt_succ_self k)
    have a := (segment_projection hp hi.le).2
    have b := (segment_projection hq hk.le).1
    have h : Z k 0 = p 0 := le_antisymm b (a.trans (hr.monotone hik))
    exact ⟨hr.injective (le_antisymm (hr.monotone hik) (b.trans a)),
      (segment_ends hq hk).1 h.symm⟩
  side_meet i _ k _ p hp hq :=
    hr.injective ((segment_projection_eq hp (hx i)).symm.trans (segment_projection_eq hq (hx k)))
  both_meet i _ k _ p hp hq := by
    have hi := hr (Nat.lt_succ_self i)
    have e := segment_projection_eq hq (hx k)
    obtain ⟨a,b⟩ := segment_projection hp hi.le
    have h₁ : i ≤ k := hr.le_iff_le.mp (a.trans_eq e)
    have h₂ : k ≤ i+1 := hr.le_iff_le.mp (e.symm.trans_le b)
    have h : k = i ∨ k = i+1 := by omega
    refine ⟨h,?_⟩
    rcases h with rfl|rfl
    · exact (segment_ends hp hi).1 e
    exact (segment_ends hp hi).2 e

theorem branch_embedded (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t) :
    Embedded N (tip N j t) (branch N j t) :=
  Embedded.of_vertical (branch_zero _ _ _) (branch_last he hj _)
    (branch_strict hN ht j) (branch_x N j t)
    (fun _ => branch_side_pos he hj ht)

theorem Embedded.change_terminals (h : Embedded N P Z) (hp : ∀ i ≤ N, P i = P' i) :
    Embedded N P' Z where
  start := h.start.trans (hp 0 (Nat.zero_le _))
  finish := h.finish.trans (hp N le_rfl)
  main_pos := h.main_pos
  side_pos i h₀ hi := by rw [←hp _ hi.le]; exact h.side_pos i h₀ hi
  main_meet := h.main_meet
  side_meet i hi k hk p := by rw [←hp i hi,←hp k hk]; exact h.side_meet i hi k hk p
  both_meet i hi k hk p := by rw [←hp k hk]; exact h.both_meet i hi k hk p

theorem Embedded.map {e : Plane ≃ Plane} (h : Embedded N P Z) (hr : 0 < r) (hs : Scales r e) :
    Embedded N (e ∘ P) (e ∘ Z) where
  start := congrArg e h.start
  finish := congrArg e h.finish
  main_pos i hi := by
    rw [Function.comp_apply,Function.comp_apply,hs _ _]
    exact mul_pos hr (h.main_pos i hi)
  side_pos i h₀ hi := by
    rw [Function.comp_apply,Function.comp_apply,hs _ _]
    exact mul_pos hr (h.side_pos i h₀ hi)
  main_meet i k hik hk p := by
    obtain ⟨p,rfl⟩ := e.surjective p
    simp only [Function.comp_apply,hs.segment_iff,e.injective.eq_iff]
    exact h.main_meet i k hik hk p
  side_meet i hi k hk p := by
    obtain ⟨p,rfl⟩ := e.surjective p
    simp only [Function.comp_apply,hs.segment_iff]
    exact h.side_meet i hi k hk p
  both_meet i hi k hk p := by
    obtain ⟨p,rfl⟩ := e.surjective p
    simp only [Function.comp_apply,hs.segment_iff,e.injective.eq_iff]
    exact h.both_meet i hi k hk p

end GP.Zig
