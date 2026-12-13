import Mathlib.Data.Nat.Basic

/-! # Recover an ordering from the tight-pair relation -/
namespace GP.Even

variable {L : Type} {N : ℕ} {p r : ℕ → L} {R : L → L → Prop}

/-- An enumeration, with no conditions past its last index. -/
structure Ordering (N : ℕ) (p : ℕ → L) : Prop where
  inj : ∀ ⦃i j⦄, i ≤ N → j ≤ N → p i = p j → i = j
  onto : ∀ l, ∃ i ≤ N, p i = l

/-- The reflexive tight-pair relation of a chain. -/
structure SquareOrder (N : ℕ) (R : L → L → Prop) (p : ℕ → L) : Prop
    extends Ordering N p where
  rel : ∀ i ≤ N, ∀ j ≤ N, R (p i) (p j) ↔ i ≤ j+2 ∧ j ≤ i+2

def reversed (N : ℕ) (p : ℕ → L) (i : ℕ) : L := p (N - i)

theorem Ordering.reverse (h : Ordering N p) : Ordering N (reversed N p) where
  inj i j hi hj he := by
    have := h.inj (Nat.sub_le N i) (Nat.sub_le N j) he
    omega
  onto l := by
    obtain ⟨i,hi,he⟩ := h.onto l
    exact ⟨N-i,Nat.sub_le N i,by rw [reversed,Nat.sub_sub_self hi,he]⟩

namespace SquareOrder

theorem reverse (h : SquareOrder N R p) : SquareOrder N R (reversed N p) where
  toOrdering := h.toOrdering.reverse
  rel i hi j hj := by
    rw [reversed,reversed,h.rel _ (Nat.sub_le _ _) _ (Nat.sub_le _ _)]
    omega

theorem near_start (h : SquareOrder N R p) (a : L) (ha : R (p 0) a)
    (hne : a ≠ p 0) : a = p 1 ∨ a = p 2 := by
  obtain ⟨i,hi,rfl⟩ := h.onto a
  have hh := ((h.rel _ (Nat.zero_le _) _ hi).mp ha).2
  have h0 : i ≠ 0 := fun he => hne (congrArg p he)
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem endpoint (h : SquareOrder N R p) (g : SquareOrder N R r) (hN : 3 ≤ N) :
    r 0 = p 0 ∨ r 0 = p N := by
  obtain ⟨i,hi,e⟩ := h.onto (r 0)
  rw [← e]
  by_cases h0 : i = 0
  · exact .inl (congrArg p h0)
  by_cases hn : i = N
  · exact .inr (congrArg p hn)
  exfalso
  have near (j : ℕ) (hj : j ≤ N) (hd : i ≤ j+2 ∧ j ≤ i+2) (hne : j ≠ i) :
      p j = r 1 ∨ p j = r 2 := by
    apply g.near_start
    · rw [← e,h.rel _ hi _ hj]
      exact hd
    · exact fun he => hne (h.inj hj hi (he.trans e.symm))
  let l := i - 1
  let b := i + 1
  let k := if i = 1 then i+2 else i-2
  have hl : l ≤ N := by dsimp [l]; omega
  have hb : b ≤ N := by dsimp [b]; omega
  have hk : k ≤ N := by dsimp [k]; split <;> omega
  have H₁ := near l hl (by dsimp [l]; omega) (by dsimp [l]; omega)
  have H₂ := near b hb (by dsimp [b]; omega) (by dsimp [b]; omega)
  have H₃ := near k hk (by dsimp [k]; split <;> omega) (by dsimp [k]; split <;> omega)
  have Hlb : p l ≠ p b := fun he => by
    have := h.inj hl hb he
    dsimp [l,b] at this
    omega
  have Hlk : p l ≠ p k := fun he => by
    have := h.inj hl hk he
    dsimp [l,k] at this
    split at this <;> omega
  have Hbk : p b ≠ p k := fun he => by
    have := h.inj hb hk he
    dsimp [b,k] at this
    split at this <;> omega
  rcases H₁ with h₁|h₁ <;> rcases H₂ with h₂|h₂ <;> rcases H₃ with h₃|h₃ <;>
    first
      | exact Hlb (h₁.trans h₂.symm)
      | exact Hlk (h₁.trans h₃.symm)
      | exact Hbk (h₂.trans h₃.symm)

/-- Relative to a common start, index 1 and 2 initially form an unordered pair. -/
theorem next_pair (h : SquareOrder N R p) (g : SquareOrder N R r) (hN : 3 ≤ N)
    (e : r 0 = p 0) :
    (r 1 = p 1 ∧ r 2 = p 2) ∨ (r 1 = p 2 ∧ r 2 = p 1) := by
  have n (i : ℕ) (hi : i = 1 ∨ i = 2) : r i = p 1 ∨ r i = p 2 := by
    have hiN : i ≤ N := by omega
    apply h.near_start
    · rw [← e,g.rel _ (Nat.zero_le _) _ hiN]
      omega
    · intro he
      have := g.inj hiN (Nat.zero_le _) (he.trans e.symm)
      omega
  have hne : r 1 ≠ r 2 := fun he =>
    (show (1 : ℕ) ≠ 2 by decide) (g.inj (by omega) (by omega) he)
  rcases n 1 (.inl rfl) with h₁|h₁ <;> rcases n 2 (.inr rfl) with h₂|h₂
  · exact False.elim (hne (h₁.trans h₂.symm))
  · exact .inl ⟨h₁,h₂⟩
  · exact .inr ⟨h₁,h₂⟩
  · exact False.elim (hne (h₁.trans h₂.symm))

/-- Once the first two positions agree, each later label is forced. -/
theorem forced (h : SquareOrder N R p) (g : SquareOrder N R r)
    (h0 : r 0 = p 0) (h1 : r 1 = p 1) : ∀ i ≤ N, r i = p i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hz : i = 0
    · exact hz ▸ h0
    by_cases ho : i = 1
    · exact ho ▸ h1
    obtain ⟨k,hk,he⟩ := h.onto (r i)
    have hprev : i-2 < i := by omega
    have hr := (g.rel (i-2) (by omega) i hi).mpr (by omega)
    rw [ih _ hprev (by omega), ← he, h.rel _ (by omega) k hk] at hr
    by_cases hki : k < i
    · have eq := g.inj hk hi ((ih _ hki hk).trans he)
      omega
    have : k = i := by omega
    exact he.symm.trans (congrArg p this)

/-- A middle swap cannot extend to a fifth position. -/
theorem swap_four (h : SquareOrder N R p) (g : SquareOrder N R r) (hN : 3 ≤ N)
    (h0 : r 0 = p 0) (h2 : r 2 = p 1) : N = 3 := by
  by_contra hc
  have hb (i : ℕ) (hi : i = 3 ∨ i = 4) : r i = p 3 := by
    have hiN : i ≤ N := by omega
    obtain ⟨k,hk,he⟩ := h.onto (r i)
    have h02 := (g.rel 0 (by omega) i hiN).not.mpr (by omega)
    have h2i := (g.rel 2 (by omega) i hiN).mpr (by omega)
    rw [h0,← he,h.rel _ (by omega) _ hk] at h02
    rw [h2,← he,h.rel _ (by omega) _ hk] at h2i
    exact he.symm.trans (congrArg p (by omega : k = 3))
  have := g.inj (show 3 ≤ N by omega) (show 4 ≤ N by omega)
    ((hb 3 (.inl rfl)).trans (hb 4 (.inr rfl)).symm)
  omega

theorem oriented (h : SquareOrder N R p) (g : SquareOrder N R r) (hN : 3 ≤ N)
    (e : r 0 = p 0) : (∀ i ≤ N, r i = p i) ∨
      (N = 3 ∧ r 1 = p 2 ∧ r 2 = p 1 ∧ r 3 = p 3) := by
  rcases h.next_pair g hN e with ⟨h1,_⟩|⟨h1,h2⟩
  · exact .inl (h.forced g e h1)
  have he := h.swap_four g hN e h2
  subst N
  have hh := h.endpoint g.reverse hN
  simp only [reversed,Nat.sub_zero] at hh
  refine .inr ⟨rfl,h1,h2,hh.resolve_left ?_⟩
  intro ha
  have := g.inj (show 3 ≤ 3 by omega) (show 0 ≤ 3 by omega) (ha.trans e.symm)
  omega

theorem orient (h : SquareOrder N R p) (g : SquareOrder N R r) (hN : 3 ≤ N) :
    r 0 = p 0 ∨ reversed N r 0 = p 0 := by
  rcases h.endpoint g hN with e|e
  · exact .inl e
  refine .inr ((h.endpoint g.reverse hN).resolve_right ?_)
  intro eh
  simp only [reversed,Nat.sub_zero] at eh
  have := g.inj (le_refl N) (Nat.zero_le _) (eh.trans e.symm)
  omega

end SquareOrder
end GP.Even
