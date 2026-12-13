import GPEven.BinaryRoot

/-! Optimal prices for two nonempty classes with unit internal distances.
The argument also covers the case of a singleton child. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {T a b : ℝ}

theorem root_high_sq (hT : 1 < T) :
    Real.sqrt (T^2 - 1/4)^2 = T^2 - 1/4 := by
  exact Real.sq_sqrt (by nlinarith only [hT])

theorem root_high_gt (hT : 1 < T) :
    q*T < Real.sqrt (T^2 - 1/4) := by
  have hp : 0 < T := zero_lt_one.trans hT
  apply (sq_lt_sq₀ (mul_pos q_pos hp).le (Real.sqrt_nonneg _)).mp
  rw [root_high_sq hT,mul_pow,q_sq]
  nlinarith only [hT]

theorem root_high_admissible (hT : 1 < T) :
    q^2 / 1^2 + Real.sqrt (T^2 - 1/4)^2 / (4*T^2 - 1^2) = 1 := by
  rw [q_sq,root_high_sq hT,← eq_sub_iff_add_eq',div_eq_iff (pair_denom zero_lt_one hT).ne']
  ring

/-- The lost root price is at least three times each possible gain at a
unit child, so it dominates the gains even with two binary children. -/
theorem root_price_loss (hT : 1 < T) (ha : q ≤ a)
    (hp : a^2 / 1^2 + b^2 / (4*T^2 - 1^2) ≤ 1) :
    3 * (a - q) ≤ Real.sqrt (T^2 - 1/4) - b := by
  let H := Real.sqrt (T^2 - 1/4)
  have hH : H^2 = T^2 - 1/4 := root_high_sq hT
  have hq : q ≤ H := (le_mul_of_one_le_right q_pos.le hT.le).trans (root_high_gt hT).le
  have hpos := q_pos.trans_le hq
  have hden : 4*T^2 - 1 = 4*H^2 := by rw [hH]; ring
  rw [one_pow,div_one,← le_sub_iff_add_le',div_le_iff₀ (by nlinarith only [hT]),hden] at hp
  have h1 : 2*q*(a-q) ≤ a^2 - q^2 := by nlinarith only [sq_nonneg (a-q)]
  have h2 : (a^2 - q^2)*(4*H^2) ≤ H^2 - b^2 := by
    rw [q_sq]
    linarith only [hp]
  have h3 : H^2 - b^2 ≤ (H-b)*(2*H) := by nlinarith only [sq_nonneg (H-b)]
  have h4 : 4*H*q*(a-q) ≤ H-b := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 2*H by positivity)).mp
    rw [show 4*H*q*(a-q)*(2*H) = 2*q*(a-q)*(4*H^2) by ring]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (h2.trans h3)
  have h5 : 3 ≤ 4*H*q := by nlinarith only [q_sq,mul_le_mul_of_nonneg_right hq q_pos.le]
  exact (mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr ha)).trans h4

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}

namespace BinaryRoot
variable (h : u.BinaryRoot T)
include h

theorem prices_feasible : u.Feasible (fun C =>
    if C = univ then Real.sqrt (T^2 - 1/4) else u.ordinaryPrice C) where
  off C hc := by
    rw [if_neg (show C ≠ univ by rintro rfl; exact hc h.root),u.ordinary_feasible.off _ hc]
  lower C hc := by
    split
    · subst C
      rw [h.top]
      exact (root_high_gt h.large).le
    exact u.ordinary_feasible.lower _ hc
  fixed C hc hm := by
    have hn : C ≠ univ := by
      intro e
      rw [e,h.arity] at hm
      omega
    rw [if_neg hn,u.ordinaryPrice_on hc]
  pair C hc D hd hs := by
    have e := h.ancestor_root hc hd hs
    subst D
    have hC : C ≠ univ := fun e => hs.2 e.ge
    rw [if_neg hC,if_pos rfl,u.ordinaryPrice_on hc,h.below C hc hC,h.top,mul_one]
    exact (root_high_admissible h.large).le

theorem lower : q * ((Fintype.card L : ℝ)-2) + Real.sqrt (T^2 - 1/4) ≤ u.Bstar := by
  have hl := u.cost_le_Bstar h.count h.prices_feasible
  rw [h.cost_constant (a := q) (fun C hc hC => by
    rw [if_neg hC,u.ordinaryPrice_on hc,h.below C hc hC,mul_one]),if_pos rfl,mul_comm] at hl
  exact hl


variable {τ : Finset L → ℝ} (hf : u.Feasible τ)
include hf

theorem price_loss {C : Finset L} (hc : C ∈ u.nodes) (hC : C ≠ univ) :
    3 * (τ C - q) ≤ Real.sqrt (T^2 - 1/4) - τ univ := by
  have hlow := hf.lower _ hc
  have hp := hf.pair _ hc _ h.root ⟨subset_univ _,fun e => hC (Subset.antisymm (subset_univ _) e)⟩
  rw [h.below _ hc hC,mul_one] at hlow
  rw [h.below _ hc hC,h.top] at hp
  exact root_price_loss h.large hlow hp

theorem upper_root : τ univ ≤ Real.sqrt (T^2 - 1/4) := by
  obtain ⟨C,hc,hs⟩ := u.has_proper_node h.count h.arity
  have hne : C ≠ univ := fun e => hs.2 e.ge
  have hl := hf.lower _ hc
  rw [h.below _ hc hne,mul_one] at hl
  linarith only [h.price_loss hf hc hne,hl]

theorem upper : u.cost τ ≤ q * ((Fintype.card L : ℝ)-2) + Real.sqrt (T^2 - 1/4) := by
  let δ := (Real.sqrt (T^2 - 1/4) - τ univ)/3
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (h.upper_root hf)) (by norm_num)
  let w (C : Finset L) := ((u.children C).card:ℝ)-1
  have h1 : ∀ C ∈ u.nodes.erase univ, w C * τ C ≤ w C * q + δ := by
    intro C hC
    obtain ⟨hne,hc⟩ := mem_erase.mp hC
    by_cases ht : 3 ≤ (u.children C).card
    · rw [hf.fixed C hc ht,h.below C hc hne,mul_one]
      exact le_add_of_nonneg_right hδ
    have he : (u.children C).card = 2 := by have := u.two_le_children hc; omega
    dsimp [w,δ]
    rw [he]
    push_cast
    linarith only [h.price_loss hf hc hne]
  have h2 := sum_le_sum h1
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul] at h2
  have hw : ∑ C ∈ u.nodes.erase univ, w C = (Fintype.card L:ℝ)-2 := h.weights
  rw [hw] at h2
  have h3 : ((u.nodes.erase univ).card:ℝ) * δ ≤ 2 * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h.proper_count) hδ
  rw [cost,← sum_erase_add _ _ h.root,h.arity]
  push_cast
  dsimp [w,δ] at h2 h3 hδ
  linarith only [h2,h3,hδ]

omit hf in
theorem Bstar_eq : u.Bstar = q * ((Fintype.card L : ℝ)-2) + Real.sqrt (T^2 - 1/4) := by
  obtain ⟨σ,⟨hs,he⟩,_⟩ := u.Bstar_achieved h.count
  exact le_antisymm (he.symm.trans_le (h.upper hs)) h.lower

end BinaryRoot

variable (u)
theorem Bstar_two_classes {A : Finset L} {T : ℝ} (hn : 3 ≤ Fintype.card L) (ha : A.Nonempty)
    (hb : (univ \ A).Nonempty) (hT : 1 < T)
    (hd : ∀ i j, i ≠ j → u.d i j = if (i ∈ A ↔ j ∈ A) then 1 else T) :
    u.Bstar = q*((Fintype.card L : ℝ)-2) + Real.sqrt (T^2 - 1/4) :=
  (u.binaryRoot_of_classes hn ha hb hT hd).Bstar_eq

end GP.Ultra
