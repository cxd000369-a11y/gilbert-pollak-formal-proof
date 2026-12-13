import GPEven.SlopeLeft
import GPEven.SlopeRight

/-!
# Basic gradients at the short-base corner, Lemma 17

The two nontrivial branches are proved in SlopeLeft and SlopeRight.
The remaining branches lie on segments between vectors of norm at most
two, or between zero and the downward gradient. Recording the possible
extreme vectors also gives the directions required in §5.
-/
noncomputable section
namespace GP.Even.Slope
open GP135

inductive Base (p : Params) : ℝ → ℝ → Prop
  | zero : Base p 0 0
  | rise : Base p (-1) (2*q)
  | fall : Base p 1 (-p.R)
  | small : Base p (1/p.D) (-p.R/p.D)
  | large : Base p (-1-p.e) (p.R+p.e*p.u)
  | first : Base p (-1) (-p.u)
  | low : Base p (-1/p.d) (2*q/p.d)
  | wide : Base p (-2+1/p.d) (2*q/p.d)

/-- Before the correction terms, all scaled base gradients satisfy
(3.10). Only two vectors can occur if (3.10) is saturated. -/
structure Safe (p : Params) (x y : ℝ) : Prop where
  sq : (-p.T*p.α-x)^2 + (-p.T*p.β-y)^2 ≤ p.T^2+4
  tight : (-p.T*p.α-x)^2 + (-p.T*p.β-y)^2 = p.T^2+4 →
    p.c = 0 ∧ ((x = -1 ∧ y = 2*q) ∨ (x = 1 ∧ y = -2*q))

namespace Safe
variable {p : Params} {x y : ℝ}

theorem of_lt (h : (-p.T*p.α-x)^2 + (-p.T*p.β-y)^2 < p.T^2+4) :
    Safe p x y := ⟨h.le,fun e => (h.ne e).elim⟩

theorem reduce {x₀ y₀ t : ℝ} (h : Safe p x y)
    (h₀ : (-p.T*p.α-x₀)^2 + (-p.T*p.β-y₀)^2 < p.T^2+4)
    (hp : 0 ≤ t) (hu : t ≤ 1) :
    Safe p (t*x+(1-t)*x₀) (t*y+(1-t)*y₀) := by
  rcases hu.eq_or_lt with rfl|ht
  · simpa using h
  apply of_lt
  have hd := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr ht.le))
    (add_nonneg (sq_nonneg (x-x₀)) (sq_nonneg (y-y₀)))
  have hs := mul_le_mul_of_nonneg_left h.sq hp
  have hq := mul_lt_mul_of_pos_left h₀ (sub_pos.mpr ht)
  linarith only [hd,hs,hq]

end Safe

namespace Params
variable (p : Params)

theorem ab_weighted : p.T^2 * p.α^2 + p.T^2 * p.β^2 ≤ p.T^2 := by
  linarith only [mul_le_mul_of_nonneg_left p.ab (sq_nonneg p.T)]

theorem safe_zero : (-p.T*p.α-0)^2 + (-p.T*p.β-0)^2 < p.T^2+4 := by
  linarith only [p.ab_weighted]

theorem safe_rise : Safe p (-1) (2*q) := by
  have h : 2*q*p.β ≤ p.α := by
    linarith only [mul_le_mul_of_nonneg_left p.bh q_pos.le,p.aq]
  have h₁ := mul_le_mul_of_nonneg_left h p.Tp.le
  refine ⟨by linarith only [h₁,p.ab_weighted,q_sq],?_⟩
  intro he
  have hb : p.β = 1/2 := by
    by_contra hne
    have h₂ := mul_lt_mul_of_pos_left (lt_of_le_of_ne p.bh hne) q_pos
    have hs := mul_lt_mul_of_pos_left
      (show 2*q*p.β < p.α by linarith only [h₂,p.aq]) p.Tp
    linarith only [hs,p.ab_weighted,q_sq,he]
  exact ⟨by unfold c; rw [hb]; norm_num,Or.inl ⟨rfl,rfl⟩⟩

theorem safe_fall : Safe p 1 (-p.R) := by
  refine ⟨by linarith only [p.right_defect.1,p.ab_weighted],?_⟩
  intro he
  have hc : p.c = 0 := by
    by_contra h
    linarith only [p.right_defect.2 (lt_of_le_of_ne p.cp (Ne.symm h)),p.ab_weighted,he]
  exact ⟨hc,Or.inr ⟨rfl,by unfold R; rw [hc]; ring⟩⟩

theorem safe_large : Safe p (-1-p.e) (p.R+p.e*p.u) := by
  refine ⟨by linarith only [p.left_defect,sq_nonneg p.c],?_⟩
  intro he
  have hc : p.c = 0 := by
    by_contra h
    linarith only [p.left_defect,sq_pos_of_pos (lt_of_le_of_ne p.cp (Ne.symm h)),he]
  exact ⟨hc,Or.inl ⟨by unfold e; rw [hc]; ring, by unfold R e; rw [hc]; ring⟩⟩

theorem safe_first : (-p.T*p.α-(-1))^2 + (-p.T*p.β-(-p.u))^2 < p.T^2+4 := by
  linarith only [p.ab_weighted,p.u2,mul_pos p.Tp p.ap,mul_pos (mul_pos p.Tp p.bpos) p.up]

theorem safe_small : Safe p (1/p.D) (-p.R/p.D) := by
  have h := Safe.reduce p.safe_fall p.safe_zero (one_div_nonneg.mpr p.Dp.le)
    (div_le_self zero_le_one p.D_ge)
  simpa [div_eq_mul_inv, mul_comm] using h


theorem safe_low : Safe p (-1/p.d) (2*q/p.d) := by
  have h := Safe.reduce p.safe_rise p.safe_zero (one_div_nonneg.mpr p.dp.le)
    (div_le_self zero_le_one p.d_ge)
  simpa [div_eq_mul_inv, mul_comm] using h

theorem safe_wide : Safe p (-2+1/p.d) (2*q/p.d) := by
  have h₀ : (-p.T*p.α-(-2))^2 + (-p.T*p.β-0)^2 < p.T^2+4 := by
    linarith only [p.ab_weighted,mul_pos p.Tp p.ap]
  have h := Safe.reduce p.safe_rise h₀ (one_div_nonneg.mpr p.dp.le)
    (div_le_self zero_le_one p.d_ge)
  convert h using 1 <;> ring

end Params

namespace Base
variable {p : Params} {x y : ℝ}

/-- Lemma 17. -/
theorem safe (h : Base p x y) : Safe p x y := by
  cases h with
  | zero => exact Safe.of_lt p.safe_zero
  | rise => exact p.safe_rise
  | fall => exact p.safe_fall
  | small => exact p.safe_small
  | large => exact p.safe_large
  | first => exact Safe.of_lt p.safe_first
  | low => exact p.safe_low
  | wide => exact p.safe_wide

theorem box (h : Base p x y) :
    -2 ≤ x ∧ x ≤ 1 ∧ -p.R ≤ y ∧ y < 2.53 := by
  have h₁ := div_le_self zero_le_one p.d_ge
  have h₂ := div_le_self zero_le_one p.D_ge
  have h₃ := div_le_self p.Rp.le p.D_ge
  have h₄ := div_le_self q_twice_pos.le p.d_ge
  have h₅ := div_pos q_twice_pos p.dp
  have h₆ := div_pos p.Rp p.Dp
  have h₇ := one_div_pos.mpr p.dp
  have h₈ := one_div_pos.mpr p.Dp
  have t₁ := p.Rq
  have t₂ := p.Ru'
  have t₃ := p.eh
  have t₄ := p.ep
  have t₅ := p.up
  have t₆ := p.uu
  have t₇ := q_upper
  have t₈ := q_lower
  have t₉ := mul_nonneg p.ep p.up.le
  cases h <;> refine ⟨?_,?_,?_,?_⟩ <;> (try rw [neg_div]) <;> linarith

end Base
end GP.Even.Slope
