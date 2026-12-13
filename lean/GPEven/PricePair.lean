import GP.ChordVertex
import Mathlib.Tactic.FieldSimp

/-! Algebraic proof of the chain separation in (1.3), without differentiation. -/

noncomputable section
namespace GP.Ultra
open GP135

variable {t r a b : ℝ}

theorem pair_denom (ht : 0 < t) (hr : t < r) : 0 < 4 * r^2 - t^2 := by
  nlinarith only [sq_nonneg r, (sq_lt_sq₀ ht.le (ht.trans hr).le).mpr hr]

theorem ordinary_pair_strict (ht : 0 < t) (hr : t < r) :
    (q*t)^2/t^2 + (q*r)^2/(4*r^2-t^2) < 1 := by
  rw [mul_pow,mul_pow,q_sq,mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (pair_denom ht hr)]
  linarith only [(sq_lt_sq₀ ht.le (ht.trans hr).le).mpr hr]

theorem pair_upper_sq (ht : 0 < t) (hr : t < r)
    (ha : q*t ≤ a) (hp : a^2/t^2 + b^2/(4*r^2-t^2) ≤ 1) :
    b^2 ≤ r^2 - t^2/4 := by
  have hq : (3:ℝ)/4 ≤ a^2/t^2 := by
    rw [le_div_iff₀ (pow_pos ht _),← q_sq,← mul_pow]
    exact pow_le_pow_left₀ (mul_pos q_pos ht).le ha _
  have h : b^2/(4*r^2-t^2) ≤ 1/4 := by linarith only [hp,hq]
  linarith only [(div_le_iff₀ (pair_denom ht hr)).mp h]

theorem pair_low_sq (ht : 0 < t) (hr : t < r)
    (hp : a^2/t^2 + b^2/(4*r^2-t^2) ≤ 1) :
    a^2 ≤ t^2 := by
  have h : a^2/t^2 ≤ 1 := by
    linarith only [hp, div_nonneg (sq_nonneg b) (pair_denom ht hr).le]
  simpa only [one_mul] using (div_le_iff₀ (pow_pos ht _)).mp h

theorem pair_gap (ht : 0 < t) (hr : t < r)
    (hb : q*r ≤ b)
    (hp : a^2/t^2 + b^2/(4*r^2-t^2) ≤ 1) :
    (4 * Real.sqrt 3 / 9) * (r - t) ≤ b - a := by
  have hd := pair_denom ht hr
  have hq : (q*r)^2 ≤ b^2 := pow_le_pow_left₀ (mul_pos q_pos (ht.trans hr)).le hb _
  rw [mul_pow,q_sq] at hq
  have hu : a^2 / t^2 + ((3:ℝ)/4 * r^2)/(4*r^2-t^2) ≤ 1 :=
    (add_le_add_left (div_le_div_of_nonneg_right hq hd.le) _).trans hp
  rw [← le_sub_iff_add_le, div_le_iff₀ (pow_pos ht _)] at hu
  have hu' : (a^2 - (q*t)^2) * (4*r^2-t^2) ≤ (r-t)*(r+t)*t^2/4 := by
    rw [mul_pow,q_sq]
    have hh := mul_le_mul_of_nonneg_right hu hd.le
    rw [show (1 - 3 / 4 * r^2 / (4*r^2-t^2)) * t^2 * (4*r^2-t^2) =
        (4*r^2-t^2 - 3 / 4 * r^2) * t^2 by
      rw [mul_right_comm,sub_mul,one_mul,div_mul_cancel₀ _ hd.ne']] at hh
    linarith only [hh]

  have hc : 3*(r+t)*t ≤ 2*(4*r^2-t^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr.le)
      (show 0 ≤ 8*r+5*t from by linarith only [ht,hr])]
  have he : (r-t)*(r+t)*t^2/4 ≤ q/9*(r-t) * (2*q*t) * (4*r^2-t^2) := by
    rw [show q/9*(r-t) * (2*q*t) * (4*r^2-t^2)
        = 2*q^2/9*(r-t)*t*(4*r^2-t^2) by ring,q_sq]
    linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sub_nonneg.mpr hr.le) ht.le)]
  have hdiff : a-q*t ≤ q/9*(r-t) := by
    have hw : 0 < 2*q*t*(4*r^2-t^2) := mul_pos (mul_pos (mul_pos (by norm_num) q_pos) ht) hd
    apply le_of_mul_le_mul_right _ hw
    rw [← mul_assoc (a-q*t) (2*q*t),← mul_assoc (q/9*(r-t)) (2*q*t)]
    apply le_trans _ (hu'.trans he)
    apply mul_le_mul_of_nonneg_right _ hd.le
    linarith only [sq_nonneg (a-q*t)]
  have hcoef : 4 * Real.sqrt 3 / 9 = 8*q/9 := by unfold q; ring
  rw [hcoef]
  linarith only [hdiff,hb]

end GP.Ultra
