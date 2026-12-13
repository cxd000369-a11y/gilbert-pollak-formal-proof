import GPEven.ZigProjection

/-!
# The common rotation and the value of the calibration

The cosine and sine are algebraic parameters. Rotating clockwise makes
the side rods vertical. The main-path projection of the rotated terminals
is exactly the square root in the lower bound.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

def target (N : ℕ) (t : ℝ) := Real.sqrt ((amount (N+1) t)^2 + 1/4)
def co (N : ℕ) (t : ℝ) := amount (N+1) t / target N t
def sn (N : ℕ) (t : ℝ) := (1/2) / target N t

theorem amount_succ (N : ℕ) (t : ℝ) : amount (N+1) t = q * N + t := by
  simp [amount]

theorem target_pos (N : ℕ) (t : ℝ) : 0 < target N t := by
  unfold target
  positivity

theorem target_sq (N : ℕ) (t : ℝ) : target N t ^ 2 = (amount (N+1) t)^2 + 1/4 :=
  Real.sq_sqrt (by positivity)

theorem sn_pos (N : ℕ) (t : ℝ) : 0 < sn N t := div_pos (by norm_num) (target_pos _ _)

theorem co_sn (N : ℕ) (t : ℝ) : co N t = 2 * amount (N+1) t * sn N t := by
  unfold co sn
  ring

theorem co_sq_add_sn_sq (N : ℕ) (t : ℝ) : co N t ^ 2 + sn N t ^ 2 = 1 := by
  rw [co,sn,div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero 2 (target_pos _ _).ne'),target_sq]
  ring

def tilt (N : ℕ) (t : ℝ) : Plane ≃ Plane := turn (co N t) (sn N t) (co_sq_add_sn_sq N t)

theorem tilt_scales (N : ℕ) (t : ℝ) : Scales 1 (tilt N t) := by
  intro x y
  rw [one_mul]
  exact rot_dist (co_sq_add_sn_sq N t) x y

theorem untilt_scales (N : ℕ) (t : ℝ) : Scales 1 (tilt N t).symm := by
  simpa only [inv_one] using (tilt_scales N t).symm zero_lt_one

def tip (N j : ℕ) (t : ℝ) : ℕ → Plane := tilt N t ∘ point j t

theorem tip_x (N j : ℕ) (t : ℝ) (i : ℕ) :
    tip N j t i 0 = co N t * point j t i 0 + sn N t * point j t i 1 := rfl
theorem tip_y (N j : ℕ) (t : ℝ) (i : ℕ) :
    tip N j t i 1 = co N t * point j t i 1 - sn N t * point j t i 0 := rfl

theorem tip_x_diff (N j : ℕ) (t : ℝ) (i : ℕ) :
    tip N j t (i+1) 0 - tip N j t i 0 =
      co N t * (1/2 + q * (if i=j then t else 0)) +
        sn N t * (eps i * (q + (if i=j then t else 0)/2)) := by
  rw [tip_x,tip_x,← step_x,← step_y]
  ring

theorem tip_y_diff (N j : ℕ) (t : ℝ) (i : ℕ) :
    tip N j t (i+1) 1 - tip N j t i 1 =
      co N t * (eps i * (q + (if i=j then t else 0)/2)) -
        sn N t * (1/2 + q * (if i=j then t else 0)) := by
  rw [tip_y,tip_y,← step_x,← step_y]
  ring

theorem tip_axial (N j : ℕ) (t : ℝ) (i : ℕ) :
    axial i (tip N j t i) (tip N j t (i+1)) =
      co N t * (q + (if i=j then t else 0)) + sn N t / 2 * eps i := by
  rw [axial,tip_x_diff,tip_y_diff]
  rcases eps_cases i with he|he
  · rw [he]
    linear_combination (co N t * (if i=j then t else 0) + sn N t) * q_sq
  · rw [he]
    linear_combination (co N t * (if i=j then t else 0) - sn N t) * q_sq

theorem tip_vertical (N j : ℕ) (t : ℝ) (i : ℕ) :
    q * (tip N j t (i+1) 1 - tip N j t i 1) -
      eps i / 2 * (tip N j t (i+1) 0 - tip N j t i 0) =
      eps i / 2 * co N t - sn N t * (q + (if i=j then t else 0)) := by
  rw [tip_x_diff,tip_y_diff]
  rcases eps_cases i with he|he
  · rw [he]
    linear_combination (co N t - sn N t * (if i=j then t else 0)) * q_sq
  · rw [he]
    linear_combination (-co N t - sn N t * (if i=j then t else 0)) * q_sq

variable {N j i : ℕ} {t : ℝ}

theorem phase_last (he : Even (N+1)) : phase N = 1 := by
  have h : (N+1)%2 = 0 := Nat.even_iff.mp he
  have h' : N%2=1 := by omega
  simp [phase,h']

theorem eps_sum (he : Even (N+1)) : ∑ i ∈ range N, eps i = 1 := by
  have e (i : ℕ) : eps i = phase (i+1) - phase i := by
    rw [eps,phase_succ]
    ring
  simp_rw [e]
  rw [sum_range_sub,phase_last he,phase_zero,sub_zero]

theorem tip_score (he : Even (N+1)) (hj : j < N) (t : ℝ) :
    score N (tip N j t) = target N t := by
  unfold score
  simp_rw [tip_axial]
  rw [sum_add_distrib,←mul_sum,←mul_sum,eps_sum he,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,sum_ite_eq',if_pos (mem_range.mpr hj)]
  rw [show (N:ℝ)*q+t=amount (N+1) t by rw [amount_succ,mul_comm],co,sn]
  rw [div_mul_eq_mul_div,
    show (1/2) / target N t / 2 * 1 = (1/4) / target N t by ring, ←add_div,
    div_eq_iff (target_pos N t).ne']
  linarith only [target_sq N t]

theorem amount_ge (hN : 3 ≤ N) (ht : 0 ≤ t) : 3*q ≤ amount (N+1) t := by
  have h : (3:ℝ) ≤ N := by exact_mod_cast hN
  rw [amount_succ]
  linarith only [ht,mul_le_mul_of_nonneg_left h q_pos.le]

theorem co_gt (hN : 3 ≤ N) (ht : 0 ≤ t) : sn N t * q < co N t / 2 := by
  rw [co_sn]
  have ha : q < amount (N+1) t := by linarith [amount_ge hN ht,q_pos]
  linarith only [mul_lt_mul_of_pos_left ha (sn_pos N t)]

theorem co_q_gt (hN : 3 ≤ N) (ht : 0 ≤ t) : sn N t / 2 < co N t * q := by
  have hx := mul_lt_mul_of_pos_right (co_gt hN ht) q_pos
  have hq := congrArg (fun z : ℝ => sn N t * z) q_sq
  dsimp only at hq
  linarith only [hq,hx,sn_pos N t]

theorem tip_right (hN : 3 ≤ N) (ht : 0 ≤ t) (j i : ℕ) :
    tip N j t i 0 < tip N j t (i+1) 0 := by
  apply sub_pos.mp
  rw [tip_x_diff]
  have h₀ : (0:ℝ) ≤ (if i=j then t else 0) := by split <;> first | exact le_rfl | exact ht
  have h₁ : 0 < sn N t * q := mul_pos (sn_pos _ _) q_pos
  have h₂ := mul_le_mul_of_nonneg_right (co_q_gt hN ht).le h₀
  have h₃ := mul_nonneg (sn_pos N t).le h₀
  rcases eps_cases i with e|e <;> rw [e] <;>
    linarith only [co_gt hN ht,h₁,h₂,h₃]

theorem tip_mono (hN : 3 ≤ N) (ht : 0 ≤ t) (j : ℕ) :
    StrictMono (fun i => tip N j t i 0) :=
  strictMono_nat_of_lt_succ (tip_right hN ht j)

end GP.Zig
