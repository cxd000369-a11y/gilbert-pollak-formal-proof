import GPEven.ZigTilt

/-!
# Explicit positive realization of the chain

Equation (5.4) is used as a closed formula for the signed vertical offset.
The main-direction equality is then verified by differencing consecutive
offsets, including at the cut itself.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

def accum (j : ℕ) (t : ℝ) (i : ℕ) : ℝ := q*i + moved j t i

def offset (N j : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  sn N t / q * (amount (N+1) t * phase i - accum j t i)

def branch (N j : ℕ) (t : ℝ) (i : ℕ) : Plane :=
  !₂[tip N j t i 0, tip N j t i 1 - offset N j t i]

theorem branch_x (N j : ℕ) (t : ℝ) (i : ℕ) :
    branch N j t i 0 = tip N j t i 0 := rfl
theorem branch_y (N j : ℕ) (t : ℝ) (i : ℕ) :
    branch N j t i 1 = tip N j t i 1 - offset N j t i := rfl

variable {N j i : ℕ} {t : ℝ}

theorem accum_zero (j : ℕ) (t : ℝ) : accum j t 0 = 0 := by
  simp [accum,moved]

theorem accum_last (hj : j < N) (t : ℝ) : accum j t N = amount (N+1) t := by
  rw [accum,amount_succ,moved,if_pos hj]

theorem accum_diff (j : ℕ) (t : ℝ) (i : ℕ) :
    accum j t (i+1) - accum j t i = q + (if i=j then t else 0) := by
  rw [accum,accum,Nat.cast_add,Nat.cast_one,←moved_step]
  ring

theorem accum_mono (j : ℕ) (ht : 0 ≤ t) : StrictMono (accum j t) := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply sub_pos.mp
  rw [accum_diff]
  split <;> linarith [q_pos]

theorem offset_zero (N j : ℕ) (t : ℝ) : offset N j t 0 = 0 := by
  simp [offset,accum_zero]

theorem offset_last (he : Even (N+1)) (hj : j < N) (t : ℝ) :
    offset N j t N = 0 := by
  rw [offset,phase_last he,accum_last hj,mul_one,sub_self,mul_zero]

theorem branch_eq_of_offset (h : offset N j t i = 0) :
    branch N j t i = tip N j t i := by
  ext k
  fin_cases k
  · exact branch_x _ _ _ _
  change branch N j t i 1 = _
  rw [branch_y,h,sub_zero]
  rfl

theorem branch_zero (N j : ℕ) (t : ℝ) : branch N j t 0 = tip N j t 0 :=
  branch_eq_of_offset (offset_zero N j t)

theorem branch_last (he : Even (N+1)) (hj : j < N) (t : ℝ) :
    branch N j t N = tip N j t N := branch_eq_of_offset (offset_last he hj t)

theorem offset_diff (N j : ℕ) (t : ℝ) (i : ℕ) :
    q * (offset N j t (i+1) - offset N j t i) =
      eps i / 2 * co N t - sn N t * (q + (if i=j then t else 0)) := by
  rw [offset,offset,←mul_sub,←mul_assoc,mul_div_cancel₀ _ q_pos.ne',
    co_sn,eps,phase_succ,←accum_diff]
  ring

theorem branch_step (N j : ℕ) (t : ℝ) (i : ℕ) :
    q * (branch N j t (i+1) 1 - branch N j t i 1) =
      eps i / 2 * (branch N j t (i+1) 0 - branch N j t i 0) := by
  rw [branch_y,branch_y,branch_x,branch_x]
  linarith only [offset_diff N j t i,tip_vertical N j t i]

theorem branch_strict (hN : 3 ≤ N) (ht : 0 ≤ t) (j : ℕ) :
    StrictMono (fun i => branch N j t i 0) := tip_mono hN ht j

theorem side_pos (hj : j < N) (ht : 0 ≤ t) (h₀ : 0 < i) (hi : i < N) :
    0 < side i (branch N j t i) (tip N j t i) := by
  rw [side,branch_y,sub_sub_cancel,offset,eps]
  have hsp := div_pos (sn_pos N t) q_pos
  rcases phase_cases i with h|h
  · have hp : 0 < accum j t i := by simpa only [accum_zero] using accum_mono j ht h₀
    rw [h,mul_zero,mul_zero,sub_zero,zero_sub,mul_neg,neg_mul,one_mul,neg_neg]
    exact mul_pos hsp hp
  have hp : accum j t i < amount (N+1) t := by simpa only [accum_last hj] using accum_mono j ht hi
  rw [h,mul_one,mul_one,show -((1:ℝ)-2) = 1 by norm_num,one_mul]
  exact mul_pos hsp (sub_pos.mpr hp)

theorem branch_axial (hN : 3 ≤ N) (ht : 0 ≤ t) (j i : ℕ) :
    axial i (branch N j t i) (branch N j t (i+1)) =
      dist (branch N j t i) (branch N j t (i+1)) :=
  axial_eq (tip_right hN ht j i).le (branch_step N j t i)

theorem branch_side (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t) (hi : i ≤ N) :
    side i (branch N j t i) (tip N j t i) = dist (branch N j t i) (tip N j t i) := by
  apply side_eq (branch_x _ _ _ _)
  rcases hi.eq_or_lt with rfl|hi
  · simp [branch_last he hj,side]
  rcases Nat.eq_zero_or_pos i with rfl|h₀
  · simp [branch_zero,side]
  exact (side_pos hj ht h₀ hi).le

theorem branch_length (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t) :
    chainLength N (tip N j t) (branch N j t) = target N t :=
  (score_eq (branch_zero N j t) (branch_last he hj t)
    (fun i _ => branch_axial hN ht j i) (fun _ hi => branch_side he hj ht hi)).symm.trans
      (tip_score he hj t)

theorem branch_pos (hN : 3 ≤ N) (ht : 0 ≤ t) (j i : ℕ) :
    0 < dist (branch N j t i) (branch N j t (i+1)) :=
  dist_pos.mpr (fun h => ((branch_strict hN ht j) (Nat.lt_succ_self i)).ne (congrArg (fun p : Plane => p 0) h))

theorem branch_side_pos (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t)
    (h₀ : 0 < i) (hi : i < N) : 0 < dist (branch N j t i) (tip N j t i) :=
  (side_pos hj ht h₀ hi).trans_eq (branch_side he hj ht hi.le)

end GP.Zig
