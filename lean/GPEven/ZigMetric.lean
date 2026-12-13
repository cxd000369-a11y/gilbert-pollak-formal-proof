import GPEven.ZigModel
import GP.ChordVertex
import GP.MotionBasic

/-!
# Chords of a single-cut sequence

The squared length separates into the unshifted chord, the squared translation,
and a mixed term. This gives the measurement of every chord and the complete
tight edge graph independently of the network inequality.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (y 0 - x 0)^2 + (y 1 - x 1)^2 := by
  rw [dist_comm,EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq,sq_abs]

theorem gap_sq (t : ℝ) : gap t ^ 2 = 1 + 2*q*t + t^2 := by
  rw [gap,Real.sq_sqrt (by positivity)]
  linarith only [q_sq]

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := Real.sqrt_nonneg _

theorem one_le_gap {t : ℝ} (ht : 0 ≤ t) : 1 ≤ gap t := by
  apply (sq_le_sq₀ zero_le_one (gap_nonneg t)).mp
  rw [gap_sq]
  nlinarith [q_pos]

theorem one_lt_gap {t : ℝ} (ht : 0 < t) : 1 < gap t := by
  apply (sq_lt_sq₀ zero_le_one (gap_nonneg t)).mp
  rw [gap_sq]
  nlinarith [q_pos]

@[simp] theorem gap_zero : gap 0 = 1 := by
  apply (sq_eq_sq₀ (gap_nonneg 0) zero_le_one).mp
  rw [gap_sq]
  ring

theorem gap_inv {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (gap t ^ 2 - 1/4) = q+t := by
  rw [gap,Real.sq_sqrt (by positivity),add_sub_cancel_right,
    Real.sqrt_sq (add_nonneg q_pos.le ht)]

theorem gap_root {L : ℝ} (hl : 1 ≤ L) :
    gap (Real.sqrt (L^2-1/4) - q) = L := by
  rw [gap,add_sub_cancel,Real.sq_sqrt (by nlinarith),sub_add_cancel,
    Real.sqrt_sq (by linarith)]

theorem root_pos {L : ℝ} (hl : 1 < L) :
    0 < Real.sqrt (L^2-1/4) - q := by
  apply sub_pos.mpr
  apply (sq_lt_sq₀ q_pos.le (Real.sqrt_nonneg _)).mp
  rw [q_sq,Real.sq_sqrt (by nlinarith)]
  nlinarith

variable {j i a b c : ℕ} {t : ℝ}

theorem moved_step (j : ℕ) (t : ℝ) (i : ℕ) :
    moved j t (i+1) - moved j t i = if i = j then t else 0 := by
  unfold moved
  split_ifs <;> first | omega | ring

theorem step_x (j : ℕ) (t : ℝ) (i : ℕ) :
    point j t (i+1) 0 - point j t i 0 = 1/2 + q * (if i=j then t else 0) := by
  rw [←moved_step,point_x,point_x,Nat.cast_add,Nat.cast_one]
  ring

theorem step_y (j : ℕ) (t : ℝ) (i : ℕ) :
    point j t (i+1) 1 - point j t i 1 = eps i * (q + (if i=j then t else 0)/2) := by
  have h : eps j * (moved j t (i+1) - moved j t i) = eps i * (if i=j then t else 0) := by
    rw [moved_step]
    by_cases e : i=j
    · rw [e]
    simp [e]
  rw [point_y,point_y,phase_succ]
  unfold eps at h ⊢
  linarith only [h]

/-- The orientation of successive consecutive triples alternates. -/
theorem step_cross (j : ℕ) (t : ℝ) (i : ℕ) :
    -eps i * Motion.cross (point j t (i+1) - point j t i)
        (point j t (i+2) - point j t (i+1)) =
      q + (if i=j then t else 0) + (if i+1=j then t else 0) := by
  unfold Motion.cross
  simp only [PiLp.sub_apply]
  rw [step_x,step_y _ _ (i+1),step_y,step_x _ _ (i+1),eps_succ]
  have h := congrArg (fun z : ℝ => z*t) q_sq
  dsimp only at h
  rcases eps_cases i with he|he <;> rw [he] <;>
    split_ifs <;> first | omega | linarith only [h]

theorem step_cross_pos (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    0 < -eps i * Motion.cross (point j t (i+1) - point j t i)
      (point j t (i+2) - point j t (i+1)) := by
  rw [step_cross]
  split_ifs <;> linarith [q_pos]

theorem sep_self (j : ℕ) (t : ℝ) (i : ℕ) : sep j t i i = 0 := by simp [sep]

theorem sep_symm (j : ℕ) (t : ℝ) (a b : ℕ) : sep j t a b = sep j t b a := by
  unfold sep
  split_ifs <;> first | omega | rfl

theorem sep_le_gap (j : ℕ) (ht : 0 ≤ t) (a b : ℕ) : sep j t a b ≤ gap t := by
  unfold sep
  split_ifs <;> first | exact gap_nonneg _ | exact one_le_gap ht | exact le_rfl

theorem one_le_sep (j : ℕ) (ht : 0 ≤ t) (hab : a ≠ b) : 1 ≤ sep j t a b := by
  rw [sep,if_neg hab]
  split <;> first | exact le_rfl | exact one_le_gap ht

theorem sep_nonneg (j : ℕ) (t : ℝ) (a b : ℕ) : 0 ≤ sep j t a b := by
  unfold sep
  split_ifs <;> first | exact gap_nonneg _ | exact zero_le_one | exact le_rfl

theorem sep_tri (j : ℕ) (ht : 0 ≤ t) (a b c : ℕ) :
    sep j t a b ≤ max (sep j t a c) (sep j t c b) := by
  by_cases h : a = b
  · rw [h,sep_self]
    exact (sep_nonneg _ _ _ _).trans (le_max_left _ _)
  by_cases hc : a = c
  · rw [hc]
    exact le_max_right _ _
  by_cases hc' : c = b
  · rw [hc']
    exact le_max_left _ _
  rw [sep,if_neg h,sep,if_neg hc,sep,if_neg hc']
  split_ifs <;> first | omega | simp [max_eq_right (one_le_gap ht),max_eq_left (one_le_gap ht),
    one_le_gap ht]


theorem sep_sq (j : ℕ) (t : ℝ) (hab : a < b) :
    sep j t a b ^ 2 = 1 + 2*q*(moved j t b - moved j t a)
      + (moved j t b - moved j t a)^2 := by
  rw [sep,if_neg hab.ne]
  unfold moved
  split_ifs <;> first | omega | simp [gap_sq]

/-- Exact squared distance expansion. -/
theorem chord_sq (j : ℕ) (t : ℝ) (a b : ℕ) :
    dist (point j t a) (point j t b) ^ 2 =
      ((b:ℝ) - a)^2/4 + (q*(phase b - phase a))^2
        + (moved j t b - moved j t a)^2
        + q * (moved j t b - moved j t a) * ((b:ℝ) - a + eps j * (phase b - phase a)) := by
  have hu := congrArg (fun z : ℝ => z * (moved j t b - moved j t a)^2) q_sq
  have hv := congrArg (fun z : ℝ => z * (moved j t b - moved j t a)^2) (eps_sq j)
  dsimp only at hu hv
  rw [dist_sq,point_x,point_x,point_y,point_y]
  linarith only [hu,hv]

theorem chord_step (j : ℕ) (t : ℝ) (i : ℕ) :
    dist (point j t i) (point j t (i+1)) = sep j t i (i+1) := by
  apply (sq_eq_sq₀ dist_nonneg (sep_nonneg _ _ _ _)).mp
  rw [sep_sq j t (Nat.lt_succ_self i),dist_sq,step_x,step_y,moved_step,mul_pow,eps_sq]
  have hu := congrArg (fun z : ℝ => z * (if i=j then t else 0)^2) q_sq
  dsimp only at hu
  linarith only [q_sq,hu]

theorem chord_pair (j : ℕ) (t : ℝ) (i : ℕ) :
    dist (point j t i) (point j t (i+2)) = sep j t i (i+2) := by
  apply (sq_eq_sq₀ dist_nonneg (sep_nonneg _ _ _ _)).mp
  have hp : phase (i+2) = phase i := by
    change phase (i+1+1) = _
    rw [phase_succ,phase_succ,sub_sub_cancel]
  rw [sep_sq j t (show i < i+2 by omega),chord_sq,hp,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem chord_strict (j : ℕ) (ht : 0 ≤ t) (hab : a+2 < b) :
    sep j t a b < dist (point j t a) (point j t b) := by
  apply (sq_lt_sq₀ (sep_nonneg _ _ _ _) dist_nonneg).mp
  rw [sep_sq j t (show a < b by omega),chord_sq]
  have hab' : (a:ℝ) + 3 ≤ b := by exact_mod_cast (show a+3 ≤ b by omega)
  have hsq : 1 < ((b:ℝ)-a)^2 / 4 := by nlinarith
  have hm : 0 ≤ moved j t b - moved j t a := by
    unfold moved
    split_ifs <;> first | omega | linarith
  have hp : -1 ≤ eps j * (phase b - phase a) := by
    rcases eps_cases j with he|he <;> rcases phase_cases b with hb|hb <;>
      rcases phase_cases a with ha|ha <;> norm_num [he,hb,ha]
  have hu : 2 ≤ (b:ℝ) - a + eps j * (phase b - phase a) := by linarith
  linarith only [hsq,sq_nonneg (q * (phase b - phase a)),
    mul_le_mul_of_nonneg_left hu (mul_nonneg q_pos.le hm)]

theorem point_dist (j : ℕ) (ht : 0 ≤ t) (a b : ℕ) :
    sep j t a b ≤ dist (point j t a) (point j t b) := by
  wlog h : a ≤ b generalizing a b
  · rw [dist_comm,sep_symm]
    exact this b a (le_of_not_ge h)
  rcases (show a=b ∨ b=a+1 ∨ b=a+2 ∨ a+2<b by omega) with rfl|rfl|rfl|hp
  · rw [dist_self,sep_self]
  · exact (chord_step j t a).ge
  · exact (chord_pair j t a).ge
  exact (chord_strict j ht hp).le

theorem point_tight {j a b : ℕ} {t : ℝ} (ht : 0 ≤ t) (hab : a < b) :
    dist (point j t a) (point j t b) = sep j t a b ↔ b ≤ a+2 := by
  constructor
  · intro h
    exact le_of_not_gt (fun h' => (chord_strict j ht h').ne h.symm)
  intro h
  rcases (show b=a+1 ∨ b=a+2 by omega) with rfl|rfl
  · exact chord_step _ _ _
  exact chord_pair _ _ _

theorem point_inj (j : ℕ) (ht : 0 ≤ t) : Function.Injective (point j t) := by
  intro a b h
  by_contra he
  have hu := (one_le_sep j ht he).trans (point_dist j ht a b)
  rw [h,dist_self] at hu
  exact not_le.mpr zero_lt_one hu

end GP.Zig
