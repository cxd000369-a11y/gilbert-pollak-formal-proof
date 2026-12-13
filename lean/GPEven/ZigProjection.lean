import GPEven.ZigFrame

/-!
# Calibration and rigidity for a fixed chain ordering

Work in coordinates rotated by the common angle in (5.3). Unit projections
onto the consecutive main directions and the side directions telescope.
The equality proof also permits coincident successive nodes.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

def axial (i : ℕ) (x y : Plane) :=
  q * (y 0 - x 0) + eps i / 2 * (y 1 - x 1)

def side (i : ℕ) (x y : Plane) :=
  -eps i * (y 1 - x 1)

def score (N : ℕ) (P : ℕ → Plane) :=
  ∑ i ∈ range N, axial i (P i) (P (i+1))

theorem axial_pythag (i : ℕ) (x y : Plane) :
    dist x y ^ 2 = axial i x y ^ 2 +
      (q * (y 1 - x 1) - eps i / 2 * (y 0 - x 0))^2 := by
  rw [dist_sq,axial]
  rcases eps_cases i with h|h <;> rw [h] <;>
    linear_combination -((y 0 - x 0)^2 + (y 1 - x 1)^2) * q_sq

theorem side_pythag (i : ℕ) (x y : Plane) :
    dist x y ^ 2 = side i x y ^ 2 + (y 0 - x 0)^2 := by
  rw [dist_sq,side,mul_pow,neg_sq,eps_sq]
  ring

theorem axial_le (i : ℕ) (x y : Plane) : axial i x y ≤ dist x y := by
  have h := dist_nonneg (x:=x) (y:=y)
  nlinarith only [h,axial_pythag i x y,sq_nonneg (q*(y 1-x 1)-eps i/2*(y 0-x 0))]

theorem side_le (i : ℕ) (x y : Plane) : side i x y ≤ dist x y := by
  have h := dist_nonneg (x:=x) (y:=y)
  nlinarith only [h,side_pythag i x y,sq_nonneg (y 0-x 0)]

theorem axial_eq {i : ℕ} {x y : Plane} (h : x 0 ≤ y 0)
    (hu : q * (y 1 - x 1) = eps i / 2 * (y 0 - x 0)) :
    axial i x y = dist x y := by
  have ha : q * axial i x y = y 0 - x 0 := by
    rw [axial]
    linear_combination (y 0 - x 0) * q_sq + (y 0 - x 0)/4 * eps_sq i + eps i/2 * hu
  have hnon : 0 ≤ axial i x y := by
    apply nonneg_of_mul_nonneg_right _ q_pos
    rw [ha]
    exact sub_nonneg.mpr h
  apply (sq_eq_sq₀ hnon dist_nonneg).mp
  rw [axial_pythag i,hu,sub_self,zero_pow (by decide),add_zero]

theorem side_eq {i : ℕ} {x y : Plane} (h : x 0 = y 0)
    (hu : 0 ≤ side i x y) : side i x y = dist x y := by
  apply (sq_eq_sq₀ hu dist_nonneg).mp
  rw [side_pythag i,h,sub_self,zero_pow (by decide),add_zero]

def residual (i : ℕ) (P Z : ℕ → Plane) :=
  q * (P i 0 - Z i 0) - eps i / 2 * (P i 1 - Z i 1)

theorem projection_step (P Z : ℕ → Plane) (i : ℕ) :
    axial i (P i) (P (i+1)) - axial i (Z i) (Z (i+1)) - side i (Z i) (P i) =
      residual (i+1) P Z - residual i P Z := by
  rw [axial,axial,side,residual,residual,eps_succ]
  ring

variable {N : ℕ} {P Z W : ℕ → Plane}

theorem projection_sum (hz : Z 0 = P 0) (hn : Z N = P N) :
    score N P = score N Z + ∑ i ∈ range (N+1), side i (Z i) (P i) := by
  have hu : (∑ i ∈ range N, (residual (i+1) P Z - residual i P Z)) =
      residual N P Z - residual 0 P Z := sum_range_sub (fun i => residual i P Z) N
  simp_rw [←projection_step] at hu
  simp only [sum_sub_distrib,residual,hn,hz,sub_self,mul_zero] at hu
  rw [score,score,sum_range_succ]
  have hd : side N (Z N) (P N) = 0 := by simp [side,hn]
  linarith only [hu,hd]

theorem score_le (hz : Z 0 = P 0) (hn : Z N = P N) :
    score N P ≤ chainLength N P Z := by
  rw [projection_sum hz hn]
  exact add_le_add (sum_le_sum fun i _ => axial_le i _ _) (sum_le_sum fun i _ => side_le i _ _)

theorem score_eq (hz : Z 0 = P 0) (hn : Z N = P N)
    (ha : ∀ i < N, axial i (Z i) (Z (i+1)) = dist (Z i) (Z (i+1)))
    (hs : ∀ i ≤ N, side i (Z i) (P i) = dist (Z i) (P i)) :
    score N P = chainLength N P Z := by
  rw [projection_sum hz hn,chainLength,score]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i hi => ha i (mem_range.mp hi)))
    (sum_congr rfl (fun i hi => hs i (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem projection_equalities (hz : Z 0 = P 0) (hn : Z N = P N)
    (hl : chainLength N P Z ≤ score N P) :
    (∀ i < N, q * (Z (i+1) 1 - Z i 1) = eps i / 2 * (Z (i+1) 0 - Z i 0)) ∧
    (∀ i ≤ N, Z i 0 = P i 0) := by
  let a (i : ℕ) := dist (Z i) (Z (i+1)) - axial i (Z i) (Z (i+1))
  let b (i : ℕ) := dist (Z i) (P i) - side i (Z i) (P i)
  have ha (i : ℕ) (_ : i ∈ range N) : 0 ≤ a i := sub_nonneg.mpr (axial_le i _ _)
  have hb (i : ℕ) (_ : i ∈ range (N+1)) : 0 ≤ b i := sub_nonneg.mpr (side_le i _ _)
  have h : (∑ i ∈ range N, a i) + ∑ i ∈ range (N+1), b i ≤ 0 := by
    rw [projection_sum hz hn,score,chainLength] at hl
    dsimp only [a,b]
    rw [sum_sub_distrib,sum_sub_distrib]
    linarith only [hl]
  constructor
  · have hu : (∑ i ∈ range N, a i) = 0 := by
      linarith only [h,sum_nonneg ha,sum_nonneg hb]
    intro i hi
    have he := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg ha).mp hu i (mem_range.mpr hi))
    have hk := axial_pythag i (Z i) (Z (i+1))
    rw [he] at hk
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hk]))
  · have hu : (∑ i ∈ range (N+1), b i) = 0 := by
      linarith only [h,sum_nonneg ha,sum_nonneg hb]
    intro i hi
    have he := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hb).mp hu i (mem_range.mpr (by omega)))
    have hk := side_pythag i (Z i) (P i)
    rw [he] at hk
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hk]))).symm

theorem score_unique (hz : Z 0 = P 0) (hz' : Z N = P N)
    (hw : W 0 = P 0) (hw' : W N = P N)
    (hlz : chainLength N P Z ≤ score N P) (hlw : chainLength N P W ≤ score N P) :
    ∀ i ≤ N, Z i = W i := by
  obtain ⟨ha,hx⟩ := projection_equalities hz hz' hlz
  obtain ⟨hb,hy⟩ := projection_equalities hw hw' hlw
  intro i hi
  induction i with
  | zero => exact hz.trans hw.symm
  | succ i ih =>
    have hz₀ := ih (by omega)
    ext k
    fin_cases k
    · exact (hx _ hi).trans (hy _ hi).symm
    change Z (i+1) 1 = W (i+1) 1
    have e := ha i hi
    have f := hb i hi
    rw [hz₀,hx _ hi] at e
    rw [hy _ hi] at f
    apply mul_left_cancel₀ q_pos.ne'
    linarith only [e,f]

end GP.Zig
