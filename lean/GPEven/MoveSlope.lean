import GPEven.MoveRates
import GP.MotionSlope

/-!
# One-sided and two-sided slopes at an open pin

The one-sided estimate applies even at a peak. The input uses the actual
table and its actual supports. Slopes in the input are with respect to the
affine parameter, while the conclusion divides by the length of the base.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Trial Finset Filter Topology
open scoped RealInnerProductSpace

private theorem touch_right {p z d : Plane} {b : ℝ} (hz : z ≠ p)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → dist p z + t*b ≤ dist (p + t • d) z) :
    b ≤ ⟪arm z p,d⟫ := by
  have hl := dist_pos.mpr hz.symm
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < dist p z + t*b :=
    continuousAt_const.eventually_lt (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by simpa using hl)
  let A := 2 * dist p z * (b - ⟪arm z p,d⟫)
  let B := ‖d‖^2 - b^2
  by_contra! hn
  have ha : 0 < A := mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr hn)
  have hc : ContinuousAt (fun t : ℝ => t * B) 0 := continuousAt_id.mul continuousAt_const
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), t * B < A :=
    hc.eventually_lt continuousAt_const (by simpa using ha)
  obtain ⟨t,ht0,_,⟨ht,hpt,hu⟩,_⟩ := positive_small (h.and (hp.and hq))
  have hs := (sq_le_sq₀ hpt.le dist_nonneg).mpr (ht ht0)
  have hid : p + t • d - z = p - z + t • d := by abel
  have he : ⟪p - z,d⟫ = dist p z * ⟪arm z p,d⟫ := by
    rw [dist_comm,← real_inner_smul_left,arm_smul hz]
  rw [dist_eq_norm (p + t • d) z,hid,norm_add_sq_real,real_inner_smul_right,he,
    ← dist_eq_norm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  have hlt := mul_lt_mul_of_pos_left hu ht0
  unfold A B at hlt
  linarith only [hs,hlt]

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
  {r : Trial L} {i j : ℕ} {b : ℝ}

theorem R_leaf (hi : i ∈ r.K) (u v : Ultra L) (W : Finset L) (d : Plane) (t : ℝ) :
    R u v W (r.act 0 (unitAt i) (moveAt i d) t) - R u v W r =
      edgeF u v W ((r.P i).slide 1 t) (r.B i) - edgeF u v W (r.P i) (r.B i) := by
  have hr : (∑ k ∈ r.K.erase i, edgeF u v W ((r.P k).slide (unitAt i k) t) (r.B k)) =
      ∑ k ∈ r.K.erase i, edgeF u v W (r.P k) (r.B k) := by
    apply sum_congr rfl
    intro k hk
    simp [unitAt,(mem_erase.mp hk).1]
  simp only [R,act,add_sub_add_left_eq_sub]
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun k => edgeF u v W (r.P k) (r.B k)) hi,hr,
    add_sub_add_right_eq_sub]
  simp only [unitAt,if_true]

theorem Top.leaf_cost (h : Top u v W r) (hn : r.Trim) (ht : GTree r.V r.E)
    (hi : i ∈ r.K) (ho : (r.P i).Open) (hj : neighbors r.E i = {j}) :
    ∀ᶠ t in 𝓝 (0 : ℝ), dist (r.z i) (r.z j) +
        (edgeF u v W ((r.P i).slide 1 t) (r.B i) - edgeF u v W (r.P i) (r.B i)) ≤
      dist (r.z i + t • r.baseVec i) (r.z j) := by
  have tan : Tangent u r.s r.x 0 := by intro a _ b _ _; simp
  have hs : r.SlideRate (unitAt i) := by
    intro k _ hk
    have hki : k ≠ i := by rintro rfl; exact hk ho
    simp [unitAt,hki]
  have hfit : r.Fit 0 (unitAt i) (moveAt i (r.baseVec i)) := by
    intro k _
    by_cases hki : k = i <;> simp [rate,moveAt,unitAt,hki,baseVec]
  filter_upwards [h.toValid.small hn tan (zero_fixed r) hs hfit] with t hm
  have hh := h.maxD _ hm.1 rfl rfl W h.parity
  unfold defect at hh
  linarith only [hh,R_leaf hi u v W (r.baseVec i) t,T_leaf ht hj (r.baseVec i) t]

theorem Top.stationary (h : Top u v W r) (hn : r.Trim) (hm : MildFull r)
    (ht : GTree r.V r.E) (hi : i ∈ r.K) (ho : (r.P i).Open)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), edgeF u v W ((r.P i).slide 1 t) (r.B i) -
      edgeF u v W (r.P i) (r.B i) = t * b) :
    ⟪r.tip i,r.baseVec i⟫ = b := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (hm.leaf i hi)
  have hz := (hm.pos_adj (i := i) (j := j) (by simp [hj])).symm
  rw [tip_eq hj]
  apply touch hz
  filter_upwards [h.leaf_cost hn ht hi ho hj,hs] with t hc hs'
  rwa [hs'] at hc

theorem Top.slope (h : Top u v W r) (hn : r.Trim) (hm : MildFull r)
    (ht : GTree r.V r.E) (hi : i ∈ r.K) (ho : (r.P i).Open)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), -(|t| * b) ≤ edgeF u v W ((r.P i).slide 1 t) (r.B i) -
      edgeF u v W (r.P i) (r.B i)) :
    |⟪r.tip i,r.baseDir i⟫| ≤ b / u.d (r.P i).a (r.P i).b := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (hm.leaf i hi)
  have hz := (hm.pos_adj (i := i) (j := j) (by simp [hj])).symm
  have hc := (h.leaf_cost hn ht hi ho hj).and hs
  have hpos : -b ≤ ⟪arm (r.z j) (r.z i),r.baseVec i⟫ := by
    apply touch_right hz
    filter_upwards [hc] with t hh ht'
    rw [abs_of_pos ht'] at hh
    linarith only [hh.1,hh.2]
  have hneg : -b ≤ ⟪arm (r.z j) (r.z i),-r.baseVec i⟫ := by
    apply touch_right hz
    have hg := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) from by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto).eventually hc
    filter_upwards [hg] with t hh ht'
    simp only [abs_neg,abs_of_pos ht',neg_smul] at hh
    rw [smul_neg]
    linarith only [hh.1,hh.2]
  rw [inner_neg_right] at hneg
  have he : |⟪r.tip i,r.baseVec i⟫| ≤ b := by
    rw [tip_eq hj]
    exact abs_le.mpr ⟨hpos,by linarith only [hneg]⟩
  have hp := u.pos ho.1
  rw [baseDir,arm,real_inner_smul_right,(h.pin _ hi).2.2.1,abs_mul,abs_inv,
    abs_of_pos hp,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp.le)

end GP.Even
