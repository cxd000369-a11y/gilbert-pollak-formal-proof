import GP.Base

/-! §3.4 and §5.1. Local two-arm shortening, degree three and the
strict maximum principle at a junction. Only a finite nearby comparison
is used, with its quadratic remainder bounded explicitly. -/

noncomputable section
namespace GP
open GP135 Finset
open scoped RealInnerProductSpace

/-- Unit direction from a junction to an adjacent node of positive distance. -/
def arm (p z : Plane) : Plane := (dist p z)⁻¹ • (z - p)

theorem arm_norm {p z : Plane} (hp : p ≠ z) : ‖arm p z‖ = 1 := by
  have hd := dist_pos.mpr hp
  rw [arm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    ← dist_eq_norm, dist_comm z p, inv_mul_cancel₀ hd.ne']

theorem arm_smul {p z : Plane} (hp : p ≠ z) : dist p z • arm p z = z - p :=
  smul_inv_smul₀ (dist_pos.mpr hp).ne' _

theorem arm_step {p z w : Plane} {t ε : ℝ} (hp : p ≠ z) (ht : 0 < t)
    (hsmall : ‖w‖^2 * t < ε * dist p z) :
    dist (p + t • w) z < dist p z - t * ⟪arm p z, w⟫ + t*ε/2 := by
  have hd := dist_pos.mpr hp
  have he : dist (p + t • w) z ^ 2 = dist p z ^ 2 -
      2 * t * dist p z * ⟪arm p z,w⟫ + t^2 * ‖w‖^2 := by
    rw [dist_comm, dist_eq_norm, sub_add_eq_sub_sub, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm : ‖z-p‖ = dist p z := by rw [← dist_eq_norm, dist_comm]
    rw [hnorm, ← arm_smul hp, real_inner_smul_left]
    ring
  have h1 := sq_nonneg (dist (p + t • w) z - dist p z)
  have h2 := mul_lt_mul_of_pos_left hsmall ht
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [he,h1,h2]

/-- Two branches at a shortest junction cannot have angle below 120°. -/
theorem arms_obtuse {p y z : Plane} (hy : p ≠ y) (hz : p ≠ z)
    (hmin : ∀ w : Plane, dist p y + dist p z ≤ dist p w + dist w y + dist w z) :
    ⟪arm p y, arm p z⟫ ≤ -(1:ℝ)/2 := by
  let v := arm p y + arm p z
  by_contra! hn
  have hv : 1 < ‖v‖ := by
    apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
    rw [norm_add_sq_real, arm_norm hy, arm_norm hz]
    linarith only [hn]
  let ε := ‖v‖^2 - ‖v‖
  have hε : 0 < ε := by
    exact sub_pos.mpr (by rw [sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hv) hv)
  obtain ⟨t,ht,htv⟩ := exists_pos_mul_lt
    (mul_pos hε (lt_min (dist_pos.mpr hy) (dist_pos.mpr hz))) (‖v‖^2)
  have h1 := arm_step hy ht (htv.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le))
  have h2 := arm_step hz ht (htv.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le))
  have h3 := hmin (p + t • v)
  rw [dist_comm p (p + t • v), dist_eq_norm (p + t • v) p, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at h3
  have hv' : ⟪arm p y,v⟫ + ⟪arm p z,v⟫ = ‖v‖^2 := by
    rw [← inner_add_left]
    exact real_inner_self_eq_norm_sq v
  unfold ε at h1 h2
  linarith only [h1,h2,h3,congrArg (t * ·) hv']

/-- Three such unit arms balance, and every pair is exactly at 120°. -/
theorem unit_triple_balance {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a,b⟫ ≤ -(1:ℝ)/2) (hac : ⟪a,c⟫ ≤ -(1:ℝ)/2) (hbc : ⟪b,c⟫ ≤ -(1:ℝ)/2) :
    a + b + c = 0 ∧ ⟪a,b⟫ = -(1:ℝ)/2 := by
  have he : ‖a + b + c‖^2 = 3 + 2*(⟪a,b⟫ + ⟪a,c⟫ + ⟪b,c⟫) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, ha,hb,hc]
    ring
  have hn := sq_nonneg ‖a + b + c‖
  constructor
  · apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [he,hn,hab,hac,hbc]
  · linarith only [he,hn,hab,hac,hbc]

/-- The two directions at angle 120° span the actual plane. -/
theorem arm_pair_independent {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = -(1:ℝ)/2) : LinearIndependent ℝ ![a,b] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  change g 0 • a + g 1 • b = 0 at hg
  have h0 : ⟪a,g 0 • a + g 1 • b⟫ = 0 := by rw [hg, inner_zero_right]
  have h1 : ⟪b,g 0 • a + g 1 • b⟫ = 0 := by rw [hg, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ha, hab] at h0
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hb, real_inner_comm a b, hab] at h1
  fin_cases i
  · change g 0 = 0
    linarith only [h0,h1]
  · change g 1 = 0
    linarith only [h0,h1]

private theorem triple_strict {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (he : a + b + c = 0) (hab : ⟪a,b⟫ = -(1:ℝ)/2)
    (l : Plane →ₗ[ℝ] ℝ) (hl : l ≠ 0) (h1 : l a ≤ 0) (h2 : l b ≤ 0) (h3 : l c ≤ 0) :
    False := by
  have h : l a + l b + l c = 0 := by rw [← map_add, ← map_add, he, map_zero]
  have hspan := (arm_pair_independent ha hb hab).span_eq_top_of_card_eq_finrank
    (by simp [Plane,finrank_euclideanSpace_fin])
  apply hl
  apply LinearMap.ext_on_range hspan
  intro i
  fin_cases i
  · change l a = 0
    linarith only [h,h1,h2,h3]
  · change l b = 0
    linarith only [h,h1,h2,h3]

variable {N : Finset ℕ} {z : ℕ → Plane} {p : Plane}

/-- Every degree ≥3 positive junction satisfying all the local comparisons
is trivalent and balanced. In particular a nonzero linear functional
increases along at least one incident edge. -/
theorem star (hp : ∀ j ∈ N, p ≠ z j)
    (hmin : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ∀ y : Plane,
      dist p (z a) + dist p (z b) ≤ dist p y + dist y (z a) + dist y (z b))
    (hN : 3 ≤ N.card) :
    N.card = 3 ∧ (∑ j ∈ N, arm p (z j)) = 0 ∧
    ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 → ∃ j ∈ N, l p < l (z j) := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hN
  have hpair (i : ℕ) (hi : i ∈ N) (j : ℕ) (hj : j ∈ N) (h : i ≠ j) :
      ⟪arm p (z i), arm p (z j)⟫ ≤ -(1:ℝ)/2 :=
    arms_obtuse (hp i hi) (hp j hj) (hmin i hi j hj h)
  obtain ⟨he,hangle⟩ := unit_triple_balance (arm_norm (hp a ha)) (arm_norm (hp b hb))
    (arm_norm (hp c hc)) (hpair a ha b hb hab) (hpair a ha c hc hac) (hpair b hb c hc hbc)
  have hset : N = {a,b,c} := by
    ext i
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hi
      by_contra! hn
      have hsum : ⟪arm p (z i), arm p (z a) + arm p (z b) + arm p (z c)⟫ = 0 :=
        by rw [he,inner_zero_right]
      rw [inner_add_right,inner_add_right] at hsum
      linarith only [hsum,hpair i hi a ha hn.1,hpair i hi b hb hn.2.1,hpair i hi c hc hn.2.2]
    · rintro (rfl|rfl|rfl) <;> assumption
  refine ⟨card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,hset⟩,?_,?_⟩
  · rw [hset, sum_insert (by simp [hab,hac]), sum_pair hbc, ← add_assoc]
    exact he
  · intro l hl
    by_contra! hn
    have hle (i : ℕ) (hi : i ∈ N) : l (arm p (z i)) ≤ 0 := by
      rw [arm, map_smul, map_sub, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr dist_nonneg) (sub_nonpos.mpr (hn i hi))
    exact triple_strict (arm_norm (hp a ha)) (arm_norm (hp b hb)) he hangle l hl
      (hle a ha) (hle b hb) (hle c hc)

end GP
