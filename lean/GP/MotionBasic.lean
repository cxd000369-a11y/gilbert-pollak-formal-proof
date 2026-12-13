import GP.Trial
import GP.Planar
import Mathlib.Tactic.Module

/-! §4. Parallel motions of the rods, and tangent velocities of the support
graph. All the small-time assertions use the ordinary topology of the line.
The precise set of surviving tight edges is calculated for each small time. -/
noncomputable section
namespace GP.Motion
open GP135 Finset Filter Topology
open scoped RealInnerProductSpace

def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

def spin (x : Plane) : Plane := !₂[-x 1, x 0]

theorem cross_add (x y z : Plane) : cross x (y + z) = cross x y + cross x z := by
  simp only [cross, PiLp.add_apply]
  ring

theorem cross_smul (x y : Plane) (a : ℝ) : cross x (a • y) = a * cross x y := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

theorem smul_cross (x y : Plane) (a : ℝ) : cross (a • x) y = a * cross x y := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

theorem of_cross_zero {d v : Plane} (hd : d ≠ 0) (h : cross d v = 0) :
    ∃ c : ℝ, v = c • d := by
  unfold cross at h
  by_cases h0 : d 0 = 0
  · have h1 : d 1 ≠ 0 := by
      intro hn
      apply hd
      ext i
      fin_cases i <;> assumption
    refine ⟨v 1 / d 1, ?_⟩
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change v 0 = v 1 / d 1 * d 0
      rw [h0, mul_zero]
      exact (mul_eq_zero.mp (by rw [h0] at h; linarith : d 1 * v 0 = 0)).resolve_left h1
    · exact (div_mul_cancel₀ _ h1).symm
  refine ⟨v 0 / d 0, ?_⟩
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · exact (div_mul_cancel₀ _ h0).symm
  · change v 1 = v 0 / d 0 * d 1
    rw [div_mul_eq_mul_div, eq_div_iff h0]
    linarith

theorem spin_orthog (x : Plane) : ⟪x, spin x⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, spin]
  ring

theorem spin_sub (x y : Plane) : spin (x - y) = spin x - spin y := by
  ext i
  fin_cases i <;> simp [spin]
  ring

theorem spin_inj : Function.Injective spin := by
  intro x y h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp [spin] at h0 h1
  ext i
  fin_cases i <;> assumption

theorem positive_small {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p t ∧ p (-t) := by
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), p (-t) :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) from by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto).eventually h
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := gt_mem_nhds (by norm_num)
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (h0.and ((h1.and (h.and hh)).filter_mono nhdsWithin_le_nhds)).exists

def move {ι : Type} (x w : ι → Plane) (t : ℝ) (i : ι) := x i + t • w i

variable {ι : Type} {x w : ι → Plane}

@[simp] theorem move_zero (x w : ι → Plane) (i : ι) : move x w 0 i = x i := by simp [move]

theorem move_cont (x w : ι → Plane) (i : ι) : Continuous (fun t : ℝ => move x w t i) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem move_sub (x w : ι → Plane) (t : ℝ) (i j : ι) :
    move x w t i - move x w t j = x i - x j + t • (w i - w j) := by
  simp only [move, smul_sub]
  abel

theorem move_sq (x w : ι → Plane) (t : ℝ) (i j : ι) :
    dist (move x w t i) (move x w t j) ^ 2 =
      dist (x i) (x j) ^ 2 + 2 * t * ⟪x i - x j, w i - w j⟫ +
        (t * dist (w i) (w j)) ^ 2 := by
  simp only [dist_eq_norm, move_sub, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem move_inj {a : Finset ι} (h : Set.InjOn x a) (w : ι → Plane) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Set.InjOn (move x w t) a := by
  suffices ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ a, ∀ j ∈ a,
      i ≠ j → move x w t i ≠ move x w t j from
    this.mono fun _ ht i hi j hj he => by_contra fun hn => ht i hi j hj hn he
  apply (eventually_all_finset a).mpr
  intro i hi
  apply (eventually_all_finset a).mpr
  intro j hj
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hn => False.elim (hn hij)
  have h0 : x i - x j ≠ 0 := sub_ne_zero.mpr (fun he => hij (h hi hj he))
  have h1 := ((move_cont x w i).sub (move_cont x w j)).continuousAt (x := (0 : ℝ))
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), move x w t i - move x w t j ≠ 0 :=
    h1.eventually_ne (by simpa using h0)
  exact h2.mono fun _ hn _ => sub_ne_zero.mp hn


/-- One homogeneous transverse equation on each rod. -/
def Parallel (z v : ι → Plane) (E : Finset (ι × ι)) : Prop :=
  ∀ e ∈ E, cross (z e.1 - z e.2) (v e.1 - v e.2) = 0

def Along (z z' : ι → Plane) (E : Finset (ι × ι)) : Prop :=
  ∀ e ∈ E, ∃ a : ℝ, 0 < a ∧ z' e.1 - z' e.2 = a • (z e.1 - z e.2)

theorem Along.pull {z z' v : ι → Plane} {E : Finset (ι × ι)}
    (ha : Along z z' E) (hp : Parallel z' v E) : Parallel z v E := by
  intro e he
  obtain ⟨a,ha',he'⟩ := ha e he
  have h := hp e he
  rw [he', smul_cross] at h
  exact (mul_eq_zero.mp h).resolve_left ha'.ne'

theorem Along.pos {z z' : ι → Plane} {E : Finset (ι × ι)}
    (ha : Along z z' E) (hz : ∀ e ∈ E, z e.1 ≠ z e.2) :
    ∀ e ∈ E, z' e.1 ≠ z' e.2 := by
  intro e he
  obtain ⟨a,ha',he'⟩ := ha e he
  rw [← sub_ne_zero, he']
  exact smul_ne_zero ha'.ne' (sub_ne_zero.mpr (hz e he))

theorem Parallel.small {E : Finset (ι × ι)} (h : Parallel x w E)
    (hx : ∀ e ∈ E, x e.1 ≠ x e.2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Along x (move x w t) E := by
  unfold Along
  apply (eventually_all_finset E).mpr
  intro e he
  obtain ⟨c,hc⟩ := of_cross_zero (sub_ne_zero.mpr (hx e he)) (h e he)
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t * c :=
    continuousAt_const.eventually_lt
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simp)
  refine hp.mono fun t ht => ⟨_, ht, ?_⟩
  rw [move_sub, hc, add_smul, one_smul, smul_smul]

theorem total_mid {E : Finset (ι × ι)} {t : ℝ}
    (hp : Along x (move x w t) E) (hn : Along x (move x w (-t)) E)
    (hx : ∀ e ∈ E, x e.1 ≠ x e.2) :
    total E (move x w t) + total E (move x w (-t)) = 2 * total E x := by
  rw [total, total, total, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro e he
  obtain ⟨a,ha,ea⟩ := hp e he
  obtain ⟨b,hb,eb⟩ := hn e he
  have hab : a + b = 2 := by
    apply smul_left_injective ℝ (sub_ne_zero.mpr (hx e he))
    dsimp only
    rw [add_smul, ← ea, ← eb, move_sub, move_sub, neg_smul, two_smul]
    abel
  simp only [dist_eq_norm, ea, eb, norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  rw [← add_mul, hab]

/-- Tangency is required only at pairs attaining the original lower bound. -/
def Tangent (u : Ultra ι) (s : Finset ι) (x w : ι → Plane) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) = u.d i j → ⟪x i - x j, w i - w j⟫ = 0

def Survives (u : Ultra ι) (s : Finset ι) (x w : ι → Plane) (t : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, dist (move x w t i) (move x w t j) = u.d i j ↔
    dist (x i) (x j) = u.d i j ∧ (t = 0 ∨ w i = w j)

/-- Formula (10), together with strict persistence of every old nonedge. -/
theorem Tangent.small {u : Ultra ι} {s : Finset ι}
    (h : Tangent u s x w) (hx : Spaced u s x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Spaced u s (move x w t) ∧ Survives u s x w t := by
  suffices ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, ∀ j ∈ s,
      u.d i j ≤ dist (move x w t i) (move x w t j) ∧
      (dist (move x w t i) (move x w t j) = u.d i j ↔
        dist (x i) (x j) = u.d i j ∧ (t = 0 ∨ w i = w j)) from
    this.mono fun _ ht => ⟨fun i hi j hj => (ht i hi j hj).1, fun i hi j hj => (ht i hi j hj).2⟩
  apply (eventually_all_finset s).mpr
  intro i hi
  apply (eventually_all_finset s).mpr
  intro j hj
  rcases (hx i hi j hj).eq_or_lt with he|hl
  · apply Eventually.of_forall
    intro t
    rw [← sq_le_sq₀ (u.nonneg i j) dist_nonneg,
      ← sq_eq_sq₀ dist_nonneg (u.nonneg i j), move_sq, h i hi j hj he.symm, he]
    simp only [mul_zero, add_zero, le_add_iff_nonneg_right, sq_nonneg, true_and,
      add_eq_left, sq_eq_zero_iff, mul_eq_zero, dist_eq_zero]
  have hc := ((move_cont x w i).dist (move_cont x w j)).continuousAt (x := (0 : ℝ))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), u.d i j < dist (move x w t i) (move x w t j) :=
    continuousAt_const.eventually_lt hc (by simpa using hl)
  exact hs.mono fun _ ht => ⟨ht.le, by simp [ht.ne', hl.ne']⟩

end GP.Motion

