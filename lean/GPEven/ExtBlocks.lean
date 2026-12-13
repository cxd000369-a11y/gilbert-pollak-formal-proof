import GPEven.ExtSymm

/-! # Monotonicity, mass and telescoping of the correction blocks -/

noncomputable section
namespace GP.Even
open Finset GP135

variable {s h a b t r x y z : ℝ}

theorem JA_anti (hs : 0 < s) (hsh : s ≤ h) (ht : 0 < t) (htr : t ≤ r)
    (a b x : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    JA s h a b r x y z ≤ JA s h a b t x y z := by
  have hm := lt_min ht hs
  have hn : min t s ≤ min r s := min_le_min htr le_rfl
  exact sub_le_sub_left (max_le_max le_rfl (sub_le_sub (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (D_antitone hm hn (min_le_right r s) a) hy) _)
    (mul_le_mul_of_nonneg_right (D_antitone hm hn ((min_le_right r s).trans hsh) b) hz))) _

theorem JC_anti (ht : 0 < t) (htr : t ≤ r) (hr : r ≤ h) (b z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    JC h b r x y z ≤ JC h b t x y z :=
  sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (D_antitone ht htr hr b) (add_nonneg hx hy)) _)) _

theorem JP_anti (hs : 0 < s) (hsh : s ≤ h) (htr : t ≤ r) (hr : r ≤ h)
    (b x y : ℝ) (hz : 0 ≤ z) :
    JP s h b r x y z ≤ JP s h b t x y z :=
  sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (D_antitone (hs.trans_le (le_max_right t s))
      (max_le_max htr le_rfl) (max_le hr hsh) b) hz) _)) _

theorem JA_nonneg (hs : 0 < s) (hsh : s ≤ h) (ht : 0 < t)
    (a b x : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ JA s h a b t x y z := by
  have hm := lt_min ht hs
  refine sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub (sub_le_sub_left ?_ _) ?_))
  · exact le_mul_of_one_le_left hy (D_lower hm (min_le_right _ _) a)
  · exact mul_le_mul_of_nonneg_right (D_antitone hm (min_le_right _ _) hsh b) hz

theorem JC_nonneg (ht : 0 < t) (hh : t ≤ h) (b z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ JC h b t x y z :=
  sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_left
    (le_mul_of_one_le_left (add_nonneg hx hy) (D_lower ht hh b)) _))

theorem JP_nonneg (hs : 0 < s) (hsh : s ≤ h) (hh : t ≤ h)
    (b x y : ℝ) (hz : 0 ≤ z) : 0 ≤ JP s h b t x y z :=
  sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_left
    (le_mul_of_one_le_left hz (D_lower (hs.trans_le (le_max_right t s)) (max_le hh hsh) b)) _))

theorem JA_le (s h a b t x y z : ℝ) :
    JA s h a b t x y z ≤ max 0 (x-y-D s h b*z) :=
  sub_le_self _ (le_max_left _ _)

theorem JC_le (h b t x y z : ℝ) : JC h b t x y z ≤ max 0 (z-(x+y)) :=
  sub_le_self _ (le_max_left _ _)

theorem JA_add_JP (hs : 0 < s) (ha : q*s ≤ a) (h b t x y z : ℝ) :
    JA s h a b t x y z + JP s h b t x y z =
      max 0 (x-y-z) - max 0 (x - D (min t s) s a * y - D t h b * z) := by
  unfold JA JP
  rcases le_total t s with ht|ht
  · rw [min_eq_left ht,max_eq_right ht]
    ring
  · rw [min_eq_right ht,max_eq_left ht,D_diag hs ha,one_mul]
    ring

theorem JA_add_JP_le (hs : 0 < s) (ha : q*s ≤ a) (h b t x y z : ℝ) :
    JA s h a b t x y z + JP s h b t x y z ≤ max 0 (x-y-z) := by
  rw [JA_add_JP hs ha]
  exact sub_le_self _ (le_max_left _ _)

namespace PairData
variable {k : ℝ} (p : PairData s h a b k)
include p
theorem baseShape : Shape (Real.sqrt 3 * (alt s h / s) - 1/2) (D s h b) (2*clipC s h b) := by
  rw [← p.params_d,← p.params_D,← p.params_e]
  exact p.params.shape
theorem short_pos : 0 < s := zero_lt_one.trans_le p.s1
theorem long_one : 1 ≤ h := p.s1.trans p.sh
theorem JA_bound (ht : t ∈ Set.Icc (1:ℝ) h) (x : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    JA s h a b t x y z ∈ Set.Icc (0:ℝ) (JA s h a b 1 x y z) :=
  ⟨JA_nonneg p.short_pos p.sh (zero_lt_one.trans_le ht.1) a b x hy hz,
    JA_anti p.short_pos p.sh zero_lt_one ht.1 a b x hy hz⟩
omit p in
theorem JC_bound (ht : t ∈ Set.Icc (1:ℝ) h) (z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    JC h b t x y z ∈ Set.Icc (0:ℝ) (JC h b 1 x y z) :=
  ⟨JC_nonneg (zero_lt_one.trans_le ht.1) ht.2 b z hx hy,
    JC_anti zero_lt_one ht.1 ht.2 b z hx hy⟩
theorem JP_bound (ht : t ∈ Set.Icc (1:ℝ) h) (x y : ℝ) (hz : 0 ≤ z) :
    JP s h b t x y z ∈ Set.Icc (0:ℝ) (JP s h b 1 x y z) :=
  ⟨JP_nonneg p.short_pos p.sh ht.2 b x y hz,JP_anti p.short_pos p.sh ht.1 ht.2 b x y hz⟩

theorem inactive_A (ht : t ∈ Set.Icc (1:ℝ) h) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx : x ≤ y+z) : JA s h a b t x y z = 0 ∧ JP s h b t x y z = 0 := by
  have hm := JA_add_JP_le p.short_pos p.aq h b t x y z
  rw [max_eq_left (by linarith only [hx] : x-y-z ≤ 0)] at hm
  have ha := (p.JA_bound ht x hy hz).1
  have hb := (p.JP_bound ht x y hz).1
  exact ⟨by linarith only [ha,hb,hm],by linarith only [ha,hb,hm]⟩

omit p in
theorem inactive_C (ht : t ∈ Set.Icc (1:ℝ) h) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z ≤ x+y) : JC h b t x y z = 0 := by
  have hm := JC_le h b t x y z
  rw [max_eq_left (sub_nonpos.mpr hz)] at hm
  exact le_antisymm hm (JC_bound (b:=b) ht z hx hy).1

theorem jp_full (ht : t ≤ s) (x y z : ℝ) :
    JP s h b t x y z = JP s h b 1 x y z := by
  rw [JP, JP,max_eq_right ht,max_eq_right p.s1]

end PairData

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}

theorem Geom.delta_mem (g : Geom u v) (U : Finset L) (i : L) (hh : 1 ≤ h) :
    delta u U i h ∈ Set.Icc (1:ℝ) h :=
  ⟨g.delta_one U i hh,delta_le ..⟩

end GP.Even
