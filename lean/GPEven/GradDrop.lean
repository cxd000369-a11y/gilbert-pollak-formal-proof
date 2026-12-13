import GPEven.GradBlock

/-! # Relating the actual truncations to the offset estimates -/

noncomputable section
namespace GP.Even.Slope
open GP135

variable {s h a b k r : ℝ}

def Low.kDrop (l : Low s h a b k) := (D l.t s a-1)/(k*s)
def Low.jDrop (l : Low s h a b k) := (D l.t h b-D s h b)/(k*alt s h)
def Low.iDrop (l : Low s h a b k) := (D l.t h b-D l.t s a)/(k*alt s h)
def Low.pDrop (l : Low s h a b k) := (D l.t h b-1)/(k*alt s h)
def Cut.vDrop (l : Cut h b k) (s : ℝ) := (D l.t h b-1)/(k*alt s h)

theorem scaled_vertical (d : PairData s h a b k) (r : ℝ) :
    d.params.T * (r/(k*alt s h)) = 2*d.params.u*r := by
  have hx := alt_pos d.short_pos d.sh
  have hk : 0 < k := d.params.elp
  change k*s * (r/(k*alt s h)) = 2*(s/(2*alt s h))*r
  field_simp
  ring

namespace Cut
variable (l : Cut h b k) (d : PairData s h a b k)
include d

theorem v_bounds :
    0 ≤ l.vDrop s ∧ l.vDrop s ≤ 5*l.cost (alt s h)/6 := by
  have hx := alt_pos d.short_pos d.sh
  exact ⟨div_nonneg (sub_nonneg.mpr (D_lower l.positive l.th _))
      (mul_pos d.params.elp hx).le,l.deduct hx d.bq⟩

/-- The fine estimate costs nothing extra: ℓ ≥ 4q(1+2s), while the
splitting node, whether above or below s, has height at least one. -/
theorem v_fine : l.vDrop s ≤ d.params.η*l.cost (alt s h) := by
  have hx := alt_pos d.short_pos d.sh
  have hl := l.cost0 hx
  rcases l.th.eq_or_lt with he|he
  · rw [vDrop,he,D_diag (l.positive.trans_eq he) d.bq,sub_self,zero_div]
    exact mul_nonneg d.params.eta_pos.le hl
  have hu := (l.pair he).D_scaled hx
  change l.vDrop s*(k*l.t) ≤ (10*q)*l.cost (alt s h) at hu
  have hk : 4*q*(1+2*s) ≤ k*l.t :=
    le_trans d.params.ell_sq (le_mul_of_one_le_right d.params.elp.le l.t1)
  have hm := (mul_le_mul_of_nonneg_left hk (l.v_bounds d).1).trans hu
  change _ ≤ 8/(3*(1+2*s))*_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [d.s1] : 0 < 3*(1+2*s))]
  apply le_of_mul_le_mul_left _ q_pos
  linarith only [hm,mul_nonneg q_pos.le hl]

end Cut


namespace Low
variable (l : Low s h a b k) (d : PairData s h a b k)

theorem diff (ht : l.t < s) : Diff d.params l.costA l.kDrop l.jDrop := by
  rw [costA,min_eq_right (l.le.mpr ht.le)]
  exact d.diff (l.below ht)

theorem i_bounds (ht : l.t < s) : 0 ≤ l.iDrop ∧ l.iDrop ≤ d.params.η*l.costP := by
  have hx := alt_pos d.short_pos d.sh
  rw [l.p_eq d ht.le,d.price_piece]
  have hb := mul_pos q_pos (d.short_pos.trans_le d.sh)
  exact ⟨div_nonneg
      (sub_nonneg.mpr (D_height_low l.positive ht.le d.sh d.aq d.top_le_alt (hb.le.trans d.bq)))
      (mul_pos d.params.elp hx).le,d.D_height_eta l.t1 ht.le⟩

theorem p_bounds (ht : s ≤ l.t) : 0 ≤ l.pDrop ∧ l.pDrop ≤ d.params.η*l.costP := by
  rw [costP,max_eq_right (l.ge.mpr ht)]
  exact ⟨(l.v_bounds d).1,l.v_fine d⟩

include d in
theorem k_scale : d.params.T*l.kDrop = D l.t s a-1 :=
  mul_div_cancel₀ _ d.params.Tp.ne'

theorem ji_scale : d.params.T * (l.jDrop-d.params.u*l.kDrop) =
    2*d.params.u*(D l.t h b-D s h b)-d.params.u*(D l.t s a-1) := by
  rw [mul_sub, mul_left_comm d.params.T d.params.u, l.k_scale d, jDrop,scaled_vertical d]

theorem ik_scale : d.params.T * (l.iDrop+d.params.u*l.kDrop) =
    2*d.params.u*(D l.t h b-1)-d.params.u*(D l.t s a-1) := by
  rw [mul_add, mul_left_comm d.params.T d.params.u, l.k_scale d, iDrop,scaled_vertical d]
  ring

end Low
end GP.Even.Slope
