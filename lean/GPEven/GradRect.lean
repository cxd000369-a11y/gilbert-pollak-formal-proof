import GPEven.GradBlock
import GPEven.SlopeVoid

/-! # The two rectangles for single positive parts (lemma 15) -/
noncomputable section
namespace GP.Even.Slope
open GP135

variable {s h t a b k x y X Y : ℝ}

theorem D_linear (ht : 1 ≤ t) (hh : t ≤ h) (hb : q*h ≤ b) :
    D t h b+1/2 ≤ 9/4*h := by
  have ht' := zero_lt_one.trans_le ht
  have hh' := ht'.trans_le hh
  have hx := alt_pos ht' hh
  have hu : alt t h ≤ h :=
    le_of_sq_le_sq (by linarith only [alt_sq ht' hh,sq_nonneg t]) hh'.le
  have hc : clipC t h b ≤ 1/4 := by
    refine max_le (by norm_num) ?_
    have h₀ := pow_le_pow_left₀ (mul_pos q_pos hh').le hb 2
    rw [mul_pow,q_sq] at h₀
    have h₁ : 3/4 ≤ b^2/(alt t h)^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hx)]
      linarith only [h₀,pow_le_pow_left₀ hx.le hu 2]
    linarith only [h₁]
  have hr : 2*q*(1+7*clipC t h b/6) ≤ 9/4 := by
    linarith only [mul_le_mul_of_nonneg_left hc q_pos.le,q_upper]
  rw [D,sub_add_cancel,root_three,div_le_iff₀ ht']
  exact (mul_le_mul hr hu hx.le (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) ht)

structure Rect (s x y : ℝ) : Prop where
  left : -2.75*s ≤ x
  right : x ≤ 0
  down : -2.6*s ≤ y
  up : y ≤ 0

structure Vertical (s x y : ℝ) : Prop where
  eq : x = 0
  bottom : 0 ≤ y
  top : y ≤ 3.2*s


theorem Rect.zero (hs : 0 < s) : Rect s 0 0 :=
  ⟨by linarith only [hs],le_rfl,by linarith only [hs],le_rfl⟩

theorem Vertical.zero (hs : 0 < s) : Vertical s 0 0 :=
  ⟨rfl,le_rfl,by linarith only [hs]⟩

theorem Rect.diff (h₁ : Rect s x y) (h₂ : Rect s X Y) :
    (x-X)^2+(y-Y)^2 ≤ (3.8*s)^2 := by
  have hx : |x-X| ≤ 2.75*s := by
    rw [abs_le]
    constructor <;> linarith only [h₁.left,h₂.left,h₁.right,h₂.right]
  have hy : |y-Y| ≤ 2.6*s := by
    rw [abs_le]
    constructor <;> linarith only [h₁.down,h₂.down,h₁.up,h₂.up]
  linarith only [sq_le_sq.mpr (hx.trans (le_abs_self _)),
    sq_le_sq.mpr (hy.trans (le_abs_self _)),sq_nonneg s]

theorem Vertical.diff (h₁ : Vertical s x y) (h₂ : Vertical s X Y) :
    (x-X)^2+(y-Y)^2 ≤ (3.8*s)^2 := by
  have hy : |y-Y| ≤ 3.2*s := by
    rw [abs_le]
    constructor <;> linarith only [h₁.bottom,h₂.bottom,h₁.top,h₂.top]
  rw [h₁.eq,h₂.eq]
  linarith only [sq_le_sq.mpr (hy.trans (le_abs_self _)),sq_nonneg s]

namespace CutBox
variable (d : PairData s h a b k) (ht : t ∈ Set.Icc (1:ℝ) h)
include d ht

theorem le_high :
    D (min t s) s a ≤ D t h b := by
  have ht' := zero_lt_one.trans_le ht.1
  rcases le_total t s with he|he
  · rw [min_eq_left he]
    exact D_height_low ht' he d.sh d.aq d.top_le_alt
      ((mul_pos q_pos (ht'.trans_le ht.2)).le.trans d.bq)
  · rw [min_eq_right he,D_diag d.short_pos d.aq]
    exact D_lower ht' ht.2 _

theorem high :
    2*d.params.u*D t h b ≤ 2.6*s ∧ 2*d.params.u*(1+D t h b) ≤ 3.2*s := by
  have hh := zero_lt_one.trans_le d.long_one
  have hl : q*h ≤ d.params.H := d.params.Hlow
  have hv : 2*d.params.u*d.params.H = s := d.params.axis_u
  have hm := mul_le_mul_of_nonneg_right q_lower.le hh.le
  have hu := D_linear ht.1 ht.2 d.bq
  have h₁ : D t h b ≤ 2.6*d.params.H := by linarith only [hu,hm,hl,hh]
  have h₂ : 1+D t h b ≤ 3.2*d.params.H := by linarith only [hu,hm,hl,d.long_one]
  exact ⟨by linarith only [hv,mul_le_mul_of_nonneg_left h₁ d.params.up.le],
    by linarith only [hv,mul_le_mul_of_nonneg_left h₂ d.params.up.le]⟩


theorem rect :
    Rect s (-1-D (min t s) s a*1-D t h b*0)
      (-d.params.u-D (min t s) s a*(-d.params.u)-D t h b*(2*d.params.u)) := by
  have hm := le_min ht.1 d.s1
  have hu := D_linear hm (min_le_right _ _) d.aq
  have hl := D_lower (zero_lt_one.trans_le hm) (min_le_right _ _) a
  have hx := D_lower (zero_lt_one.trans_le ht.1) ht.2 b
  have hp := d.params.up
  constructor
  · linarith only [hu,d.s1]
  · linarith only [hl]
  · linarith only [mul_le_mul_of_nonneg_left hl hp.le,(high d ht).1]
  · linarith only [mul_le_mul_of_nonneg_left (le_high d ht) hp.le,
      mul_le_mul_of_nonneg_left hx hp.le,hp]

theorem vertical :
    Vertical s (0-D t h b*(-1+1)) (2*d.params.u-D t h b*(-d.params.u+-d.params.u)) := by
  have hx := D_lower (zero_lt_one.trans_le ht.1) ht.2 b
  exact ⟨by ring,by linarith only [mul_le_mul_of_nonneg_left hx d.params.up.le,d.params.up],
    by linarith only [(high d ht).2]⟩

end CutBox
end GP.Even.Slope
