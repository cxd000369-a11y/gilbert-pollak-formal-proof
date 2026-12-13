import GPEven.SlopeBalance

/-! Bounding the difference of basic gradients when a group contains no
corner of the triangle. Scaled gradients are used throughout this file. -/

noncomputable section
namespace GP.Even.Slope
open GP135

inductive FAbox (p : Params) : ℝ → ℝ → Prop
  | rise : FAbox p (-1) (2*q)
  | small : FAbox p (1/p.D) (-p.R/p.D)
  | steep : FAbox p (-3) (-3*p.u)

inductive FCbox (p : Params) : ℝ → ℝ → Prop
  | flank {x : ℝ} (hx : |x| ≤ 2+p.e) : FCbox p x (-p.u*p.e)
  | cap : FCbox p 0 (2*p.R)

structure GCbox (p : Params) (x y : ℝ) : Prop where
  xa : |x| ≤ 2
  yl : -p.u*p.e ≤ y
  yh : y ≤ 2*p.e*p.d*p.u

namespace Params
variable (p : Params)

theorem top_min : -0.29 ≤ -p.u*p.e := by
  linarith only [mul_le_mul p.uu.le p.eh.le p.ep (show (0:ℝ) ≤ 0.578 by norm_num)]

theorem top_max : 2*p.e*p.d*p.u ≤ 0.867 := by
  rw [show 2*p.e*p.d*p.u = p.e*(2*q-p.u) by rw [← p.d_eq]; ring]
  have h₁ := mul_le_mul_of_nonneg_left (show 2*q-p.u ≤ 2*q by linarith only [p.up]) p.ep
  have h₂ := mul_le_mul_of_nonneg_right p.eh.le q_twice_pos.le
  exact h₁.trans (h₂.trans (by linarith only [q_upper]))

end Params

namespace Base
variable {p : Params} {x y : ℝ}

theorem sign (h : Base p x y) (hp : 0 < x) : y ≤ 0 := by
  have hd := div_le_self zero_le_one p.d_ge
  have h₁ := one_div_pos.mpr p.dp
  cases h with
  | fall => linarith only [p.Rp]
  | small => exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.Rp.le) p.Dp.le
  | large => linarith only [hp,p.ep]
  | low => rw [neg_div] at hp; linarith only [hp,h₁]
  | zero | rise | first | wide => linarith only [hp,hd]

end Base

namespace FAbox
variable {p : Params} {x y : ℝ}

theorem box (h : FAbox p x y) :
    -3 ≤ x ∧ x ≤ 1 ∧ -1.734 ≤ y ∧ y ≤ 1.733 ∧ (x < -2 → y ≤ 0) := by
  cases h with
  | rise => exact ⟨by norm_num,by norm_num,by linarith only [q_lower],
      by linarith only [q_upper],fun he => by linarith only [he]⟩
  | small =>
    have hd := one_div_pos.mpr p.Dp
    refine ⟨by linarith only [hd],div_le_self zero_le_one p.D_ge,?_,?_,
      fun he => by linarith only [he,hd]⟩
    · rw [neg_div]
      linarith only [(div_le_iff₀ p.Dp).mpr p.RsD,q_upper]
    · rw [neg_div]
      linarith only [div_pos p.Rp p.Dp]
  | steep =>
    exact ⟨le_rfl,by norm_num,by linarith only [p.uu],by linarith only [p.up],
      fun _ => by linarith only [p.up]⟩

private theorem box_sq {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b)
    (hs : a^2+b^2 < 5.25^2) : x^2+y^2 < 5.25^2 := by
  linarith only [hs,sq_le_sq.mpr (le_trans hx (le_abs_self _)),
    sq_le_sq.mpr (le_trans hy (le_abs_self _))]

theorem diff {X Y : ℝ} (h : FAbox p x y) (hb : Base p X Y) :
    (x-X)^2+(y-Y)^2 < 5.25^2 := by
  obtain ⟨hx₁,hx₂,hy₁,hy₂,hs⟩ := h.box
  obtain ⟨hX₁,hX₂,hY₁,hY₂⟩ := hb.box
  rcases le_or_gt (X-x) 3 with h₀|h₀
  · apply box_sq (a := 3) (b := 4.3)
    · rw [abs_le]
      constructor <;> linarith only [h₀,hX₁,hx₂]
    · rw [abs_le]
      constructor <;> linarith only [hy₁,hy₂,hY₁,hY₂,p.Ru]
    · norm_num
  · have hsg := hs (by linarith only [h₀,hX₂])
    have htg := hb.sign (by linarith only [h₀,hx₁])
    apply box_sq (a := 4) (b := 2.25)
    · rw [abs_le]
      constructor <;> linarith only [h₀,hX₂,hx₁]
    · rw [abs_le]
      constructor <;> linarith only [hsg,htg,hy₁,hY₁,p.Ru]
    · norm_num

end FAbox

namespace FCbox
variable {p : Params} {x y X Y : ℝ}

theorem top (h : FCbox p x y) : |x| ≤ 2+p.e ∧ -p.u*p.e ≤ y ∧ y ≤ 2*p.R := by
  have hn := mul_nonneg p.up.le p.ep
  cases h with
  | flank hx => exact ⟨hx,le_rfl,by linarith only [hn,p.Rp]⟩
  | cap => exact ⟨by rw [abs_zero]; linarith only [p.ep],by linarith only [hn,p.Rp],le_rfl⟩

theorem diff (h : FCbox p x y) (hb : GCbox p X Y) :
    (x-X)^2+(y-Y)^2 < 5.25^2 := by
  obtain ⟨hX,hY₁,hY₂⟩ := hb
  cases h with
  | flank hx =>
    apply FAbox.box_sq (a := 4.5) (b := 1.2)
    · rw [abs_le] at hx hX ⊢
      constructor <;> linarith only [hx,hX,p.eh]
    · rw [abs_le]
      constructor <;> linarith only [p.top_max,p.top_min,hY₁,hY₂]
    · norm_num
  | cap =>
    apply FAbox.box_sq (a := 2) (b := 4.8)
    · simpa using hX
    · rw [abs_le]
      constructor <;> linarith only [p.top_max,p.top_min,hY₁,hY₂,p.Ru,p.Rp]
    · norm_num

end FCbox

namespace GCbox
variable {p : Params} {x y : ℝ}

theorem top (h : GCbox p x y) : |x| ≤ 2+p.e ∧ -p.u*p.e ≤ y ∧ y ≤ 2*p.R :=
  ⟨by linarith only [h.xa,p.ep],h.yl,by linarith only [h.yh,p.top_max,p.Rq,q_lower]⟩

end GCbox
end GP.Even.Slope
