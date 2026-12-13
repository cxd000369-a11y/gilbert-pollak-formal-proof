import GPEven.SlopeDLower

/-! # Changing the base: upper comparison and chord estimates (lemma 14) -/
noncomputable section
namespace GP.Even.Slope
open GP135

variable {t s h a b c k : ℝ}

private theorem D_mass (ht : 0 < t) (hh : t ≤ h) (hb : 0 ≤ b) (hb' : b ≤ alt t h) :
    (D t h b+1/2)*t*alt t h = 2*q*(13/6*(alt t h)^2-7/6*b^2) := by
  have hx := alt_pos ht hh
  rw [D_exact ht hh hb hb']
  field_simp
  ring

private theorem D_mass_sub (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h)
    (hb : 0 ≤ b) (hb' : b ≤ alt s h) :
    (D t h b-D s h b)*s*t*alt s h =
      2*q*(13/6*(s*alt t h-t*alt s h)*alt s h - 7/6*b^2*((s*alt s h-t*alt t h)/alt t h)) := by
  have hX := alt_pos ht (hs.trans hh)
  apply mul_right_cancel₀ hX.ne'
  rw [mul_assoc (2*q),sub_mul (_ * alt s h),mul_assoc (7/6*b^2),div_mul_cancel₀ _ hX.ne']
  have e := D_mass ht (hs.trans hh) hb (hb'.trans (alt_antitone ht hs hh))
  have f := D_mass (ht.trans_le hs) hh hb hb'
  linarith only [congrArg (·*(s*alt s h)) e,congrArg (·*(t*alt t h)) f]

private theorem D_mass_up (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h)
    (hb : q*h ≤ b) (hb' : b ≤ alt s h) (hu : (s/(2*alt s h))^2 ≤ 1) :
    (D t h b-D s h b)*s*t*alt s h ≤
      2*q*(31/24 + 7/8*(s/(2*alt s h))^2)*(s-t)*h^2 := by
  have hb0 := mul_pos q_pos (ht.trans_le (hs.trans hh))
  have hb2 := pow_le_pow_left₀ hb0.le hb 2
  rw [mul_pow,q_sq] at hb2
  have hX := alt_pos ht (hs.trans hh)
  have hd := (le_div_iff₀ hX).mpr (alt_increment_lower ht hs hh)
  have hx := mul_le_mul hb2 hd
    (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs)) (sq_nonneg b)
  rw [D_mass_sub ht hs hh (hb0.le.trans hb) hb',mul_assoc (2*q),mul_assoc (2*q)]
  apply mul_le_mul_of_nonneg_left _ q_twice_pos.le
  linarith only [hx,alt_increment_upper ht hs hh]


def F (x : ℝ) := (93+63*x^2)*(1+x^2)/16

theorem F_pos (x : ℝ) : 0 < F x := by unfold F; positivity

namespace Params
variable (p : Params)

theorem height_identity : p.L^2 = (1+p.u^2)*p.H^2 := by
  linarith only [p.axis_sq,congrArg (·^2) p.axis_u]

theorem F_chord : F p.u ≤ 93/16 + 59/8*q*p.u := by
  unfold F
  linarith only [mul_le_mul_of_nonneg_right p.u2 (sq_nonneg p.u),
    mul_le_mul_of_nonneg_right p.u_root p.up.le]

theorem F_small (ht : 1 ≤ t) : F p.u ≤ (p.u+0.56)*(p.ell*t) := by
  have hx := p.ep_min.trans (le_mul_of_one_le_right p.elp.le ht)
  linarith only [mul_le_mul_of_nonneg_left hx p.up.le,p.F_chord,hx,q_lower,mul_pos q_pos p.up]

theorem F_long (ht : 1 ≤ t) (hl : 2 ≤ p.s) :
    F p.u ≤ (p.u+0.34*(1-2*q*p.u))*(p.ell*t) := by
  have h₁ : 20*q ≤ p.ell := by
    linarith only [p.ell_sq,mul_le_mul_of_nonneg_right hl q_pos.le]
  have h₂ := h₁.trans (le_mul_of_one_le_right p.elp.le ht)
  have hm := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ p.u+0.34*(1-2*q*p.u) by
    linarith only [p.up,p.uq])
  linarith only [hm,p.F_chord,congrArg (·*p.u) q_sq,q_lower,
    mul_le_mul_of_nonneg_right q_lower.le p.up.le,p.up]

theorem F_combined (ht : 1 ≤ t) :
    F p.u + (0.64-p.u)*(10*q) ≤ (p.u+0.64)*(p.ell*t) := by
  have hs : 1 ≤ 2*p.u*p.L := by
    linarith only [p.s1,p.axis_u,mul_le_mul_of_nonneg_left p.HL p.up.le]
  have hp : 3.46*(4*p.u+1) ≤ 2*p.u*(p.ell*t) := by
    have h₁ : 3.46*(1+p.s+p.L) ≤ p.ell := by
      linarith only [p.fee,mul_le_mul_of_nonneg_right q_lower.le (show 0 ≤ 1+p.s+p.L by
        linarith only [p.s1,p.sl]),p.s1,p.sl]
    linarith only [mul_le_mul_of_nonneg_left (h₁.trans (le_mul_of_one_le_right p.elp.le ht)) p.up.le,
      hs,mul_le_mul_of_nonneg_left p.s1 p.up.le]
  have hf : F p.u + (0.64-p.u)*(10*q) ≤ 11.37-2.26*p.u := by
    linarith only [p.F_chord,q_upper,mul_le_mul_of_nonneg_right q_lower.le p.up.le,p.up]
  refine hf.trans ?_
  apply le_of_mul_le_mul_left _ p.up
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ p.u+0.64 by linarith only [p.up]),
    sq_nonneg (3*p.u-1),sq_nonneg p.u,p.up]

end Params
end GP.Even.Slope


namespace GP.Even.PairData
open GP135 Slope
variable {t s h a b c k : ℝ} (d : PairData s h a b k)
include d

theorem D_base_scaled (d₀ : PairData t s c a k) :
    (D t h b-D s h b)/(k*alt s h)*(k*t) ≤ F d.params.u*((a-c)/(2*s)) := by
  have h₁ := zero_lt_one.trans_le d₀.s1
  have hs := zero_lt_one.trans_le d.s1
  have hx := alt_pos hs d.sh
  have hk : 0 < k := d.params.elp
  have hu : (s/(2*alt s h))^2 ≤ 1 := by
    change d.params.u^2 ≤ 1
    linarith only [d.params.u2]
  have he := D_mass_up h₁ d₀.sh d.sh d.bq d.top_le_alt hu
  have hH := d.params.height_identity
  rw [d.params_H] at hH
  change h^2 = (1+d.params.u^2)*(alt s h)^2 at hH
  rw [hH] at he
  have hw : (D t h b-D s h b)*s*t*alt s h ≤
      F d.params.u * ((8*q/9)*(s-t)) * (alt s h)^2/2 := by
    refine he.trans (le_of_eq ?_)
    unfold F
    change 2*q*(31/24+7/8*d.params.u^2)*(s-t)*_ = _
    ring
  have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d₀.price_gap
    (F_pos d.params.u).le) (sq_nonneg (alt s h))
  rw [div_mul_eq_mul_div,← mul_div_assoc (F d.params.u),div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hx
  linarith only [mul_le_mul_of_nonneg_right hw hk.le,mul_le_mul_of_nonneg_right hg hk.le]

end GP.Even.PairData
