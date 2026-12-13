import GPEven.TableGrowth
import GPEven.PricePair

/-!
# Changing the height at a fixed base (lemma 13)

Use finite differences throughout.  The clipped term can be bounded even
without assuming that the price of the near node is below the altitude.
-/
noncomputable section
namespace GP.Even

open GP135
variable {t s h a b c k : ℝ}

namespace Slope

theorem D_price (ht : 0 < t) (hh : t ≤ h) (ha : 0 ≤ a) (hab : a ≤ b) :
    D t h b ≤ D t h a := by
  have hx := alt_pos ht hh
  have hc : clipC t h b ≤ clipC t h a :=
    max_le_max le_rfl (sub_le_sub_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (sq_nonneg _)) _)
  unfold D
  exact sub_le_sub (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hc])
      (Real.sqrt_nonneg _)) hx.le) ht.le) le_rfl

theorem D_expand (ht : 0 < t) (hh : t ≤ h) (b : ℝ) :
    D t h b + 1/2 = 2*q/t * (alt t h + 7/6 * (max 0 ((alt t h)^2-b^2) / alt t h)) := by
  have hx := alt_pos ht hh
  have hc : clipC t h b = max 0 ((alt t h)^2-b^2) / (alt t h)^2 := by
    rw [← max_div_div_right (sq_nonneg _),zero_div,sub_div,div_self (sq_pos_of_pos hx).ne']
    rfl
  rw [D,root_three,hc,sub_add_cancel]
  field_simp
  ring

theorem D_exact (ht : 0 < t) (hh : t ≤ h) (hb : 0 ≤ b) (hb' : b ≤ alt t h) :
    D t h b + 1/2 = 2*q/t * (alt t h + 7/6 * (((alt t h)^2-b^2) / alt t h)) := by
  rw [D_expand ht hh,max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ hb hb' 2))]

theorem D_minor (ht : 0 < t) (hh : t ≤ h) (b : ℝ) :
    2*q/t * (alt t h + 7/6 * (((alt t h)^2-b^2) / alt t h)) ≤ D t h b + 1/2 := by
  rw [D_expand ht hh]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_max_right _ _) (alt_nonneg _ _)) (by norm_num)))
      (div_pos q_twice_pos ht).le

theorem D_ordinary (ht : 0 < t) (hh : t ≤ h) :
    D t h (q*h) + 1/2 = 2*q/t * (alt t h + 7/24 * ((h^2-t^2) / alt t h)) := by
  rw [D_exact ht hh (mul_pos q_pos (ht.trans_le hh)).le (alt_lower ht hh)]
  rw [show (alt t h)^2 - (q*h)^2 = (h^2-t^2)/4 by
    rw [mul_pow,q_sq,alt_sq ht hh]; ring]
  ring

theorem alt_mono (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) : alt t s ≤ alt t h :=
  le_of_sq_le_sq (by rw [alt_sq ht hs,alt_sq ht (hs.trans hh)]
                     exact sub_le_sub (pow_le_pow_left₀ (ht.trans_le hs).le hh 2) le_rfl)
    (alt_nonneg _ _)

theorem D_height_low (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h)
    (ha : q*s ≤ a) (hb : b ≤ alt s h) (hb0 : 0 ≤ b) : D t s a ≤ D t h b := by
  have hy := alt_pos ht hs
  have hxy := alt_mono ht hs hh
  have hx := hy.trans_le hxy
  have hw := alt_pos (ht.trans_le hs) hh
  refine (D_price ht hs (mul_pos q_pos (ht.trans_le hs)).le ha).trans ?_
  apply le_trans _ (D_price ht (hs.trans hh) hb0 hb)
  suffices h₀ : D t s (q*s) + 1/2 ≤ D t h (alt s h) + 1/2 by linarith only [h₀]
  rw [D_ordinary ht hs,D_exact ht (hs.trans hh) hw.le (alt_antitone ht hs hh)]
  rw [show (alt t h)^2-(alt s h)^2 = (s^2-t^2)/4 by
    rw [alt_sq ht (hs.trans hh),alt_sq (ht.trans_le hs) hh]; ring]
  apply mul_le_mul_of_nonneg_left _ (div_pos q_twice_pos ht).le
  have hu : 7/24 * (s^2-t^2) ≤ alt t h*alt t s := by
    linarith only [alt_sq ht hs,
      mul_le_mul_of_nonneg_right hxy hy.le,sq_nonneg s,sq_nonneg t]
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hu)]


theorem D_ordinary_gap (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) :
    D t h (q*h) - D t s (q*s) ≤ 19*(h-s)/(6*t) := by
  have hy := alt_pos ht hs
  have hxy := alt_mono ht hs hh
  have hx := hy.trans_le hxy
  have hqh := alt_lower ht (hs.trans hh)
  have hqs := alt_lower ht hs
  have hu : q*(alt t h-alt t s) ≤ h-s := by
    apply le_of_mul_le_mul_left _ (add_pos (ht.trans_le (hs.trans hh)) (ht.trans_le hs))
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hqh hqs) (sub_nonneg.mpr hxy),
      alt_sq ht hs,alt_sq ht (hs.trans hh)]
  have hv : q*((h^2-t^2)/alt t h - (s^2-t^2)/alt t s) ≤ 2*(h-s) := by
    have he : (s^2-t^2) / alt t h ≤ (s^2-t^2) / alt t s :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hs 2)) hy hxy
    refine (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl he) q_pos.le).trans ?_
    rw [← sub_div,← mul_div_assoc, div_le_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_right (show q*(h+s) ≤ 2*alt t h by
      linarith only [hqh,mul_le_mul_of_nonneg_left hh q_pos.le]) (sub_nonneg.mpr hh)]
  have he := congrArg (t * ·) (D_ordinary ht (hs.trans hh))
  have hf := congrArg (t * ·) (D_ordinary ht hs)
  simp only [mul_div_cancel₀ _ ht.ne',← mul_assoc] at he hf
  rw [le_div_iff₀ (by positivity : 0 < 6*t)]
  linarith only [he,hf,hu,hv]


end Slope

namespace PairData
open Slope
variable (d : PairData s h a b k)
include d

theorem top_le_alt : b ≤ alt s h := by
  have hp := d.params.bh
  change b / (2 * alt s h) ≤ (1:ℝ)/2 at hp
  have := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  linarith only [(div_le_iff₀ (by positivity : 0 < 2 * alt s h)).mp hp]

theorem low_price_sq : a^2-(q*s)^2 ≤ (h-s)*s/6 := by
  have hs := zero_lt_one.trans_le d.s1
  have hh := hs.trans_le d.sh
  have hsq := pow_le_pow_left₀ hs.le d.sh 2
  have hd : 0 < 4*h^2-s^2 := by linarith only [hsq,sq_pos_of_pos hs]
  have hb := pow_le_pow_left₀ (mul_pos q_pos hh).le d.bq 2
  rw [mul_pow,q_sq] at hb
  have hx : a^2/s^2 + (3/4*h^2)/(4*h^2-s^2) ≤ 1 :=
    (add_le_add le_rfl (div_le_div_of_nonneg_right hb hd.le)).trans d.pair
  rw [← le_sub_iff_add_le,div_le_iff₀ (sq_pos_of_pos hs)] at hx
  have he := mul_le_mul_of_nonneg_right hx hd.le
  rw [mul_right_comm (1-_) (s^2),sub_mul,one_mul,div_mul_cancel₀ _ hd.ne'] at he
  apply le_of_mul_le_mul_right _ hd
  rw [mul_pow,q_sq]
  have hc : 3*(h+s)*s ≤ 2*(4*h^2-s^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr d.sh) (show 0 ≤ 8*h+5*s by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hc (mul_nonneg (sub_nonneg.mpr d.sh) hs.le)]


theorem price_gap : (8*q/9)*(h-s) ≤ b-a := by
  rcases d.sh.eq_or_lt with he|hh
  · have h : a^2 ≤ (q*s)^2 := by linarith only [d.low_price_sq,congrArg (·*s) he]
    have hi : a ≤ q*s := le_of_sq_le_sq h (mul_pos q_pos (zero_lt_one.trans_le d.s1)).le
    rw [← he,sub_self,mul_zero]
    exact sub_nonneg.mpr (hi.trans (he ▸ d.bq))
  have h := Ultra.pair_gap (zero_lt_one.trans_le d.s1) hh d.bq d.pair
  rw [root_three] at h
  linarith only [h]

theorem D_subsidy (ht : 0 < t) (hs : t ≤ s) :
    D t s (q*s) - D t s a ≤ 7*(h-s)/(18*t) := by
  have hx := alt_pos ht hs
  have e := congrArg (t * ·) (D_exact ht hs (mul_pos q_pos (ht.trans_le hs)).le (alt_lower ht hs))
  have f := mul_le_mul_of_nonneg_left (D_minor ht hs a) ht.le
  simp only [mul_div_cancel₀ _ ht.ne',← mul_assoc] at e f
  rw [le_div_iff₀ (by positivity : 0 < 18*t)]
  have hg : q*(((alt t s)^2-(q*s)^2)/alt t s - ((alt t s)^2-a^2)/alt t s) ≤
      (h-s)/6 := by
    rw [← sub_div,← mul_div_assoc,div_le_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_left d.low_price_sq q_pos.le,
      mul_le_mul_of_nonneg_left (alt_lower ht hs) (sub_nonneg.mpr d.sh)]
  linarith only [e,f,hg]

theorem D_height_up (ht : 0 < t) (hs : t ≤ s) :
    D t h b - D t s a ≤ 32*(h-s)/(9*t) := by
  have he := D_price ht (hs.trans d.sh)
    (mul_pos q_pos (ht.trans_le (hs.trans d.sh))).le d.bq
  have hf := D_ordinary_gap ht hs d.sh
  have hg := d.D_subsidy ht hs
  rw [le_div_iff₀ (by positivity : 0 < 6*t)] at hf
  rw [le_div_iff₀ (by positivity : 0 < 18*t)] at hg
  rw [le_div_iff₀ (by positivity : 0 < 9*t)]
  linarith only [hf,hg,mul_le_mul_of_nonneg_right he ht.le]


theorem price_nonneg : 0 ≤ b-a := by
  linarith only [d.price_gap,mul_nonneg q_pos.le (sub_nonneg.mpr d.sh)]

theorem price_strict (hh : s < h) : a < b := by
  linarith only [d.price_gap,mul_pos q_pos (sub_pos.mpr hh)]

theorem price_piece : d.params.β-d.params.u*d.params.α = (b-a)/(2*alt s h) := by
  change b/(2*alt s h) - s/(2*alt s h) * (a/s) = _
  have := zero_lt_one.trans_le d.s1
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ this.ne',sub_div]

theorem D_height_eta (ht : 1 ≤ t) (hs : t ≤ s) :
    (D t h b - D t s a)/(k*alt s h) ≤ d.params.η * ((b-a)/(2*alt s h)) := by
  have ht' := zero_lt_one.trans_le ht
  have he := d.D_height_up ht' hs
  have hf := d.price_gap
  have hg : 4*q*(1+2*s) ≤ k := d.params.ell_sq
  have hi : 3*(1+2*s)*(D t h b - D t s a) ≤ 4*k*(b-a) := by
    have hD : D t h b - D t s a ≤ 32*(h-s)/9 :=
      he.trans (div_le_div_of_nonneg_left (by linarith only [d.sh])
        (by norm_num) (by linarith only [ht]))
    have hx := mul_le_mul hg hf
      (mul_nonneg (by have := q_pos; positivity) (sub_nonneg.mpr d.sh)) d.params.elp.le
    have hy := mul_le_mul_of_nonneg_left hD (show 0 ≤ 1+2*s by linarith only [d.s1])
    linarith only [hx,hy,congrArg (fun x => x*(1+2*s)*(h-s)) q_sq]
  change _ ≤ 8/(3*(1+2*s)) * _
  have := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  have hp : 0 < k := d.params.elp
  have hq : 0 < 1+2*s := by linarith only [d.s1]
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi this.le]


theorem D_scaled (hc : 0 < c) :
    (D s h b-1)/(k*c)*(k*s) ≤ (10*q)*((b-a)/(2*c)) := by
  have hs := zero_lt_one.trans_le d.s1
  have hk : 0 < k := d.params.elp
  have hx := d.D_gap
  rw [root_three,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*s)] at hx
  rw [div_mul_eq_mul_div,← mul_div_assoc (10*q),div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (D s h b-1)*s ≤ 5*q*(b-a) := by
    linarith only [hx,mul_nonneg q_pos.le d.price_nonneg]
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos hk hc).le]

theorem D_five (hc : 0 < c) :
    (D s h b-1)/(k*c) ≤ 5*((b-a)/(2*c))/6 := by
  have hs := zero_lt_one.trans_le d.s1
  have hk : 0 < k := d.params.elp
  have hm : 12*q ≤ k*s := d.params.T_min
  have hf := div_nonneg d.price_nonneg (by positivity : 0 ≤ 2*c)
  apply le_of_mul_le_mul_right _ (mul_pos hk hs)
  linarith only [d.D_scaled hc,mul_le_mul_of_nonneg_right hm hf]

end PairData
end GP.Even
