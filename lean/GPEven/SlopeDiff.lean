import GPEven.SlopeDUpper
import GPEven.SlopeOffset

/-! # The three differences for an actual descendant (lemmas 13–14) -/
noncomputable section
namespace GP.Even.PairData
open GP135 Slope
variable {t s h a b c k : ℝ} (d : PairData s h a b k)
include d

theorem diff (d₀ : PairData t s c a k) :
    Diff d.params ((a-c)/(2*s)) ((D t s a-1)/(k*s)) ((D t h b-D s h b)/(k*alt s h)) := by
  have ht := zero_lt_one.trans_le d₀.s1
  have hs := zero_lt_one.trans_le d.s1
  have hx := alt_pos hs d.sh
  have hk : 0 < k := d.params.elp
  have ht' := mul_pos hk ht
  have h₀ := div_nonneg d₀.price_nonneg (by positivity : 0 ≤ 2*s)
  have he := d.D_base_scaled d₀
  constructor
  · exact div_nonneg (sub_nonneg.mpr (D_lower ht d₀.sh _)) (mul_pos hk hs).le
  · exact d₀.D_five hs
  · have hb := mul_pos q_pos (hs.trans_le d.sh)
    have hf := D_base_low ht d₀.sh d.sh d.aq (hb.le.trans d.bq) d.top_le_alt
    change 1.98*(s/(2*alt s h))*_ ≤ _
    rw [← mul_div_assoc (1.98:ℝ),div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf (mul_pos (mul_pos hs hk) hx).le]
  · apply le_of_mul_le_mul_right _ ht'
    have hi := mul_le_mul_of_nonneg_right (d.params.F_small d₀.s1) h₀
    change F d.params.u * _ ≤ (d.params.u+0.56)*(k*t)*_ at hi
    linarith only [he,hi]
  · intro hl
    apply le_of_mul_le_mul_right _ ht'
    have hi := mul_le_mul_of_nonneg_right (d.params.F_long d₀.s1 hl) h₀
    change F d.params.u * _ ≤ (d.params.u+0.34*(1-2*q*d.params.u))*(k*t)*_ at hi
    linarith only [he,hi]
  · apply le_of_mul_le_mul_right _ ht'
    have hi := mul_le_mul_of_nonneg_right (d.params.F_combined d₀.s1) h₀
    change (F d.params.u+(0.64-d.params.u)*(10*q))*_ ≤ (d.params.u+0.64)*(k*t)*_ at hi
    have hj := mul_le_mul_of_nonneg_left (d₀.D_scaled hs)
      (show 0 ≤ 0.64-d.params.u by linarith only [d.params.uu])
    linarith only [he,hi,hj]

end GP.Even.PairData
