import GPEven.SlopeDHeight

/-!
# Changing the base: lower comparison of the two increments (lemma 14)

A finite difference argument compares two reciprocal terms in A.  It
applies without taking a derivative and includes the case t = s.
-/
noncomputable section
namespace GP.Even.Slope
open GP135

variable {t s h a b X Y H Q : ℝ}

theorem alt_increment (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) :
    4*(alt t h-alt s h)*alt s h ≤ s*(s-t) := by
  linarith only [alt_sq ht (hs.trans hh),alt_sq (ht.trans_le hs) hh,
    sq_nonneg (s-t),sq_nonneg (alt t h-alt s h)]

theorem alt_increment_upper (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) :
    (s*alt t h-t*alt s h)*alt s h ≤ (s-t)*h^2 := by
  linarith only [mul_le_mul_of_nonneg_left (alt_increment ht hs hh) (ht.trans_le hs).le,
    congrArg (fun v => (s-t)*v) (alt_sq (ht.trans_le hs) hh)]

theorem alt_increment_lower (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) :
    (1-(s/(2*alt s h))^2)*(s-t)*alt t h ≤ s*alt s h-t*alt t h := by
  have hH := alt_pos (ht.trans_le hs) hh
  have h1 := alt_increment ht hs hh
  have h2 : 4*(alt t h-alt s h)*(alt s h)^2 ≤ s*(s-t)*alt t h := by
    linarith only [mul_le_mul_of_nonneg_right h1 hH.le,
      mul_le_mul_of_nonneg_left (alt_antitone ht hs hh)
        (mul_nonneg (ht.trans_le hs).le (sub_nonneg.mpr hs))]
  field_simp
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left h2 (ht.trans_le hs).le]

theorem base_alt_mono (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) : t*alt t h ≤ s*alt s h := by
  have hH := alt_pos (ht.trans_le hs) hh
  have hu : (s/(2*alt s h))^2 ≤ 1 := by
    rw [div_pow,div_le_iff₀ (by positivity : 0 < (2*alt s h)^2)]
    linarith only [alt_sq (ht.trans_le hs) hh,pow_le_pow_left₀ (ht.trans_le hs).le hh 2,
      sq_nonneg s]
  exact sub_nonneg.mp ((mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs))
    (alt_nonneg _ _)).trans (alt_increment_lower ht hs hh))


theorem D_change (ht : 0 < t) (hh : t ≤ h) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ alt t h) :
    D t h a-D t h b = (2*q*(7/6)*(b^2-a^2))/(t*alt t h) := by
  have ha' := D_exact ht hh ha (hab.trans hb)
  have hb' := D_exact ht hh (ha.trans hab) hb
  rw [← add_sub_add_right_eq_sub (D t h a) (D t h b) (1/2),ha',hb']
  ring

theorem D_floor (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) (hb : 0 ≤ b)
    (hb' : b ≤ alt s h) :
    D t h (alt s h)-D s h (alt s h) ≤ D t h b-D s h b := by
  have hdiff : 0 ≤ (alt s h)^2-b^2 := sub_nonneg.mpr (pow_le_pow_left₀ hb hb' 2)
  have hmul : 0 ≤ 2*q*(7/6)*((alt s h)^2-b^2) := by have := q_pos; positivity
  have htx := mul_pos ht (alt_pos ht (hs.trans hh))
  have hx := div_le_div_of_nonneg_left hmul htx (base_alt_mono ht hs hh)
  rw [← D_change ht (hs.trans hh) hb hb' (alt_antitone ht hs hh),
    ← D_change (ht.trans_le hs) hh hb hb' le_rfl] at hx
  linarith only [hx]

def amp (s t X H : ℝ) := H + s*(s+t)*(1/(4*(X+H)) + 7/(24*X))

theorem D_amp (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h) :
    D t h (alt s h)-D s h (alt s h) =
      2*q*(s-t)/(s*t) * amp s t (alt t h) (alt s h) := by
  have hX := alt_pos ht (hs.trans hh)
  have hH := alt_pos (ht.trans_le hs) hh
  have hs' := ht.trans_le hs
  have ht₁ := D_exact ht (hs.trans hh) hH.le (alt_antitone ht hs hh)
  have hs₁ := D_exact hs' hh hH.le le_rfl
  rw [← add_sub_add_right_eq_sub (D t h (alt s h)) (D s h (alt s h)) (1/2),ht₁,hs₁]
  have hx : (alt t h)^2-(alt s h)^2 = (s-t)*(s+t)/4 := by
    linarith only [alt_sq ht (hs.trans hh),alt_sq hs' hh]
  have he : alt t h = alt s h+(s-t)*(s+t)/(4*(alt t h+alt s h)) := by
    rw [← sub_eq_iff_eq_add',eq_div_iff (by positivity : 4*(alt t h+alt s h) ≠ 0)]
    linarith only [hx]
  rw [hx,sub_self,zero_div,mul_zero,add_zero]
  unfold amp
  conv_lhs => lhs; rhs; lhs; rw [he]
  field_simp
  ring


private theorem amp_correction (hQ : 0 < Q) (hH : Q ≤ H) (hX : H ≤ X) (hY : Q ≤ Y)
    (hxy : X-Y ≤ H-Q) :
    1/(4*(Y+Q))+7/(24*Y)-(1/(4*(X+H))+7/(24*X)) ≤
      5/12*((H-Q)/(H*Q)) := by
  have hH' := hQ.trans_le hH
  have hX' := hH'.trans_le hX
  have hY' := hQ.trans_le hY
  have h1 : 1/(Y+Q)-1/(X+H) ≤ (H-Q)/(2*(H*Q)) := by
    rw [div_sub_div _ _ (by positivity : Y+Q ≠ 0) (by positivity : X+H ≠ 0)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hxy (mul_pos hH' hQ).le,
      mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add hY (le_refl Q))
        (add_le_add hX (le_refl H)) (add_pos hH' hH').le (add_pos hY' hQ).le)
          (sub_nonneg.mpr hH)]
  have h2 : 1/Y-1/X ≤ (H-Q)/(H*Q) := by
    rw [div_sub_div _ _ hY'.ne' hX'.ne']
    refine le_trans (div_le_div_of_nonneg_right (by simpa using hxy : 1*X-Y*1 ≤ H-Q)
      (mul_pos hY' hX').le) ?_
    rw [mul_comm Y]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hH) (mul_pos hH' hQ)
      (mul_le_mul hX hY hQ.le hX'.le)
  have h3 : 1/(4*(Y+Q))+7/(24*Y)-(1/(4*(X+H))+7/(24*X)) =
      1/4*(1/(Y+Q)-1/(X+H)) + 7/24*(1/Y-1/X) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [h3]
  rw [show (H-Q)/(2*(H*Q)) = 1/2*((H-Q)/(H*Q)) by ring] at h1
  linarith only [h1,h2]


private theorem amp_ratio (ht : 0 < t) (hs : t ≤ s)
    (hQ : 0 < Q) (hH : Q ≤ H) (hX : H ≤ X) (hY : Q ≤ Y)
    (hxy : X-Y ≤ H-Q) (hq : Q^2 = 3/4*s^2) :
    0.99 * amp s t Y Q ≤ amp s t X H := by
  have hs' := ht.trans_le hs
  have hH' := hQ.trans_le hH
  have hY' := hQ.trans_le hY
  have h₀ : Q ≤ amp s t Y Q := by
    unfold amp
    exact le_add_of_nonneg_right (by positivity)
  have hm : s*(s+t) ≤ 2*s^2 := by linarith only [mul_le_mul_of_nonneg_left hs hs'.le]
  have ha := mul_le_mul (amp_correction hQ hH hX hY hxy) hm
    (by positivity) (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hH) (mul_pos hH' hQ).le))
  have hb : 5/12 * ((H-Q)/(H*Q))*(2*s^2) ≤ H-Q+Q/100 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hH' hQ)]
    apply le_of_mul_le_mul_left _ (show 0 < (9:ℝ) by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (sq_nonneg (3*H-3.152*Q)) hQ.le,
      mul_nonneg (mul_pos hH' hQ).le hQ.le, mul_nonneg (sq_nonneg Q) hQ.le,
      congrArg (fun x => x*(H-Q)) hq]
  have hc := ha.trans hb
  unfold amp at h₀ ⊢
  linarith only [hc,h₀]


theorem D_base_low (ht : 0 < t) (hs : t ≤ s) (hh : s ≤ h)
    (ha : q*s ≤ a) (hb : 0 ≤ b) (hb' : b ≤ alt s h) :
    0.99 * (D t s a-1) ≤ D t h b-D s h b := by
  have hs' := ht.trans_le hs
  have hQ := mul_pos q_pos hs'
  have hH := (mul_le_mul_of_nonneg_left hh q_pos.le).trans (alt_lower hs' hh)
  have hX := alt_antitone ht hs hh
  have hY := alt_lower ht hs
  have hxy : alt t h-alt t s ≤ alt s h-q*s := by
    have hxy := alt_mono ht hs hh
    apply le_of_mul_le_mul_right _ (add_pos (alt_pos hs' hh) hQ)
    have he := mul_le_mul_of_nonneg_left (add_le_add hX hY) (sub_nonneg.mpr hxy)
    linarith only [he,alt_sq ht hs,alt_sq ht (hs.trans hh),alt_sq hs' hh,
      congrArg (·*s^2) q_sq]
  have hc := amp_ratio ht hs hQ hH hX hY hxy (by rw [mul_pow,q_sq])
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (D_price ht hs hQ.le ha) le_rfl) (by norm_num)) ?_
  apply le_trans _ (D_floor ht hs hh hb hb')
  have he := D_amp ht hs (le_refl s)
  rw [alt_diag hs',D_diag hs' le_rfl] at he
  rw [he,D_amp ht hs hh,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc
    (div_nonneg (mul_nonneg q_twice_pos.le (sub_nonneg.mpr hs)) (mul_pos hs' ht).le)

end GP.Even.Slope
