import GPEven.TableDelta
import GP.ChordVertex

/-! Height and clipping bounds for the common edge parameters. -/

noncomputable section
namespace GP.Even
open Finset GP135

variable {s t h b : ℝ}

theorem alt_sq (ht : 0 < t) (hh : t ≤ h) : (alt t h)^2 = h^2 - t^2/4 := by
  apply Real.sq_sqrt
  linarith only [(sq_le_sq₀ ht.le (ht.le.trans hh)).mpr hh, sq_nonneg t]

theorem alt_nonneg (t h : ℝ) : 0 ≤ alt t h := Real.sqrt_nonneg _

theorem alt_lower (ht : 0 < t) (hh : t ≤ h) : q * h ≤ alt t h := by
  apply le_of_sq_le_sq _ (alt_nonneg _ _)
  rw [mul_pow,q_sq,alt_sq ht hh]
  linarith only [(sq_le_sq₀ ht.le (ht.le.trans hh)).mpr hh]

theorem alt_pos (ht : 0 < t) (hh : t ≤ h) : 0 < alt t h :=
  (mul_pos q_pos (ht.trans_le hh)).trans_le (alt_lower ht hh)

theorem alt_diag (ht : 0 < t) : alt t t = q * t := by
  apply le_antisymm _ (alt_lower ht le_rfl)
  apply le_of_sq_le_sq _ (mul_nonneg q_pos.le ht.le)
  rw [mul_pow,q_sq,alt_sq ht le_rfl]
  linarith

theorem alt_antitone (hs : 0 < s) (hst : s ≤ t) (hh : t ≤ h) :
    alt t h ≤ alt s h := by
  apply le_of_sq_le_sq _ (alt_nonneg _ _)
  rw [alt_sq (hs.trans_le hst) hh,alt_sq hs (hst.trans hh)]
  linarith only [(sq_le_sq₀ hs.le (hs.le.trans hst)).mpr hst]

theorem clipC_nonneg (s h b : ℝ) : 0 ≤ clipC s h b := le_max_left _ _

theorem clipC_diag (ht : 0 < t) (hb : q * t ≤ b) : clipC t t b = 0 := by
  unfold clipC
  rw [alt_diag ht]
  apply max_eq_left
  have hq := mul_pos q_pos ht
  exact sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hq)).mpr
    ((sq_le_sq₀ hq.le (hq.le.trans hb)).mpr hb))

theorem clipC_antitone (hs : 0 < s) (hst : s ≤ t) (hh : t ≤ h) (b : ℝ) :
    clipC t h b ≤ clipC s h b := by
  have ht := alt_pos (hs.trans_le hst) hh
  exact max_le_max le_rfl (sub_le_sub_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ht)
      ((sq_le_sq₀ ht.le (alt_nonneg _ _)).mpr (alt_antitone hs hst hh))) _)

theorem D_diag (ht : 0 < t) (hb : q * t ≤ b) : D t t b = 1 := by
  rw [D,clipC_diag ht hb,alt_diag ht]
  have e : Real.sqrt 3 * q = 3/2 := by
    rw [show Real.sqrt 3 = 2*q by unfold q; ring]
    linarith only [q_sq]
  simp only [mul_zero,zero_div,add_zero,mul_one,← mul_assoc,e,mul_div_cancel_right₀ _ ht.ne']
  norm_num

theorem D_antitone (hs : 0 < s) (hst : s ≤ t) (hh : t ≤ h) (b : ℝ) :
    D t h b ≤ D s h b := by
  have hc := clipC_antitone hs hst hh b
  have ha := alt_antitone hs hst hh
  have hr : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  apply sub_le_sub_right
  have cp : 0 ≤ Real.sqrt 3 * (1 + 7 * clipC s h b / 6) :=
    mul_nonneg hr (by linarith only [clipC_nonneg s h b])
  apply div_le_div₀ (mul_nonneg cp (alt_nonneg _ _)) _ hs hst
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hc]) hr)
    ha (alt_nonneg _ _) cp

theorem d_lower (ht : 0 < t) (hh : t ≤ h) :
    1 ≤ Real.sqrt 3 * (alt t h / t) - 1/2 := by
  have hq : q ≤ alt t h / t :=
    (le_div_iff₀ ht).mpr ((mul_le_mul_of_nonneg_left hh q_pos.le).trans (alt_lower ht hh))
  rw [show Real.sqrt 3 = 2*q by unfold q; ring]
  linarith only [mul_le_mul_of_nonneg_left hq q_pos.le,q_sq]

theorem d_le_D (ht : 0 < t) (_hh : t ≤ h) (b : ℝ) :
    Real.sqrt 3 * (alt t h / t) - 1/2 ≤ D t h b := by
  have ha : 0 ≤ Real.sqrt 3 * (alt t h / t) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (alt_nonneg _ _) ht.le)
  unfold D
  rw [mul_div_assoc]
  have h : 1 ≤ 1 + 7 * clipC t h b / 6 := by linarith only [clipC_nonneg t h b]
  apply sub_le_sub_right
  rw [mul_right_comm (Real.sqrt 3)]
  exact le_mul_of_one_le_right ha h

theorem D_lower (ht : 0 < t) (hh : t ≤ h) (b : ℝ) : 1 ≤ D t h b :=
  (d_lower ht hh).trans (d_le_D ht hh b)

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {i j : L}

theorem slopeB_lower (u v : Ultra L) (U : Finset L) (hij : i ≠ j) :
    2 ≤ slopeB u v U i j := by
  unfold slopeB
  linarith only [D_lower (delta_pos u U i (u.pos hij)) (delta_le u U i _) (v.d i j)]

end GP.Even
