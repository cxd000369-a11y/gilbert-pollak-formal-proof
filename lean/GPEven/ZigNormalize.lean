import GPEven.ZigTasks
import GPEven.ZigScale
import GPEven.PriceScale

/-!
# Normalizing all of Theorem A

Both the prescribed ultrametric and the placements are scaled. The
equivalence below transports the two equality criteria as well as the
inequality, attainment and the number of geometric minimizers.
-/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

variable {L : Type} [Fintype L] {u : Ultra L} {x : L → Plane}
    {s : ℝ} {e : Plane ≃ Plane} {X : Finset Plane}

theorem rescale_extremal (he : Zig.Scales s e) (hs : 0 < s) (hn : 2 ≤ Fintype.card L) :
    extremalData (u.rescale s hs) (e ∘ x) ↔ extremalData u x := by
  simp only [extremalData,ordered,Ultra.rescale_d,u.rescale_rho s hs hn,Function.comp_apply,
    he _ _,mul_assoc,mul_right_inj' hs.ne']

theorem rescale_exceptional (hs : 0 < s) (hn : 2 ≤ Fintype.card L) :
    exceptionalFour (u.rescale s hs) ↔ exceptionalFour u := by
  have hlt (a b : ℝ) : s * a < s * b ↔ a < b :=
    ⟨fun h => lt_of_mul_lt_mul_left h hs.le,fun h => mul_lt_mul_of_pos_left h hs⟩
  simp only [exceptionalFour,Ultra.rescale_d,u.rescale_rho s hs hn,mul_right_inj' hs.ne',hlt]

theorem rescale_count (he : Zig.Scales s e) (hs : 0 < s) (hn : 2 ≤ Fintype.card L)
    (hx : X.Nonempty) :
    countOK (u.rescale s hs) (X.image e) ↔ countOK u X := by
  simp only [countOK,he.optima_finite hs hx,he.optima_ncard hs hx,rescale_exceptional hs hn]

variable [DecidableEq L]

def AConclusion (u : Ultra L) (x : L → Plane) : Prop :=
  let X := univ.image x
  let lower := Real.sqrt (u.Bstar^2 + u.rho^2 / 4)
  lower ≤ S X ∧ (optima X).Nonempty ∧
    (S X = lower ↔ extremalData u x) ∧ (S X = lower → countOK u X)

theorem rescale_lower (hs : 0 < s) (hn : 2 ≤ Fintype.card L) :
    Real.sqrt ((u.rescale s hs).Bstar^2 + (u.rescale s hs).rho^2 / 4) =
      s * Real.sqrt (u.Bstar^2 + u.rho^2 / 4) := by
  rw [u.rescale_Bstar s hs hn,u.rescale_rho s hs hn,
      show (s*u.Bstar)^2 + (s*u.rho)^2 / 4 = s^2*(u.Bstar^2 + u.rho^2 / 4) by ring,
      Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]

theorem rescale_conclusion (he : Zig.Scales s e) (hs : 0 < s) (hn : 2 ≤ Fintype.card L) :
    AConclusion (u.rescale s hs) (e ∘ x) ↔ AConclusion u x := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hx : (univ.image x).Nonempty := univ_nonempty.image _
  have hle (a b : ℝ) : s * a ≤ s * b ↔ a ≤ b :=
    ⟨fun h => le_of_mul_le_mul_left h hs,fun h => mul_le_mul_of_nonneg_left h hs.le⟩
  simp only [AConclusion,←image_image,rescale_lower hs hn,he.S_image hs hx,
    hle,mul_right_inj' hs.ne',rescale_extremal he hs hn,rescale_count he hs hn hx,
    he.optima_image hs hx,Set.image_nonempty]

theorem reduce_to_unit
    (h : ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Ultra I) (x : I → Plane),
      4 ≤ Fintype.card I → _root_.Even (Fintype.card I) → u.rho = 1 →
      (∀ i j, u.d i j ≤ dist (x i) (x j)) → AConclusion u x) :
    StatementA := by
  intro I _ _ u x hn he hd
  have h₂ : 2 ≤ Fintype.card I := by omega
  have hr := u.rho_pos h₂
  have hs := inv_pos.mpr hr
  have hg := Zig.dilate_scales hs
  apply (rescale_conclusion hg hs h₂).mp
  apply h I _ _ hn he
  · rw [u.rescale_rho _ hs h₂,inv_mul_cancel₀ hr.ne']
  intro i j
  rw [Function.comp_apply,Function.comp_apply,hg _ _,Ultra.rescale_d]
  exact mul_le_mul_of_nonneg_left (hd i j) hs.le

end GP.Even
