import GPEven.RigidMotion

/-! # Moving barycentric coordinates

Multiplying the apex coordinate by the positive number d puts all three
angular tests in the same cyclic form. A forward ray increases precisely
its own coordinate. The sign at the far end of an even ray and the sign
at the near end of an odd ray are both strict. -/
noncomputable section
namespace GP.Even
open GP135

abbrev B3 := Fin 3 → ℝ

def liftB (H : ℝ) (P : B3) : B3 := ![P 0,P 1,turnD H * P 2]

def turnX : B3 := ![-q,q,0]
def turnY : B3 := ![-1/2,-1/2,1]

def skew (P : B3) (i : Fin 3) : ℝ := P (i+1) - P (i+2)

structure Sweep (P Q : B3) (i : Fin 3) (σ p : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  rise : P i < Q i
  fall : ∀ k, k ≠ i → Q k < P k
  even : p = 0 → 0 ≤ σ * skew P i ∧ 0 < σ * skew Q i
  odd : p = 1 → σ * skew P i < 0 ∧ σ * skew Q i ≤ 0

variable {E H w p σ ex ey r r' gx gy : ℝ} {P Q : B3} {i : Fin 3}

theorem Turn.unique {σ' : ℝ} (h : Turn E p ex ey r gx gy σ)
    (h' : Turn E p ex ey r' gx gy σ') (hy : ey ≠ 0) : σ = σ' := by
  have ha := h.2.1.symm.trans h'.2.1
  apply mul_right_cancel₀ hy
  linarith only [ha]

theorem turnY_ne (i : Fin 3) : turnY i ≠ 0 := by
  fin_cases i <;> norm_num [turnY]

theorem TurnBounds.lift_pos (m : TurnBounds E H) (P : B3) (i : Fin 3) :
    0 < liftB H P i ↔ 0 < P i := by
  fin_cases i
  · exact Iff.rfl
  · exact Iff.rfl
  · exact mul_pos_iff_of_pos_left (zero_lt_one.trans_le m.dp)

theorem TurnBounds.lift_zero (m : TurnBounds E H) (P : B3) (i : Fin 3) :
    liftB H P i = 0 ↔ P i = 0 := by
  fin_cases i
  · exact Iff.rfl
  · exact Iff.rfl
  · exact (mul_eq_zero.trans (or_iff_right (zero_lt_one.trans_le m.dp).ne'))

theorem TurnBounds.lift_lt (m : TurnBounds E H) (P Q : B3) (i : Fin 3) :
    liftB H P i < liftB H Q i ↔ P i < Q i := by
  fin_cases i
  · exact Iff.rfl
  · exact Iff.rfl
  · have hp := zero_lt_one.trans_le m.dp
    exact ⟨fun h => lt_of_mul_lt_mul_left h hp.le,fun h => mul_lt_mul_of_pos_left h hp⟩

theorem bary_nonneg (h : Bary (P 0) (P 1) (P 2)) (i : Fin 3) : 0 ≤ P i := by
  fin_cases i
  · exact h.x0
  · exact h.y0
  · exact h.z0

theorem TurnBounds.lift_nonneg (m : TurnBounds E H) (h : Bary (P 0) (P 1) (P 2))
    (i : Fin 3) : 0 ≤ liftB H P i := by
  rcases (bary_nonneg (P:=P) h i).eq_or_lt with he|he
  · exact ((m.lift_zero P i).mpr he.symm).ge
  exact ((m.lift_pos P i).mpr he).le


theorem SpinStep.motion
    (h : SpinStep E H (turnX i) (turnY i) σ (P 0) (P 1) (P 2) (Q 0) (Q 1) (Q 2) w)
    (m : TurnBounds E H) (hw : 0 < w) :
    P i < Q i ∧ (∀ k, k ≠ i → Q k < P k) ∧
      skew (liftB H Q) i - skew (liftB H P) i = 4*w*σ := by
  fin_cases i
  · obtain ⟨a,b,c,d⟩ := SpinStep.toA h m hw
    refine ⟨a,?_,d⟩
    intro k hk
    fin_cases k
    · exact False.elim (hk rfl)
    · exact b
    · exact c
  · obtain ⟨a,b,c,d⟩ := SpinStep.toB h m hw
    refine ⟨b,?_,d⟩
    intro k hk
    fin_cases k
    · exact a
    · exact False.elim (hk rfl)
    · exact c
  obtain ⟨a,b,c,d⟩ := SpinStep.toC h m hw
  refine ⟨c,?_,d⟩
  intro k hk
  fin_cases k
  · exact a
  · exact b
  · exact False.elim (hk rfl)

theorem SpinStep.sweep
    (h : SpinStep E H (turnX i) (turnY i) σ (P 0) (P 1) (P 2) (Q 0) (Q 1) (Q 2) w)
    (m : TurnBounds E H) (hw : 0 < w)
    (ha : p = 0 → 0 ≤ σ * skew (liftB H P) i)
    (hb : p = 1 → σ * skew (liftB H Q) i ≤ 0) : Sweep (liftB H P) (liftB H Q) i σ p := by
  obtain ⟨a,b,c⟩ := h.motion (P:=P) (Q:=Q) m hw
  have hs : σ * skew (liftB H P) i < σ * skew (liftB H Q) i := by
    rcases h.turn with rfl|rfl <;> linarith only [c,hw]
  exact ⟨h.turn,(m.lift_lt P Q i).mpr a,fun k hk => (m.lift_lt Q P k).mpr (b k hk),
    fun he => ⟨ha he,(ha he).trans_lt hs⟩,fun he => ⟨hs.trans_le (hb he),hb he⟩⟩

end GP.Even
