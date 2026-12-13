import GPEven.GradLine

/-! # Dividing by the common denominator and recognizing criticality -/

noncomputable section
namespace GP.Even.Slope

namespace Params
variable (p : Params)

def unit (r : ℝ) := r/Real.sqrt (p.ell^2+4)/p.s

theorem unit_sq (x y : ℝ) :
    (p.unit x)^2+(p.unit y)^2 = (x^2+y^2)/(p.T^2+4*p.s^2) := by
  unfold unit T
  rw [div_pow,div_pow,div_pow,div_pow,Real.sq_sqrt (by positivity),
    ← add_div,← add_div,div_div]
  congr 1
  ring

theorem unit_one (hs : p.s = 1) (x : ℝ) : Real.sqrt (p.ell^2+4)*p.unit x = x := by
  rw [unit,hs,div_one,mul_div_cancel₀ _ (by positivity : Real.sqrt (p.ell^2+4) ≠ 0)]

end Params

variable {p : Params} {x y : ℝ}

theorem Fits.normalize {P : ℝ → ℝ → Prop} (h : Fits p P x y) :
    (p.unit x)^2+(p.unit y)^2 ≤ 1 ∧
    ((p.unit x)^2+(p.unit y)^2 = 1 → p.s = 1 ∧ P x y) := by
  have hs := p.sp
  have hp : 0 < p.T^2+4*p.s^2 := by positivity
  have he := pow_le_pow_left₀ zero_le_one p.s1 2
  rw [p.unit_sq,div_le_iff₀ hp,div_eq_iff hp.ne']
  refine ⟨by linarith only [h.1,he],fun e => ?_⟩
  have hs₁ : p.s = 1 := le_antisymm
    (le_of_sq_le_sq (by linarith only [e,h.1]) zero_le_one) p.s1
  rw [hs₁] at e
  exact ⟨hs₁,h.2 (by linarith only [e])⟩

theorem Spin.turn {i ex ey r σ : ℝ} (hs : p.s = 1)
    (h : Spin p.T i ex ey r x y σ) :
    Turn p.ell i ex ey r (p.unit x) (p.unit y) σ := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  rw [Params.T,hs,mul_one] at h₁ h₂
  exact ⟨h₀,(p.unit_one hs x).trans h₁,(p.unit_one hs y).trans h₂,h₃,h₄⟩

end GP.Even.Slope


namespace GP.Even
open Slope

theorem PairData.critical {s h a b k : ℝ} (d : PairData s h a b k) (hc : d.params.c = 0) :
    b = alt s h := by
  have he := Cuts.β_scale d
  rw [d.params.critical_β hc] at he
  linarith only [he]

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {U : Finset L}
   {A B C : L}

theorem Geom.critical_of_slope (g : Geom u v) (f : Face u A B C)
    (hs : (g.params f).s = 1) (hc : (g.params f).c = 0) : Critical u v A B C :=
  ⟨hs,(g.pairData f).critical hc⟩

theorem Geom.delta_of_vanish (g : Geom u v) (f : Face u A B C) (hv : (g.costs f U).V = 0) :
    delta u U C (u.d A C) = u.d A C :=
  (g.cuts U f).C.free hv (alt_pos f.pos f.short)

theorem Geom.delta_of_zero_P (g : Geom u v) (f : Face u A B C) (hp : (g.costs f U).P = 0) :
    max (u.d A B) (delta u U A (u.d A C)) = u.d A C :=
  (g.cuts U f).A.at_root (g.pairData f) hp

end GP.Even
