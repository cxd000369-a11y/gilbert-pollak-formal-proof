import GPEven.GradApply
import GPEven.GradSwap

/-!
# GP-199 §§3.1–3.11, local slope estimate with the equality directions

The one-sided affine interval is along the chosen segment, including
its initial point. No regularity assumption on the endpoints is needed.
-/

noncomputable section
namespace GP.Even.Geom
open Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W U : Finset L}
  {A B C : L} (g : Geom u v) (f : Face u A B C)

include g f

theorem localB {x y z X Y Z : ℝ} (h₀ : Bary x y z) (h₁ : Bary X Y Z)
    (ha : A ∉ U) (hb : B ∈ U) (hc : C ∉ U) : FaceLocal u v W A B C x y z X Y Z U :=
  (g.localA f.swap h₀.swap h₁.swap hb ha hc).flipAB g f

omit f in
theorem faceLocalAll (hw : W.card % 2 = 0) (f : Face u A B C) :
    FaceLocalAll u v W A B C := by
  intro x y z X Y Z h₀ h₁ U
  by_cases ha : A ∈ U
  · by_cases hb : B ∈ U
    · by_cases hc : C ∈ U
      · exact (g.localNone f h₀ h₁ (U := Uᶜ)
          (by simpa using ha) (by simpa using hb) (by simpa using hc)).complement hw h₀ h₁
      · exact (g.localC f h₀ h₁ (U := Uᶜ)
          (by simpa using ha) (by simpa using hb) (by simpa using hc)).complement hw h₀ h₁
    · by_cases hc : C ∈ U
      · exact (g.localB f h₀ h₁ (U := Uᶜ)
          (by simpa using ha) (by simpa using hb) (by simpa using hc)).complement hw h₀ h₁
      · exact g.localA f h₀ h₁ ha hb hc
  · by_cases hb : B ∈ U
    · by_cases hc : C ∈ U
      · exact (g.localA f h₀ h₁ (U := Uᶜ)
          (by simpa using ha) (by simpa using hb) (by simpa using hc)).complement hw h₀ h₁
      · exact g.localB f h₀ h₁ ha hb hc
    · by_cases hc : C ∈ U
      · exact g.localC f h₀ h₁ ha hb hc
      · exact g.localNone f h₀ h₁ ha hb hc

end GP.Even.Geom
