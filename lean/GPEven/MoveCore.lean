import GPEven.MoveFull
import GPEven.Contest

/-! GP-199 §4.5. Two local persistence statements are kept separate.
A fixed-support choice invokes only the closed region condition, while a
moving support invokes only persistence of the strict example or its witness.
-/

noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology

variable {L : Type}

/-- Stability used only for motions with fixed edge bases. -/
def StableZone (r : Trial L) (Z : Set Plane) : Prop :=
  ∀ (σ : ℕ → ℝ) (z : ℕ → Plane), r.SlideRate σ → r.Fit 0 σ z →
    Parallel r.z z r.E → ∀ᶠ t in 𝓝 (0 : ℝ), trace (r.act 0 σ z t) ⊆ Z

variable [Fintype L] [DecidableEq L]

/-- Persistence of the witness when the support is moving. The final
quantifier permits changing to any tied table at the original record. -/
def StableBad (u v : Ultra L) (W : Finset L) (r : Trial L) : Prop :=
  ∀ (w : L → Plane) (σ : ℕ → ℝ) (z : ℕ → Plane),
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ B : Finset L,
    defect u v B (r.act w σ z t) = defect u v W r → Bad u v B (r.act w σ z t)

end GP.Even
