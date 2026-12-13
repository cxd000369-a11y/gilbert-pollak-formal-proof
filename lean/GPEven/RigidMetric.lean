import GPEven.GradDef

/-! The metric interface for interpolation along a chord of a face. -/
noncomputable section
namespace GP.Even
open GP135 Finset

def faceDist (s h x y z X Y Z : ℝ) : ℝ :=
  Real.sqrt (faceDX s x y X Y ^ 2 + faceDY s h z Z ^ 2)

def FaceLip {L : Type} [Fintype L] [DecidableEq L] (u v : Ultra L) (W : Finset L)
    (A B C : L) : Prop :=
  ∀ {x y z X Y Z : ℝ}, Bary x y z → Bary X Y Z → ∀ U : Finset L,
    faceF u v W A B C X Y Z U - faceF u v W A B C x y z U ≤
      faceDist (u.d A B) (u.d A C) x y z X Y Z

end GP.Even
