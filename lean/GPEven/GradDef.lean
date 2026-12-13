import GPEven.TableGeom
import GPEven.Ext

/-!
# Interface for the directional estimate on a face
The line runs from (x,y,z) to (X,Y,Z), in barycentric coordinates.  The
gradient components are in actual Cartesian length units.  At saturation
we retain the chosen corner, the turn and the first split heights.
-/

noncomputable section
namespace GP.Even
open GP135

def mixR (x X t : ℝ) := x + t*(X-x)

def faceDX (s x y X Y : ℝ) := s*((Y-X)-(y-x))/2
def faceDY (s h z Z : ℝ) := alt s h*(Z-z)

def Turn (l p ex ey r gx gy σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧
  Real.sqrt (l^2+4)*gx = l*ex-2*σ*ey ∧
  Real.sqrt (l^2+4)*gy = l*ey+2*σ*ex ∧
  (p = 0 → 0 ≤ σ*r) ∧ (p = 1 → σ*r ≤ 0)

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The indicated group contains precisely one corner.  Its gradient
points in the stated direction. -/
def SingleTurn (u v : Ultra L) (W : Finset L) (A B C : L)
    (x y z : ℝ) (U : Finset L) (gx gy : ℝ) : Prop :=
  let s := u.d A B
  let h := u.d A C
  let d := Real.sqrt 3 * alt s h / s - 1/2
  let p := chi W U
  delta u U C h = h ∧ ∃ σ : ℝ,
    (A ∈ U ∧ B ∉ U ∧ C ∉ U ∧
      Turn (ell v) p (-q) (-1/2) (y-d*z) gx gy σ ∧
      (s < h → p = 0 → σ = 1)) ∨
    (B ∈ U ∧ A ∉ U ∧ C ∉ U ∧
      Turn (ell v) p q (-1/2) (d*z-x) gx gy σ ∧
      (s < h → p = 0 → σ = -1)) ∨
    (C ∈ U ∧ A ∉ U ∧ B ∉ U ∧
      Turn (ell v) p 0 1 (x-y) gx gy σ ∧
      max s (delta u U A h) = h)


def FaceLocal (u v : Ultra L) (W : Finset L) (A B C : L)
    (x y z X Y Z : ℝ) (U : Finset L) : Prop :=
  let s := u.d A B
  let h := u.d A C
  ∃ gx gy ε : ℝ, 0 < ε ∧
    (∀ t ∈ Set.Icc (0:ℝ) ε,
      faceF u v W A B C (mixR x X t) (mixR y Y t) (mixR z Z t) U -
          faceF u v W A B C x y z U =
        t*(gx*faceDX s x y X Y + gy*faceDY s h z Z)) ∧
    gx^2+gy^2 ≤ 1 ∧
    (gx^2+gy^2 = 1 → Critical u v A B C ∧
      (SingleTurn u v W A B C x y z U gx gy ∨
       SingleTurn u v W A B C x y z Uᶜ (-gx) (-gy)))

/-- Quantified over every admissible segment of this face. -/
def FaceLocalAll (u v : Ultra L) (W : Finset L) (A B C : L) : Prop :=
  ∀ {x y z X Y Z : ℝ}, Bary x y z → Bary X Y Z → ∀ U : Finset L,
    FaceLocal u v W A B C x y z X Y Z U

end GP.Even
