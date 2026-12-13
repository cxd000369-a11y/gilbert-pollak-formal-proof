import GP.MotionBasic

/-!
# Supporting triangles and quadrilaterals in §§4.9–4.10

A quadrilateral carries the four prescribed edges. The strict inequalities
for its diagonals allow perturbations. All comparisons are made with the
original labels, including those not used as support coordinates.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset

variable {L : Type} [DecidableEq L]

structure FlexQuad (u : Ultra L) (r : Trial L) (a b c d : L) : Prop where
  support : r.s = {a,b,c,d}
  ab : dist (r.x a) (r.x b) = u.d a b
  bc : dist (r.x b) (r.x c) = u.d b c
  cd : dist (r.x c) (r.x d) = u.d c d
  da : dist (r.x d) (r.x a) = u.d d a
  ac : u.d a c < dist (r.x a) (r.x c)
  bd : u.d b d < dist (r.x b) (r.x d)
  opposite : cross (r.x c-r.x a) (r.x b-r.x a) *
    cross (r.x c-r.x a) (r.x d-r.x a) < 0

structure FlexTri (u : Ultra L) (r : Trial L) (a b c : L) : Prop where
  support : r.s = {a,b,c}
  ab : dist (r.x a) (r.x b) = u.d a b
  bc : dist (r.x b) (r.x c) = u.d b c
  ac : u.d a c < dist (r.x a) (r.x c)
  corner : cross (r.x a-r.x b) (r.x c-r.x b) ≠ 0

omit [DecidableEq L] in
def EnergyComparison (u : Ultra L) (r : Trial L) (a b c d : L) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ y : L → Plane, Spaced u r.s y →
    (∀ i ∈ r.s, ∀ k ∈ r.s, dist (r.x i) (r.x k) = u.d i k → dist (y i) (y k) = u.d i k) →
    A * dist (r.x a) (r.x c)^2 + B * dist (r.x b) (r.x d)^2 ≤
      A * dist (y a) (y c)^2 + B * dist (y b) (y d)^2

end GP.Even
