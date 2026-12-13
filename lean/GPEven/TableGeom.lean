import GPEven.Table

/-! Numerical data shared by the interpolation and slope arguments. -/

noncomputable section
namespace GP.Even
open Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The input to the interpolation inequalities, instantiated by a feasible
price on the full merge tree.  It does not refer to an extension or to any
competitor network. -/
structure Geom (u v : Ultra L) : Prop where
  gap : ∀ {i j : L}, i ≠ j → 1 ≤ u.d i j
  order : ∀ i j k : L, v.d i j ≤ v.d i k ↔ u.d i j ≤ u.d i k
  lower : ∀ i j : L, q * u.d i j ≤ v.d i j
  pair : ∀ {i j k : L}, i ≠ j → u.d i j < u.d i k →
    (v.d i j)^2 / (u.d i j)^2 + (v.d i k)^2 / (4 * (u.d i k)^2 - (u.d i j)^2) ≤ 1
  equi : ∀ {i j k : L}, i ≠ j → u.d i j = u.d i k → u.d i j = u.d j k →
    v.d i j = q * u.d i j
  triple : ∀ {i j k : L}, i ≠ j → u.d i j ≤ u.d i k → u.d i k = u.d j k →
    q * (1 + u.d i j + u.d i k) ≤ v.H

/-- A prescribed isosceles triple with short base AB. -/
structure Face (u : Ultra L) (A B C : L) : Prop where
  ne : A ≠ B
  short : u.d A B ≤ u.d A C
  legs : u.d A C = u.d B C

/-- Normalized barycentric coordinates. -/
structure Bary (x y z : ℝ) : Prop where
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  z0 : 0 ≤ z
  add : x + y + z = 1

/-- Criticality in the given metric and price, independently of the placement. -/
def Critical (u v : Ultra L) (A B C : L) : Prop :=
  u.d A B = 1 ∧ v.d A C = alt (u.d A B) (u.d A C)

end GP.Even
