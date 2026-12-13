import GPEven.Opt
import GPEven.Merge
import GPEven.ZigModel

/-! Working form of A.  The network inequality follows from the infimum
bound by the comparison theorem for finite unions of segments. -/

noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

variable {L : Type} [Fintype L]

def ordered (x : L → Plane) (e : Fin (Fintype.card L) ≃ L) (r : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  ∀ i k, dist (x (e i)) (x (e k)) = r * dist (Zig.point j t i.val) (Zig.point j t k.val)

def extremalData (u : Ultra L) (x : L → Plane) : Prop :=
  ∃ (e : Fin (Fintype.card L) ≃ L) (j : ℕ) (t : ℝ),
    j+1 < Fintype.card L ∧ 0 ≤ t ∧ ordered x e u.rho j t ∧
    ∀ i k, u.d (e i) (e k) = u.rho * Zig.sep j t i.val k.val

def exceptionalFour (u : Ultra L) : Prop :=
  Fintype.card L = 4 ∧
    ((∀ i j, i ≠ j → u.d i j = u.rho) ∨ (∃ i, ∀ j, i ≠ j → u.rho < u.d i j))

def countOK (u : Ultra L) (X : Finset Plane) : Prop :=
  (optima X).Finite ∧ (optima X).ncard = if exceptionalFour u then 2 else 1

def StatementA : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (u : Ultra I) (x : I → Plane),
    4 ≤ Fintype.card I → Even (Fintype.card I) →
    (∀ i j, u.d i j ≤ dist (x i) (x j)) →
    let X := univ.image x
    let lower := Real.sqrt (u.Bstar^2 + u.rho^2 / 4)
    lower ≤ S X ∧ (optima X).Nonempty ∧
    (S X = lower ↔ extremalData u x) ∧ (S X = lower → countOK u X)

def StatementTwo : Prop :=
  ∀ X : Finset Plane, X.card = 2 → ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      S X = dist a b ∧ M X = dist a b ∧ optima X = {segment ℝ a b}

end GP.Even
