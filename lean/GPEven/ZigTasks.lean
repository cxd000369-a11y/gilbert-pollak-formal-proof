import GPEven.PathWitness
import GPEven.PassageA

/-! The three normalized obligations in the proof of Theorem A. -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

def NormLower : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (u : Ultra L) (x : L → Plane),
    4 ≤ Fintype.card L → _root_.Even (Fintype.card L) → u.rho = 1 →
    (∀ i j, u.d i j ≤ dist (x i) (x j)) →
    Real.sqrt (u.Bstar^2 + 1/4) ≤ S (univ.image x)

def NormAttain : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (u : Ultra L) (x : L → Plane),
    4 ≤ Fintype.card L → _root_.Even (Fintype.card L) → u.rho = 1 →
    (∀ i j, u.d i j ≤ dist (x i) (x j)) →
    (optima (univ.image x)).Nonempty

def NormPaths : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (u : Ultra L) (x : L → Plane),
    4 ≤ Fintype.card L → _root_.Even (Fintype.card L) → u.rho = 1 →
    (∀ i j, u.d i j ≤ dist (x i) (x j)) →
    S (univ.image x) = Real.sqrt (u.Bstar^2 + 1/4) →
    ∀ D ∈ optima (univ.image x), ∃ p, PathWitness u x u.rho (Fintype.card L - 1) D p

end GP.Even
