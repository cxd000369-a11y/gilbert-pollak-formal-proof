import GPEven.TableGeom
import GP.Trial
import GP.Geometric

/-! The two types of failed comparisons, and the order of the selections in §4.
A record has no fixed tree shape, no fixed bound on its number of rods, and no
restriction on coincident coordinates other than spacing of the support labels. -/

noncomputable section
namespace GP.Even
open GP135 Finset
variable {L : Type}

/-- Geometric image with all vertices included, even in the edgeless case. -/
def trace (r : Trial L) : Set Plane :=
  r.z '' (↑r.V : Set ℕ) ∪ rodUnion r.E (fun e => r.z e.1) (fun e => r.z e.2)

structure Drawn (u : Ultra L) (s : Finset L) (x : L → Plane) (a b c : L) : Prop
    extends Face u a b c where
  ma : a ∈ s
  mb : b ∈ s
  mc : c ∈ s
  ab : dist (x a) (x b) = u.d a b
  ac : dist (x a) (x c) = u.d a c
  bc : dist (x b) (x c) = u.d b c

def triangle (a b c : Plane) : Set Plane := convexHull ℝ {a,b,c}

def KG (u v : Ultra L) (s : Finset L) (x : L → Plane) : Set Plane :=
  {p | OnGraph u s x p ∨ ∃ a b c, Drawn u s x a b c ∧ Critical u v a b c ∧
    p ∈ triangle (x a) (x b) (x c)}

def tied [DecidableEq L] (u : Ultra L) (s : Finset L) (x : L → Plane) : Finset (L × L) :=
  s.offDiag.filter (fun e => dist (x e.1) (x e.2) = u.d e.1 e.2)

variable [Fintype L] [DecidableEq L]

def R (u v : Ultra L) (W : Finset L) (r : Trial L) : ℝ :=
  bound v + ∑ i ∈ r.K, edgeF u v W (r.P i) (r.B i)

def defect (u v : Ultra L) (W : Finset L) (r : Trial L) : ℝ :=
  R u v W r - r.T

def Bad (u v : Ultra L) (W : Finset L) (r : Trial L) : Prop :=
  0 < defect u v W r ∨ (defect u v W r = 0 ∧ ¬ trace r ⊆ KG u v r.s r.x)

/-- Every table in the comparison is a single even set of labels.
The last integer selection counts both orientations of each tight edge. -/
structure Top (u v : Ultra L) (W : Finset L) (r : Trial L) : Prop extends r.Valid u where
  parity : W.card % 2 = 0
  bad : Bad u v W r
  least : ∀ w : Trial L, w.Valid u → ∀ B : Finset L, B.card % 2 = 0 →
    Bad u v B w → r.k ≤ w.k
  leastM : ∀ w : Trial L, w.Valid u → w.k = r.k → ∀ B : Finset L, B.card % 2 = 0 →
    Bad u v B w → r.s.card ≤ w.s.card
  maxD : ∀ w : Trial L, w.Valid u → w.k = r.k → w.s.card = r.s.card →
    ∀ B : Finset L, B.card % 2 = 0 → defect u v B w ≤ defect u v W r
  minE : ∀ w : Trial L, w.Valid u → w.k = r.k → w.s.card = r.s.card →
    ∀ B : Finset L, B.card % 2 = 0 → defect u v B w = defect u v W r →
      Bad u v B w → (tied u r.s r.x).card ≤ (tied u w.s w.x).card

/-- In the equality case the second selection takes place in the closed
region Z. The global maximum and the first three integer comparisons carry
no such restriction. -/
structure Best (u v : Ultra L) (W : Finset L) (r : Trial L) (Z : Set Plane) : Prop
    extends Top u v W r where
  inside : trace r ⊆ Z
  optT : ∀ w : Trial L, w.Valid u → w.k = r.k → w.s = r.s → w.x = r.x →
    trace w ⊆ Z → ∀ B : Finset L, B.card % 2 = 0 → defect u v B w = defect u v W r →
    (0 < defect u v W r → r.T ≤ w.T) ∧ (defect u v W r = 0 → w.T ≤ r.T)
  minA : ∀ w : Trial L, w.Valid u → w.k = r.k → w.s = r.s → w.x = r.x →
    trace w ⊆ Z → ∀ B : Finset L, B.card % 2 = 0 → defect u v B w = defect u v W r →
    w.T = r.T → r.A u ≤ w.A u

theorem Bad.nonneg {u v : Ultra L} {r : Trial L} {W : Finset L} (h : Bad u v W r) :
    0 ≤ defect u v W r := h.elim (fun hp => hp.le) fun he => he.1.ge

end GP.Even
