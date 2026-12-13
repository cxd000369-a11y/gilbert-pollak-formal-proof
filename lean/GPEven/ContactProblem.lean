import GPEven.Problem
import Mathlib.Analysis.Convex.Hull

/-!
# Independent statement of the contact inequality (§§1.4–1.6)

This file only uses the problem definitions and mathlib. The geometric metric d,
the induced price metric v, and the support s play different roles. Coordinates
outside s do not occur in the demands. All labels do occur in the class charges,
the minimum defining firstSplit, and the partition.
-/

noncomputable section
namespace GP199
open Finset
open scoped Classical
namespace Contact

variable {I : Type} [Fintype I] [DecidableEq I]

def cluster (v : I → I → ℝ) (r : ℝ) (i : I) : Finset I :=
  univ.filter (fun j => v i j ≤ r)

def price (d : I → I → ℝ) (τ : Finset I → ℝ) (i j : I) : ℝ :=
  τ (cluster d (d i j) i)

def levels (v : I → I → ℝ) : Finset ℝ :=
  insert 0 (univ.image fun p : I × I => v p.1 p.2)

def nextLevel (v : I → I → ℝ) (r : ℝ) : ℝ :=
  if h : ((levels v).filter fun s => r < s).Nonempty then
    ((levels v).filter fun s => r < s).min' h
  else r

def charge (C U : Finset I) : ℝ :=
  if Disjoint C U then 0 else if C ⊆ U then 1 else 1/2

/-- Integral of the negative class charges, exactly as a finite staircase. -/
def potential (v : I → I → ℝ) (U : Finset I) (i : I) : ℝ :=
  -∑ r ∈ levels v, (nextLevel v r - r) *
     ∑ C ∈ (univ.image (cluster v r)).erase (cluster v r i), charge C U

def bit (U : Finset I) (i : I) : ℝ := if i ∈ U then 1 else 0

def firstSplit (d : I → I → ℝ) (U : Finset I) (i j : I) : ℝ :=
  (insert (d i j) ((univ.filter fun k => bit U i ≠ bit U k).image (d i))).min'
    (insert_nonempty _ _)

/-- Parameter b_i of (1.7). -/
def slope (d v : I → I → ℝ) (U : Finset I) (i j : I) : ℝ :=
  let r := firstSplit d U i j
  let h := Real.sqrt ((d i j)^2 - r^2/4)
  let c := max 0 (1 - (v i j)^2 / h^2)
  1 + (Real.sqrt 3 * (1 + 7 * c / 6) * h / r - 1/2)

def correction (d v : I → I → ℝ) (W U : Finset I) (a b : I) (t : ℝ) : ℝ :=
  let χ : ℝ := ((U ∩ W).card % 2 : ℕ)
  if a = b then bit U a + χ * (1 - 2 * bit U a) else
    (1-t) * bit U a + t * bit U b +
      χ * ((1 - 2 * bit U a) * max 0 (1 - slope d v U a b * t) +
           (1 - 2 * bit U b) * max 0 (1 - slope d v U b a * (1-t)))

def edgeValue (d : I → I → ℝ) (τ : Finset I → ℝ) (W U : Finset I)
    (a b : I) (t : ℝ) : ℝ :=
  let v := price d τ
  let ℓ := 4 * cost d τ
  (ℓ * ((1-t) * potential v U a + t * potential v U b) -
    correction d v W U a b t) / Real.sqrt (ℓ^2 + 4)

def demand {ι : Type} (d : I → I → ℝ) (τ : Finset I → ℝ) (W : Finset I)
    (K : Finset ι) (U : ι → Finset I) (a b : ι → I) (t : ι → ℝ) : ℝ :=
  let ℓ := 4 * cost d τ
  (ℓ * cost d τ + 1) / Real.sqrt (ℓ^2 + 4) +
    ∑ i ∈ K, edgeValue d τ W (U i) (a i) (b i) (t i)

/-- Endpoints may agree, so all support vertices are included. -/
def graph (d : I → I → ℝ) (s : Finset I) (x : I → Plane) : Set Plane :=
  {p | ∃ a ∈ s, ∃ b ∈ s, dist (x a) (x b) = d a b ∧ p ∈ segment ℝ (x a) (x b)}

def region (d : I → I → ℝ) (τ : Finset I → ℝ) (s : Finset I) (x : I → Plane) :
    Set Plane :=
  {p | p ∈ graph d s x ∨ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s,
    a ≠ b ∧ d a b ≤ d a c ∧ d a c = d b c ∧
    dist (x a) (x b) = d a b ∧ dist (x a) (x c) = d a c ∧ dist (x b) (x c) = d b c ∧
    d a b = 1 ∧ price d τ a c = Real.sqrt ((d a c)^2 - (d a b)^2/4) ∧
    p ∈ convexHull ℝ {x a, x b, x c}}

end Contact

/-- The lower bound holds for any nonempty support and any even marking W.
The full number of labels is at least four and can be odd. Equality localizes
the original network, with a finite intersection even at total length zero. -/
def P : Prop :=
  ∀ (I ι κ : Type) [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (τ : Finset I → ℝ) (s W : Finset I) (x : I → Plane),
    4 ≤ Fintype.card I → PositiveUltra d → rho d = 1 → admissible d τ →
    s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, d i j ≤ dist (x i) (x j)) → W.card % 2 = 0 →
    ∀ (K : Finset ι) (U : ι → Finset I) (a b : ι → I) (t : ι → ℝ),
    (∀ i ∈ K, (U i).Nonempty) →
    (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (U i) (U j)) → K.biUnion U = univ →
    (∀ i ∈ K, a i ∈ s ∧ b i ∈ s ∧ dist (x (a i)) (x (b i)) = d (a i) (b i) ∧
      t i ∈ Set.Icc (0:ℝ) 1) →
    ∀ (F : Finset κ) (y z : κ → Plane),
    let N := ⋃ j ∈ F, segment ℝ (y j) (z j)
    IsConnected N → (∀ i ∈ K, AffineMap.lineMap (x (a i)) (x (b i)) (t i) ∈ N) →
    let R := Contact.demand d τ W K U a b t
    let T := ∑ j ∈ F, dist (y j) (z j)
    R ≤ T ∧ (R = T → N ⊆ Contact.region d τ s x ∧ (N ∩ Contact.graph d s x).Finite)

end GP199
