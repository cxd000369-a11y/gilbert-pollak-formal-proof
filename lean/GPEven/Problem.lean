import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Convex.Segment

/-!
# Independent statement of the even theorem

The only imports in this file are from mathlib.  The two problems below keep
prescribed separations distinct from Euclidean bottlenecks.  The objectives,
the optimization domain and the geometric identities used in counting are
all defined before the propositions.
-/

noncomputable section
namespace GP199
open Finset
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def q : ℝ := Real.sqrt 3 / 2

def treeLengths (X : Finset Plane) : Set ℝ :=
  {r | ∃ G : SimpleGraph ↥X, G.IsTree ∧
    (∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun i j : X => dist i.val j.val, fun _ _ => dist_comm _ _⟩ e) = r}

def M (X : Finset Plane) : ℝ := sInf (treeLengths X)
def costs (X : Finset Plane) : Set ℝ :=
  {r | ∃ Y : Finset Plane, X ⊆ Y ∧ M Y = r}
def S (X : Finset Plane) : ℝ := sInf (costs X)

def lengthOn (X : Finset Plane) (N : Set Plane) (r : ℝ) : Prop :=
  ∃ (ι : Type) (F : Finset ι) (a b : ι → Plane),
    (⋃ j ∈ F, segment ℝ (a j) (b j)) = N ∧ IsConnected N ∧ (↑X : Set Plane) ⊆ N ∧
    (∑ i ∈ F, dist (a i) (b i)) = r

/-- Network identity is equality of subsets, independent of subdivisions.
The infimum in S itself has no attainment hypothesis. -/
def optima (X : Finset Plane) : Set (Set Plane) := {N | lengthOn X N (S X)}

def spacing (X : Finset Plane) : ℝ :=
  sInf {r | ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ dist a b = r}

/-- Reachability at threshold h uses the complete graph on the terminals.
The reflexive path at a single label has bottleneck zero. -/
def bottleneck (X : Finset Plane) (i j : X) : ℝ :=
  sInf {h : ℝ | 0 ≤ h ∧
    Relation.ReflTransGen (fun a b : X => dist a.val b.val ≤ h) i j}

variable {L : Type} [Fintype L] [DecidableEq L]

def PositiveUltra (d : L → L → ℝ) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧
  (∀ i j, i ≠ j → 0 < d i j) ∧ (∀ i j k, d i j ≤ max (d i k) (d k j))

def rho (d : L → L → ℝ) : ℝ := sInf {r | ∃ i j, i ≠ j ∧ d i j = r}

/-- One index for each nontrivial cluster, including distinct branches
that first appear at exactly the same threshold. -/
def nodes (d : L → L → ℝ) : Finset (Finset L) :=
  (univ : Finset L).offDiag.image (fun p => univ.filter (fun j => d p.1 j ≤ d p.1 p.2))

def height (d : L → L → ℝ) (C : Finset L) : ℝ :=
  (insert 0 ((C ×ˢ C).image (fun p => d p.1 p.2))).max' ⟨0, mem_insert_self _ _⟩

def children (d : L → L → ℝ) (C : Finset L) : Finset (Finset L) :=
  C.image (fun i => univ.filter (fun j => d i j < height d C))

def admissible (d : L → L → ℝ) (τ : Finset L → ℝ) : Prop :=
  (∀ C, C ∉ nodes d → τ C = 0) ∧
  (∀ C ∈ nodes d, q * height d C ≤ τ C) ∧
  (∀ C ∈ nodes d, 3 ≤ (children d C).card → τ C = q * height d C) ∧
  (∀ C ∈ nodes d, ∀ D ∈ nodes d, C ⊂ D →
    (τ C)^2 / (height d C)^2 + (τ D)^2 / (4 * (height d D)^2 - (height d C)^2) ≤ 1)

def cost (d : L → L → ℝ) (τ : Finset L → ℝ) : ℝ :=
  ∑ C ∈ nodes d, (((children d C).card : ℝ) - 1) * τ C

def Bstar (d : L → L → ℝ) : ℝ :=
  if Fintype.card L = 2 then q * rho d else sSup (cost d '' {τ | admissible d τ})

def binary (d : L → L → ℝ) : Prop := ∃ C ∈ nodes d, (children d C).card = 2

/-- A cut after j. t = sqrt(L^2 - 1/4) - q is the translation distance. -/
def point (j : ℕ) (t : ℝ) (i : ℕ) : Plane :=
  !₂[(i : ℝ) / 2, q * ((i%2:ℕ) : ℝ)] +
    (if i > j then t else 0) • (!₂[q, (-1:ℝ)^j / 2] : Plane)

def gap (t : ℝ) := Real.sqrt ((q+t)^2 + 1/4)
def prescribed (j : ℕ) (t : ℝ) (i k : ℕ) : ℝ :=
  if i = k then 0 else if (i ≤ j ↔ k ≤ j) then 1 else gap t

def ordered (x : L → Plane) (e : Fin (Fintype.card L) ≃ L) (r : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  ∀ i k, dist (x (e i)) (x (e k)) = r * dist (point j t i.val) (point j t k.val)

def extremalData (d : L → L → ℝ) (x : L → Plane) : Prop :=
  ∃ (e : Fin (Fintype.card L) ≃ L) (j : ℕ) (t : ℝ),
    j+1 < Fintype.card L ∧ 0 ≤ t ∧ ordered x e (rho d) j t ∧
    ∀ i k, d (e i) (e k) = rho d * prescribed j t i.val k.val

def shape (X : Finset Plane) (t : ℝ) : Prop :=
  ∃ (e : Fin (Fintype.card ↥X) ≃ ↥X) (j : ℕ),
    j+1 < X.card ∧ ordered Subtype.val e (spacing X) j t

def exceptionalFour (d : L → L → ℝ) : Prop :=
  Fintype.card L = 4 ∧
    ((∀ i j, i ≠ j → d i j = rho d) ∨ (∃ i, ∀ j, i ≠ j → rho d < d i j))

def countOK (d : L → L → ℝ) (X : Finset Plane) : Prop :=
  (optima X).Finite ∧ (optima X).ncard = if exceptionalFour d then 2 else 1

def Optimization : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → I → ℝ),
    PositiveUltra d → 3 ≤ Fintype.card I →
    IsCompact {τ | admissible d τ} ∧
    ∃! τ, admissible d τ ∧ cost d τ = Bstar d

def A : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (d : I → I → ℝ) (x : I → Plane),
    4 ≤ Fintype.card I → Even (Fintype.card I) → PositiveUltra d →
    (∀ i j, d i j ≤ dist (x i) (x j)) →
    let X := univ.image x
    let lower := Real.sqrt ((Bstar d)^2 + (rho d)^2 / 4)
    (∀ N r, lengthOn X N r → lower ≤ r) ∧ lower ≤ S X ∧
    (optima X).Nonempty ∧ (S X = lower ↔ extremalData d x) ∧
    (S X = lower → countOK d X)

def E : Prop :=
  ∀ X : Finset Plane, 2 ≤ X.card → Even X.card →
    let d := bottleneck X
    let mid := 4 * (Bstar d)^2 + (spacing X)^2
    let rhs := 3 * (M X)^2 + (spacing X)^2
    (∀ Y, X ⊆ Y → IsLeast (treeLengths Y) (M Y)) ∧
    (costs X).Nonempty ∧ BddBelow (costs X) ∧ (optima X).Nonempty ∧
    rho d = spacing X ∧
    4 * (S X)^2 ≥ mid ∧ mid ≥ rhs ∧
    (4 * (S X)^2 = mid ↔ ∃ t : ℝ, 0 ≤ t ∧ shape X t) ∧
    (mid = rhs ↔ X.card = 2 ∨ ¬ binary d) ∧
    (4 * (S X)^2 = rhs ↔ shape X 0) ∧
    (4 * (S X)^2 = mid → countOK d X) ∧
    (X.card = 2 → ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
       S X = dist a b ∧ M X = dist a b ∧ optima X = {segment ℝ a b})

def Sharp : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ c : ℝ, 1 < c →
    ∃ X : Finset Plane, X.card = n ∧
       (S X)^2 < q^2 * (M X)^2 + (spacing X)^2/4 +
          c * ((Bstar (bottleneck X))^2 - q^2 * (M X)^2)

end GP199
