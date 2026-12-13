import GP.Fees

/-!
# The endpoint table of GP-199 §§1.5–1.6

The geometry uses the metric `u`.  The second ultrametric `v` gives the prices
of the corresponding merges.  Keeping the two arguments separate makes the
identities valid before optimizing over prices.  All labels, including unplaced
labels, occur in the first split `delta` and the parity `chi`.
-/

noncomputable section
namespace GP.Even
open Finset

def alt (t h : ℝ) : ℝ := Real.sqrt (h^2 - t^2/4)

def clipC (t h b : ℝ) : ℝ := max 0 (1 - b^2 / (alt t h)^2)

/-- In the notation D(t,L), the third argument is the price of L. -/
def D (t h b : ℝ) : ℝ :=
  Real.sqrt 3 * (1 + 7 * clipC t h b / 6) * alt t h / t - 1/2

variable {L : Type} [Fintype L] [DecidableEq L]

def ell (v : Ultra L) : ℝ := 4 * v.H

def bound (v : Ultra L) : ℝ := (ell v * v.H + 1) / Real.sqrt ((ell v)^2 + 4)

def chi (W U : Finset L) : ℝ := ((U ∩ W).card % 2 : ℕ)

def bit (U : Finset L) (i : L) : ℝ := if i ∈ U then 1 else 0

def delta (u : Ultra L) (U : Finset L) (i : L) (h : ℝ) : ℝ :=
  (insert h ((univ.filter (fun j => bit U i ≠ bit U j)).image (u.d i))).min'
    (insert_nonempty _ _)

def vertexK (W U : Finset L) (i : L) : ℝ := bit U i + chi W U * (1 - 2 * bit U i)

def slopeB (u v : Ultra L) (U : Finset L) (i j : L) : ℝ :=
  1 + D (delta u U i (u.d i j)) (u.d i j) (v.d i j)

def edgeK (u v : Ultra L) (W : Finset L) (P : Pin L) (U : Finset L) : ℝ :=
  if P.a = P.b then vertexK W U P.a else
    (1 - P.t) * bit U P.a + P.t * bit U P.b +
      chi W U * ((1 - 2 * bit U P.a) * max 0 (1 - slopeB u v U P.a P.b * P.t) +
                 (1 - 2 * bit U P.b) * max 0 (1 - slopeB u v U P.b P.a * (1 - P.t)))

def edgeF (u v : Ultra L) (W : Finset L) (P : Pin L) (U : Finset L) : ℝ :=
  (ell v * P.cost v.fees U - edgeK u v W P U) / Real.sqrt ((ell v)^2 + 4)

end GP.Even
