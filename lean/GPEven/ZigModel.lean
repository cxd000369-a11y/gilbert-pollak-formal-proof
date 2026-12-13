import GP135.Geometry

/-!
# Single-cut model for the even problem

The cut follows index `j`. The parameter `t` is the translation distance.
The last index is denoted by `N`. For the auxiliary path one uses `Z 0 = P 0`
and `Z N = P N`, so the two extra terms in the side sum have length zero.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

def phase (i : ℕ) : ℝ := (i % 2 : ℕ)
def eps (i : ℕ) : ℝ := 1 - 2 * phase i
def moved (j : ℕ) (t : ℝ) (i : ℕ) : ℝ := if j < i then t else 0

/-- Equation (1.5), with `t = H - q`. -/
def point (j : ℕ) (t : ℝ) (i : ℕ) : Plane :=
  !₂[(i : ℝ) / 2 + q * moved j t i, q * phase i + eps j / 2 * moved j t i]

def gap (t : ℝ) : ℝ := Real.sqrt ((q + t)^2 + 1 / 4)

def sep (j : ℕ) (t : ℝ) (a b : ℕ) : ℝ :=
  if a = b then 0 else if (a ≤ j ↔ b ≤ j) then 1 else gap t

def amount (n : ℕ) (t : ℝ) : ℝ := q * ((n : ℝ) - 1) + t

def chainLength (N : ℕ) (P Z : ℕ → Plane) : ℝ :=
  (∑ i ∈ range N, dist (Z i) (Z (i+1))) + ∑ i ∈ range (N+1), dist (Z i) (P i)

def chain (N : ℕ) (P Z : ℕ → Plane) : Set Plane :=
  {p | (∃ i < N, p ∈ segment ℝ (Z i) (Z (i+1))) ∨
       (∃ i ≤ N, p ∈ segment ℝ (Z i) (P i))}


@[simp] theorem point_x (j : ℕ) (t : ℝ) (i : ℕ) :
    point j t i 0 = (i : ℝ) / 2 + q * moved j t i := rfl

@[simp] theorem point_y (j : ℕ) (t : ℝ) (i : ℕ) :
    point j t i 1 = q * phase i + eps j / 2 * moved j t i := rfl

@[simp] theorem phase_zero : phase 0 = 0 := by simp [phase]

@[simp] theorem eps_zero : eps 0 = 1 := by simp [eps]

theorem phase_cases (i : ℕ) : phase i = 0 ∨ phase i = 1 := by
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with hi|hi <;> simp [phase,hi]

theorem eps_cases (i : ℕ) : eps i = 1 ∨ eps i = -1 := by
  rcases phase_cases i with hi|hi <;> norm_num [eps,hi]

theorem phase_succ (i : ℕ) : phase (i+1) = 1 - phase i := by
  have h : (i+1)%2 + i%2 = 1 := by omega
  unfold phase
  exact eq_sub_of_add_eq (by exact_mod_cast h)

theorem eps_succ (i : ℕ) : eps (i+1) = -eps i := by
  rw [eps,phase_succ,eps]
  ring

theorem eps_sq (i : ℕ) : eps i ^ 2 = 1 := by
  rcases eps_cases i with h|h <;> norm_num [h]

@[simp] theorem point_zero (j : ℕ) (t : ℝ) : point j t 0 = 0 := by
  ext k
  fin_cases k <;> simp [moved]

theorem formula (j : ℕ) (t : ℝ) (i : ℕ) :
    point j t i = !₂[(i:ℝ)/2, q * ((i%2:ℕ) : ℝ)] +
      (if i > j then t else 0) • (!₂[q, (-1:ℝ)^j / 2] : Plane) := by
  have he : eps j = (-1:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [eps_succ,ih,pow_succ]; ring
  ext k
  fin_cases k
  · change point j t i 0 = (i:ℝ)/2 + moved j t i * q
    rw [point_x,mul_comm q]
  · change point j t i 1 = q * phase i + moved j t i * ((-1:ℝ)^j / 2)
    rw [point_y,he,mul_comm (_ / 2)]

end GP.Zig
