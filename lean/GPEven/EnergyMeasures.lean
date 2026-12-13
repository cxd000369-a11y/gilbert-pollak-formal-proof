import GPEven.EnergyScalar

/-! Harmonic coordinates. The off-diagonal coefficients after eliminating
the interior are strictly positive even when a leaf is a singleton pin. -/

noncomputable section
namespace GP.Even.RodEnergy
open GP135 Finset

variable {L : Type} (r : Trial L)

structure Measures where
  value : ℕ → ℕ → ℝ
  harmonic : ∀ j, Harmonic r (value j)
  boundary : ∀ j, ∀ i ∈ r.K, value j i = if j = i then 1 else 0

/-- Vector Dirichlet equations, with the old rod lengths kept fixed. -/
def Solves (z : ℕ → Plane) : Prop :=
  ∀ i ∈ r.I, ∑ j ∈ neighbors r.E i, conductance r i j • (z j - z i) = 0

variable {r}

def Frame.measures (h : Frame r) : Measures r where
  value j := (h.solve (fun i => if j = i then 1 else 0)).choose
  harmonic j := (h.solve (fun i => if j = i then 1 else 0)).choose_spec.1
  boundary j := (h.solve (fun i => if j = i then 1 else 0)).choose_spec.2

namespace Measures
variable (m : Measures r) {i j : ℕ}

theorem nonneg (h : Frame r) (j : ℕ) (hi : i ∈ r.V) : 0 ≤ m.value j i := by
  refine h.nonneg (m.harmonic j) ?_ i hi
  intro k hk
  rw [m.boundary j k hk]
  split <;> norm_num

theorem sum_one (h : Frame r) (hi : i ∈ r.V) :
    ∑ j ∈ r.K, m.value j i = 1 := by
  let f (i : ℕ) := (∑ j ∈ r.K, m.value j i) - 1
  have hf : Harmonic r f := by
    intro a ha
    rw [lap]
    simp only [f,sub_sub_sub_cancel_right,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => m.harmonic j a ha
  have hb : ∀ a ∈ r.K, f a = 0 := by
    intro a ha
    simp [f,fun j => m.boundary j a ha,ha]
  exact sub_eq_zero.mp (h.zero hf hb _ hi)

def coeff (i j : ℕ) : ℝ := if i = j then 0 else lap r (m.value j) i

theorem coeff_pos (h : Frame r) (hi : i ∈ r.K) (hj : j ∈ r.K) (hne : i ≠ j) :
    0 < m.coeff i j := by
  rw [coeff,if_neg hne]
  by_contra! hl
  have hp : 0 < m.value j j := by rw [m.boundary j j hj,if_pos rfl]; norm_num
  have hh := h.positive (m.harmonic j) (fun _ hk => m.nonneg h j hk)
    ⟨j,hj,hp⟩ (h.sub hi) hl
  rw [m.boundary j i hi,if_neg hne.symm] at hh
  exact (lt_irrefl _) hh

theorem coeff_nonneg (h : Frame r) (hi : i ∈ r.K) (hj : j ∈ r.K) : 0 ≤ m.coeff i j := by
  by_cases he : i = j
  · rw [coeff,if_pos he]
  exact (m.coeff_pos h hi hj he).le

def extension (P : ℕ → Plane) (i : ℕ) : Plane := ∑ j ∈ r.K, m.value j i • P j

theorem fixed (P : ℕ → Plane) (hi : i ∈ r.K) : m.extension P i = P i := by
  rw [extension,sum_eq_single_of_mem i hi]
  · rw [m.boundary i i hi,if_pos rfl,one_smul]
  intro j _ hji
  rw [m.boundary j i hi,if_neg hji,zero_smul]

theorem solves (P : ℕ → Plane) : Solves r (m.extension P) := by
  intro i hi
  simp only [extension,← sum_sub_distrib,← sub_smul,smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← sum_smul]
  change lap r (m.value j) i • P j = 0
  rw [m.harmonic j i hi,zero_smul]

end Measures
end GP.Even.RodEnergy
