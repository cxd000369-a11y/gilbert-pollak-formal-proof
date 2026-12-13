import GPEven.EnergyMeasures

/-! Green's identity reduces the quadratic energy of any harmonic drawing
to strictly positive leaf-pair coefficients. This is the Dirichlet
equivalent of the successive elimination in Lemma 31. -/

noncomputable section
namespace GP.Even.RodEnergy
open GP135 Finset
open scoped RealInnerProductSpace

variable {L : Type} (r : Trial L)

def energy (z : ℕ → Plane) : ℝ :=
  ∑ e ∈ r.E, conductance r e.1 e.2 * dist (z e.1) (z e.2)^2

def localEnergy (z : ℕ → Plane) (i : ℕ) : ℝ :=
  ∑ j ∈ neighbors r.E i, conductance r i j * dist (z i) (z j)^2

variable {r} {z : ℕ → Plane}

theorem Frame.local_sum (h : Frame r) (z : ℕ → Plane) :
    ∑ i ∈ r.V, localEnergy r z i = 2 * energy r z := by
  rw [energy,mul_sum]
  unfold localEnergy
  rw [h.tree.incident_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [conductance_symm r e.2 e.1,dist_comm (z e.2),two_mul]

theorem Frame.green (h : Frame r) (f g : ℕ → ℝ) :
    (∑ i ∈ r.V, f i * lap r g i) = (∑ i ∈ r.V, g i * lap r f i) := by
  simp only [lap,mul_sum]
  rw [h.tree.incident_sum,h.tree.incident_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [conductance_symm r e.2 e.1]
  ring

theorem lap_distance (r : Trial L) (z : ℕ → Plane) (p : Plane) (i : ℕ) :
    lap r (fun k => dist (z k) p ^ 2) i = localEnergy r z i +
    2 * ⟪∑ j ∈ neighbors r.E i, conductance r i j • (z j - z i), z i - p⟫ := by
  rw [lap,localEnergy,sum_inner,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,dist_comm (z i) (z j),dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show z j-p = z j-z i+(z i-p) by abel,norm_add_sq_real]
  ring

namespace Measures
variable (m : Measures r)

def pairEnergy (P : ℕ → Plane) : ℝ :=
  ∑ i ∈ r.K, ∑ j ∈ r.K, m.coeff i j * dist (P i) (P j)^2

theorem column (h : Frame r) (hz : Solves r z) (j : ℕ) :
    (∑ i ∈ r.K, m.coeff i j * dist (z i) (z j)^2) =
      ∑ i ∈ r.V, m.value j i * localEnergy r z i := by
  let g := fun k => dist (z k) (z j) ^ 2
  calc
    _ = ∑ i ∈ r.K, g i * lap r (m.value j) i := by
      refine sum_congr rfl fun i _ => ?_
      by_cases he : i = j
      · simp [g,he]
      rw [coeff,if_neg he,mul_comm]
    _ = ∑ i ∈ r.V, g i * lap r (m.value j) i := by
      apply sum_subset h.sub
      intro i hi hne
      rw [m.harmonic j i (mem_sdiff.mpr ⟨hi,hne⟩),mul_zero]
    _ = ∑ i ∈ r.V, m.value j i * lap r g i := h.green _ _
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      dsimp [g]
      rw [lap_distance]
      by_cases him : i ∈ r.K
      · by_cases he : j = i
        · rw [he,sub_self,inner_zero_right,mul_zero,add_zero]
        rw [m.boundary j i him,if_neg he,zero_mul,zero_mul]
      rw [hz i (mem_sdiff.mpr ⟨hi,him⟩),inner_zero_left,mul_zero,add_zero]

theorem pair_eq (h : Frame r) (hz : Solves r z) :
    m.pairEnergy z = 2 * energy r z := by
  rw [pairEnergy,sum_comm]
  rw [sum_congr rfl (fun j _ => m.column h hz j),sum_comm,← h.local_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul,m.sum_one h hi,one_mul]

theorem pair_congr {P Q : ℕ → Plane} (he : ∀ i ∈ r.K, P i = Q i) :
    m.pairEnergy P = m.pairEnergy Q := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [he _ hi,he _ hj]

end Measures

theorem Frame.original (h : Frame r) : energy r r.z = r.T := by
  refine sum_congr rfl fun e he => ?_
  have hp := dist_pos.mpr (h.full.pos e he)
  rw [conductance,pow_two,inv_mul_cancel_left₀ hp.ne']

/-- The comparison in Lemma 31 only needs the tangent inequality
2d ≤ ℓ + d²/ℓ. Summing avoids division by the total length. -/
theorem Frame.length (h : Frame r) (z : ℕ → Plane) :
    2 * total r.E z ≤ r.T + energy r z := by
  rw [Trial.T,total,total,mul_sum,energy,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have hp := dist_pos.mpr (h.full.pos e he)
  rw [conductance,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ hp]
  nlinarith only [sq_nonneg (dist (r.z e.1) (r.z e.2) - dist (z e.1) (z e.2))]

end GP.Even.RodEnergy
