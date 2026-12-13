import GPEven.EnergyGreen

/-! The reduced expression represents an attained minimum over all
placements of the interior vertices with the prescribed boundary. -/

noncomputable section
namespace GP.Even.RodEnergy
open GP135 Finset
open scoped RealInnerProductSpace

variable {L : Type} {r : Trial L} {z : ℕ → Plane}

/-- Interior harmonicity makes the first variation vanish for arbitrary
displacements fixing the boundary. -/
theorem Frame.orthogonal (h : Frame r) (hz : Solves r z) (w : ℕ → Plane)
    (hw : ∀ i ∈ r.K, w i = 0) :
    ∑ e ∈ r.E, conductance r e.1 e.2 *
      ⟪z e.1 - z e.2,w e.1 - w e.2⟫ = 0 := by
  let F (i j : ℕ) := -⟪conductance r i j • (z j-z i),w i⟫
  have he : ∀ i ∈ r.V, ∑ j ∈ neighbors r.E i, F i j = 0 := by
    intro i hi
    unfold F
    rw [sum_neg_distrib,← sum_inner]
    by_cases hk : i ∈ r.K
    · rw [hw i hk,inner_zero_right,neg_zero]
    rw [hz i (mem_sdiff.mpr ⟨hi,hk⟩),inner_zero_left,neg_zero]
  have hs := sum_eq_zero he
  rw [h.tree.incident_sum] at hs
  refine Eq.trans (sum_congr rfl fun e _ => ?_) hs
  unfold F
  rw [conductance_symm r e.2 e.1,real_inner_smul_left,real_inner_smul_left,
      inner_sub_right,inner_sub_left,inner_sub_left,inner_sub_left]
  ring

theorem Frame.minimum (h : Frame r) (hz : Solves r z) {y : ℕ → Plane}
    (hy : ∀ i ∈ r.K, y i = z i) : energy r z ≤ energy r y := by
  let w : ℕ → Plane := fun i => y i - z i
  have hw : ∀ i ∈ r.K, w i = 0 := fun _ hi => sub_eq_zero.mpr (hy _ hi)
  have hp : 0 ≤ energy r w :=
    sum_nonneg fun e _ => mul_nonneg (inv_nonneg.mpr dist_nonneg) (sq_nonneg _)
  have eq : energy r y = energy r z + 2 * (∑ e ∈ r.E, conductance r e.1 e.2 *
      ⟪z e.1 - z e.2,w e.1 - w e.2⟫) + energy r w := by
    rw [energy,energy,energy,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have he : y e.1-y e.2 = (z e.1-z e.2) + (w e.1-w e.2) := by dsimp [w]; abel
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,he,norm_add_sq_real]
    ring
  rw [eq,h.orthogonal hz w hw,mul_zero,add_zero]
  exact le_add_of_nonneg_right hp

theorem Measures.minimum (m : Measures r) (h : Frame r) (P : ℕ → Plane) :
    IsLeast {t : ℝ | ∃ z : ℕ → Plane, (∀ i ∈ r.K, z i = P i) ∧ energy r z = t}
      (m.pairEnergy P / 2) := by
  have he : m.pairEnergy P / 2 = energy r (m.extension P) := by
    rw [← m.pair_congr (P := m.extension P) (fun _ hi => m.fixed _ hi),m.pair_eq h (m.solves P)]
    ring
  rw [he]
  refine ⟨⟨_,fun _ hi => m.fixed _ hi,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact h.minimum (m.solves P) (fun i hi => (hy i hi).trans (m.fixed P hi).symm)

end GP.Even.RodEnergy
