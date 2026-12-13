import GP135.Tree

/-! A non-vacuity check for the exact hypotheses of Tree.section5.
The test data are abstract vertex costs, not the level integral of §1. -/
noncomputable section
namespace GP135.Witness
open Finset

def center (b : Tri) : Plane :=
  univ.affineCombination ℝ b (fun _ => (1/3 : ℝ))

theorem center_coord (b : Tri) (i : Fin 3) : b.coord i (center b) = 1/3 := by
  have hs : ∑ _ : Fin 3, (1/3 : ℝ) = 1 := by norm_num [Fin.sum_univ_three]
  exact b.coord_apply_combination_of_mem (mem_univ i) hs

theorem vertex_side (b : Tri) (i : Fin 3) : OnSide b (b i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨i,j,hj.symm,0,⟨le_rfl,zero_le_one⟩, by simp [edge]⟩

def star (b : Tri) : Tree (Fin 3) :=
  .fork 2 (center b) (fun i => .leaf (b i) {i})

theorem star_valid (b : Tri) : (star b).Partition ∧ (star b).Placed b := by
  constructor
  · constructor
    · constructor
      · intro i
        exact singleton_nonempty _
      · intro i j h
        simpa only [Tree.labels, disjoint_singleton] using h
    · ext i
      simp [star, Tree.labels]
  · constructor
    · intro i
      rw [center_coord]
      norm_num
    · exact fun i => vertex_side b i

def K (b : Tri) (k : Fin 2) : ℝ :=
  1 + |b 0 k| + |b 1 k| + |b 2 k|

theorem K_bound (b : Tri) (k : Fin 2) (i : Fin 3) : |b i k| ≤ K b k := by
  unfold K
  have h0 := abs_nonneg (b 0 k)
  have h1 := abs_nonneg (b 1 k)
  have h2 := abs_nonneg (b 2 k)
  fin_cases i
  · change |b 0 k| ≤ _
    linarith
  · change |b 1 k| ≤ _
    linarith
  · change |b 2 k| ≤ _
    linarith

def test (b : Tri) (k : Fin 2) (i j : Fin 3) : DataAtVertices (Fin 3) :=
  fun A l => (if i ∈ A then b l k - K b k else 0) +
             (if j ∈ A then -b l k - K b k else 0)

theorem atom_union {A B : Finset (Fin 3)} (h : Disjoint A B) (i : Fin 3) (r : ℝ) :
    (if i ∈ A then r else 0) + (if i ∈ B then r else 0) =
      if i ∈ A ∪ B then r else 0 := by
  by_cases ha : i ∈ A
  · simp [ha, Finset.disjoint_left.mp h ha]
  · simp [ha]

theorem test_rules (b : Tri) (k : Fin 2) (i j l : Fin 3) :
    Rules (2 * K b k) (fun A => test b k i j A l) := by
  constructor
  · simp [test]
  · intro A
    have h := abs_le.mp (K_bound b k l)
    unfold test
    split_ifs <;> linarith
  · simp [test]; ring
  · intro A
    simp only [test, mem_sdiff, mem_univ, true_and]
    by_cases h : i ∈ A <;> by_cases g : j ∈ A <;> simp [h,g] <;> ring
  · intro A B h
    unfold test
    rw [add_add_add_comm, atom_union h, atom_union h]

theorem q_le_one : q ≤ 1 := by
  rw [q, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_iff]
  norm_num

theorem test_chord (b : Tri) (k : Fin 2) (i j : Fin 3) (A : Finset (Fin 3)) :
    BoundaryChord b (test b k i j A) := by
  intro a c d e _ _ t _ u _
  have h : q * |edge b a c t k - edge b d e u k| ≤
      dist (edge b a c t) (edge b d e u) := by
    refine (mul_le_of_le_one_left (abs_nonneg _) q_le_one).trans ?_
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le _ _ _
  have hd : 0 ≤ dist (edge b a c t) (edge b d e u) := dist_nonneg
  have he (a c : Fin 3) (t : ℝ) :
      edge b a c t k = (1-t) * b a k + t * b c k := by
    rw [edge, AffineMap.lineMap_apply_module]
    rfl
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · have hz : interp (test b k i j A) a c t - interp (test b k i j A) d e u = 0 := by
      simp [interp, test, hi, hj]
      ring
    rw [hz, abs_zero, mul_zero]
    exact hd
  · have hz : interp (test b k i j A) a c t - interp (test b k i j A) d e u =
        edge b a c t k - edge b d e u k := by
      simp [interp, test, hi, hj, he]
      ring
    rw [hz]; exact h
  · have hz : interp (test b k i j A) a c t - interp (test b k i j A) d e u =
        -(edge b a c t k - edge b d e u k) := by
      simp [interp, test, hi, hj, he]
      ring
    rw [hz, abs_neg]; exact h
  · simpa [interp, test, hi, hj] using hd

theorem star_R (b : Tri) (k : Fin 2) (i j : Fin 3) :
    (star b).R (2 * K b k) (potential b (test b k i j)) = b i k - b j k := by
  simp only [star, Tree.R, Tree.leafSum, potential, extend_vertex, test, mem_singleton,
    sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  ring

/-- The very same hypotheses hold on a genuine three-leaf star with R strictly positive. -/
theorem nonvacuous (b : Tri) :
    ∃ (H : ℝ) (a : DataAtVertices (Fin 3)), 0 < H ∧
      (∀ i, Rules H (fun A => a A i)) ∧ (∀ A, BoundaryChord b (a A)) ∧
      (star b).Partition ∧ (star b).Placed b ∧
      0 < (star b).R H (potential b a) := by
  have hb : b 0 ≠ b 1 := by
    intro h
    have hh := congrArg (b.coord 0) h
    simp [b.coord_apply] at hh
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, b 0 k ≠ b 1 k := by
    by_contra! h
    exact hb (by ext k; exact h k)
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin 3, b j k < b i k := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨1,0,h⟩
    · exact ⟨0,1,h⟩
  exact ⟨2 * K b k, test b k i j, by unfold K; positivity,
    test_rules b k i j, test_chord b k i j, (star_valid b).1, (star_valid b).2,
    by rw [star_R]; exact sub_pos.mpr hij⟩

end GP135.Witness
