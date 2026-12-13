import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! GP r6.29x / 135, §5. Actual Euclidean plane.
A chord parallel to a given displacement suffices for an affine function. -/
noncomputable section
namespace GP135
open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Tri := AffineBasis (Fin 3) ℝ Plane
def q : ℝ := Real.sqrt 3 / 2

theorem q_pos : 0 < q := by unfold q; positivity

theorem triangle_exists : Nonempty Tri := by
  apply AffineBasis.exists_affineBasis_of_finiteDimensional
  simp

def Inside (b : Tri) (x : Plane) : Prop := ∀ i, 0 ≤ b.coord i x

def edge (b : Tri) (i j : Fin 3) (t : ℝ) : Plane :=
  AffineMap.lineMap (b i) (b j) t

def OnSide (b : Tri) (x : Plane) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = edge b i j t

theorem side_inside {b : Tri} {x : Plane} (h : OnSide b x) : Inside b x := by
  obtain ⟨i,j,_,t,⟨ht,ht'⟩,rfl⟩ := h
  intro k
  rw [edge, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    b.coord_apply, b.coord_apply]
  have he : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  split_ifs <;> positivity

/-- A nonnegative unit mass with one missing coefficient is on a literal side. -/
theorem onSide_of_zero (b : Tri) (w : Fin 3 → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hz : ∃ i, w i = 0) :
    OnSide b (∑ i, w i • b i) := by
  obtain ⟨k, hk⟩ := hz
  rw [Fin.sum_univ_three] at hs ⊢
  fin_cases k
  · change w 0 = 0 at hk
    refine ⟨1, 2, by decide, w 2, ⟨hn 2, by linarith [hn 1]⟩, ?_⟩
    rw [edge, AffineMap.lineMap_apply_module, hk, zero_smul, zero_add,
      show 1 - w 2 = w 1 by linarith]
  · change w 1 = 0 at hk
    refine ⟨0, 2, by decide, w 2, ⟨hn 2, by linarith [hn 0]⟩, ?_⟩
    rw [edge, AffineMap.lineMap_apply_module, hk, zero_smul, add_zero,
      show 1 - w 2 = w 0 by linarith]
  · change w 2 = 0 at hk
    refine ⟨0, 1, by decide, w 1, ⟨hn 1, by linarith [hn 0]⟩, ?_⟩
    rw [edge, AffineMap.lineMap_apply_module, hk, zero_smul, add_zero,
      show 1 - w 1 = w 0 by linarith]

theorem normalize_side (b : Tri) (u : Fin 3 → ℝ) (s : ℝ)
    (hs : 0 < s) (hu : ∀ i, 0 ≤ u i) (he : ∑ i, u i = s) (hz : ∃ i, u i = 0) :
    ∃ P, OnSide b P ∧ s • P = ∑ i, u i • b i := by
  refine ⟨∑ i, (u i / s) • b i, onSide_of_zero b (fun i => u i / s)
    (fun i => div_nonneg (hu i) hs.le) ?_ ?_, ?_⟩
  · change (∑ i, u i / s) = 1
    rw [← Finset.sum_div, he, div_self hs.ne']
  · obtain ⟨i, hi⟩ := hz
    exact ⟨i, by simp only [hi, zero_div]⟩
  · rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul, mul_div_cancel₀ _ hs.ne']

/-- Subtract barycentric coordinates, split into two equal masses, then normalize.
The points constructed need not lie on the original line. -/
theorem parallel_chord (b : Tri) (x y : Plane) (hxy : x ≠ y) :
    ∃ P Q : Plane, OnSide b P ∧ OnSide b Q ∧
      ∃ s : ℝ, 0 < s ∧ x - y = s • (P - Q) := by
  let d (i : Fin 3) := b.coord i x - b.coord i y
  let u (i : Fin 3) := max (d i) 0
  let v (i : Fin 3) := max (-d i) 0
  have hd : ∑ i, d i = 0 := by simp [d, sum_sub_distrib]
  have hu (i) : 0 ≤ u i := le_max_right _ _
  have hv (i) : 0 ≤ v i := le_max_right _ _
  have huv (i) : u i - v i = d i := by
    unfold u v
    rcases le_total 0 (d i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hm : ∑ i, u i = ∑ i, v i := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simp only [huv, hd]
  have hvec : (∑ i, u i • b i) - (∑ i, v i • b i) = x - y := by
    rw [← sum_sub_distrib]
    simp_rw [← sub_smul, huv, d, sub_smul, sum_sub_distrib,
      b.linear_combination_coord_eq_self]
  have hP : ∃ i, u i = 0 := by
    by_contra! h
    have hpos : 0 < ∑ i, d i := sum_pos (fun i _ => by
      by_contra! hi
      exact h i (max_eq_right hi)) univ_nonempty
    exact hpos.ne' hd
  have hQ : ∃ i, v i = 0 := by
    by_contra! h
    have hneg : 0 < ∑ i, -d i := sum_pos (fun i _ => by
      by_contra! hi
      exact h i (max_eq_right hi)) univ_nonempty
    rw [sum_neg_distrib, hd, neg_zero] at hneg
    exact lt_irrefl _ hneg
  have hs : 0 < ∑ i, u i := by
    apply lt_of_le_of_ne (sum_nonneg fun i _ => hu i)
    intro hz
    have zu := (sum_eq_zero_iff_of_nonneg (s := univ) (f := u) (fun i _ => hu i)).mp hz.symm
    have zv := (sum_eq_zero_iff_of_nonneg (s := univ) (f := v) (fun i _ => hv i)).mp
      (hm.symm.trans hz.symm)
    apply hxy
    apply sub_eq_zero.mp
    rw [← hvec]
    simp [fun i => zu i (mem_univ i), fun i => zv i (mem_univ i)]
  obtain ⟨P,hp,ep⟩ := normalize_side b u _ hs hu rfl hP
  obtain ⟨Q,hq,eq⟩ := normalize_side b v _ hs hv hm.symm hQ
  exact ⟨P,Q,hp,hq,_,hs, by rw [smul_sub, ep, eq, hvec]⟩

/-- Any affine function transfers its two-sided side-to-side bound to the plane. -/
theorem affine_chord (b : Tri) (f : Plane →ᵃ[ℝ] ℝ)
    (h : ∀ P Q, OnSide b P → OnSide b Q → q * |f P - f Q| ≤ dist P Q)
    (x y : Plane) : q * |f x - f y| ≤ dist x y := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨P,Q,hP,hQ,s,hs,hv⟩ := parallel_chord b x y he
  have hl (a c : Plane) : f.linear (a - c) = f a - f c := f.linearMap_vsub a c
  have hf : f x - f y = s * (f P - f Q) := by
    rw [← hl, hv, map_smul, hl, smul_eq_mul]
  rw [hf, abs_mul, dist_eq_norm, hv, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact h P Q hP hQ) hs.le

/-- All group extensions use the very same affine basis. -/
def extend (b : Tri) (a : Fin 3 → ℝ) : Plane →ᵃ[ℝ] ℝ :=
  a 0 • b.coord 0 + a 1 • b.coord 1 + a 2 • b.coord 2

theorem extend_apply (b : Tri) (a : Fin 3 → ℝ) (x : Plane) :
    extend b a x = ∑ i, b.coord i x * a i := by
  rw [Fin.sum_univ_three]
  change a 0 * b.coord 0 x + a 1 * b.coord 1 x + a 2 * b.coord 2 x = _
  ring

@[simp] theorem extend_vertex (b : Tri) (a : Fin 3 → ℝ) (i : Fin 3) :
    extend b a (b i) = a i := by simp [extend_apply, b.coord_apply]

def interp (a : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ) : ℝ :=
  (1-t) * a i + t * a j

theorem extend_edge (b : Tri) (a : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ) :
    extend b a (edge b i j t) = interp a i j t := by
  rw [edge, AffineMap.apply_lineMap, extend_vertex, extend_vertex,
    AffineMap.lineMap_apply_ring, interp]

/-- The sole geometric inequality supplied from §2. Only segment parameters occur. -/
def BoundaryChord (b : Tri) (a : Fin 3 → ℝ) : Prop :=
  ∀ i j k l, i ≠ j → k ≠ l → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    q * |interp a i j t - interp a k l u| ≤ dist (edge b i j t) (edge b k l u)

theorem interior_chord {b : Tri} {a : Fin 3 → ℝ} (h : BoundaryChord b a)
    (x y : Plane) : q * |extend b a x - extend b a y| ≤ dist x y := by
  refine affine_chord b _ ?_ x y
  rintro _ _ ⟨i,j,hij,t,ht,rfl⟩ ⟨k,l,hkl,u,hu,rfl⟩
  rw [extend_edge, extend_edge]
  exact h i j k l hij hkl t ht u hu

end GP135
