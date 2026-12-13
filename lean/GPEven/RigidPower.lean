import GPEven.RigidBasis

/-!
# Empty circumdisks and consistency along intersections

The affine interpolant of squared norm on a tight triangle is strictly below
squared norm on any other support point. This provides a direct test for which
supports may carry a point in two different closed triangles.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset
open scoped RealInnerProductSpace

def powerLine (A B : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (innerₗ Plane (A+B)).toAffineMap - AffineMap.const ℝ Plane ⟪A,B⟫

theorem powerLine_eq (A B P : Plane) :
    ‖P‖ ^ 2 - powerLine A B P = ⟪A-P,B-P⟫ := by
  change ‖P‖ ^ 2 - (⟪A+B,P⟫ - ⟪A,B⟫) = _
  rw [inner_add_left,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm B P]
  ring

theorem powerLine_left (A B : Plane) : powerLine A B A = ‖A‖ ^ 2 := by
  simpa using (sub_eq_zero.mp ((powerLine_eq A B A).trans (by simp))).symm

theorem powerLine_right (A B : Plane) : powerLine A B B = ‖B‖ ^ 2 := by
  simpa using (sub_eq_zero.mp ((powerLine_eq A B B).trans (by simp))).symm

def powerFace (t : Tri) : Plane →ᵃ[ℝ] ℝ :=
  GP135.extend t (fun i => ‖t i‖ ^ 2)

theorem powerFace_at (t : Tri) (i : Fin 3) : powerFace t (t i) = ‖t i‖ ^ 2 := by
  simp only [powerFace, extend_vertex]

theorem twoOthers (k : Fin 3) :
    ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j ∧ ∀ l : Fin 3, l ≠ k → l = i ∨ l = j := by
  fin_cases k <;> decide

theorem excluded (t : Tri) (p : Plane) (hp : ∀ i, 0 < ⟪t 0-p,t i-p⟫) :
    ∃ k, t.coord k p < 0 := by
  by_contra! h
  let f := (innerₗ Plane (t 0 - p)).toAffineMap
  have aux : ∑ i, t.coord i p * f (t i) = ∑ i, t.coord i p * f p := by
    rw [← affine_eval,← sum_mul,t.sum_coord_apply_eq_one,one_mul]
  have hz : ∃ i, 0 < t.coord i p := by
    by_contra! hx
    have hh := sum_nonpos (s := (univ : Finset (Fin 3))) (fun i _ => hx i)
    rw [t.sum_coord_apply_eq_one] at hh
    exact not_le_of_gt one_pos hh
  have hd (i) : f p < f (t i) := by
    change ⟪t 0-p,p⟫ < ⟪t 0-p,t i⟫
    exact sub_pos.mp (by rw [← inner_sub_right]; exact hp i)
  obtain ⟨i,hi⟩ := hz
  exact aux.not_gt (sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hd j).le (h j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hd i) hi⟩)

theorem powerFace_lt (t : Tri) (p : Plane) (hp : ∀ i j, 0 < ⟪t i-p,t j-p⟫)
    (ht : ∀ i j k, i ≠ k → j ≠ k → 0 ≤ ⟪t i-t k,t j-t k⟫) :
    powerFace t p < ‖p‖ ^ 2 := by
  obtain ⟨k,hk⟩ := excluded t p (hp 0)
  obtain ⟨i,j,hi,hj,_,ha⟩ := twoOthers k
  let f := powerFace t - powerLine (t i) (t j)
  have h₀ (l) (hl : l ≠ k) : f (t l) = 0 := by
    change powerFace t (t l) - powerLine (t i) (t j) (t l) = 0
    rw [powerFace_at]
    rcases ha l hl with rfl|rfl
    · rw [powerLine_left, sub_self]
    · rw [powerLine_right, sub_self]
  have h₁ : f p ≤ 0 := by
    rw [affine_eval t f, sum_eq_single k]
    · apply mul_nonpos_of_nonpos_of_nonneg hk.le
      change 0 ≤ powerFace t (t k) - powerLine (t i) (t j) (t k)
      rw [powerFace_at,powerLine_eq]
      exact ht i j k hi hj
    · exact fun l _ hl => by rw [h₀ l hl,mul_zero]
    · simp
  apply (sub_nonpos.mp (show powerFace t p - powerLine (t i) (t j) p ≤ 0 from h₁)).trans_lt
  rw [← sub_pos, powerLine_eq]
  exact hp i j

variable {L : Type} {u : Ultra L} {s : Finset L} {x : L → Plane}
  {a b c d : L}

def corner (a b c : L) : Fin 3 → L := ![a,b,c]

namespace Drawn

theorem listed (h : Drawn u s x a b c) (i : Fin 3) : corner a b c i ∈ s := by
  fin_cases i
  · exact h.ma
  · exact h.mb
  · exact h.mc

theorem tied_corners (h : Drawn u s x a b c) (i j : Fin 3) :
    dist (x (corner a b c i)) (x (corner a b c j)) = u.d (corner a b c i) (corner a b c j) := by
  fin_cases i <;> fin_cases j <;> simp only [corner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, dist_self, u.self] <;>
    first | exact h.ab | exact h.ac | exact h.bc |
      (rw [dist_comm,u.symm]; first | exact h.ab | exact h.ac | exact h.bc)

theorem frame_corner (h : Drawn u s x a b c) (hs : Spaced u s x) (i : Fin 3) :
    h.frame hs i = x (corner a b c i) := by
  fin_cases i <;> rfl

theorem corner_inj (h : Drawn u s x a b c) (hs : Spaced u s x) :
    Function.Injective (corner a b c) := by
  intro i j he
  apply (h.frame hs).ind.injective
  rw [h.frame_corner hs i, h.frame_corner hs j, he]

theorem power_lt (h : Drawn u s x a b c) (hs : Spaced u s x)
    {l : L} (hl : l ∈ s) (hne : ∀ i, l ≠ corner a b c i) :
    powerFace (h.frame hs) (x l) < ‖x l‖ ^ 2 := by
  apply powerFace_lt
  · intro i j
    rw [h.frame_corner hs i,h.frame_corner hs j]
    exact sight hs (h.listed i) (h.listed j) hl (hne i) (hne j) (h.tied_corners i j)
  · intro i j k hi hj
    rw [h.frame_corner hs i,h.frame_corner hs j,h.frame_corner hs k]
    exact (sight hs (h.listed i) (h.listed j) (h.listed k)
      (fun e => hi ((h.corner_inj hs e).symm)) (fun e => hj ((h.corner_inj hs e).symm))
      (h.tied_corners i j)).le

theorem power_le (h : Drawn u s x a b c) (hs : Spaced u s x)
    {l : L} (hl : l ∈ s) : powerFace (h.frame hs) (x l) ≤ ‖x l‖ ^ 2 := by
  by_cases he : ∃ i, l = corner a b c i
  · obtain ⟨i,rfl⟩ := he
    rw [← h.frame_corner hs i,powerFace_at]
  · exact (h.power_lt hs hl (not_exists.mp he)).le

theorem only_vertices (h : Drawn u s x a b c) (hs : Spaced u s x) {i : L}
    (hi : i ∈ s) (hp : x i ∈ triangle (x a) (x b) (x c)) :
    i = a ∨ i = b ∨ i = c := by
  by_contra! he
  have hn (j) : i ≠ corner a b c j := by
    fin_cases j
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  have hh (j) : 0 < ⟪h.frame hs 0 - x i,h.frame hs j - x i⟫ := by
    rw [h.frame_corner hs 0,h.frame_corner hs j]
    exact sight hs (h.listed 0) (h.listed j) hi (hn 0) (hn j) (h.tied_corners 0 j)
  obtain ⟨k,hk⟩ := excluded _ _ hh
  exact not_le_of_gt hk ((h.inside_iff hs).mp hp k)

end Drawn
end GP.Even
