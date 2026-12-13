import GPEven.RigidAngle
import GPEven.Contest
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Affine coordinates and interpolation on a drawn tight triangle -/
noncomputable section
namespace GP.Even
open GP135 Motion Finset
open scoped RealInnerProductSpace
variable {L : Type} {u : Ultra L} {s : Finset L} {x : L → Plane}
  {a b c d : L}

theorem affine_eval (t : Tri) (f : Plane →ᵃ[ℝ] ℝ) (p : Plane) :
    f p = ∑ i, t.coord i p * f (t i) := by
  have h := univ.map_affineCombination t _ (t.sum_coord_apply_eq_one p) f
  rw [t.affineCombination_coord_eq_self,
    univ.affineCombination_eq_linear_combination _ _ (t.sum_coord_apply_eq_one p)] at h
  exact h

theorem ne_collinear {A B C : Plane} (hne : cross (B-A) (C-A) ≠ 0) :
    ¬ Collinear ℝ ({A,B,C} : Set Plane) := by
  intro h
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (Set.mem_insert _ _)).mp h
  obtain ⟨b,hb⟩ := hv B (by simp)
  obtain ⟨c,hc⟩ := hv C (by simp)
  apply hne
  rw [hb,hc,vadd_eq_add,vadd_eq_add,add_sub_cancel_right,add_sub_cancel_right,
    smul_cross,cross_smul,cross]
  ring

def triOfCross (A B C : Plane) (hne : cross (B-A) (C-A) ≠ 0) : Tri :=
  let h : AffineIndependent ℝ ![A,B,C] :=
    affineIndependent_iff_not_collinear_set.mpr (ne_collinear hne)
  ⟨![A,B,C],h,h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩

namespace Drawn

theorem neAC (h : Drawn u s x a b c) : a ≠ c := by
  intro eq
  have hp := (u.pos h.ne).trans_le h.short
  rw [eq,u.self] at hp
  exact lt_irrefl _ hp

theorem neBC (h : Drawn u s x a b c) : b ≠ c := by
  intro eq
  have hp := (u.pos h.ne).trans_le h.short
  rw [h.legs,eq,u.self] at hp
  exact lt_irrefl _ hp

theorem determinant (h : Drawn u s x a b c) (hs : Spaced u s x) :
    cross (x b-x a) (x c-x a) ≠ 0 := by
  have hA := sight hs h.mb h.mc h.ma h.ne h.neAC h.bc
  have hB := sight hs h.ma h.mc h.mb h.ne.symm h.neBC h.ac
  have hC := sight hs h.ma h.mb h.mc h.neAC.symm h.neBC.symm h.ab
  have hAC : x a ≠ x c := fun he => h.neAC (hs.injOn h.ma h.mc he)
  have hh := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAC))
  rw [← real_inner_self_eq_norm_sq] at hh
  rw [real_inner_comm] at hC
  have hp := add_pos (mul_pos hB hh) (mul_pos hA hC)
  rw [← turn_identity] at hp
  exact left_ne_zero_of_mul hp.ne'

def frame (h : Drawn u s x a b c) (hs : Spaced u s x) : Tri :=
  triOfCross (x a) (x b) (x c) (h.determinant hs)

@[simp] theorem atA (h : Drawn u s x a b c) (hs : Spaced u s x) :
    h.frame hs 0 = x a := rfl
@[simp] theorem atB (h : Drawn u s x a b c) (hs : Spaced u s x) :
    h.frame hs 1 = x b := rfl
@[simp] theorem atC (h : Drawn u s x a b c) (hs : Spaced u s x) :
    h.frame hs 2 = x c := rfl

theorem range (h : Drawn u s x a b c) (hs : Spaced u s x) :
    Set.range (h.frame hs) = {x a,x b,x c} := by
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem inside_iff (h : Drawn u s x a b c) (hs : Spaced u s x) {p : Plane} :
    p ∈ triangle (x a) (x b) (x c) ↔ ∀ i, 0 ≤ (h.frame hs).coord i p := by
  rw [triangle,← h.range hs,(h.frame hs).convexHull_eq_nonneg_coord]
  rfl

theorem strict_iff (h : Drawn u s x a b c) (hs : Spaced u s x) {p : Plane} :
    p ∈ interior (triangle (x a) (x b) (x c)) ↔ ∀ i, 0 < (h.frame hs).coord i p := by
  rw [triangle,← h.range hs,(h.frame hs).interior_convexHull]
  rfl

end Drawn
end GP.Even
