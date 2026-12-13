import GPEven.RigidLanding
import Mathlib.Tactic.Module

/-! # Interpreting the scalar fork in the actual Euclidean triangle

The directed unit vectors of the physical rods are projected along the base.
No choice of orientation of the plane is needed. -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped RealInnerProductSpace

def weights (t : Tri) (p : Plane) : B3 := fun i => t.coord i p

theorem weights_sum (t : Tri) (p : Plane) :
    weights t p 0 + weights t p 1 + weights t p 2 = 1 := by
  simpa only [Fin.sum_univ_three,weights] using t.sum_coord_apply_eq_one p

theorem weights_value (t : Tri) (p : Plane) :
    weights t p 0 • t 0 + weights t p 1 • t 1 + weights t p 2 • t 2 = p := by
  simpa only [Fin.sum_univ_three,weights] using t.linear_combination_coord_eq_self p

theorem weights_pair (t : Tri) (p r : Plane) : r-p =
    (weights t r 1 - weights t p 1) • (t 1 - t 0) +
    (weights t r 2 - weights t p 2) • (t 2 - t 0) := by
  have val (z : Plane) : z = t 0 + weights t z 1 • (t 1 - t 0) +
      weights t z 2 • (t 2 - t 0) := by
    calc
      z = _ := (weights_value t z).symm
      _ = _ := by
        rw [show weights t z 0 = 1 - weights t z 1 - weights t z 2 by
          linarith only [weights_sum t z]]
        module
  calc
    _ = (t 0 + weights t r 1 • (t 1 - t 0) + weights t r 2 • (t 2 - t 0)) -
      (t 0 + weights t p 1 • (t 1 - t 0) + weights t p 2 • (t 2 - t 0)) :=
      congrArg₂ (· - ·) (val r) (val p)
    _ = _ := by module

theorem vertexAt_iff (t : Tri) (p : Plane) (hp : Inside t p) (i : Fin 3) :
    VertexAt (weights t p) i ↔ p = t i := by
  constructor
  · intro hv
    have hz (k : Fin 3) (hk : k ≠ i) : t.coord k p = 0 :=
      le_antisymm (le_of_not_gt (mt (hv k).mp hk)) (hp _)
    have hs := t.sum_coord_apply_eq_one p
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => hz k hk)] at hs
    rw [← t.linear_combination_coord_eq_self p,
      sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => by rw [hz k hk,zero_smul]),hs,one_smul]
  rintro rfl k
  rw [weights,t.coord_apply]
  split <;> simp_all

private theorem basis_sq {s h a b : ℝ} {X Y : Plane} (hs : ‖X‖ = s)
    (hh : ‖Y‖ = h) (he : ‖Y-X‖ = h) :
    ‖a • X + b • Y‖^2 = s^2*(a^2+a*b)+h^2*b^2 := by
  have hv : ‖Y-X‖^2 = h^2 := congrArg (fun t => t^2) he
  rw [norm_sub_sq_real,hs,hh,real_inner_comm] at hv
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,hs,hh]
  linear_combination -a*b*hv

variable {L : Type} {u : Ultra L} {A B C : L} {x : L → Plane} {p : Plane}
  {s : Finset L}

namespace Drawn

theorem bary (h : Drawn u s x A B C) (hs : Spaced u s x)
    (hp : p ∈ triangle (x A) (x B) (x C)) :
    Bary (weights (h.frame hs) p 0) (weights (h.frame hs) p 1) (weights (h.frame hs) p 2) := by
  have hk := (h.inside_iff hs).mp hp
  exact ⟨hk 0,hk 1,hk 2,weights_sum _ _⟩

theorem size (h : Drawn u s x A B C) (hs : Spaced u s x) (p r : Plane) :
    chordSize u A B C (weights (h.frame hs) p) (weights (h.frame hs) r) = dist p r := by
  let t := h.frame hs
  have ha : ‖t 1 - t 0‖ = u.d A B := by rw [← dist_eq_norm,dist_comm]; exact h.ab
  have hb : ‖t 2 - t 0‖ = u.d A C := by rw [← dist_eq_norm,dist_comm]; exact h.ac
  have hc : ‖t 2 - t 1‖ = u.d A C := by
    rw [← dist_eq_norm,dist_comm,h.legs]
    exact h.bc
  have he : ‖t 2 - t 0 - (t 1 - t 0)‖ = u.d A C := by rw [sub_sub_sub_cancel_right]; exact hc
  have hp : 0 ≤ chordSize u A B C (weights t p) (weights t r) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hp dist_nonneg).mp
  rw [chordSize,faceDist_sq,dist_comm,dist_eq_norm,weights_pair t p r,basis_sq ha hb he]
  unfold faceDX faceDY
  rw [mul_pow (alt _ _),alt_sq (u.pos h.ne) h.short]
  rw [show weights t p 0 = 1-weights t p 1-weights t p 2 by linarith only [weights_sum t p],
      show weights t r 0 = 1-weights t r 1-weights t r 2 by linarith only [weights_sum t r]]
  ring


end Drawn
end GP.Even
