import GP.MotionBasic

/-! # Strict angle tests for support triangles -/
noncomputable section
namespace GP.Even
open GP135 Motion
open scoped RealInnerProductSpace

theorem strict_sight {a b c : Plane} (ha : c ≠ a) (hb : c ≠ b)
    (h : dist a b ≤ dist c a ∨ dist a b ≤ dist c b) :
    0 < ⟪a-c,b-c⟫ := by
  have hca : 0 < ‖a - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha.symm))
  have hcb : 0 < ‖b - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hb.symm))
  rw [dist_comm c a, dist_comm c b] at h
  simp only [dist_eq_norm, show a-b = (a-c)-(b-c) by abel] at h
  rcases h with h|h
  · have h' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    rw [norm_sub_sq_real] at h'
    linarith
  · have h' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    rw [norm_sub_sq_real] at h'
    linarith

variable {L : Type} {u : Ultra L} {s : Finset L} {x : L → Plane}
  {a b c d : L}

theorem sight (hs : Spaced u s x) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hca : c ≠ a) (hcb : c ≠ b)
    (ht : dist (x a) (x b) = u.d a b) : 0 < ⟪x a - x c,x b - x c⟫ :=
  strict_sight (fun he => hca (hs.injOn hc ha he)) (fun he => hcb (hs.injOn hc hb he))
    (hs.two_step ha hb hc ht)

theorem coord_inner (U V : Plane) : ⟪U,V⟫ = U 0 * V 0 + U 1 * V 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem coord_norm (U : Plane) : ‖U‖ ^ 2 = U 0 ^ 2 + U 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,coord_inner]
  ring

theorem gram_cross (U V : Plane) : cross U V ^ 2 = ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U,V⟫ ^ 2 := by
  rw [coord_norm,coord_norm,coord_inner,cross]
  ring

theorem turn_identity (A B C D : Plane) :
    cross (B-A) (C-A) * (cross (B-A) (C-A) - cross (B-A) (D-A)) =
      ⟪A-B, C-B⟫ * ⟪A-C, D-C⟫ + ⟪B-A, C-A⟫ * ⟪B-C, D-C⟫ := by
  simp only [coord_inner,cross,PiLp.sub_apply]
  ring

theorem tight_turn (hs : Spaced u s x)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (ncd : c ≠ d)
    (hac : dist (x a) (x c) = u.d a c) (hbc : dist (x b) (x c) = u.d b c)
    (had : dist (x a) (x d) = u.d a d) (hbd : dist (x b) (x d) = u.d b d) :
    0 < cross (x b-x a) (x c-x a) *
      (cross (x b-x a) (x c-x a) - cross (x b-x a) (x d-x a)) := by
  rw [turn_identity]
  exact add_pos (mul_pos (sight hs ha hc hb nab.symm nbc hac)
      (sight hs ha hd hc nac.symm ncd had))
    (mul_pos (sight hs hb hc ha nab nac hbc) (sight hs hb hd hc nbc.symm ncd hbd))

theorem tight_opposite (hs : Spaced u s x)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (nad : a ≠ d) (nbd : b ≠ d) (ncd : c ≠ d)
    (hac : dist (x a) (x c) = u.d a c) (hbc : dist (x b) (x c) = u.d b c)
    (had : dist (x a) (x d) = u.d a d) (hbd : dist (x b) (x d) = u.d b d) :
    cross (x b-x a) (x c-x a) * cross (x b-x a) (x d-x a) < 0 := by
  have h₁ := tight_turn hs ha hb hc hd nab nac nbc ncd hac hbc had hbd
  have h₂ := tight_turn hs ha hb hd hc nab nad nbd ncd.symm had hbd hac hbc
  rcases mul_pos_iff.mp h₁ with ⟨he,hg⟩ | ⟨he,hg⟩ <;>
    rcases mul_pos_iff.mp h₂ with ⟨hf,hh⟩ | ⟨hf,hh⟩
  · linarith
  · exact mul_neg_of_pos_of_neg he hf
  · exact mul_neg_of_neg_of_pos he hf
  · linarith

end GP.Even
