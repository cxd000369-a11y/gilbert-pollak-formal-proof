import GPEven.SurfaceContinuity
import GPEven.RigidLocal

/-!
# From one-sided local affine pieces to all chords of the face

Continuous induction uses the affine estimate only in the direction of
the remaining tail. No uniform lower bound on the step size is required.
-/

noncomputable section
namespace GP.Even
open Set

variable {x y z X Y Z t : ℝ}
variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {W U : Finset L} {A B C : L}

theorem face_dot_le {gx gy : ℝ} (hn : gx^2+gy^2 ≤ 1) (s h x y z X Y Z : ℝ) :
    gx*faceDX s x y X Y + gy*faceDY s h z Z ≤ faceDist s h x y z X Y Z := by
  let dx := faceDX s x y X Y
  let dy := faceDY s h z Z
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  change (gx*dx+gy*dy)^2 ≤ dx^2+dy^2
  linarith only [sq_nonneg (gx*dy-gy*dx),mul_le_mul_of_nonneg_right hn
    (add_nonneg (sq_nonneg dx) (sq_nonneg dy))]

theorem FaceLocal.step (h : FaceLocal u v W A B C x y z X Y Z U) :
    ∃ r ∈ Ioc (0:ℝ) 1,
      faceF u v W A B C (mixR x X r) (mixR y Y r) (mixR z Z r) U -
        faceF u v W A B C x y z U ≤ r * faceDist (u.d A B) (u.d A C) x y z X Y Z := by
  obtain ⟨gx,gy,ε,he,hf,hn,_⟩ := h
  have hp := lt_min he zero_lt_one
  refine ⟨min ε 1,⟨hp,min_le_right _ _⟩,?_⟩
  rw [hf _ ⟨hp.le,min_le_left _ _⟩]
  exact mul_le_mul_of_nonneg_left (face_dot_le hn ..) hp.le

theorem mixR_tail (x X t r : ℝ) : mixR (mixR x X t) X r = mixR x X (t+r*(1-t)) := by
  unfold mixR
  ring

private theorem iterate_step (F : ℝ → ℝ) (d : ℝ) (hc : Continuous F)
    (hs : ∀ t ∈ Ico (0:ℝ) 1, ∃ r ∈ Ioc (0:ℝ) 1,
      F (t+r*(1-t)) - F t ≤ r*((1-t)*d)) :
    F 1 - F 0 ≤ d := by
  let S := {t : ℝ | F t ≤ F 0 + t*d}
  have hs' : IsClosed S := isClosed_le hc (continuous_const.add (continuous_id.mul continuous_const))
  have hm : (1:ℝ) ∈ S := by
    apply (hs'.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt
      (show (0:ℝ) ∈ S by simp [S]) zero_le_one
    rintro t ⟨ht,h0,h1⟩
    obtain ⟨r,⟨hr,hr'⟩,he⟩ := hs t ⟨h0,h1⟩
    change F t ≤ F 0 + t*d at ht
    have hp := sub_pos.mpr h1
    refine ⟨t+r*(1-t),show F _ ≤ _ by linarith only [ht,he],
      lt_add_of_pos_right _ (mul_pos hr hp),?_⟩
    linarith only [mul_le_mul_of_nonneg_right hr' hp.le]
  change F 1 ≤ F 0 + 1*d at hm
  linarith only [hm]

theorem FaceLocalAll.lip (hf : FaceLocalAll u v W A B C) : FaceLip u v W A B C := by
  intro x y z X Y Z h0 h1 U
  let F := fun t => faceF u v W A B C (mixR x X t) (mixR y Y t) (mixR z Z t) U
  let d := faceDist (u.d A B) (u.d A C) x y z X Y Z
  have hc : Continuous F := continuous_faceF u v W A B C (continuous_mixR x X)
    (continuous_mixR y Y) (continuous_mixR z Z) U
  have hs : ∀ t ∈ Ico (0:ℝ) 1, ∃ r ∈ Ioc (0:ℝ) 1,
      F (t+r*(1-t)) - F t ≤ r*((1-t)*d) := by
    intro t ht
    obtain ⟨r,hr,he⟩ := (hf (h0.mixed h1 ⟨ht.1,ht.2.le⟩) h1 U).step
    rw [mixR_tail,mixR_tail,mixR_tail,faceDist_tail _ _ _ _ _ _ _ _ ht.2.le] at he
    exact ⟨r,hr,he⟩
  simpa [F,d,mixR,add_sub_cancel] using iterate_step F d hc hs

theorem FaceLocalAll.strict (hf : FaceLocalAll u v W A B C)
    (h0 : Bary x y z) (h1 : Bary X Y Z)
    (hnc : ¬ Critical u v A B C)
    (hd : 0 < faceDist (u.d A B) (u.d A C) x y z X Y Z) (U : Finset L) :
    faceF u v W A B C X Y Z U - faceF u v W A B C x y z U <
      faceDist (u.d A B) (u.d A C) x y z X Y Z := by
  refine lt_of_le_of_ne (hf.lip h0 h1 U) ?_
  intro he
  obtain ⟨_,_,_,_,hc,_⟩ := hf.saturated hf.lip h0 h1 hd he
  exact hnc hc

end GP.Even
