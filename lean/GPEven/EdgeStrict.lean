import GPEven.EdgeStrictDef
import GPEven.RigidMotion
import GPEven.SurfaceLip
import GPEven.ExtRules

/-! §3.12. No side can carry a saturated positive subsegment. The
two-dimensional saturation directions change all three barycentric
coordinates. This handles every choice of the third label at once. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {W : Finset L} {A B C : L} {x y z X Y Z s t : ℝ}

def LocalEstimates (u v : Ultra L) : Prop :=
  ∀ {W : Finset L}, W.card % 2 = 0 → ∀ {A B C}, Face u A B C → FaceLocalAll u v W A B C

theorem FaceLocalAll.side_lt (hf : FaceLocalAll u v W A B C) (g : Geom u v)
    (f : Face u A B C) (h₀ : Bary x y z) (h₁ : Bary X Y Z)
    (hs : X = x ∨ Y = y ∨ Z = z) (hd : 0 < faceDist (u.d A B) (u.d A C) x y z X Y Z)
    (U : Finset L) :
    faceF u v W A B C X Y Z U - faceF u v W A B C x y z U <
      faceDist (u.d A B) (u.d A C) x y z X Y Z := by
  refine lt_of_le_of_ne (hf.lip h₀ h₁ U) ?_
  intro he
  obtain ⟨gx,gy,hx,hy,hc,h,_⟩ := hf.saturated hf.lip h₀ h₁ hd he
  have hh : X ≠ x ∧ Y ≠ y ∧ Z ≠ z := by
    rcases h with h|h
    · exact h.transverse g f hc h₀ h₁ hd.ne' hx hy
    exact h.transverse g f hc h₀ h₁ (neg_ne_zero.mpr hd.ne')
      (by rw [neg_mul_neg,hx]) (by rw [neg_mul_neg,hy])
  exact hs.elim hh.1 (fun h => h.elim hh.2.1 hh.2.2)

theorem FaceLocalAll.side_abs (hf : FaceLocalAll u v W A B C) (g : Geom u v)
    (f : Face u A B C) (h₀ : Bary x y z) (h₁ : Bary X Y Z)
    (hs : X = x ∨ Y = y ∨ Z = z) {d : ℝ}
    (hd : faceDist (u.d A B) (u.d A C) x y z X Y Z = d)
    (hp : 0 < d) (U : Finset L) :
    |faceF u v W A B C x y z U - faceF u v W A B C X Y Z U| < d := by
  have he := (faceDist_symm _ _ x y z X Y Z).trans hd
  have hs' : x = X ∨ y = Y ∨ z = Z := by simpa only [eq_comm] using hs
  refine abs_lt.mpr ⟨?_,(hf.side_lt g f h₁ h₀ hs' (he.symm ▸ hp) U).trans_eq he⟩
  have hm := (hf.side_lt g f h₀ h₁ hs (hd.symm ▸ hp) U).trans_eq hd
  linarith only [hm]

theorem FaceLocalAll.strict_base (hf : FaceLocalAll u v W A B C) (g : Geom u v)
    (f : Face u A B C) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hne : s ≠ t) (U : Finset L) :
    |edgeF u v W ⟨A,B,s⟩ U - edgeF u v W ⟨A,B,t⟩ U| < |s-t| * u.d A B := by
  have hp := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (u.pos f.ne)
  rw [← faceF_AB g f W hs,← faceF_AB g f W ht]
  refine hf.side_abs g f ⟨sub_nonneg.mpr hs.2,hs.1,le_rfl,by ring⟩
    ⟨sub_nonneg.mpr ht.2,ht.1,le_rfl,by ring⟩ (.inr (.inr rfl)) ?_ hp _
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hp.le).mp
  rw [Real.sq_sqrt (by positivity), mul_pow,sq_abs]
  unfold faceDX faceDY
  ring

theorem FaceLocalAll.strict_leg (hf : FaceLocalAll u v W A B C) (g : Geom u v)
    (f : Face u A B C) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hne : s ≠ t) (U : Finset L) :
    |edgeF u v W ⟨A,C,s⟩ U - edgeF u v W ⟨A,C,t⟩ U| < |s-t| * u.d A C := by
  have hp := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) ((u.pos f.ne).trans_le f.short)
  rw [← faceF_AC g f W hs,← faceF_AC g f W ht]
  refine hf.side_abs g f ⟨sub_nonneg.mpr hs.2,le_rfl,hs.1,by ring⟩
    ⟨sub_nonneg.mpr ht.2,le_rfl,ht.1,by ring⟩ (.inr (.inl rfl)) ?_ hp _
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hp.le).mp
  rw [Real.sq_sqrt (by positivity), mul_pow,sq_abs]
  unfold faceDX faceDY
  rw [mul_pow (alt _ _),alt_sq (u.pos f.ne) f.short]
  ring

theorem LocalEstimates.edgeStrict (hf : LocalEstimates u v) (g : Geom u v)
    (hn : 3 ≤ Fintype.card L) : EdgeStrict u v := by
  intro W hw A B hab s t hs ht hne U
  have hc : ({A,B} : Finset L).card < (univ : Finset L).card := by
    rw [card_univ,card_insert_of_not_mem (by simpa using hab : A ∉ ({B} : Finset L)),
      card_singleton]
    omega
  obtain ⟨C,_,hh⟩ := exists_mem_not_mem_of_card_lt_card hc
  simp only [mem_insert,mem_singleton,not_or] at hh
  rcases face_order u hab (Ne.symm hh.1) (Ne.symm hh.2) with f|f|f
  · exact FaceLocalAll.strict_base (hf hw f) g f hs ht hne U
  · exact FaceLocalAll.strict_leg (hf hw f) g f hs ht hne U
  have h' := FaceLocalAll.strict_leg (hf hw f) g f
    (show 1-s ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
    (show 1-t ∈ Set.Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
    (by intro he; apply hne; linarith only [he]) U
  rw [show 1-s-(1-t) = -(s-t) by ring,abs_neg,u.symm B A] at h'
  rw [← edgeF_rev u v W ⟨A,B,s⟩, ← edgeF_rev u v W ⟨A,B,t⟩]
  exact h'

end GP.Even
