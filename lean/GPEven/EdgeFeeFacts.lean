import GPEven.EdgeFee
import GPEven.EdgeFeeUnique

/-! # Pointwise K identities at vertices and kinks (Lemma 5) -/

noncomputable section
namespace GP.Even

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {W U : Finset L} {P : Pin L}

theorem edgeK_empty (u v : Ultra L) (W : Finset L) (P : Pin L) :
    edgeK u v W P ∅ = 0 := by
  simp [edgeK,bit,vertexK,chi]

theorem edgeK_zero (u v : Ultra L) (W U : Finset L) (i j : L) :
    edgeK u v W ⟨i,j,0⟩ U = vertexK W U i := by
  by_cases h : i = j
  · simp [edgeK,h]
  have he : max 0 (1 - slopeB u v U j i) = 0 :=
    max_eq_left (by linarith only [slopeB_lower u v U (Ne.symm h)])
  simp [edgeK,h,he,vertexK]

theorem edgeK_one (u v : Ultra L) (W U : Finset L) (i j : L) :
    edgeK u v W ⟨i,j,1⟩ U = vertexK W U j := by
  rw [← edgeK_rev]
  simpa [Pin.rev] using edgeK_zero u v W U j i

theorem edgeK_disjoint_clips (u v : Ultra L) (U : Finset L) (hn : P.a ≠ P.b) :
    max 0 (1 - slopeB u v U P.a P.b * P.t) = 0 ∨
      max 0 (1 - slopeB u v U P.b P.a * (1-P.t)) = 0 := by
  rcases le_total (1/2) P.t with h|h
  · left
    have hh := mul_le_mul_of_nonneg_right (slopeB_lower u v U hn)
      (show 0 ≤ P.t by linarith only [h])
    exact max_eq_left (by linarith only [h,hh])
  · right
    have hh := mul_le_mul_of_nonneg_right (slopeB_lower u v U hn.symm)
      (show 0 ≤ 1-P.t by linarith only [h])
    exact max_eq_left (by linarith only [h,hh])

theorem peak_clips (hp : peak u v W P U) (hn : P.a ≠ P.b) :
    max 0 (1 - slopeB u v U P.a P.b * P.t) = 0 ∧
      max 0 (1 - slopeB u v U P.b P.a * (1-P.t)) = 0 := by
  have ha := slopeB_lower u v U hn
  have hb := slopeB_lower u v U hn.symm
  have aux {a b t : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (he : 1-a*t=0) :
      max 0 (1-b*(1-t)) = 0 := by
    have ht : 0 ≤ t := by
      apply le_of_mul_le_mul_left _ (show 0 < a by linarith only [ha])
      linarith only [he]
    have ht' : t ≤ 1/2 := by linarith only [he,mul_le_mul_of_nonneg_right ha ht]
    have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1-t by linarith only [ht'])
    exact max_eq_left (by linarith only [ht',hh])
  rcases hp.2 with h|h
  · exact ⟨by rw [h,max_self],aux ha hb h⟩
  · exact ⟨by simpa only [sub_sub_cancel] using aux hb ha h,by rw [h,max_self]⟩

end GP.Even
