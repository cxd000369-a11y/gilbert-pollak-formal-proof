import GPEven.ExtBasic
import GPEven.EdgeFeeUnique

/-! # Symmetries of the common interpolation table -/

noncomputable section
namespace GP.Even
open Finset

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {A B C : L} {W : Finset L} {x y z : ℝ}

omit [Fintype L] in
theorem byCorners_swap (A B C : L) (U : Finset L) (a b c m : ℝ) :
    byCorners A B C U a b c m = byCorners B A C U b a c m := by
  by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> simp [byCorners,ha,hb]

theorem byCorners_compl (A B C : L) (U : Finset L) (a b c m : ℝ) :
    byCorners A B C U a b c m + byCorners A B C (univ \ U) a b c m = 1 := by
  by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> by_cases hc : C ∈ U <;>
    simp [byCorners,ha,hb,hc]

theorem noAngle_swap (a b c : Col) (i j k : Split) (p : ℝ) :
    noAngle a b c i j k p = noAngle b a c j i k p := by
  unfold noAngle
  rw [max_left_comm (a.M i) (b.M j)]

theorem colC_swap (s h a b x y z : ℝ) : colC s h a b x y z = colC s h a b y x z := by
  unfold colC
  dsimp only
  rw [fc_swap (x:=x),gc_swap (x:=x),jc_swap (x:=x)]
  congr 1
  ring

theorem splitC_swap (s h a b i j k x y z : ℝ) :
    splitC s h a b i j k x y z = splitC s h a b j i k y x z := by
  unfold splitC
  rw [jc_swap (x:=x)]
  congr 1
  ring

theorem faceK_swap (g : Geom u v) (f : Face u A B C) (W U : Finset L) (x y z : ℝ) :
    faceK u v W A B C x y z U = faceK u v W B A C y x z U := by
  simp only [faceK,tabulate,u.symm B A,v.symm B A,← f.legs,← (f.priced g).legs]
  rw [byCorners_swap A B C, noAngle_swap, colC_swap _ _ _ _ x y, splitC_swap _ _ _ _ _ _ _ x y]

theorem faceP_swap (v : Ultra L) (A B C : L) (x y z : ℝ) (U : Finset L) :
    faceP v A B C x y z U = faceP v B A C y x z U := by
  unfold faceP
  rw [add_comm (x*_)]

theorem faceF_swap (g : Geom u v) (f : Face u A B C) (W U : Finset L) (x y z : ℝ) :
    faceF u v W A B C x y z U = faceF u v W B A C y x z U := by
  unfold faceF
  rw [faceK_swap g f,faceP_swap]

theorem faceK_compl (u v : Ultra L) (hw : W.card % 2 = 0) (A B C : L)
    (x y z : ℝ) (U : Finset L) :
    faceK u v W A B C x y z U + faceK u v W A B C x y z (univ \ U) = 1 := by
  simp only [faceK,tabulate,chi_compl hw,delta_compl]
  exact byCorners_compl ..

theorem faceP_rules (v : Ultra L) (A B C : L) (b : Bary x y z) :
    GP135.Rules v.H (faceP v A B C x y z) := by
  have ha := v.p_rules A
  have hb := v.p_rules B
  have hc := v.p_rules C
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [faceP,ha.empty,hb.empty,hc.empty]
  · intro U
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos b.x0 (ha.nonpos U))
      (mul_nonpos_of_nonneg_of_nonpos b.y0 (hb.nonpos U)))
        (mul_nonpos_of_nonneg_of_nonpos b.z0 (hc.nonpos U))
  · unfold faceP
    rw [ha.full,hb.full,hc.full,← add_mul,← add_mul,b.add,one_mul]
  · intro U
    unfold faceP
    linarith only [congrArg (x * ·) (ha.compl U),congrArg (y * ·) (hb.compl U),
      congrArg (z * ·) (hc.compl U),congrArg (· * v.H) b.add]
  · intro U V h
    unfold faceP
    linarith only [mul_le_mul_of_nonneg_left (ha.union U V h) b.x0,
      mul_le_mul_of_nonneg_left (hb.union U V h) b.y0,
      mul_le_mul_of_nonneg_left (hc.union U V h) b.z0]

theorem faceF_compl (u v : Ultra L) (hw : W.card % 2 = 0) (A B C : L)
    (b : Bary x y z) (U : Finset L) :
    faceF u v W A B C x y z U + faceF u v W A B C x y z (univ \ U) = -bound v := by
  unfold faceF bound
  rw [← add_div,← neg_div]
  congr 1
  have hp := (faceP_rules v A B C b).compl U
  linarith only [faceK_compl u v hw A B C x y z U,congrArg (ell v * ·) hp]

theorem faceF_empty (u v : Ultra L) (W : Finset L) (A B C : L) (b : Bary x y z) :
    faceF u v W A B C x y z ∅ = 0 := by
  rw [faceF,(faceP_rules v A B C b).empty]
  simp [faceK,tabulate,byCorners,noAngle,chi]

theorem faceF_full (u v : Ultra L) (hw : W.card % 2 = 0) (A B C : L) (b : Bary x y z) :
    faceF u v W A B C x y z univ = -bound v := by
  simpa only [faceF_empty u v W A B C b,sdiff_empty,zero_add] using
    faceF_compl u v hw A B C b ∅

end GP.Even
