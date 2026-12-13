import GPEven.GradTotal
import GPEven.GradRateA
import GPEven.GradRateC

/-! # Identification with the columns of the common table -/
noncomputable section
namespace GP.Even.Slope.Walk

variable {s h a b k : ℝ} {d : PairData s h a b k}
  (w : Walk d.params) (c : Cuts s h a b k)

def rowA (t : ℝ) := colA s h a b (w.x t) (w.y t) (w.z t)
def rowC (t : ℝ) := colC s h a b (w.x t) (w.y t) (w.z t)
def partRowA (t : ℝ) := splitA s h a b c.A.t c.B.t c.C.t (w.x t) (w.y t) (w.z t)
def partRowC (t : ℝ) := splitC s h a b c.A.t c.B.t c.C.t (w.x t) (w.y t) (w.z t)

def valueA (i t : ℝ) := (w.rowA t).value (w.partRowA c t) i
def valueC (i t : ℝ) := (w.rowC t).value (w.partRowC c t) i
def valueN (i t : ℝ) := noAngle (w.rowA t) (w.flip.rowA t) (w.rowC t)
  (w.partRowA c t) (w.flip.partRowA c.flip t) (w.partRowC c t) i

theorem rowAF (t : ℝ) : (w.rowA t).F = w.baseF t := by
  rw [baseF,d.params_d,d.params_D]
  rfl

theorem rowAG (t : ℝ) : (w.rowA t).G = w.baseG t := by
  rw [baseG,d.params_d,d.params_D,d.params_e]
  rfl

theorem rowCF (t : ℝ) : (w.rowC t).F = w.topF t := by
  rw [topF,d.params_D,d.params_e]
  rfl

theorem rowCG (t : ℝ) : (w.rowC t).G = w.topG t := by
  rw [topG,d.params_d,d.params_e]
  rfl

theorem rowAplus (t : ℝ) : (w.rowA t).pos = w.total false 1 h h t := by
  change w.blockA 1 t = w.blockA 1 t + w.flip.blockA h t + w.blockC h t
  rw [w.flip.blockA_top,w.blockC_top,add_zero,add_zero]

theorem rowAminus (t : ℝ) : (w.rowA t).neg = w.total false h 1 1 t := by
  change w.flip.blockA 1 t+w.blockC 1 t = w.blockA h t+w.flip.blockA 1 t+w.blockC 1 t
  rw [w.blockA_top,zero_add]

theorem rowCplus (t : ℝ) : (w.rowC t).pos = w.total true h h 1 t := by
  change w.blockC 1 t = w.blockAP h t+w.flip.blockAP h t+w.blockC 1 t
  simp only [blockAP,blockA_top,blockP_top,zero_add]


theorem rowCminus (t : ℝ) : (w.rowC t).neg = w.total true 1 1 h t := by
  change w.blockA 1 t+w.flip.blockA 1 t+w.blockP 1 t+w.flip.blockP 1 t =
    w.blockAP 1 t+w.flip.blockAP 1 t+w.blockC h t
  rw [w.blockC_top]
  unfold blockAP
  ring

theorem partAsum (t : ℝ) :
    (w.partRowA c t).pos+(w.partRowA c t).neg = w.total false c.A.t c.B.t c.C.t t :=
  (add_assoc (w.blockA c.A.t t) (w.flip.blockA c.B.t t) (w.blockC c.C.t t)).symm

theorem partCsum (t : ℝ) :
    (w.partRowC c t).pos+(w.partRowC c t).neg = w.total true c.A.t c.B.t c.C.t t := by
  change w.blockC c.C.t t+
      (w.blockA c.A.t t+w.flip.blockA c.B.t t+w.blockP c.A.t t+w.flip.blockP c.B.t t) =
    w.blockAP c.A.t t+w.flip.blockAP c.B.t t+w.blockC c.C.t t
  unfold blockAP
  ring

theorem partCdiff (t : ℝ) :
    (w.partRowC c t).pos-(w.partRowC c t).neg = w.offC c t := by
  change w.blockC c.C.t t-
      (w.blockA c.A.t t+w.flip.blockA c.B.t t+w.blockP c.A.t t+w.flip.blockP c.B.t t) =
    w.blockC c.C.t t-(w.blockAP c.A.t t+w.flip.blockAP c.B.t t)
  unfold blockAP
  ring

theorem rateA {i : ℝ} (hi : i = 0 ∨ i = 1) :
    Rated w.v d.params (c.group d).xA (c.group d).yA
      (AtA (c.group d) i w.rA) (w.valueA c i) := by
  rcases hi with rfl|rfl
  · exact (w.rateF _).congr (Soon.all fun _ => by rw [valueA,Col.value,if_pos rfl,rowAF])
  · exact (w.rateOddA c).congr (Soon.all fun _ => by
      rw [valueA,Col.value,if_neg one_ne_zero,rowAG]; rfl)

theorem rateC {i : ℝ} (hi : i = 0 ∨ i = 1) :
    Rated w.v d.params (c.group d).xC (c.group d).yC
      (AtC (c.group d) i w.rC) (w.valueC c i) := by
  rcases hi with rfl|rfl
  · exact (w.rateTopF _).congr (Soon.all fun _ => by rw [valueC,Col.value,if_pos rfl,rowCF])
  · exact (w.rateOddC c).congr (Soon.all fun _ => by
      rw [valueC,Col.value,if_neg one_ne_zero,rowCG,partCdiff]; rfl)

end GP.Even.Slope.Walk
