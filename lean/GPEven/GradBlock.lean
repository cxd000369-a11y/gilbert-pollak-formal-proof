import GPEven.GradTop
import GPEven.GradPrice
import GPEven.ExtBlocks

/-! # Selection of a common correction direction (lemma 12) -/
noncomputable section
namespace GP.Even.Slope.Walk
open GP135

variable {s h a b k r : ℝ} {d : PairData s h a b k}
  (w : Walk d.params) (c : Cuts s h a b k)

def blockA (r t : ℝ) := JA s h a b r (w.x t) (w.y t) (w.z t)
def blockC (r t : ℝ) := JC h b r (w.x t) (w.y t) (w.z t)
def blockP (r t : ℝ) := JP s h b r (w.x t) (w.y t) (w.z t)
def blockAP (r t : ℝ) := w.blockA r t+w.blockP r t

def offA (t : ℝ) := w.blockA c.A.t t - (w.flip.blockA c.B.t t + w.blockC c.C.t t)
def offC (t : ℝ) := w.blockC c.C.t t - (w.blockAP c.A.t t + w.flip.blockAP c.B.t t)

def deadA := Soon fun t => w.x t ≤ w.y t+w.z t
def deadC := Soon fun t => w.z t ≤ w.x t+w.y t

theorem corners :
    (w.flip.deadA ∧ w.deadC) ∨ (w.deadA ∧ w.deadC) ∨ (w.deadA ∧ w.flip.deadA) := by
  rcases w.dx.compare (w.dy.add w.dz) with h₁|h₁
  · rcases w.dy.compare (w.dx.add w.dz) with h₂|h₂
    · exact Or.inr (Or.inr ⟨h₁,h₂⟩)
    · exact Or.inr (Or.inl ⟨h₁,w.bary.both h₂ fun _ hb he => by linarith only [hb.x0,he]⟩)
  · refine Or.inl ⟨?_,?_⟩
    · change Soon fun t => w.y t ≤ w.x t+w.z t
      exact w.bary.both h₁ fun _ hb he => by linarith only [hb.z0,he]
    · exact w.bary.both h₁ fun _ hb he => by linarith only [hb.y0,he]

theorem deadA.zero (e : w.deadA) (hr : r ∈ Set.Icc (1:ℝ) h) :
    Soon fun t => w.blockA r t = 0 ∧ w.blockP r t = 0 :=
  w.bary.both e fun _ hb he => d.inactive_A hr hb.y0 hb.z0 he

theorem deadC.zero (e : w.deadC) (hr : r ∈ Set.Icc (1:ℝ) h) :
    Soon fun t => w.blockC r t = 0 :=
  w.bary.both e fun _ hb he => PairData.inactive_C hr hb.x0 hb.y0 he


theorem offA_left (e : w.flip.deadA) (f : w.deadC) :
    Soon fun t => w.offA c t = w.blockA c.A.t t := by
  have he := deadA.zero w.flip e ⟨c.B.t1,c.B.th⟩
  have hf := deadC.zero w f ⟨c.C.t1,c.C.th⟩
  exact he.both hf fun _ hi hj => by rw [offA,hi.1,hj,add_zero,sub_zero]

theorem offA_right (e : w.deadA) (f : w.deadC) :
    Soon fun t => w.offA c t = -w.flip.blockA c.B.t t := by
  have he := deadA.zero w e ⟨c.A.t1,c.A.th⟩
  have hf := deadC.zero w f ⟨c.C.t1,c.C.th⟩
  exact he.both hf fun _ hi hj => by rw [offA,hi.1,hj,add_zero,zero_sub]

theorem offA_up (e : w.deadA) (f : w.flip.deadA) :
    Soon fun t => w.offA c t = -w.blockC c.C.t t := by
  have he := deadA.zero w e ⟨c.A.t1,c.A.th⟩
  have hf := deadA.zero w.flip f ⟨c.B.t1,c.B.th⟩
  exact he.both hf fun _ hi hj => by rw [offA,hi.1,hj.1,zero_add,zero_sub]

theorem offC_left (e : w.flip.deadA) (f : w.deadC) :
    Soon fun t => w.offC c t = -w.blockAP c.A.t t := by
  have he := deadA.zero w.flip e ⟨c.B.t1,c.B.th⟩
  have hf := deadC.zero w f ⟨c.C.t1,c.C.th⟩
  exact he.both hf fun _ hi hj => by
    simp only [offC,blockAP,hi.1,hi.2,hj,add_zero,zero_sub]

theorem offC_right (e : w.deadA) (f : w.deadC) :
    Soon fun t => w.offC c t = -w.flip.blockAP c.B.t t := by
  have he := deadA.zero w e ⟨c.A.t1,c.A.th⟩
  have hf := deadC.zero w f ⟨c.C.t1,c.C.th⟩
  exact he.both hf fun _ hi hj => by
    simp only [offC,blockAP,hi.1,hi.2,hj,add_zero,zero_add,zero_sub]

theorem offC_up (e : w.deadA) (f : w.flip.deadA) :
    Soon fun t => w.offC c t = w.blockC c.C.t t := by
  have he := deadA.zero w e ⟨c.A.t1,c.A.th⟩
  have hf := deadA.zero w.flip f ⟨c.B.t1,c.B.th⟩
  exact he.both hf fun _ hi hj => by
    simp only [offC,blockAP,hi.1,hi.2,hj.1,hj.2,add_zero,sub_zero]

end GP.Even.Slope.Walk
