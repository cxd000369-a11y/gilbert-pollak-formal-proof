import GPEven.GradBand

/-! # The active direction in a full or a partial column of the table -/
noncomputable section
namespace GP.Even.Slope
open GP135

variable {s h a b k r u z : ℝ} {d : PairData s h a b k}

def Cuts.flip (c : Cuts s h a b k) : Cuts s h a b k :=
  ⟨c.B,c.A,c.C,c.merge.symm⟩

namespace Walk
variable (w : Walk d.params) (c : Cuts s h a b k)

def leg (full : Bool) (r t : ℝ) := if full then w.blockAP r t else w.blockA r t
def total (full : Bool) (r u z t : ℝ) :=
  w.leg full r t + w.flip.leg full u t + w.blockC z t

theorem smallLeg (full : Bool) (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) :
    Band w.v (3.8*s) (fun t => w.leg full r t-w.leg full u t) := by
  cases full
  · exact w.smallA hr hu
  · exact w.smallAP hr hu

theorem deadLeg (e : w.deadA) (full : Bool) (hr : r ∈ Set.Icc (1:ℝ) h) :
    Soon fun t => w.leg full r t = 0 := by
  apply (deadA.zero w e hr).imp
  intro t hi
  simp only [leg,blockAP,hi.1,hi.2,add_zero,ite_self]

theorem totalLeft (e : w.flip.deadA) (f : w.deadC) (full : Bool)
    (r : ℝ) (hu : u ∈ Set.Icc (1:ℝ) h) (hz : z ∈ Set.Icc (1:ℝ) h) :
    Soon fun t => w.total full r u z t = w.leg full r t :=
  (w.flip.deadLeg e full hu).both (deadC.zero w f hz) fun _ i j =>
    by simp only [total,i,j,add_zero]

theorem totalRight (e : w.deadA) (f : w.deadC) (full : Bool)
    (hr : r ∈ Set.Icc (1:ℝ) h) (u : ℝ) (hz : z ∈ Set.Icc (1:ℝ) h) :
    Soon fun t => w.total full r u z t = w.flip.leg full u t :=
  (w.deadLeg e full hr).both (deadC.zero w f hz) fun _ i j =>
    by simp only [total,i,j,add_zero,zero_add]

theorem totalUp (e : w.deadA) (f : w.flip.deadA) (full : Bool)
    (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) (z : ℝ) :
    Soon fun t => w.total full r u z t = w.blockC z t :=
  (w.deadLeg e full hr).both (w.flip.deadLeg f full hu) fun _ i j =>
    by simp only [total,i,j,zero_add]


theorem smallTotal (full : Bool)
    (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) (hz : z ∈ Set.Icc (1:ℝ) h) :
    Band w.v (3.8*s) (fun t => w.total full r u z t - w.total full c.A.t c.B.t c.C.t t) := by
  have ha : c.A.t ∈ Set.Icc (1:ℝ) h := ⟨c.A.t1,c.A.th⟩
  have hb : c.B.t ∈ Set.Icc (1:ℝ) h := ⟨c.B.t1,c.B.th⟩
  have hc : c.C.t ∈ Set.Icc (1:ℝ) h := ⟨c.C.t1,c.C.th⟩
  rcases w.corners with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · apply (w.smallLeg full hr ha).congr
    exact (w.totalLeft e f full r hu hz).both (w.totalLeft e f full _ hb hc)
      fun _ i j => by rw [i,j]
  · apply (Band.flip (v := w.v) (w.flip.smallLeg full hu hb)).congr
    exact (w.totalRight e f full hr u hz).both (w.totalRight e f full ha _ hc)
      fun _ i j => by rw [i,j]
  · apply (w.smallC hz hc).congr
    exact (w.totalUp e f full hr hu z).both (w.totalUp e f full ha hb _)
      fun _ i j => by rw [i,j]

theorem blockA_top (t : ℝ) : w.blockA h t = 0 := by
  rw [blockA,JA,min_eq_right d.sh,D_diag d.short_pos d.aq,one_mul,sub_self]

theorem blockC_top (t : ℝ) : w.blockC h t = 0 := by
  rw [blockC,JC,D_diag (d.short_pos.trans_le d.sh) d.bq,one_mul,sub_self]

theorem blockP_top (t : ℝ) : w.blockP h t = 0 := by
  rw [blockP,JP,max_eq_left d.sh,D_diag (d.short_pos.trans_le d.sh) d.bq,one_mul,sub_self]

end Walk
end GP.Even.Slope
