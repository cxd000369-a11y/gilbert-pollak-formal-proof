import GPEven.GradBottom
import GPEven.SlopeTopShift

/-! # Top-corner pieces with their horizontal signs -/
noncomputable section
namespace GP.Even.Slope

structure TopOrient (i r a : ℝ) : Prop where
  plus : a = 2 → (i = 0 → 0 ≤ r) ∧ (i = 1 → r ≤ 0)
  minus : a = -2 → (i = 0 → r ≤ 0) ∧ (i = 1 → 0 ≤ r)

theorem TopOrient.flip {i r a : ℝ} (h : TopOrient i r a) : TopOrient i (-r) (-a) := by
  constructor
  · intro e
    obtain ⟨f,g⟩ := h.minus (by linarith only [e])
    exact ⟨fun t => neg_nonneg.mpr (f t),fun t => neg_nonpos.mpr (g t)⟩
  · intro e
    obtain ⟨f,g⟩ := h.plus (by linarith only [e])
    exact ⟨fun t => neg_nonpos.mpr (f t),fun t => neg_nonneg.mpr (g t)⟩

namespace Walk

variable {p : Params} (w : Walk p)

def rC := w.x 0-w.y 0

theorem flip_rC : w.flip.rC = -w.rC := by change w.y 0-w.x 0 = -(w.x 0-w.y 0); ring

def EvenC (_ x y : ℝ) := FCbox p x y ∧ TopOrient 0 w.rC x
def OddC (_ x y : ℝ) := GCbox p x y ∧ TopOrient 1 w.rC x

private theorem FC_side : Piece w.v w.EvenC
    (fun t => 1-|w.x t-w.y t|+p.e*min (w.x t) (w.y t)) := by
  have ha : 0 ≤ 2+p.e := by linarith only [p.ep]
  rcases w.dy.compare w.dx with h|h
  · have hf := ((Flat.const w.v 1).sub (w.dx.sub w.dy)).add (w.dy.scale p.e)
    have ho : TopOrient 0 w.rC (2+p.e) := by
      constructor
      · intro _
        exact ⟨fun _ => sub_nonneg.mpr h.zero,fun e => by norm_num at e⟩
      · intro e; linarith only [e,ha]
    exact (Piece.of_flat (P := w.EvenC)
      (hf.cast (a := 2+p.e) (b := -p.u*p.e) (by ring) (by ring))
      ⟨.flank (abs_of_nonneg ha).le,ho⟩).congr
        (h.imp fun _ he => by rw [abs_of_nonneg (sub_nonneg.mpr he),min_eq_right he])
  · have hf := ((Flat.const w.v 1).sub (w.dy.sub w.dx)).add (w.dx.scale p.e)
    have ho : TopOrient 0 w.rC (-(2+p.e)) := by
      constructor
      · intro e; linarith only [e,ha]
      · intro _
        exact ⟨fun _ => sub_nonpos.mpr h.zero,fun e => by norm_num at e⟩
    exact (Piece.of_flat (P := w.EvenC)
      (hf.cast (a := -(2+p.e)) (b := -p.u*p.e) (by ring) (by ring))
      ⟨.flank (by rw [abs_neg,abs_of_nonneg ha]),ho⟩).congr
        (h.imp fun _ he => by rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub,min_eq_left he])


private theorem FC_cap : Piece w.v w.EvenC (fun t => (2*p.D+1)*w.z t) := by
  refine Piece.of_flat ((w.dz.scale (2*p.D+1)).cast (a := 0) (b := 2*p.R)
    (by ring) (by linarith only [p.D_eq])) ⟨.cap,?_⟩
  constructor <;> intro e <;> norm_num at e

theorem FC_piece : Piece w.v w.EvenC (fun t => FC p.D p.e (w.x t) (w.y t) (w.z t)) :=
  w.FC_side.min w.FC_cap

theorem GC_pos (h : Soon fun t => w.y t ≤ w.x t) :
    ∃ a b, Flat w.v (fun t => GC p.d p.e (w.x t) (w.y t) (w.z t)) a b ∧
      GCbox p a b ∧ a ≤ 0 ∧ TopOrient 1 w.rC a := by
  have ho : ∀ a : ℝ, a ≤ 0 → TopOrient 1 w.rC a := by
    intro a ha
    constructor
    · intro e; linarith only [ha,e]
    · intro _
      exact ⟨fun e => by norm_num at e,fun _ => sub_nonneg.mpr h.zero⟩
  have he : -p.u*p.e ≤ 2*p.e*p.d*p.u := by
    have := p.dp
    have := p.ep
    have := p.up
    exact le_trans (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.up.le) p.ep)
      (by positivity)
  rcases (w.dz.scale p.d).compare w.dy with k|k
  · have hf := (w.dx.sub w.dy).add ((w.dz.scale p.d).scale p.e)
    refine ⟨-2,2*p.e*p.d*p.u,?_,⟨by norm_num,he,le_rfl⟩,by norm_num,ho _ (by norm_num)⟩
    exact (hf.cast (a := -2) (b := 2*p.e*p.d*p.u) (by ring) (by ring)).congr
      (h.both k fun _ e i => by
        rw [GC,abs_of_nonneg (sub_nonneg.mpr e),min_eq_right e,min_eq_left i])
  · have hf := (w.dx.sub w.dy).add (w.dy.scale p.e)
    have ha : -2+p.e ≤ 0 := by linarith only [p.eh]
    have hx : |-2+p.e| ≤ 2 := by
      rw [abs_of_nonpos ha]
      linarith only [p.ep]
    refine ⟨-2+p.e,-p.u*p.e,?_,⟨hx,le_rfl,he⟩,ha,ho _ ha⟩
    exact (hf.cast (a := -2+p.e) (b := -p.u*p.e) (by ring) (by ring)).congr
      (h.both k fun _ e i => by
        rw [GC,abs_of_nonneg (sub_nonneg.mpr e),min_eq_right e,min_eq_right i])


theorem GC_neg (h : Soon fun t => w.x t ≤ w.y t) :
    ∃ a b, Flat w.v (fun t => GC p.d p.e (w.x t) (w.y t) (w.z t)) a b ∧
      GCbox p a b ∧ 0 ≤ a ∧ TopOrient 1 w.rC a := by
  obtain ⟨a,b,hf,hg,ha,ho⟩ := w.flip.GC_pos h
  have hi := ho.flip
  rw [w.flip_rC,neg_neg] at hi
  have hc : Flat w.v.flip (fun t => GC p.d p.e (w.y t) (w.x t) (w.z t)) a b := hf
  refine ⟨-a,b,hc.flip.congr ?_,⟨by rw [abs_neg]; exact hg.xa,hg.yl,hg.yh⟩,neg_nonneg.mpr ha,hi⟩
  exact Soon.all fun t => by rw [GC,GC,abs_sub_comm (w.y t),min_comm (w.y t)]

theorem GC_piece : Piece w.v w.OddC (fun t => GC p.d p.e (w.x t) (w.y t) (w.z t)) := by
  rcases w.dy.compare w.dx with h|h
  · obtain ⟨a,b,hf,hg,_,ho⟩ := w.GC_pos h
    exact ⟨a,b,hf,hg,ho⟩
  · obtain ⟨a,b,hf,hg,_,ho⟩ := w.GC_neg h
    exact ⟨a,b,hf,hg,ho⟩

end Walk
end GP.Even.Slope
