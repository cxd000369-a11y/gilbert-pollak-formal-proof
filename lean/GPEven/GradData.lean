import GPEven.GradCuts
import GPEven.GradFee

/-! # Recovering the three cuts from the full ultrametrics -/
noncomputable section
namespace GP.Even.Geom
open GP135 Slope

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {A B C i j l : L}
  {s h a b : ℝ} (g : Geom u v) (U : Finset L)

def cutAt (hij : i ≠ j) (hh : u.d i j = h) (hb : v.d i j = b) : Cut h b (ell v) where
  t := delta u U i h
  c := delta v U i b
  t1 := g.delta_one U i ((g.gap hij).trans_eq hh)
  th := delta_le _ _ _ _
  cq := by
    rw [← hh,← hb]
    obtain ⟨m,hu,hv⟩ := g.delta_pair U i j
    rw [hu,hv]
    exact g.lower _ _
  cb := delta_le _ _ _ _
  at_top := by
    rw [← hh,← hb]
    exact g.delta_eq_iff U i j j
  pair := by
    rw [← hh,← hb]
    obtain ⟨m,hu,hv⟩ := g.delta_pair U i j
    rw [hu,hv]
    intro he
    have hm : i ≠ m := by
      intro e
      have hx := g.delta_one U i (g.gap hij)
      rw [hu,e,u.self] at hx
      norm_num at hx
    exact g.pairData (strict_face u hm he)

def lowAt (hil : i ≠ l) (hs : u.d i j = s) (ha : v.d i j = a)
    (hh : u.d i l = h) (hb : v.d i l = b) : Low s h a b (ell v) where
  toCut := g.cutAt U hil hh hb
  le := by
    change delta v U i b ≤ a ↔ delta u U i h ≤ s
    rw [← hs,← ha,← hh,← hb]
    exact g.delta_le_iff U i l j
  eq := by
    change delta v U i b = a ↔ delta u U i h = s
    rw [← hs,← ha,← hh,← hb]
    exact g.delta_eq_iff U i l j
  below := by
    change delta u U i h < s → PairData (delta u U i h) s (delta v U i b) a (ell v)
    rw [← hs,← ha,← hh,← hb]
    obtain ⟨m,hu,hv⟩ := g.delta_pair U i l
    rw [hu,hv]
    intro he
    have hm : i ≠ m := by
      intro e
      have hx := g.delta_one U i (g.gap hil)
      rw [hu,e,u.self] at hx
      norm_num at hx
    exact g.pairData (strict_face u hm he)


def cuts (f : Face u A B C) :
    Cuts (u.d A B) (u.d A C) (v.d A B) (v.d A C) (ell v) where
  A := g.lowAt U f.neAC rfl rfl rfl rfl
  B := g.lowAt U f.neBC (u.symm B A) (v.symm B A) f.legs.symm (f.priced g).legs.symm
  C := g.cutAt U f.neAC.symm (u.symm C A) (v.symm C A)
  merge := max_delta_eq v U A B _

end GP.Even.Geom
