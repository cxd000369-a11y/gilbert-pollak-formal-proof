import GPEven.Level
import GPEven.Second
import GPEven.Zone
import Mathlib.Topology.Separation.Connected

/-! The closed region at the second extremum excludes all critical
interiors. Every positive segment in a zero-defect trial in that region
contains a point outside the original allowed image. -/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {r w : Trial L}
  {W B : Finset L} {a b : Plane}

theorem segment_infinite (hab : a ≠ b) : (segment ℝ a b).Infinite :=
  (convex_segment _ _).isPreconnected.infinite_of_nontrivial
    ⟨a,left_mem_segment _ _ _,b,right_mem_segment _ _ _,hab⟩

theorem AtBound.witness (h : AtBound u v W r) (g : Geom u v) (hs : EdgeStrict u v)
    (hab : a ≠ b) (ha : segment ℝ a b ⊆ trace r) (hz : trace r ⊆ zone u v r.s r.x) :
    ¬ segment ℝ a b ⊆ KG u v r.s r.x := by
  intro hk
  exact segment_infinite hab ((h.finite g hs).subset fun _ hp =>
    ⟨ha hp,(zone_KG h.spaced (hz (ha hp))).mp (hk hp)⟩)

theorem AtBound.bad (h : AtBound u v W r) (g : Geom u v) (hs : EdgeStrict u v)
    (ht : 0 < r.T) (hz : trace r ⊆ zone u v r.s r.x) : Bad u v W r := by
  refine Or.inr ⟨sub_eq_zero.mpr h.eq, fun hh => ?_⟩
  have he : ∀ e ∈ r.E, r.z e.1 = r.z e.2 := by
    intro e he
    by_contra hn
    exact h.witness g hs hn (plot_segment he) hz ((plot_segment he).trans hh)
  have ht' : r.T = 0 := sum_eq_zero fun e h => dist_eq_zero.mpr (he e h)
  exact ht.ne' ht'

theorem Selected.second (h : Selected u v W r) (g : Geom u v) (hs : EdgeStrict u v)
    {Z : Set Plane} (hc : IsClosed Z) (hi : trace r ⊆ Z)
    (hz : defect u v W r = 0 → Z ⊆ zone u v r.s r.x) :
    ∃ B w, Best u v B w Z ∧ Selected u v B w ∧ w.s = r.s ∧ w.x = r.x ∧
      defect u v B w = defect u v W r := by
  apply Second.choose h g hc hi
  intro B w hw hb hk hS hx hd he ht hN
  apply (h.atBound he hw hk hS hx hb hd).bad g hs ht
  rw [hS,hx]
  exact hN.trans (hz he)

end GP.Even
