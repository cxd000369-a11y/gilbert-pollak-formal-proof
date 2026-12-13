import GPEven.MoveSeparate
import GPEven.MoveSlope
import GPEven.Persistence

/-!
# GP-199, lemmas 25–29

The primary extremum runs over all valid trials and even tables, including
ties after losses of tight edges. Only fixed-support motions use the
secondary region and its extrema.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {r : Trial L} {W : Finset L} {Z : Set Plane} {F : Finset ℕ} {E : Finset (L × L)}

theorem MotionData.linked (h : MotionData u v W r Z F) (he : TightSet u r.s r.x E)
    (hd : Set.InjOn r.z r.K) (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) : Linked r.s E := by
  by_contra hn
  obtain ⟨A,B,ha,hb,hab,hs,ma,mb⟩ := h.pair he hd hc hn
  obtain ⟨n,w,hl,hr⟩ := ha.separate hb hab he h.best.spaced ma mb
  exact h.best.toTop.no_separation h.trim he ha hb hab hs hl hr

/-- Connectivity, the edge lower bound, and the global slide count. -/
theorem Best.motion (h : Best u v W r Z) (hn : r.Trim) (hm : MildFull r)
    (hb : r.Balanced) (ht : GTree r.V r.E) (hz : StableZone r Z)
    (hd : Set.InjOn r.z r.K) (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p)
    (he : TightSet u r.s r.x E) :
    Linked r.s E ∧ 2 * r.s.card ≤ E.card + 4 ∧ r.sliders.card ≤ 2 := by
  obtain ⟨B,F,h',_⟩ := h.motionData hn hm hb ht hz h.bad.stable
  have hlink := h'.linked he hd hc
  exact ⟨hlink,h'.edge_lower he hlink,h'.slider_count⟩

end GP.Even
