import GPEven.HullThree
import GPEven.HullFour
import GPEven.HullTree
import GPEven.FlexEnd
import GPEven.ZoneBody
import GP.Network

/-!
# Support reduction, GP-199 §§4.8–4.10

The count classifies the original support as a drawn triangle, an open
two-sided corner, or an ordered quadrilateral with both diagonals loose.
The last two cases yield a shortening or a contradictory slope comparison.
The conclusion about the original support retains the original table.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Hull Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {r : Trial L} {W : Finset L} {Z : Set Plane} {E : Finset (L × L)}

theorem Best.hull (h : Best u v W r Z) (hn : r.Trim) (hm : MildFull r)
    (hb : r.Balanced) (ht : GTree r.V r.E) (hz : StableZone r Z)
    (hd : Set.InjOn r.z r.K) (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p)
    (hs : ∀ i ∈ r.I, ∀ l : Form, l ≠ 0 → ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j))
    (he : TightSet u r.s r.x E) :
    (∀ p ∈ r.body, InsideAll r.s r.x p) ∧
    ((∃ a b c, Drawn u r.s r.x a b c ∧ r.s = {a,b,c}) ∨
      (∃ a b c, FlexTri u r a b c) ∨ (∃ a b c d, FlexQuad u r a b c d)) := by
  obtain ⟨hlink,hlow,_⟩ := h.motion hn hm hb ht hz hd hc he
  have hconn := hm.body_connected h.toValid
  have hoff : ∀ p ∈ r.body, ¬OnDrawing r.s E r.x p := fun _ hp hon => hc _ hp (he.onGraph hon)
  have hsee := Trial.seesAll h.toValid hn he hm.leaf_closure
  have hin := hm.body_inside h.toValid hn ht he hlink hc hs
  obtain ⟨z,hz⟩ := hconn.nonempty
  have hz' := hin z hz
  have hno := hlink.noIsolates ((by decide : 2 ≤ 3).trans hz'.card)
  obtain ⟨_,_,hcases⟩ := Rim.count (he.drawing h.spaced) hno hconn hoff hsee hin hlow
  refine ⟨hin,?_⟩
  rcases hcases with hw|⟨hw,hsat,hsize⟩
  · exact (Rim.three h.spaced he hz' hw).imp_right Or.inl
  exact .inr (.inr (Rim.four h.spaced he hz' hw hsat hsize))

theorem Best.drawn (h : Best u v W r Z) (hn : r.Trim) (hm : MildFull r)
    (hb : r.Balanced) (ht : GTree r.V r.E) (hz : StableZone r Z)
    (hd : Set.InjOn r.z r.K) (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p)
    (hs : ∀ i ∈ r.I, ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 → ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j)) :
    ∃ a b c, Drawn u r.s r.x a b c ∧ r.s = {a,b,c} ∧
      trace r ⊆ triangle (r.x a) (r.x b) (r.x c) ∧
      ∀ p ∈ r.body, InsideAll r.s r.x p := by
  obtain ⟨E,he⟩ := tight_exists u r.s r.x
  obtain ⟨hin,htype⟩ := h.hull hn hm hb ht hz hd hc hs he
  obtain ⟨B,F,hbest,_,hf⟩ := h.free
  rcases htype with ⟨a,b,c,hd',heq⟩|⟨a,b,c,htri⟩|⟨a,b,c,d,hquad⟩
  · refine ⟨a,b,c,hd',heq,?_,hin⟩
    have hreg : r.body ⊆ region r.s r.x := fun _ hp => interior_subset (hin _ hp).mem_interior
    have htr : trace r ⊆ region r.s r.x := (trace_in_body_closure hm ht).trans
      (closure_minimal hreg (closed_region _ _))
    simpa only [region,heq,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,
      Set.image_singleton,triangle] using htr
  · exact False.elim (no_tri_flex hbest.toTop hn hm ht hb hf htri)
  exact False.elim (no_quad_flex hbest.toTop hn hm ht hb hf hquad)

end GP.Even
