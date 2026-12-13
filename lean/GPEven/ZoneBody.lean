import GPEven.ZoneDef
import GPEven.MoveBody
import GPEven.RigidFaces
import GPEven.Sample
import Mathlib.Analysis.Convex.Topology

/-! A connected open-rod body that misses the support cannot meet a critical
closed triangle if the trace has a point outside the union of the allowed faces. -/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} {u v : Ultra L} {r : Trial L} {W : Finset L}

theorem trace_in_body_closure (hm : MildFull r) (ht : GTree r.V r.E) :
    trace r ⊆ closure r.body := by
  have hv : ∀ i ∈ r.V, r.z i ∈ closure r.body := by
    intro i hi
    by_cases hk : i ∈ r.K
    · exact hm.leaf_closure i hk
    exact subset_closure (r.inner_in_body i (mem_sdiff.mpr ⟨hi,hk⟩))
  refine trace_sub.mpr ⟨hv,?_⟩
  intro e he p hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t,hmt,rfl⟩ := hp
  rcases hmt.1.eq_or_lt with h|h
  · rw [← h,AffineMap.lineMap_apply_zero]
    exact hv _ (ht.rodEnds _ he).1
  rcases hmt.2.eq_or_lt with h'|h'
  · rw [h',AffineMap.lineMap_apply_one]
    exact hv _ (ht.rodEnds _ he).2
  exact subset_closure (Trial.open_in_body (r := r) (.inl he) ⟨h,h'⟩)

theorem triangle_closed (A B C : Plane) : IsClosed (triangle A B C) :=
  ((Set.finite_singleton C).insert B |>.insert A).isClosed_convexHull

variable [Fintype L] [DecidableEq L]

theorem body_avoids_critical (h : Top u v W r) (hm : MildFull r) (ht : GTree r.V r.E)
    (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) (hz : defect u v W r = 0)
    {a b c : L} (hd : Drawn u r.s r.x a b c) (hk : Critical u v a b c) :
    ∀ p ∈ r.body, p ∉ triangle (r.x a) (r.x b) (r.x c) := by
  let T := triangle (r.x a) (r.x b) (r.x c)
  have ht' : IsClosed T := triangle_closed _ _ _
  have hbad := (h.bad.resolve_left (not_lt.mpr hz.le)).2
  have hq : ¬ r.body ⊆ T := by
    intro hs
    apply hbad
    intro p hp
    exact Or.inr ⟨a,b,c,hd,hk,closure_minimal hs ht' (trace_in_body_closure hm ht hp)⟩
  obtain ⟨q,hq,hout⟩ := Set.not_subset.mp hq
  have hcov : r.body ⊆ T ∪ (interior T)ᶜ := by
    intro p _
    exact or_iff_not_imp_left.mpr (fun hp => mt (@interior_subset _ _ T p) hp)
  intro p hp hpin
  obtain ⟨w,hw,hwT,hwN⟩ := isPreconnected_closed_iff.mp
    (hm.body_connected h.toValid).isPreconnected _ _ ht' isOpen_interior.isClosed_compl
    hcov ⟨p,hp,hpin⟩ ⟨q,hq,fun hq' => hout (interior_subset hq')⟩
  exact hc w hw (hd.onGraph_of_boundary h.spaced hwT hwN)

theorem trace_zone (h : Top u v W r) (hm : MildFull r) (ht : GTree r.V r.E)
    (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) (hz : defect u v W r = 0) :
    trace r ⊆ zone u v r.s r.x := by
  refine (trace_in_body_closure hm ht).trans (closure_minimal ?_ (zone_closed _ _ _ _))
  intro p hp a b c hd hk hin
  exact body_avoids_critical h hm ht hc hz hd hk p hp (interior_subset hin)

end GP.Even
