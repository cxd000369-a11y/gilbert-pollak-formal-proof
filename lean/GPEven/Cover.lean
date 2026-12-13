import GPEven.Assemble
import GPEven.Subdivide
import GPEven.ZoneBody

/-! # The two endpoints of each subdivided rod lie in one critical face

The open rod is disjoint from the graph. Starting from one point in a
critical triangle, preconnectedness prevents departure across its boundary.
Only after this step do we take closure to recover both endpoints.
-/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L]
  {u v : Ultra L} {x : L → Plane} {r : Trial L}

theorem covered_of_trace (hx : Spaced u univ x) (ht : trace r ⊆ KG u v univ x)
    (ho : ∀ i j, Adj r.E i j → ∀ p ∈ openSegment ℝ (r.z i) (r.z j),
      ¬ OnGraph u univ x p) :
    Covered u v x r := by
  intro i j hij
  let D := openSegment ℝ (r.z i) (r.z j)
  have hD : D.Nonempty := by
    rw [show D = _ from openSegment_eq_image_lineMap ℝ (r.z i) (r.z j)]
    exact (Set.nonempty_Ioo.mpr (by norm_num : (0:ℝ) < 1)).image _
  obtain ⟨p,hp⟩ := hD
  have ht' : p ∈ trace r :=
    plot_adj (V := r.V) (z := r.z) hij (openSegment_subset_segment _ _ _ hp)
  obtain ⟨A,B,C,hd,hk,hm⟩ := (ht ht').resolve_left (ho i j hij p hp)
  let T := triangle (x A) (x B) (x C)
  have hT : IsClosed T := triangle_closed _ _ _
  have hcov : D ⊆ T ∪ (interior T)ᶜ := fun _ _ =>
    or_iff_not_imp_left.mpr (fun hp => mt (@interior_subset _ _ T _) hp)
  have hs : D ⊆ T := by
    intro q hq
    by_contra hout
    obtain ⟨w,hw,hwT,hwN⟩ := isPreconnected_closed_iff.mp
      (show IsPreconnected D from (convex_openSegment _ _).isPreconnected)
      _ _ hT isOpen_interior.isClosed_compl hcov ⟨p,hp,hm⟩
      ⟨q,hq,fun hq' => hout (interior_subset hq')⟩
    exact ho i j hij w hw (hd.onGraph_of_boundary hx hwT hwN)
  have hseg : segment ℝ (r.z i) (r.z j) ⊆ T :=
    segment_subset_closure_openSegment.trans (closure_minimal hs hT)
  exact ⟨A,B,C,hd,hk,hseg (left_mem_segment _ _ _),hseg (right_mem_segment _ _ _)⟩

end GP.Even
