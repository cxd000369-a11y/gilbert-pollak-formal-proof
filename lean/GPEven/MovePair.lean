import GPEven.MoveSaturated
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A disconnected maximizer would consist of two separated single edges

Each proper component carries at least one sliding leaf. There are at most
two. If two components are present, the free slide is available in the
rank test for *each* one, so both components are saturated.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology Wind
open scoped RealInnerProductSpace

variable {L : Type} [DecidableEq L] {s A B : Finset L} {E : Finset (L × L)}
  {x : L → Plane} {u v : Ultra L} {r : Trial L} {W : Finset L} {Z : Set Plane} {F : Finset ℕ}

namespace Component

theorem two_point (ha : Component s E A) (he : TightSet u s x E) (hc : A.card = 2) :
    ∃ e ∈ E, A = {e.1,e.2} := by
  obtain ⟨i,hi⟩ := ha.nonempty
  obtain ⟨e,he',_⟩ := ha.link.noIsolates hc.ge i hi
  obtain ⟨ha',hb'⟩ := (ha.tightSet he).1 e he'
  have hmem := (mem_filter.mp he').1
  have hne := (he.2.1 _ hmem).1
  have hsub : ({e.1,e.2} : Finset L) ⊆ A := insert_subset ha' (singleton_subset_iff.mpr hb')
  exact ⟨e,hmem,(eq_of_subset_of_card_le hsub (by simp [hc,hne])).symm⟩

theorem segments_apart (ha : Component s E A) (he : TightSet u s x E) (hx : Spaced u s x)
    {e d : L × L} (hea : e ∈ E) (hdb : d ∈ E) (he' : e.1 ∈ A) (hd' : d.1 ∉ A) :
    Disjoint (segment ℝ (x e.1) (x e.2)) (segment ℝ (x d.1) (x d.2)) := by
  have hsp : Spaced u A x := fun _ h _ h' => hx _ (ha.sub h) _ (ha.sub h')
  have G := (ha.tightSet he).drawing hsp
  rw [segment_eq_image_lineMap,segment_eq_image_lineMap]
  apply Set.disjoint_left.mpr
  rintro z ⟨t,ht,heq⟩ ⟨u,hu,rfl⟩
  exact ha.foreign_segment (he.drawing hx) hdb hd' hu
    (joins_drawing G (e := e) (mem_filter.mpr ⟨hea,he'⟩) ⟨t,ht,heq⟩)

private theorem compact_segment (a b : Plane) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem separate (ha : Component s E A) (hb : Component s E B) (hab : A ≠ B)
    (he : TightSet u s x E) (hx : Spaced u s x) (hca : A.card = 2) (hcb : B.card = 2) :
    ∃ (n : Plane) (w : ℝ), (∀ i ∈ A, ⟪n,x i⟫ < w) ∧ ∀ i ∈ B, w < ⟪n,x i⟫ := by
  obtain ⟨e,hea,he'⟩ := ha.two_point he hca
  obtain ⟨d,hdb,hd'⟩ := hb.two_point he hcb
  have hma : e.1 ∈ A := by simp [he']
  have hmb : d.1 ∈ B := by simp [hd']
  have hdn : d.1 ∉ A := disjoint_left.mp (hb.split ha hab.symm) hmb
  have hdis := ha.segments_apart he hx hea hdb hma hdn
  obtain ⟨f,a,b,hfa,hab',hfb⟩ := geometric_hahn_banach_compact_closed
    (convex_segment _ _) (compact_segment _ _) (convex_segment _ _)
      (compact_segment _ _).isClosed hdis
  refine ⟨(InnerProductSpace.toDual ℝ Plane).symm f,a,?_,?_⟩
  · intro i hi
    rw [InnerProductSpace.toDual_symm_apply]
    apply hfa
    rw [he',mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact left_mem_segment _ _ _
    exact right_mem_segment _ _ _
  intro i hi
  rw [InnerProductSpace.toDual_symm_apply]
  apply hab'.trans
  apply hfb
  rw [hd',mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact left_mem_segment _ _ _
  exact right_mem_segment _ _ _

end Component

theorem MotionData.pair [Fintype L] (h : MotionData u v W r Z F)
    (he : TightSet u r.s r.x E) (hd : Set.InjOn r.z r.K)
    (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) (hn : ¬ Linked r.s E) :
    ∃ A B, Component r.s E A ∧ Component r.s E B ∧ A ≠ B ∧ A ∪ B = r.s ∧
      A.card = 2 ∧ B.card = 2 := by
  have prop (A : Finset L) (ha : Component r.s E A) : A ≠ r.s := by
    intro h'
    subst A
    have hh := ha.link
    rw [Component.all_block he.1] at hh
    exact hn hh
  obtain ⟨k,hk⟩ := h.best.marked
  obtain ⟨A,ha,_⟩ := Component.exists_of_mem he.1 (h.best.pin k hk).1
  obtain ⟨j,hj,hj'⟩ := not_subset.mp
    (show ¬ r.s ⊆ A from fun h' => prop _ ha (Subset.antisymm ha.sub h'))
  obtain ⟨B,hb,hjb⟩ := Component.exists_of_mem he.1 hj
  have hab : A ≠ B := fun e => hj' (e.symm ▸ hjb)
  have has (C : Finset L) (hh : Component r.s E C) := hh.has_carrier he h hd hc (prop C hh)
  have hca := card_pos.mpr (has _ ha)
  have hcb := card_pos.mpr (has _ hb)
  have hsum := Component.count r ha hb hab
  have hbound := h.slider_count
  have hf := h.free.lost
  have hcover : carriers r A ∪ carriers r B = r.sliders := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    change r.sliders.card ≤ (carriers r A ∪ carriers r B).card
    rw [card_union_of_disjoint (Component.apart r ha hb hab)]
    omega
  have hs : A ∪ B = r.s := by
    apply Subset.antisymm (union_subset ha.sub hb.sub)
    intro i hi
    obtain ⟨C,hC,hi'⟩ := Component.exists_of_mem he.1 hi
    obtain ⟨t,ht⟩ := has _ hC
    have ht' : t ∈ carriers r A ∪ carriers r B := by rw [hcover]; exact (mem_filter.mp ht).1
    apply mem_union.mpr
    rcases mem_union.mp ht' with h'|h'
    · left
      have e : C = A := by_contra fun e =>
        disjoint_left.mp (Component.apart r hC ha e) ht h'
      rwa [← e]
    right
    have e : C = B := by_contra fun e =>
      disjoint_left.mp (Component.apart r hC hb e) ht h'
    rwa [← e]
  have hra := ha.lower he h
  have hrb := hb.lower he h
  exact ⟨A,B,ha,hb,hab,hs,(ha.small_saturated he h hd hc (prop _ ha) (by omega) (by omega)).1,
    (hb.small_saturated he h hd hc (prop _ hb) (by omega) (by omega)).1⟩

end GP.Even
