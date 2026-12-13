import GPEven.SurfaceGood
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
# Projection step for a trial with only the contacts prescribed in the face

The orthogonal projection fixes the marks. Equality in its length bound
forces a constant displacement on the connected graph, hence zero displacement.
-/

noncomputable section
namespace GP.Even
open GP135 Finset
open scoped RealInnerProductSpace

namespace FaceProjection

structure Retraction (K : Set Plane) (f : Plane → Plane) : Prop where
  range : ∀ p, f p ∈ K
  normal : ∀ p, ∀ q ∈ K, ⟪p-f p,q-f p⟫ ≤ 0

theorem exists_retraction {K : Set Plane} (hn : K.Nonempty) (hc : IsClosed K)
    (hv : Convex ℝ K) : ∃ f, Retraction K f := by
  choose f hf hm using exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv
  exact ⟨f,hf,fun p => (norm_eq_iInf_iff_real_inner_le_zero hv (hf p)).mp (hm p)⟩

variable {K : Set Plane} {f : Plane → Plane}

theorem Retraction.fixed (h : Retraction K f) {p : Plane} (hp : p ∈ K) : f p = p := by
  have he := h.normal p p hp
  rw [real_inner_self_eq_norm_sq] at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm he (sq_nonneg _))))).symm

theorem Retraction.estimate (h : Retraction K f) (p q : Plane) :
    dist (f p) (f q)^2 + ‖(p-f p)-(q-f q)‖^2 ≤ dist p q ^ 2 := by
  have h₁ := h.normal p (f q) (h.range q)
  have h₂ := h.normal q (f p) (h.range p)
  rw [← neg_sub (f p) (f q),inner_neg_right] at h₁
  have hs : p-q = ((p-f p)-(q-f q)) + (f p-f q) := by abel
  rw [dist_eq_norm,dist_eq_norm,hs,norm_add_sq_real,inner_sub_left]
  linarith only [h₁,h₂]

theorem Retraction.short (h : Retraction K f) (p q : Plane) :
    dist (f p) (f q) ≤ dist p q :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.estimate p q)) dist_nonneg

theorem Retraction.equal (h : Retraction K f) {p q : Plane} (he : dist (f p) (f q) = dist p q) :
    p-f p = q-f q := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have ht := h.estimate p q
  rw [he] at ht
  exact le_antisymm (by linarith only [ht]) (sq_nonneg _)

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {r : Trial L}

def projected (r : Trial L) (f : Plane → Plane) : Trial L := {r with z := f ∘ r.z}

theorem Retraction.valid (h : Retraction K f) (hr : r.Valid u)
    (hi : ∀ i ∈ r.K, r.z i ∈ K) : (projected r f).Valid u := by
  refine ⟨hr.ends,hr.link,hr.sub,hr.marked,hr.groups,hr.disj,hr.cover,hr.spaced,hr.pin,?_⟩
  intro i hm
  exact (h.fixed (hi i hm)).trans (hr.placed i hm)

omit [Fintype L] [DecidableEq L] in
theorem Retraction.total_le (h : Retraction K f) (r : Trial L) :
    (projected r f).T ≤ r.T := sum_le_sum fun _ _ => h.short _ _

theorem Retraction.fixed_all (h : Retraction K f) (hr : r.Valid u)
    (hi : ∀ i ∈ r.K, r.z i ∈ K) (he : r.T ≤ (projected r f).T) :
    ∀ i ∈ r.V, r.z i ∈ K := by
  have hstep (e) (hh : e ∈ r.E) :
      r.z e.1 - f (r.z e.1) = r.z e.2 - f (r.z e.2) := by
    apply h.equal
    apply le_antisymm (h.short ..)
    by_contra! hd
    exact not_lt_of_ge he (sum_lt_sum (fun _ _ => h.short _ _) ⟨e,hh,hd⟩)
  let c := fun i => r.z i - f (r.z i) = 0
  have ha : ∀ e ∈ r.E, c e.1 ↔ c e.2 :=
    fun e hh => by unfold c; rw [hstep e hh]
  obtain ⟨j,hj⟩ := hr.marked
  have hj' : c j := sub_eq_zero.mpr (h.fixed (hi j hj)).symm
  intro i hm
  have hw := sub_eq_zero.mp ((hr.link c ha j (hr.sub hj) i hm).mp hj')
  rw [hw]
  exact h.range _

end FaceProjection

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
variable {W : Finset L} {A B C : L} {r : Trial L}

theorem Drawn.trial_good_of_marks (h : Drawn u r.s r.x A B C)
    (g : Geom u v) (hw : W.card % 2 = 0) (hf : FaceLocalAll u v W A B C)
    (hr : r.Valid u) (hi : ∀ i ∈ r.K, r.z i ∈ triangle (r.x A) (r.x B) (r.x C)) :
    Good u v W r := by
  let K := triangle (r.x A) (r.x B) (r.x C)
  have hk : IsClosed K :=
    ((Set.finite_singleton (r.x C)).insert (r.x B) |>.insert (r.x A)).isClosed_convexHull
  have hc : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨i,him⟩ := hr.marked
  obtain ⟨f,hf'⟩ := FaceProjection.exists_retraction ⟨_,hi i him⟩ hk hc
  have hl : R u v W r ≤ (FaceProjection.projected r f).T :=
    h.trial_le (r:=FaceProjection.projected r f) g hw hf (hf'.valid hr hi)
      (fun _ _ => hf'.range _)
  refine ⟨hl.trans (hf'.total_le r),?_⟩
  intro he
  have hv := hf'.fixed_all hr hi (he.ge.trans hl)
  have hs : trace r ⊆ K := trace_sub.mpr ⟨hv,
    fun e hm => hc.segment_subset (hv _ (hr.ends e hm).1) (hv _ (hr.ends e hm).2)⟩
  exact (h.trial_good g hw hf hr hs).eq he

end GP.Even
