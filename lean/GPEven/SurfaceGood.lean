import GPEven.SurfaceTrial
import GPEven.PreCut

/-! # Excluding failed comparisons in a prescribed closed triangle -/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
variable {W : Finset L} {A B C : L} {r : Trial L}

theorem trial_zero_onGraph (hr : r.Valid u) (ht : r.T ≤ 0) {p : Plane} (hp : p ∈ trace r) :
    OnGraph u r.s r.x p := by
  obtain ⟨i,hi⟩ := hr.marked
  have he (j) (hj : j ∈ r.V) : r.z j = (r.P i).pt r.x := by
    have hh := hr.link.dist_le_total hr.ends r.z hj (hr.sub hi)
    exact (dist_eq_zero.mp (le_antisymm (hh.trans ht) dist_nonneg)).trans (hr.placed i hi)
  refine ⟨r.P i,hr.pin i hi,?_⟩
  rcases mem_trace.mp hp with ⟨j,hj,rfl⟩|⟨e,hj,hp⟩
  · exact (he j hj).symm
  · rw [he _ (hr.ends e hj).1,he _ (hr.ends e hj).2,segment_same] at hp
    exact (Set.mem_singleton_iff.mp hp).symm

theorem Drawn.trial_good (h : Drawn u r.s r.x A B C) (g : Geom u v) (hw : W.card % 2 = 0)
    (hf : FaceLocalAll u v W A B C) (hr : r.Valid u)
    (hi : trace r ⊆ triangle (r.x A) (r.x B) (r.x C)) :
    Good u v W r := by
  have hv := (trace_sub.mp hi).1
  refine ⟨h.trial_le g hw hf hr hv,?_⟩
  intro he p hp
  rcases le_or_gt r.T 0 with ht|ht
  · exact Or.inl (trial_zero_onGraph hr ht hp)
  · exact Or.inr ⟨A,B,C,h,h.trial_critical g hw hf hr hv he ht,hi hp⟩

theorem Drawn.not_bad (h : Drawn u r.s r.x A B C) (g : Geom u v) (hw : W.card % 2 = 0)
    (hf : FaceLocalAll u v W A B C) (hr : r.Valid u)
    (hi : trace r ⊆ triangle (r.x A) (r.x B) (r.x C)) :
    ¬ Bad u v W r := good_iff.mp (h.trial_good g hw hf hr hi)

end GP.Even
