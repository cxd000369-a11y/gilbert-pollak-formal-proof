import GPEven.EdgeStrict
import GPEven.LastHit
import GPEven.SingleRod
import GPEven.ZeroWitness
import GPEven.SurfaceGood
import GPEven.Hull

/-! End of §4. We only use the length and slide extrema for the original
fixed drawing. At equality the closed set excludes the interiors of all
critical faces. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST Filter Topology

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {W : Finset L} {r : Trial L} {Z : Set Plane}

theorem Selected.one_rod (h : Selected u v W r) (hk : r.k = 2) (g : Geom u v)
    (hs : EdgeStrict u v) (hl : LocalEstimates u v) :
    ∀ p ∈ r.body, ¬OnGraph u r.s r.x p := by
  rcases h.single_rod hk g hs with ⟨a,b,c,hd,he⟩|hc
  · exfalso
    have hmem (i) (hi : i ∈ r.s) : r.x i ∈ triangle (r.x a) (r.x b) (r.x c) := by
      apply subset_convexHull ℝ _
      rw [he,mem_insert,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simp
    have hv (i) (hi : i ∈ r.V) : r.z i ∈ triangle (r.x a) (r.x b) (r.x c) := by
      have hm := Single.all_marked h hk hi
      have hp := h.pin _ hm
      rw [h.placed _ hm]
      apply (convex_convexHull ℝ _).segment_subset (hmem _ hp.1) (hmem _ hp.2.1)
      rw [segment_eq_image_lineMap]
      exact ⟨_,hp.2.2.2,rfl⟩
    apply hd.not_bad g h.parity (hl h.parity hd.toFace) h.toValid _ h.bad
    exact trace_sub.mpr ⟨hv,fun e he => (convex_convexHull ℝ _).segment_subset
      (hv _ (h.ends _ he).1) (hv _ (h.ends _ he).2)⟩
  exact hc

theorem Best.clear_body (h : Best u v W r Z) (hr : Selected u v W r)
    (g : Geom u v) (hs : EdgeStrict u v) (hl : LocalEstimates u v)
    (hz : defect u v W r = 0 → Z ⊆ zone u v r.s r.x) :
    ∀ p ∈ r.body, ¬OnGraph u r.s r.x p := by
  rcases hr.two_le.eq_or_lt with hk|hk
  · exact hr.one_rod hk.symm g hs hl
  apply hr.avoid_of_clear g
  intro i hi j ha t ht hon
  obtain ⟨P,hp,he⟩ := hon
  have hq : P.pt r.x ∈ segment ℝ (r.z i) (r.z j) := by
    rw [segment_eq_image_lineMap]
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,he.symm⟩
  have hn : P.pt r.x ≠ r.z i := by
    rw [he,← dist_pos,dist_lineMap_left,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_pos ht.1 (dist_pos.mpr (hr.full.pos_adj (mem_neighbors.mpr ha)))
  obtain ⟨hw,hd,hlt,hKG,hsub⟩ := hr.last_step g hi (hr.next_inner hk hi ha) ha hp hq hn
  rcases hr.bad.nonneg.eq_or_lt with h0|h0
  · have ha' := hr.atBound h0.symm hr.toValid rfl rfl rfl hr.parity rfl
    have hh : segment ℝ (r.z i) (P.pt r.x) ⊆ trace r :=
      ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hq).trans (plot_adj ha)
    exact ha'.witness g hs hn.symm hh (h.inside.trans (hz h0.symm)) hKG
  exact not_le.mpr hlt ((h.optT _ hw.toValid rfl rfl rfl (hsub.trans h.inside)
    W h.parity hd).1 h0)

theorem Best.impossible (h : Best u v W r Z) (hr : Selected u v W r)
    (g : Geom u v) (hs : EdgeStrict u v) (hl : LocalEstimates u v)
    (hz : defect u v W r = 0 → Z = zone u v r.s r.x)
    (hp : 0 < defect u v W r → Z = Set.univ) : False := by
  have hc := h.clear_body hr g hs hl (fun he => (hz he).le)
  have hstab : StableZone r Z := by
    rcases hr.bad.nonneg.eq_or_lt with h0|h0
    · rw [hz h0.symm]
      exact stable_zone h.toTop hr.full hr.tree hc h0.symm
    rw [hp h0]
    exact fun _ _ _ _ _ => Eventually.of_forall (fun _ => Set.subset_univ _)
  obtain ⟨_,_,_,hd,_,hi,_⟩ := h.drawn hr.trim hr.full hr.balance hr.tree hstab
    (hr.marks_inj g) hc hr.larger
  exact hd.not_bad g h.parity (hl h.parity hd.toFace) h.toValid hi h.bad

theorem Selected.impossible (h : Selected u v W r) (g : Geom u v) (hs : EdgeStrict u v)
    (hl : LocalEstimates u v) : False := by
  rcases h.bad.nonneg.eq_or_lt with h0|h0
  · obtain ⟨w,hw,hz,hc⟩ : ∃ w, Selected u v W w ∧ defect u v W w = 0 ∧
        ∀ p ∈ w.body, ¬ OnGraph u w.s w.x p := by
      rcases h.two_le.eq_or_lt with hk|hk
      · exact ⟨r,h,h0.symm,h.one_rod hk.symm g hs hl⟩
      obtain ⟨w,hw,_,_,_,hd,hc⟩ := h.last_hits hk g
      exact ⟨w,hw,hd.trans h0.symm,hc⟩
    have hi := trace_zone hw.toTop hw.full hw.tree hc hz
    obtain ⟨_,a,hb,ha,hS,hx,he⟩ := hw.second g hs (zone_closed _ _ _ _) hi (fun _ => le_rfl)
    exact hb.impossible ha g hs hl (fun _ => by rw [hS,hx]) fun hp =>
      False.elim (hp.ne' (he.trans hz))
  obtain ⟨_,a,hb,ha,_,_,he⟩ := h.second g hs isClosed_univ (Set.subset_univ _)
    (fun he => False.elim (h0.ne' he))
  exact hb.impossible ha g hs hl (fun e => False.elim (h0.ne' (he.symm.trans e)))
    (fun _ => rfl)

/-- The comparison for arbitrary connected indexed trials. No assumption
on parity of n or cardinality of the placed support. -/
theorem LocalEstimates.good (hl : LocalEstimates u v) (g : Geom u v)
    (hn : 4 ≤ Fintype.card L) (hw : W.card % 2 = 0) (hr : r.Valid u) :
    Good u v W r := by
  apply good_iff.mpr
  intro hb
  obtain ⟨_,_,ht⟩ := exists_top hr hw hb
  obtain ⟨_,hs,_⟩ := ht.select g
  exact hs.impossible g (hl.edgeStrict g (by omega)) hl

theorem LocalEstimates.finite (hl : LocalEstimates u v) (g : Geom u v)
    (hn : 4 ≤ Fintype.card L) (hw : W.card % 2 = 0) (hr : r.Valid u)
    (he : R u v W r = r.T) :
    (trace r ∩ {p | OnGraph u r.s r.x p}).Finite := by
  have ha : AtBound u v W r := ⟨hr,hw,he,fun _ h _ _ _ => (hl.good g hn hw h).bound⟩
  exact ha.finite g (hl.edgeStrict g (by omega))

end GP.Even
