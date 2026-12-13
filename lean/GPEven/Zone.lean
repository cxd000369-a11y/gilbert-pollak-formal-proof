import GPEven.ZonePin

/-! The closed zero-defect comparison region is stable under every compatible
parallel motion with fixed supports. -/

noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {r : Trial L} {W : Finset L}
    {σ : ℕ → ℝ} {z : ℕ → Plane}

theorem zone_rod (h : Top u v W r) (hm : MildFull r) (ht : GTree r.V r.E)
    (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) (hz : defect u v W r = 0)
    (hs : r.SlideRate σ) (hf : r.Fit 0 σ z) (hp : Parallel r.z z r.E)
    {a b c : L} (hd : Drawn u r.s r.x a b c) (hk : Critical u v a b c)
    (e : ℕ × ℕ) (he : e ∈ r.E) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ segment ℝ (move r.z z t e.1) (move r.z z t e.2),
      p ∉ interior (triangle (r.x a) (r.x b) (r.x c)) := by
  let T := triangle (r.x a) (r.x b) (r.x c)
  have cv : Convex ℝ T := convex_convexHull _ _
  have ha : ∀ p ∈ segment ℝ (r.z e.1) (r.z e.2), p ∉ interior T :=
    fun _ hseg => (trace_sub.mp (trace_zone h hm ht hc hz)).2 e he hseg a b c hd hk
  have hv : ∀ i ∈ r.V, r.z i ∈ T → i ∈ r.K := by
    intro i hi hit
    by_contra hn
    exact body_avoids_critical h hm ht hc hz hd hk _ (r.inner_in_body i
      (mem_sdiff.mpr ⟨hi,hn⟩)) hit
  by_cases h1 : r.z e.1 ∈ T
  · exact zone_contact cv (hm.pos e he) (hp e he) ha
      (zone_leaf h hd (hv e.1 (h.ends e he).1 h1) hs hf h1)
  by_cases h2 : r.z e.2 ∈ T
  · have hp' : cross (r.z e.2 - r.z e.1) (z e.2 - z e.1) = 0 := by
      rw [← neg_sub (r.z e.1),← neg_sub (z e.1),← neg_one_smul ℝ (r.z e.1-r.z e.2),
        ← neg_one_smul ℝ (z e.1-z e.2),
        smul_cross,cross_smul,hp e he,mul_zero,mul_zero]
    rw [segment_symm] at ha
    have hm' := zone_contact cv (hm.pos e he).symm hp' ha
      (zone_leaf h hd (hv e.2 (h.ends e he).2 h2) hs hf h2)
    exact hm'.mono fun t h' => by rw [segment_symm]; exact h'
  apply zone_miss (triangle_closed _ _ _)
  intro p hseg
  rw [segment_eq_image_lineMap] at hseg
  obtain ⟨s,hsm,rfl⟩ := hseg
  rcases hsm.1.eq_or_lt with h0|h0
  · rw [← h0,AffineMap.lineMap_apply_zero]
    exact h1
  rcases hsm.2.eq_or_lt with h0'|h0'
  · rw [h0',AffineMap.lineMap_apply_one]
    exact h2
  exact body_avoids_critical h hm ht hc hz hd hk _
    (Trial.open_in_body (r := r) (.inl he) ⟨h0,h0'⟩)

theorem stable_zone (h : Top u v W r) (hm : MildFull r) (ht : GTree r.V r.E)
    (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) (hz : defect u v W r = 0) :
    StableZone r (zone u v r.s r.x) := by
  intro σ z hs hf hp
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b c, Drawn u r.s r.x a b c → Critical u v a b c →
      ∀ e ∈ r.E, ∀ p ∈ segment ℝ (move r.z z t e.1) (move r.z z t e.2),
        p ∉ interior (triangle (r.x a) (r.x b) (r.x c)) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    apply eventually_all.mpr
    intro c
    by_cases hd : Drawn u r.s r.x a b c
    · by_cases hk : Critical u v a b c
      · have he := (eventually_all_finset r.E).mpr (zone_rod h hm ht hc hz hs hf hp hd hk)
        exact he.mono fun t h' _ _ => h'
      exact Eventually.of_forall fun _ _ hk' => (hk hk').elim
    exact Eventually.of_forall fun _ hd' => (hd hd').elim
  filter_upwards [hall] with t hall
  have he : ∀ e ∈ r.E, segment ℝ (move r.z z t e.1) (move r.z z t e.2) ⊆ zone u v r.s r.x :=
    fun e he _ hp a b c hd hk => hall a b c hd hk e he _ hp
  refine trace_sub.mpr ⟨?_,he⟩
  intro i hi
  have hv : 2 ≤ r.V.card := hm.two_le.trans (card_le_card h.sub)
  obtain ⟨j,hj⟩ := card_pos.mp (ht.degree_pos hv hi)
  rcases mem_neighbors.mp hj with h'|h'
  · exact he (i,j) h' (left_mem_segment _ _ _)
  exact he (j,i) h' (right_mem_segment _ _ _)

omit [Fintype L] [DecidableEq L] in
theorem zone_KG {s : Finset L} {x : L → Plane} {p : Plane} (hs : Spaced u s x)
    (hp : p ∈ zone u v s x) : p ∈ KG u v s x ↔ OnGraph u s x p := by
  refine ⟨?_,fun h => Or.inl h⟩
  rintro (h|⟨a,b,c,hd,hk,ht⟩)
  · exact h
  exact hd.onGraph_of_boundary hs ht (hp a b c hd hk)

omit [Fintype L] [DecidableEq L] in
theorem graph_zone {s : Finset L} {x : L → Plane} {p : Plane} (hs : Spaced u s x)
    (hp : OnGraph u s x p) : p ∈ zone u v s x :=
  fun _ _ _ hd _ hin => hd.not_onGraph hs hin hp

end GP.Even
