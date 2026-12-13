import GP.FacesLocal

/-!
At a vertex each adjoining label occurs on at least two incident sides.
Removing a single ray from a small ball leaves a set star-shaped about
a point on the opposite ray. If only that edge carried the label, the
label would have to occur on both its sides. This argument also covers
a vertex of degree one and avoids any assumption that facial walks do
not repeat vertices.
-/

noncomputable section
namespace GP.Wind
open GP135 Finset Filter Topology
open scoped Classical

def Ray (a b w : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ AffineMap.lineMap a b t = w

variable {a b : Plane} {c : ℝ}

theorem joins_rev {z : Plane} (h : Joins a b z) : Joins b a z := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨1-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,by
    simp only [AffineMap.lineMap_apply_module,sub_sub_cancel,add_comm]⟩

theorem ray_near (hab : X c a ≠ X c b) :
    ∀ᶠ w in 𝓝 a, Ray a b w → Joins a b w := by
  have ha : par c a b a < 1 := by simp [par]
  filter_upwards [(par_cont c a b).continuousAt.eventually_lt continuousAt_const ha] with w hw
  rintro ⟨t,ht,rfl⟩
  rw [par_line hab t] at hw
  exact ⟨t,⟨ht,hw.le⟩,rfl⟩

theorem ray_star (h : a ≠ b) {u : ℝ} (hu : u < 0)
    {z : Plane} (hz : ¬ Ray a b z)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ¬ Ray a b (AffineMap.lineMap (AffineMap.lineMap a b u) z t) := by
  rintro ⟨r,hr,he⟩
  rcases ht.1.eq_or_lt with ht'|ht'
  · rw [← ht',AffineMap.lineMap_apply_zero] at he
    exact (not_lt.mpr hr) ((AffineMap.lineMap_injective ℝ h he).trans_lt hu)
  let w := (r - (1-t)*u) / t
  have hw : 0 ≤ w :=
    div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ht.2) hu.le).trans hr)) ht'.le
  have hd : AffineMap.lineMap (AffineMap.lineMap a b u) (AffineMap.lineMap a b w) t =
      AffineMap.lineMap (AffineMap.lineMap a b u) z t := by
    rw [← AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,← he]
    congr 1
    unfold w
    rw [mul_div_cancel₀ _ ht'.ne']
    ring
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module
    (AffineMap.lineMap a b u) z] at hd
  exact hz ⟨w,hw,smul_right_injective Plane ht'.ne' (add_left_cancel hd)⟩

theorem slit_constant {T : Type} {g : Plane → T} {r : ℝ}
    (h : a ≠ b) (hr : 0 < r)
    (hl : ∀ z ∈ Metric.ball a r, ¬ Ray a b z → ∀ᶠ w in 𝓝 z, g w = g z)
    {p q : Plane} (hp : p ∈ Metric.ball a r) (hq : q ∈ Metric.ball a r)
    (hp' : ¬ Ray a b p) (hq' : ¬ Ray a b q) : g p = g q := by
  have hz : Tendsto (AffineMap.lineMap a b) (𝓝[<] (0 : ℝ)) (𝓝 a) := by
    simpa only [AffineMap.lineMap_apply_zero] using
      (AffineMap.lineMap_continuous (p := a) (v := b)).continuousWithinAt
        (x := (0 : ℝ)) (s := Set.Iio 0) |>.tendsto
  have hu : ∀ᶠ u : ℝ in 𝓝[<] 0, u < 0 := self_mem_nhdsWithin
  obtain ⟨u,hu,hb⟩ := (hu.and (hz.eventually
    (show ∀ᶠ w in 𝓝 a, w ∈ Metric.ball a r from Metric.ball_mem_nhds a hr))).exists
  have key (z : Plane) (hmem : z ∈ Metric.ball a r) (hn : ¬ Ray a b z) :
      g (AffineMap.lineMap a b u) = g z :=
    segment_constant g _ _ fun _ ht =>
      hl _ ((convex_ball a r).lineMap_mem hb hmem ht) (ray_star h hu hn ht)
  exact (key p hp hp').symm.trans (key q hq hq')

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}

def Touch (i : L) (e : ↥E) : Prop := e.val.1 = i ∨ e.val.2 = i

theorem vertex_joins (G : Drawing s E x) {i : L} (hi : i ∈ s)
    {e : ↥E} (hp : Joins (x e.val.1) (x e.val.2) (x i)) : Touch i e := by
  obtain ⟨u,⟨hu,hu'⟩,h⟩ := hp
  rcases hu.eq_or_lt with hl|hl
  · exact .inl (G.inj (G.ends _ e.property).1 hi (by simpa [← hl] using h))
  rcases hu'.eq_or_lt with hr|hr
  · exact .inr (G.inj (G.ends _ e.property).2.1 hi (by simpa [hr] using h))
  exact False.elim (G.clear _ e.property i hi _ ⟨hl,hr⟩ h)

theorem near_vertex (G : Drawing s E x) {i : L} (hi : i ∈ s) :
    ∀ᶠ w in 𝓝 (x i), w ≠ x i → OnDrawing s E x w →
      ∃ e : ↥E, Touch i e ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, Chart.point x e t = w := by
  filter_upwards [near_drawing s E x (x i)] with w hw
  rintro hn (⟨j,hj,hj'⟩|⟨d,hd,t,ht,he⟩)
  · exact False.elim (hn (hj'.symm.trans (hw.1 j hj hj')))
  let e : ↥E := ⟨d,hd⟩
  exact ⟨e,vertex_joins G hi (hw.2 d hd ⟨t,⟨ht.1.le,ht.2.le⟩,he⟩),t,ht,he⟩

theorem near_outside (G : Drawing s E x) {z : Plane} (hz : ¬ OnDrawing s E x z) :
    ∀ᶠ w in 𝓝 z, ¬ OnDrawing s E x w := by
  filter_upwards [near_drawing s E x z] with w hw
  rintro (⟨j,hj,hj'⟩|⟨d,hd,t,ht,he⟩)
  · exact hz (.inl ⟨j,hj,hw.1 j hj hj'⟩)
  exact hz (joins_drawing G hd (hw.2 d hd ⟨t,⟨ht.1.le,ht.2.le⟩,he⟩))


namespace Chart
variable (D : Chart s E x)
variable {i : L} {A : Tag s E}

theorem near_not_face {e : ↥E} (h : ∀ b, D.side (e,b) ≠ A)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ w in 𝓝 (point x e t), w ∉ D.carrier A := by
  filter_upwards [D.near_sides e ht] with w hw
  rintro ⟨hw',ha⟩
  rcases hw hw' with hu|hl
  · exact h true (hu.symm.trans ha)
  · exact h false (hl.symm.trans ha)

theorem face_locally_constant {z : Plane} (hz : ¬ OnDrawing s E x z)
    (A : Tag s E) :
    ∀ᶠ w in 𝓝 z, (w ∈ D.carrier A) = (z ∈ D.carrier A) := by
  filter_upwards [near_outside D.G hz,D.tag_const hz] with w hw he
  simp [carrier,hz,hw,he]

/-- If no other edge at the vertex carries this label, the two sides
of this one have to carry it. -/
theorem both_sides (hi : i ∈ s) (hcl : x i ∈ closure (D.carrier A))
    (e : ↥E) (he : Touch i e)
    (hn : ∀ d : ↥E, Touch i d → d ≠ e → ∀ b, D.side (d,b) ≠ A) :
    ∀ b, D.side (e,b) = A := by
  obtain ⟨v,hv,heq⟩ : ∃ v, X D.c (x i) ≠ X D.c v ∧
      ∀ z, Joins (x i) v z ↔ Joins (x e.val.1) (x e.val.2) z := by
    rcases he with rfl|rfl
    · exact ⟨_,D.gen _ e.property,fun _ => Iff.rfl⟩
    · exact ⟨_,(D.gen _ e.property).symm,fun _ => ⟨joins_rev,joins_rev⟩⟩
  have hne : x i ≠ v := fun h => hv (congrArg _ h)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    ((ray_near hv).and (near_vertex D.G hi))
  have hc (z : Plane) (hz : z ∈ Metric.ball (x i) r) (hz' : ¬ Ray (x i) v z) :
      ∀ᶠ w in 𝓝 z, (w ∈ D.carrier A) = (z ∈ D.carrier A) := by
    by_cases hon : OnDrawing s E x z
    · have hneq : z ≠ x i := by
        intro h
        exact hz' ⟨0,le_rfl,by simpa using h.symm⟩
      obtain ⟨d,hd,t,ht,ht'⟩ := (hball hz).2 hneq hon
      have hde : d ≠ e := by
        rintro rfl
        obtain ⟨u,hu,hu'⟩ := (heq z).mpr ⟨t,⟨ht.1.le,ht.2.le⟩,ht'⟩
        exact hz' ⟨u,hu.1,hu'⟩
      have hzA : z ∉ D.carrier A := fun h => h.1 hon
      have hlocal := D.near_not_face (hn d hd hde) ht
      rw [ht'] at hlocal
      exact hlocal.mono fun _ hw => propext ⟨fun h => (hw h).elim,fun h => (hzA h).elim⟩
    exact D.face_locally_constant hon A
  have hlim {B : Tag s E} (hB : x i ∈ closure (D.carrier B)) :
      ∃ p ∈ Metric.ball (x i) r, ¬ Ray (x i) v p ∧ p ∈ D.carrier B := by
    obtain ⟨p,hp,hp'⟩ := mem_closure_iff_nhds.mp hB _ (Metric.ball_mem_nhds _ hr)
    exact ⟨p,hp,fun h => hp'.1 (joins_drawing D.G e.property ((heq p).mp
      ((hball hp).1 h))),hp'⟩
  obtain ⟨p,hp,hp',hpA⟩ := hlim hcl
  intro b
  obtain ⟨q,hq,hq',hqB⟩ := hlim (D.carrier_end e b he)
  have hqa : q ∈ D.carrier A :=
    (slit_constant (g := fun w => w ∈ D.carrier A) hne hr hc hp hq hp' hq').mp hpA
  exact hqB.2.symm.trans hqa.2

abbrev Hit (A : Tag s E) (i : L) (p : ↥E × Bool) : Prop :=
  D.side p = A ∧ Touch i p.1

theorem two_at (hi : i ∈ s) (hne : ∃ e : ↥E, Touch i e) (hcl : x i ∈ closure (D.carrier A)) :
    ∃ p q : ↥E × Bool, p ≠ q ∧ D.Hit A i p ∧ D.Hit A i q := by
  obtain ⟨e,he,he'⟩ : ∃ e : ↥E, Touch i e ∧ ∃ b, D.side (e,b) = A := by
    by_contra! h
    obtain ⟨e,he⟩ := hne
    exact h e he true (D.both_sides hi hcl e he (fun d hd _ => h d hd) true)
  by_cases h : ∃ d : ↥E, Touch i d ∧ d ≠ e ∧ ∃ b, D.side (d,b) = A
  · obtain ⟨d,hd,hde,b,hb⟩ := h
    obtain ⟨k,hk⟩ := he'
    exact ⟨(d,b),(e,k),fun heq => hde (congrArg Prod.fst heq),⟨hb,hd⟩,⟨hk,he⟩⟩
  have hu := D.both_sides hi hcl e he (fun d hd hde b hb => h ⟨d,hd,hde,b,hb⟩)
  exact ⟨(e,true),(e,false),by simp,⟨hu true,he⟩,⟨hu false,he⟩⟩

end Chart
end GP.Wind
