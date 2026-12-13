import GP.HullSide

/-!
# The hull boundary is covered by actual edges

An exposed section of the finite convex hull is controlled by lexicographic
maximization of two real coordinates. In particular, every non-vertex point
of the frontier lies strictly between consecutive labels of a supporting line.
-/
noncomputable section
namespace GP.Hull
open GP135 Finset Module Filter Topology

variable {L : Type} {s : Finset L} {x : L → Plane} {E : Finset (L × L)}
  {C : Set Plane} {z : Plane} {f g : Form}

def region (s : Finset L) (x : L → Plane) : Set Plane := convexHull ℝ (x '' (s : Set L))

theorem convex_region (s : Finset L) (x : L → Plane) : Convex ℝ (region s x) :=
  convex_convexHull _ _

theorem closed_region (s : Finset L) (x : L → Plane) : IsClosed (region s x) :=
  (s.finite_toSet.image x).isClosed_convexHull

theorem mem_region {i : L} (hi : i ∈ s) : x i ∈ region s x :=
  subset_convexHull _ _ (Set.mem_image_of_mem x hi)

theorem InsideAll.interior_nonempty (hz : InsideAll s x z) : (interior (region s x)).Nonempty :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hz.affine

theorem support_of_not_interior (hn : (interior (region s x)).Nonempty)
    (hz : z ∉ interior (region s x)) :
    ∃ f : Form, f ≠ 0 ∧ ∀ i ∈ s, f (x i) ≤ f z := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (convex_region s x).interior isOpen_interior hz
  have hf' : f.toLinearMap ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := hn
    have hlt : f.toLinearMap v < f.toLinearMap z := hf v hv
    rw [he] at hlt
    exact lt_irrefl 0 hlt
  have hc : closure (interior (region s x)) ⊆ {v | f v ≤ f z} :=
    closure_minimal (fun v hv => (hf v hv).le) (isClosed_le f.continuous continuous_const)
  rw [(convex_region s x).closure_interior_eq_closure_of_nonempty_interior hn,
    (closed_region s x).closure_eq] at hc
  exact ⟨f.toLinearMap,hf',fun i hi => hc (mem_region hi)⟩

theorem InsideAll.mem_interior (hz : InsideAll s x z) : z ∈ interior (region s x) := by
  by_contra hn
  obtain ⟨l,hl,hu⟩ := support_of_not_interior hz.interior_nonempty hn
  obtain ⟨i,hi,hi'⟩ := hz l hl
  exact not_le_of_gt hi' (hu i hi)

/-- Every supporting label is visible from the exterior, including labels
strictly between the extreme vertices of a flat side. -/
theorem wall_visible {i : L} (hi : i ∈ wall s x) :
    x i ∈ closure (StrictOutside s x \ region s x) := by
  obtain ⟨_,l,hl,hm⟩ := mem_wall.mp hi
  obtain ⟨v,hv⟩ := LinearMap.range_eq_top.mp (Dual.range_eq_top_of_ne_zero hl) 1
  let a : ℝ → Plane := fun t => x i + t • v
  have hc : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (x i)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [a] using hc.tendsto 0
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hlt : l (x i) < l (a t) := by
    dsimp [a]
    rw [map_add,map_smul,smul_eq_mul,hv,mul_one]
    exact lt_add_of_pos_right _ ht
  refine ⟨⟨l,fun j hj => (hm j hj).trans_lt hlt⟩,?_⟩
  have hs : region s x ⊆ l ⁻¹' Set.Iic (l (x i)) := by
    apply convexHull_min _ ((convex_Iic _).linear_preimage l)
    rintro _ ⟨j,hj,rfl⟩
    exact hm j hj
  exact fun h => not_le_of_gt hlt (hs h)

/-- The strict lexicographic lower section of (f z, g z) is convex. -/
theorem lex_convex (f g : Form) (z : Plane) :
    Convex ℝ {v | f v ≤ f z ∧ (f v = f z → g v < g z)} := by
  intro a ha b hb p q hp hq he
  rcases hp.eq_or_lt with hp|hp
  · rw [← hp, zero_add] at he
    simpa [← hp,he] using hb
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq,add_zero] at he
    simpa [← hq,he] using ha
  simp only [Set.mem_setOf_eq,map_add,map_smul,smul_eq_mul]
  have hep : p = 1-q := by linarith only [he]
  rw [hep]
  have hq' : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq,by linarith only [he,hp]⟩
  have hp' := sub_pos.mpr hq'.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 hp'.le,mul_le_mul_of_nonneg_left hb.1 hq.le]
  · intro hmax
    obtain ⟨ha',hb'⟩ := both_eq_max ha.1 hb.1 hq' hmax
    linarith only [mul_lt_mul_of_pos_left (ha.2 ha') hp',mul_lt_mul_of_pos_left (hb.2 hb') hq]

theorem exists_face_le (hz : z ∈ region s x) (hf : ∀ k ∈ s, f (x k) ≤ f z) (g : Form) :
    ∃ j ∈ s, f (x j) = f z ∧ g z ≤ g (x j) := by
  by_contra! hn
  have hs : region s x ⊆ {v | f v ≤ f z ∧ (f v = f z → g v < g z)} := by
    apply convexHull_min _ (lex_convex f g z)
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hf i hi,hn i hi⟩
  exact (lt_irrefl _) ((hs hz).2 rfl)

theorem boundary_on_drawing (hs : Saturated s E x) (hn : (interior (region s x)).Nonempty)
    (hz : z ∈ region s x) (hz' : z ∉ interior (region s x)) : OnDrawing s E x z := by
  classical
  by_cases hv : ∃ i ∈ s, x i = z
  · exact .inl hv
  obtain ⟨f,hf,hu⟩ := support_of_not_interior hn hz'
  obtain ⟨g,hg⟩ := transverse hf
  let A := s.filter (fun i => f (x i) = f z ∧ g (x i) < g z)
  let B := s.filter (fun i => f (x i) = f z ∧ g z < g (x i))
  have hne (i) (hi : i ∈ s) (he : f (x i) = f z) : g (x i) ≠ g z :=
    fun h => hv ⟨i,hi,hg _ _ he h⟩
  have ha : A.Nonempty := by
    obtain ⟨i,hi,he,hlt⟩ := exists_face_le hz hu (-g)
    rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff] at hlt
    exact ⟨i,mem_filter.mpr ⟨hi,he,lt_of_le_of_ne hlt (hne i hi he)⟩⟩
  have hb : B.Nonempty := by
    obtain ⟨i,hi,he,hlt⟩ := exists_face_le hz hu g
    exact ⟨i,mem_filter.mpr ⟨hi,he,lt_of_le_of_ne hlt (hne i hi he).symm⟩⟩
  obtain ⟨i,hi,himax⟩ := A.exists_max_image (fun k => g (x k)) ha
  obtain ⟨j,hj,hjmin⟩ := B.exists_min_image (fun k => g (x k)) hb
  obtain ⟨his,hfi,hgi⟩ := mem_filter.mp hi
  obtain ⟨hjs,hfj,hgj⟩ := mem_filter.mp hj
  have H : Side s x f g i j := by
    refine ⟨his,hjs,hf,hg,fun k hk => (hu k hk).trans_eq hfi.symm,
      hfj.trans hfi.symm,hgi.trans hgj,?_⟩
    intro k hk he
    have he' := he.trans hfi
    rcases lt_or_gt_of_ne (hne k hk he') with h|h
    · exact .inl (himax k (mem_filter.mpr ⟨hk,he',h⟩))
    · exact .inr (hjmin k (mem_filter.mpr ⟨hk,he',h⟩))
  obtain ⟨t,ht,he⟩ := on_line hg H.same hfi.symm hgi hgj
  rcases hs H with he'|he'
  · exact .inr ⟨(i,j),he',t,ht,he⟩
  · refine .inr ⟨(j,i),he',1-t,⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,?_⟩
    exact (AffineMap.lineMap_apply_one_sub _ _ _).trans he

theorem region_locally_constant (hs : Saturated s E x)
    (hn : (interior (region s x)).Nonempty) (z : Plane) (hz : ¬ OnDrawing s E x z) :
    ∀ᶠ z' in 𝓝 z, z' ∈ region s x ↔ z ∈ region s x := by
  by_cases h : z ∈ region s x
  · have hi : z ∈ interior (region s x) := by
      by_contra h'
      exact hz (boundary_on_drawing hs hn h h')
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact iff_of_true hy h
  · have hc := (closed_region s x).isOpen_compl.mem_nhds (show z ∈ (region s x)ᶜ from h)
    filter_upwards [hc] with y hy
    exact iff_of_false hy h

end GP.Hull

