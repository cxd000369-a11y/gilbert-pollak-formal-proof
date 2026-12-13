import GPEven.MoveMultiplicity

/-!
# The common complementary region for one component

Body connectedness includes the single rod. A foreign support is actually
in the common region. For a foreign sliding pin we propagate the region
along its entire closed base. This needs the global nonintersection of
tight segments and keeps all support coordinates in the drawing argument.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology Wind Wind.Chart MST

variable {L : Type} {s A : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {u : Ultra L} {r : Trial L} {i : L} {C : Set Plane}

theorem MildFull.leaf_closure (hm : MildFull r) (i : ℕ) (hi : i ∈ r.K) :
    r.z i ∈ closure r.body := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (hm.leaf i hi)
  have hj' : j ∈ neighbors r.E i := by simp [hj]
  let g := fun t : ℝ => AffineMap.lineMap (r.z i) (r.z j) t
  have hs : g '' Set.Ioo 0 1 ⊆ r.body := by
    rintro _ ⟨t,ht,rfl⟩
    exact Trial.open_in_body (mem_neighbors.mp hj') ht
  apply closure_mono hs
  apply image_closure_subset_closure_image (show Continuous g from AffineMap.lineMap_continuous)
  rw [closure_Ioo zero_ne_one]
  exact ⟨0,⟨le_rfl,zero_le_one⟩,AffineMap.lineMap_apply_zero ..⟩

theorem MildFull.body_connected [Fintype L] [DecidableEq L] (hm : MildFull r)
    (hr : r.Valid u) : IsConnected r.body := by
  by_cases hk : 3 ≤ r.k
  · exact Trial.body_connected hr (hm.full hk)
  have hI : r.I = ∅ := card_eq_zero.mp (by have := hm.count; omega)
  have hE : r.E.card = 1 := by
    have ha := hm.dim_rods hr.sub
    rw [dim_scalar,hI,card_empty] at ha
    omega
  obtain ⟨⟨i,j⟩,hij⟩ := card_eq_one.mp hE
  let g := fun t : ℝ => AffineMap.lineMap (r.z i) (r.z j) t
  have he : r.body = g '' Set.Ioo 0 1 := by
    ext p
    constructor
    · rintro (⟨a,ha,_⟩|⟨a,b,hab,t,ht,rfl⟩)
      · simp [hI] at ha
      rcases hab with hab|hab
      · rw [hij,mem_singleton] at hab
        cases hab
        exact ⟨t,ht,rfl⟩
      rw [hij,mem_singleton] at hab
      cases hab
      refine ⟨1-t,⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,?_⟩
      simp only [g,AffineMap.lineMap_apply_module,sub_sub_cancel,add_comm]
    rintro ⟨t,ht,rfl⟩
    exact Trial.open_in_body (i := i) (j := j) (.inl (by simp [hij])) ht
  rw [he]
  exact (isConnected_Ioo zero_lt_one).image g AffineMap.lineMap_continuous.continuousOn

namespace Component
variable [DecidableEq L]

theorem sees (ha : Component s E A) (hs : SeesAll s E x C) :
    SeesAll A (block E A) x C := by
  intro j hj
  rcases hs _ (ha.sub hj) with hl|⟨e,he,hj',hp⟩
  · exact .inl hl
  have hmem : e.1 ∈ A := by
    rcases hj' with h|h
    · rwa [h]
    exact (ha.closed _ he).mpr (h.symm ▸ hj)
  exact .inr ⟨e,mem_filter.mpr ⟨he,hmem⟩,hj',hp⟩

theorem off (ha : Component s E A) (he : TightSet u s x E)
    (hc : ∀ z ∈ C, ¬ OnGraph u s x z) : ∀ z ∈ C, ¬ OnDrawing A (block E A) x z := by
  intro z hz h
  apply hc _ hz
  apply he.onGraph
  rcases h with ⟨j,hj,rfl⟩|⟨e,he',hp⟩
  · exact .inl ⟨j,ha.sub hj,rfl⟩
  exact .inr ⟨e,(mem_filter.mp he').1,hp⟩

theorem foreign_off (ha : Component s E A) (G : Drawing s E x) (hi : i ∈ s) (hn : i ∉ A) :
    ¬ OnDrawing A (block E A) x (x i) := by
  rintro (⟨j,hj,he⟩|⟨e,he,t,ht,hp⟩)
  · exact hn ((G.inj (ha.sub hj) hi he) ▸ hj)
  exact G.clear _ (mem_filter.mp he).1 _ hi t ht hp

theorem foreign_segment (ha : Component s E A) (G : Drawing s E x)
    {e : L × L} (he : e ∈ E) (hn : e.1 ∉ A) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ¬ OnDrawing A (block E A) x (AffineMap.lineMap (x e.1) (x e.2) t) := by
  rcases ht.1.eq_or_lt with hl|hl
  · rw [← hl,AffineMap.lineMap_apply_zero]
    exact ha.foreign_off G (G.ends _ he).1 hn
  rcases ht.2.eq_or_lt with hr|hr
  · rw [hr,AffineMap.lineMap_apply_one]
    exact ha.foreign_off G (G.ends _ he).2.1 (mt (ha.closed _ he).mpr hn)
  rintro (⟨j,hj,hp⟩|⟨d,hd,u,hu,hp⟩)
  · exact G.clear _ he _ (ha.sub hj) _ ⟨hl,hr⟩ hp.symm
  have hd' := mem_filter.mp hd
  have hd'' := G.noCross _ hd'.1 _ he _ hu _ ⟨hl,hr⟩ hp
  exact hn (hd'' ▸ hd'.2)

theorem foreign_mem (ha : Component s E A) (G : Drawing s E x)
    {D : Chart A (block E A) x} {B : Tag A (block E A)}
    (hs : SeesAll s E x C) (hc : C ⊆ D.carrier B) (hi : i ∈ s) (hn : i ∉ A) :
    x i ∈ D.carrier B := by
  have reach (z : Plane) (hz : ¬ OnDrawing A (block E A) x z) (hx : z ∈ closure C) :
      D.tag z = B := by
    obtain ⟨p,hp,hp'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (D.tag_const hz)).exists
    exact hp'.symm.trans (hc hp).2
  have hoff := ha.foreign_off G hi hn
  refine ⟨hoff,?_⟩
  rcases hs i hi with hl|⟨e,he,hie,t,ht,hp⟩
  · exact reach _ hoff hl
  have hn' : e.1 ∉ A := by
    intro hm
    apply hn
    rcases hie with hi'|hi'
    · rwa [← hi']
    rw [← hi']
    exact (ha.closed _ he).mp hm
  let f := fun t : ℝ => AffineMap.lineMap (x e.1) (x e.2) t
  let S := f '' Set.Icc 0 1
  have hS : IsPreconnected S :=
    isPreconnected_Icc.image f AffineMap.lineMap_continuous.continuousOn
  have hs' : ∀ z ∈ S, ¬ OnDrawing A (block E A) x z := by
    rintro _ ⟨u,hu,rfl⟩
    exact ha.foreign_segment G he hn' hu
  have hm : x i ∈ S := by
    rcases hie with hi'|hi'
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [f,hi']⟩
    exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [f,hi']⟩
  have hm' : f t ∈ S := ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  have heq : D.tag (x i) = D.tag (f t) :=
    const_of_preconnected hS (fun _ hz => D.tag_const (hs' _ hz)) hm hm'
  exact heq.trans (reach _ (hs' _ hm') hp)

end Component
end GP.Even
