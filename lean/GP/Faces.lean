import GP.FacesRank

/-!
Two-face count for a finite straight-line drawing. Strictly separated points
outside K all give the same label: the ray counts there vanish. A single
connected set inside K seeing all supports forces E + w ≤ 2m, where w counts
the specified boundary vertices, including points between two extreme
vertices on a straight side.
-/

noncomputable section
namespace GP
open GP135 Finset Filter Topology
open scoped Classical

variable {L : Type} {s w : Finset L} {E : Finset (L × L)} {x : L → Plane}
variable {C K : Set Plane}

namespace Wind

theorem outside_off (G : Drawing s E x) {z : Plane} (hz : z ∈ StrictOutside s x) :
    ¬ OnDrawing s E x z := by
  obtain ⟨f,hf⟩ := hz
  rintro (⟨i,hi,rfl⟩|⟨e,he,t,⟨ht,ht'⟩,rfl⟩)
  · exact (lt_irrefl _) (hf i hi)
  obtain ⟨hi,hj,_⟩ := G.ends _ he
  have h₁ := mul_lt_mul_of_pos_left (hf e.1 hi) (sub_pos.mpr ht')
  have h₂ := mul_lt_mul_of_pos_left (hf e.2 hj) ht
  simp only [AffineMap.lineMap_apply_module,map_add,map_smul,smul_eq_mul] at h₁ h₂
  linarith only [h₁,h₂]

theorem far_abscissa (s : Finset L) (x : L → Plane)
    (c : ℝ) (f : Plane →ₗ[ℝ] ℝ) (z : Plane) :
    ∃ p k, f z ≤ f p ∧ ∀ i ∈ s, cut c (x i) p = k := by
  let h : Plane := EuclideanSpace.single 0 1
  have hx : X c h = 1 := by simp [h,X_apply,EuclideanSpace.single_apply]
  rcases le_total 0 (f h) with hpos|hneg
  · obtain ⟨b,hb⟩ := (s.image (fun i => X c (x i))).finite_toSet.bddAbove
    let t := max (b-X c z) 0
    refine ⟨z+t • h,1,?_,fun i hi => ?_⟩
    · rw [map_add,map_smul,smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) hpos)
    · have hle : X c (x i) ≤ b := hb (mem_image_of_mem _ hi)
      rw [cut,if_pos]
      rw [map_add,map_smul,smul_eq_mul,hx,mul_one]
      exact hle.trans (by linarith [show b - X c z ≤ t from le_max_left _ _])
  · obtain ⟨b,hb⟩ := (s.image (fun i => X c (x i))).finite_toSet.bddBelow
    let t := min (b-X c z-1) 0
    refine ⟨z+t • h,0,?_,fun i hi => ?_⟩
    · rw [map_add,map_smul,smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _) hneg)
    · have hle : b ≤ X c (x i) := hb (mem_image_of_mem _ hi)
      rw [cut,if_neg]
      rw [map_add,map_smul,smul_eq_mul,hx,mul_one]
      exact not_le.mpr (lt_of_lt_of_le (by linarith [show t ≤ b-X c z-1 from min_le_left _ _]) hle)

def outer (s : Finset L) (E : Finset (L × L)) : Tag s E := (fun _ => 0,False)

theorem Chart.outer_tag (D : Chart s E x) {z : Plane}
    (hz : z ∈ StrictOutside s x \ D.K) : z ∈ D.carrier (outer s E) := by
  refine ⟨outside_off D.G hz.1,Prod.ext ?_ (propext (iff_false_intro hz.2))⟩
  obtain ⟨f,hf⟩ := hz.1
  obtain ⟨p,k,hp,hab⟩ := far_abscissa s x D.c f z
  have he : D.tag z = D.tag p := by
    apply segment_constant D.tag
    intro t ht
    apply D.tag_const
    apply outside_off D.G
    refine ⟨f,fun i hi => (hf i hi).trans_le ?_⟩
    rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hp ht.1]
  rw [he]
  funext g
  change weight E x D.c p g.val = 0
  unfold weight
  apply sum_eq_zero
  intro e _
  obtain ⟨hi,hj,_⟩ := D.G.ends _ e.property
  simp only [crosses,hab _ hi,hab _ hj,sub_self,mul_zero,zero_mul]

end Wind

open Wind

namespace Drawing

/-- A common complementary region whose closure sees every vertex,
including through an open edge, yields the outerplanar edge bound. -/
theorem face_bound (G : Drawing s E x)
    (hm : 3 ≤ s.card) (hi : NoIsolates s E)
    (hC : IsConnected C) (hoff : ∀ z ∈ C, ¬ OnDrawing s E x z)
    (hsee : SeesAll s E x C) :
    E.card + 3 ≤ 2 * s.card := by
  obtain ⟨c,hc⟩ := shear G
  let D : Chart s E x := ⟨G,c,hc,∅,fun _ _ => Eventually.of_forall fun _ => Iff.rfl⟩
  obtain ⟨A,_,hA⟩ := D.common_face hC hoff hsee
  exact D.one_face hm hi hA

/-- The exact two-face inequality. The extra set K need only be locally
constant off the drawing. It will be the closed convex hull once all
missing hull segments have been added or ruled out. -/
theorem two_face_bound (G : Drawing s E x)
    (hm : 3 ≤ s.card) (hi : NoIsolates s E)
    (hC : IsConnected C) (hoff : ∀ z ∈ C, ¬ OnDrawing s E x z)
    (hsee : SeesAll s E x C)
    (hK : C ⊆ K)
    (hsep : ∀ z, ¬ OnDrawing s E x z → ∀ᶠ z' in 𝓝 z, (z' ∈ K ↔ z ∈ K))
    (hw : w ⊆ s) (hexp : ∀ i ∈ w, x i ∈ closure (StrictOutside s x \ K)) :
    E.card + w.card ≤ 2 * s.card := by
  obtain ⟨c,hc⟩ := shear G
  let D : Chart s E x := ⟨G,c,hc,K,hsep⟩
  obtain ⟨A,hs,hA⟩ := D.common_face hC hoff hsee
  have hB : ∀ i ∈ w, x i ∈ closure (D.carrier (outer s E)) :=
    fun i hi => closure_mono (fun _ hz => D.outer_tag hz) (hexp i hi)
  have hne : A ≠ outer s E := by
    obtain ⟨p,hp⟩ := hC.nonempty
    intro h
    exact (congrArg Prod.snd ((hs hp).2.trans h)).mp (hK hp)
  exact D.two_faces hm hi hA hw hB hne

theorem exterior_bound (G : Drawing s E x)
    (hm : 3 ≤ s.card) (hi : NoIsolates s E)
    (hC : IsConnected C) (hoff : ∀ z ∈ C, ¬ OnDrawing s E x z)
    (hsee : SeesAll s E x C)
    (hK : C ⊆ K)
    (hsep : ∀ z, ¬ OnDrawing s E x z → ∀ᶠ z' in 𝓝 z, (z' ∈ K ↔ z ∈ K))
    (hw : w ⊆ s) (hexp : ∀ i ∈ w, x i ∈ closure (StrictOutside s x \ K))
    (hsize : 2 * s.card ≤ E.card + 3) :
    w.card ≤ 3 := by
  have h := G.two_face_bound hm hi hC hoff hsee hK hsep hw hexp
  omega

end Drawing
end GP
