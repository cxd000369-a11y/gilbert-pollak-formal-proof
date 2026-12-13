import GPEven.ZoneBody

/-! Local persistence for one moving segment. Away from the closed convex
body use compactness in the segment parameter. At an endpoint in contact,
combine each moving point with the oppositely translated endpoint. -/

noncomputable section
namespace GP.Even
open GP135 Motion Filter Topology

variable {C : Set Plane} {X Y V W : Plane}

theorem zone_miss (hc : IsClosed C) (hm : ∀ p ∈ segment ℝ X Y, p ∉ C) (V W : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ segment ℝ (X + t • V) (Y + t • W), p ∉ interior C := by
  let I := Set.Icc (0:ℝ) 1
  let F : ℝ × ↥I → Plane := fun q =>
    AffineMap.lineMap (X + q.1 • V) (Y + q.1 • W) q.2.val
  have hF : Continuous F := by
    simp only [F,AffineMap.lineMap_apply_module]
    fun_prop
  have hs : IsClosed (Prod.fst '' (F ⁻¹' C)) := isClosedMap_fst_of_compactSpace _ (hc.preimage hF)
  have h0 : (0:ℝ) ∉ Prod.fst '' (F ⁻¹' C) := by
    rintro ⟨⟨t,s⟩,hh,ht⟩
    change t = 0 at ht
    subst t
    change F (0,s) ∈ C at hh
    apply hm _ _ hh
    rw [segment_eq_image_lineMap]
    exact ⟨s.val,s.property,by simp [F]⟩
  filter_upwards [hs.isOpen_compl.eventually_mem h0] with t ht
  intro p hp hp'
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s,hs,rfl⟩ := hp
  have hh : F (t,⟨s,hs⟩) ∈ C := interior_subset hp'
  exact ht ⟨(t,⟨s,hs⟩),hh,rfl⟩

theorem zone_contact (hc : Convex ℝ C) (hne : X ≠ Y) (hpar : cross (X-Y) (V-W) = 0)
    (hs : ∀ p ∈ segment ℝ X Y, p ∉ interior C)
    (hx : ∀ᶠ t : ℝ in 𝓝 0, X + t • V ∈ C) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ segment ℝ (X + t • V) (Y + t • W), p ∉ interior C := by
  obtain ⟨c,he⟩ := of_cross_zero (sub_ne_zero.mpr hne) hpar
  have hw : W = V - c • (X-Y) := by rw [← he]; abel
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, X + (-t) • V ∈ C :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) from by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto).eventually hx
  have hscale : ∀ᶠ t : ℝ in 𝓝 0, 1 + t*c ∈ Set.Ioo (0:ℝ) 2 :=
    (show ContinuousAt (fun t : ℝ => 1+t*c) 0 by fun_prop).eventually
      (isOpen_Ioo.eventually_mem (by norm_num))
  filter_upwards [hneg,hscale] with t ht ht'
  intro p hp hpin
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s,hsm,rfl⟩ := hp
  have hmid := hc.combo_interior_self_mem_interior hpin ht (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  apply hs _ _ hmid
  rw [segment_eq_image_lineMap]
  refine ⟨s*(1+t*c)/2,⟨div_nonneg (mul_nonneg hsm.1 ht'.1.le) (by norm_num),?_⟩,?_⟩
  · have hu := mul_le_of_le_one_left ht'.1.le hsm.2
    linarith only [hu,ht'.2]
  rw [hw,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
  module

end GP.Even
