import GPEven.ZigFrame

/-!
# Positive similarities of genuine network optima

The comparison with the finite-superset infimum uses geometric candidates
in both directions and requires no existence hypothesis. The equality of
the sets of optima is an equality of families of subsets of the plane.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset GP.Even

variable {r : ℝ} {e : Plane ≃ Plane} {X : Finset Plane} {N : Set Plane}

def dilate (r : ℝ) (hr : 0 < r) : Plane ≃ Plane where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := inv_smul_smul₀ hr.ne' x
  right_inv x := smul_inv_smul₀ hr.ne' x

theorem dilate_scales (hr : 0 < r) : Scales r (dilate r hr) := by
  intro x y
  change dist (r • x) (r • y) = _
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm]

theorem Scales.continuous (he : Scales r e) (hr : 0 < r) : Continuous e := by
  have h : LipschitzWith ⟨r,hr.le⟩ e :=
    LipschitzWith.of_dist_le_mul fun x y => (he x y).le
  exact h.continuous

theorem Scales.rods {ι : Type} (he : Scales r e) (F : Finset ι) (a b : ι → Plane) :
    rodUnion F (e ∘ a) (e ∘ b) = e '' rodUnion F a b := by
  ext p
  obtain ⟨p,rfl⟩ := e.surjective p
  simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right,mem_rodUnion,
    Function.comp_apply,he.segment_iff]

theorem Scales.cost {ι : Type} (he : Scales r e) (F : Finset ι) (a b : ι → Plane) :
    ∑ i ∈ F, dist ((e ∘ a) i) ((e ∘ b) i) = r * ∑ i ∈ F, dist (a i) (b i) := by
  simp only [Function.comp_apply,he _ _,mul_sum]

theorem Scales.candidate (he : Scales r e) (hr : 0 < r)
    {w : ℝ} (h : w ∈ geometricCandidates X) :
    r * w ∈ geometricCandidates (X.image e) := by
  obtain ⟨ι,F,a,b,hc,hx,rfl⟩ := h
  refine ⟨ι,F,e ∘ a,e ∘ b,?_,?_,he.cost F a b⟩
  · rw [he.rods]
    exact hc.image _ (he.continuous hr).continuousOn
  rw [he.rods]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact ⟨q,hx q hq,rfl⟩

theorem Scales.S_image_le (he : Scales r e) (hr : 0 < r) (hx : X.Nonempty) :
    S (X.image e) ≤ r * S X := by
  rw [mul_comm,← div_le_iff₀ hr]
  apply le_S
  intro Y hY
  obtain ⟨ι,F,a,b,hc,hx',hl⟩ := he.candidate hr (geometric_of_superset (hx.mono hY) hY)
  rw [div_le_iff₀ hr,mul_comm]
  exact (S_le_geometric hc hx').trans_eq hl

theorem Scales.S_image (he : Scales r e) (hr : 0 < r) (hx : X.Nonempty) :
    S (X.image e) = r * S X := by
  refine le_antisymm (he.S_image_le hr hx) ?_
  have h := (he.symm hr).S_image_le (inv_pos.mpr hr) (hx.image e)
  rw [image_image,show e.symm ∘ e = id from funext e.symm_apply_apply,image_id,
    inv_mul_eq_div,le_div_iff₀ hr,mul_comm] at h
  exact h

theorem Scales.optimal (he : Scales r e) (hr : 0 < r) (hx : X.Nonempty)
    (hn : OptNetwork X N) : OptNetwork (X.image e) (e '' N) := by
  obtain ⟨ι,F,a,b,rfl,hc,hx',hl⟩ := hn
  refine ⟨ι,F,e ∘ a,e ∘ b,he.rods F a b,hc.image _ (he.continuous hr).continuousOn,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨q,hx' hq,rfl⟩
  rw [he.cost,hl,he.S_image hr hx]

theorem Scales.optima_image (he : Scales r e) (hr : 0 < r) (hx : X.Nonempty) :
    optima (X.image e) = Set.image e '' optima X := by
  ext N
  constructor
  · intro hn
    have h := (he.symm hr).optimal (inv_pos.mpr hr) (hx.image e) hn
    rw [image_image,show e.symm ∘ e = id from funext e.symm_apply_apply,image_id] at h
    refine ⟨_,h,?_⟩
    change e '' (e.symm '' N) = N
    rw [Set.image_image,show (fun x => e (e.symm x)) = id from funext e.apply_symm_apply,
      Set.image_id]
  rintro ⟨A,hA,rfl⟩
  exact he.optimal hr hx hA

theorem Scales.optima_finite (he : Scales r e) (hr : 0 < r) (hx : X.Nonempty) :
    (optima (X.image e)).Finite ↔ (optima X).Finite := by
  rw [he.optima_image hr hx]
  exact Set.finite_image_iff (Set.image_injective.mpr e.injective).injOn

theorem Scales.optima_ncard (he : Scales r e) (hr : 0 < r) (hx : X.Nonempty) :
    (optima (X.image e)).ncard = (optima X).ncard := by
  rw [he.optima_image hr hx]
  exact Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)

end GP.Zig
