import GPEven.MovePeak

/-!
# Counting admissible support velocities

Internal rod variables are eliminated by (4.2). The row for that equation
costs one scalar and no rod rows are counted in addition. Motion of the
support uses only the first round of extrema. The secondary choices enter
after the support velocity has been shown to be zero.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Module
open scoped RealInnerProductSpace

variable {L U Y : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

/-- Matrix for a prescribed family of support velocities, with independent
slides indexed by F. The last row is exactly the scalar compatibility row. -/
def motionRows (r : Trial L) (F : Finset ℕ) (X : U →ₗ[ℝ] (L → Plane)) (B : U →ₗ[ℝ] Y) :
    (U × (↥F → ℝ)) →ₗ[ℝ] (Y × ℝ) where
  toFun a := (B a.1, ∑ i ∈ r.K, ⟪spin (r.tip i),r.rate (X a.1) (pad F a.2) i⟫)
  map_add' a b := by
    apply Prod.ext
    · exact B.map_add _ _
    simp only [Prod.snd_add,Prod.fst_add,Trial.rate,map_add,Pi.add_apply,add_smul,
      add_add_add_comm (X a.1 _) (X b.1 _),inner_add_right,sum_add_distrib]
  map_smul' c a := by
    apply Prod.ext
    · exact B.map_smul _ _
    simp only [Prod.smul_snd,Prod.smul_fst,Trial.rate,map_smul,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,← smul_smul,← smul_add,real_inner_smul_right,mul_sum]

variable [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
  {r : Trial L} {Z : Set Plane} {F : Finset ℕ}

/-- A fixed comparison record after the *global* table has been selected. -/
structure MotionData (u v : Ultra L) (W : Finset L) (r : Trial L) (Z : Set Plane)
    (F : Finset ℕ) : Prop where
  best : Best u v W r Z
  trim : r.Trim
  full : MildFull r
  bal : r.Balanced
  tree : GTree r.V r.E
  zone : StableZone r Z
  strict : StableBad u v W r
  free : FreeSet u v W r F

theorem Best.motionData (h : Best u v W r Z) (hn : r.Trim) (hm : MildFull r)
    (hb : r.Balanced) (ht : GTree r.V r.E) (hz : StableZone r Z) (hs : StableBad u v W r) :
    ∃ B F, MotionData u v B r Z F ∧ defect u v B r = defect u v W r := by
  obtain ⟨B,F,hb',he,hf⟩ := h.free
  exact ⟨B,F,⟨hb',hn,hm,hb,ht,hz,hs.replace he,hf⟩,he⟩

namespace MotionData

theorem rank [FiniteDimensional ℝ U] [FiniteDimensional ℝ Y]
    (h : MotionData u v W r Z F) (X : U →ₗ[ℝ] (L → Plane)) (B : U →ₗ[ℝ] Y)
    (ht : ∀ a, B a = 0 → Tangent u r.s r.x (X a) ∧ Translates r (X a))
    (hk : ∀ a, B a = 0 → (∀ i ∈ r.s, ∀ j ∈ r.s,
      dist (r.x i) (r.x j) = u.d i j → X a i = X a j) → a = 0) :
    finrank ℝ U + F.card ≤ finrank ℝ Y + 1 := by
  have hinj : Function.Injective (motionRows r F X B) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,d⟩ hd
    have ha : B a = 0 := congrArg Prod.fst hd
    have hc : ∑ i ∈ r.K, ⟪spin (r.tip i),r.rate (X a) (pad F d) i⟫ = 0 := congrArg Prod.snd hd
    obtain ⟨z,hz,hp⟩ := (h.full.compatible h.bal h.tree h.best.sub _).mpr hc
    have hs : Permitted r F (pad F d) := fun i _ hi => pad_out d hi
    have hk' := h.best.toTop.no_loss h.trim h.full h.free h.strict
      (ht _ ha).1 (ht _ ha).2 hs hz hp
    have haz := hk _ ha hk'
    subst a
    rw [map_zero] at hz
    refine Prod.ext rfl ?_
    funext i
    exact (pad_in d i.property).symm.trans
      (h.best.no_slide h.trim h.full h.free h.zone hs hz hp i
        (Trial.mem_sliders.mp (h.free.sub i.property)).1)
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_prod,dim_scalar,finrank_prod,finrank_self] at hr
  exact hr

/-- There is at most one free open pin, including in the single-rod case. -/
theorem free_count (h : MotionData u v W r Z F) : F.card ≤ 1 := by
  have hr := h.rank (0 : ℝ →ₗ[ℝ] (L → Plane)) (LinearMap.id (R := ℝ) (M := ℝ))
    (by intro a _; exact ⟨by intro i _ j _ _; simp,fun _ _ _ => rfl⟩)
    (fun _ ha _ => ha)
  exact Nat.le_of_add_le_add_left hr

theorem slider_count (h : MotionData u v W r Z F) : r.sliders.card ≤ 2 := by
  have := h.free.lost
  have := h.free_count
  omega

end MotionData
end GP.Even
