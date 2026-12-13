import GP.MotionReady

/-! §4. The transverse equations and their finite-dimensional ranks. The
matrix uses one row for every rod occurrence, whether or not geometric
images of different occurrences happen to coincide. -/
noncomputable section
namespace GP
open GP135 Motion Finset Module
open scoped Classical

namespace Motion

variable {ι V : Type} [AddCommGroup V] [Module ℝ V]

def pad (s : Finset ι) : (↥s → V) →ₗ[ℝ] (ι → V) where
  toFun f i := if hi : i ∈ s then f ⟨i,hi⟩ else 0
  map_add' f g := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  map_smul' c f := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]

theorem pad_in {s : Finset ι} (f : ↥s → V) {i : ι} (hi : i ∈ s) :
    pad s f i = f ⟨i,hi⟩ := by simp [pad,hi]
theorem pad_out {s : Finset ι} (f : ↥s → V) {i : ι} (hi : i ∉ s) :
    pad s f i = 0 := by simp [pad,hi]

theorem dim_plane (s : Finset ι) :
    finrank ℝ (↥s → Plane) = 2 * s.card := by
  rw [finrank_pi_fintype]
  simp [Plane, finrank_euclideanSpace_fin, Nat.mul_comm]

theorem dim_scalar (s : Finset ι) :
    finrank ℝ (↥s → ℝ) = s.card := by rw [finrank_pi, Fintype.card_coe]

/-- Linear functional for the transverse component on each oriented pair. -/
def rows (z : ι → Plane) (E : Finset (ι × ι)) : (ι → Plane) →ₗ[ℝ] (↥E → ℝ) where
  toFun v e := cross (z e.val.1 - z e.val.2) (v e.val.1 - v e.val.2)
  map_add' v w := by
    funext e
    simp only [Pi.add_apply, ← sub_add_sub_comm, cross_add]
  map_smul' c v := by
    funext e
    simp only [Pi.smul_apply, ← smul_sub, cross_smul, RingHom.id_apply, smul_eq_mul]

theorem rows_zero {z v : ι → Plane} {E : Finset (ι × ι)} :
    rows z E v = 0 ↔ Parallel z v E := by
  constructor
  · intro he e he'
    exact congrFun he ⟨e,he'⟩
  · intro h
    funext e
    exact h e e.property

theorem Parallel.sub {z v w : ι → Plane} {E : Finset (ι × ι)}
    (hv : Parallel z v E) (hw : Parallel z w E) : Parallel z (v - w) E := by
  rw [← rows_zero, map_sub, rows_zero.mpr hv, rows_zero.mpr hw, sub_zero]

end Motion

namespace Trial
variable {L : Type} {r : Trial L}

def sliders (r : Trial L) : Finset ℕ := r.K.filter fun i => (r.P i).Open

@[simp] theorem mem_sliders {i : ℕ} : i ∈ r.sliders ↔ i ∈ r.K ∧ (r.P i).Open := mem_filter

/-- Independent unknowns once support velocities have been specified. -/
abbrev Aux (r : Trial L) := (↥r.I → Plane) × (↥r.sliders → ℝ)

def rates (r : Trial L) (d : r.Aux) : ℕ → ℝ := pad r.sliders d.2

theorem rates_allowed (r : Trial L) (d : r.Aux) : r.SlideRate (r.rates d) := by
  intro i _ hn
  exact pad_out d.2 (fun hi => hn (mem_sliders.mp hi).2)

/-- Fill in every leaf velocity from the support motion and its slide rate. -/
def complete (r : Trial L) : ((L → Plane) × r.Aux) →ₗ[ℝ] (ℕ → Plane) where
  toFun d i := if i ∈ r.K then r.rate d.1 (r.rates d.2) i else pad r.I d.2.1 i
  map_add' d e := by
    funext i
    by_cases hi : i ∈ r.K
    · simp only [hi,if_true,rate,rates,Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,add_smul]
      abel
    simp [hi]
  map_smul' c d := by
    funext i
    by_cases hi : i ∈ r.K
    · simp [hi,rate,rates,smul_add,smul_smul]
    simp [hi]

theorem complete_fit (r : Trial L) (W : L → Plane) (d : r.Aux) :
    r.Fit W (r.rates d) (r.complete (W,d)) := by
  intro i hi
  simp [complete,hi]

theorem dim_aux (r : Trial L) :
    finrank ℝ r.Aux = 2 * r.I.card + r.sliders.card := by
  rw [finrank_prod, dim_plane, dim_scalar]

theorem Full.dim_rods (h : r.Full) (hk : r.K ⊆ r.V) :
    finrank ℝ (↥r.E → ℝ) = 2 * r.I.card + 1 := by
  rw [dim_scalar]
  have he := h.edges
  have hc : r.I.card + 2 = r.K.card := h.count
  have hs : r.I.card + r.K.card = r.V.card := card_sdiff_add_card_eq_card hk
  omega

def pureRows (r : Trial L) : r.Aux →ₗ[ℝ] (↥r.E → ℝ) :=
  (rows r.z r.E).comp (r.complete.comp (LinearMap.inr ℝ (L → Plane) r.Aux))

theorem Locked.inj (h : r.Locked) : Function.Injective r.pureRows := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  have hp : Parallel r.z (r.complete (0,d)) r.E := rows_zero.mp hd
  obtain ⟨hσ,hv⟩ := h _ _ (r.rates_allowed d) (r.complete_fit 0 d) hp
  apply Prod.ext
  · funext i
    have hi := mem_sdiff.mp i.property
    have hv' := hv i hi.1
    simpa [complete,hi.2,pad_in d.1 i.property] using hv'
  · funext i
    have hi := mem_sliders.mp i.property
    exact (pad_in d.2 i.property).symm.trans (hσ i hi.1)

theorem Locked.count (hl : r.Locked) (hf : r.Full) (hk : r.K ⊆ r.V) :
    r.sliders.card ≤ 1 := by
  have h := LinearMap.finrank_le_finrank_of_injective hl.inj
  rw [dim_aux,hf.dim_rods hk] at h
  exact Nat.le_of_add_le_add_left h

theorem Locked.one (hl : r.Locked) (hf : r.Full) (hk : r.K ⊆ r.V) :
    ∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j := by
  intro i hi j hj ho ho'
  exact card_le_one.mp (hl.count hf hk) i (mem_sliders.mpr ⟨hi,ho⟩) j (mem_sliders.mpr ⟨hj,ho'⟩)


/-- With an open leaf the fixed-support matrix is square and nonsingular.
This solves simultaneously for the unique slide and the internal velocities. -/
theorem Locked.complete_unique (hl : r.Locked) (hf : r.Full) (hk : r.K ⊆ r.V)
    (ho : r.sliders.Nonempty) (W : L → Plane) :
    ∃! d : r.Aux, Parallel r.z (r.complete (W,d)) r.E := by
  have hsl : r.sliders.card = 1 :=
    le_antisymm (hl.count hf hk) (Nat.succ_le_of_lt (card_pos.mpr ho))
  have he : finrank ℝ r.Aux = finrank ℝ (↥r.E → ℝ) := by
    rw [dim_aux,hsl,hf.dim_rods hk]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hl.inj
  let F := (rows r.z r.E).comp r.complete
  have iff' (d : r.Aux) : Parallel r.z (r.complete (W,d)) r.E ↔ r.pureRows d = -F (W,0) := by
    rw [← rows_zero]
    change F (W,d) = 0 ↔ F (0,d) = -F (W,0)
    rw [eq_neg_iff_add_eq_zero, ← map_add]
    simp
  obtain ⟨d,hd⟩ := hs (-F (W,0))
  exact ⟨d,(iff' d).mpr hd,fun d' hd' => hl.inj (((iff' d').mp hd').trans hd.symm)⟩

/-- A direct formulation of slide-rate uniqueness in the comparison variables.
The bases are fixed for the geometric application. -/
theorem Locked.unique_slide (hl : r.Locked) (hf : r.Full) (hk : r.K ⊆ r.V)
    {i : ℕ} (hi : i ∈ r.K) (ho : (r.P i).Open) (W : L → Plane) :
    ∃! a : ℝ, ∃ σ v, r.SlideRate σ ∧ σ i = a ∧ r.Fit W σ v ∧ Parallel r.z v r.E := by
  obtain ⟨d,hd,_⟩ := hl.complete_unique hf hk ⟨i,mem_sliders.mpr ⟨hi,ho⟩⟩ W
  have hf' := r.complete_fit W d
  have hs' := r.rates_allowed d
  refine ⟨r.rates d i,⟨_,_,hs',rfl,hf',hd⟩,?_⟩
  rintro a ⟨σ,v,hs,rfl,hfit,hp⟩
  have hs0 : r.SlideRate (σ - r.rates d) :=
    fun j hj hn => by simp [hs j hj hn,hs' j hj hn]
  have hv0 : r.Fit 0 (σ - r.rates d) (v - r.complete (W,d)) := by
    intro j hj
    simp [hfit j hj,hf' j hj,rate,sub_smul]
  have hz := (hl _ _ hs0 hv0 (hp.sub hd)).1 i hi
  exact sub_eq_zero.mp hz

/-- A common rank bound. U parametrizes support velocities and Y encodes
their side conditions. No independence of the side conditions is assumed. -/
theorem Locked.rank {U Y : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (hl : r.Locked) (hf : r.Full) (hk : r.K ⊆ r.V)
    (W : U →ₗ[ℝ] (L → Plane)) (B : U →ₗ[ℝ] Y)
    (h : ∀ a : U, B a = 0 → ∀ σ v, r.SlideRate σ → r.Fit (W a) σ v →
      Parallel r.z v r.E → a = 0) :
    finrank ℝ U + r.sliders.card ≤ finrank ℝ Y + 1 := by
  let F := (rows r.z r.E).comp r.complete
  let G : U × r.Aux →ₗ[ℝ] Y × (↥r.E → ℝ) :=
    (B.comp (LinearMap.fst ℝ U r.Aux)).prod (F.comp (W.prodMap LinearMap.id))
  have hi : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,d⟩ he
    have hb : B a = 0 := congrArg Prod.fst he
    have hp : F (W a,d) = 0 := congrArg Prod.snd he
    have ha := h a hb _ _ (r.rates_allowed d) (r.complete_fit (W a) d) (rows_zero.mp hp)
    subst a
    rw [map_zero] at hp
    have hd := (injective_iff_map_eq_zero _).mp hl.inj d hp
    subst d
    rfl
  have hn := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,dim_aux,finrank_prod,hf.dim_rods hk] at hn
  omega

end Trial
end GP

