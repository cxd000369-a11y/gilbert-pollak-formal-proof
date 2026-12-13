import GPEven.RankBlock

/-!
# Componentwise rank estimate

The support velocity is extended by zero off one chosen component, but
the affine slide variables on *all* components remain available. This
yields a lower bound for each component without introducing a quotient type
for the collection of components. The carrier rows are indexed by leaves,
so a repeated carrier does not require an independence assumption.
-/

noncomputable section
namespace GP.Even
open GP135 Motion Finset Module
open scoped RealInnerProductSpace

variable {L : Type} [DecidableEq L] {A : Finset L} {E : Finset (L × L)}
  {r : Trial L} {u v : Ultra L} {W : Finset L} {Z : Set Plane} {F : Finset ℕ}

/-- One transverse row per carrier, to supplement the corresponding
longitudinal row of the tight graph. -/
def baseRows (r : Trial L) (A : Finset L) : (L → Plane) →ₗ[ℝ] (↥(carriers r A) → ℝ) where
  toFun w k := cross (r.x (r.P k).a - r.x (r.P k).b) (w (r.P k).a - w (r.P k).b)
  map_add' a b := by
    funext k
    simp only [Pi.add_apply, ← sub_add_sub_comm, cross_add]
  map_smul' d a := by
    funext k
    simp only [Pi.smul_apply, ← smul_sub, cross_smul, RingHom.id_apply, smul_eq_mul]

namespace Component

variable [Fintype L]

omit [Fintype L] in
theorem tangent (ha : Component r.s E A) (he : TightSet u r.s r.x E) {a : ↥A → Plane}
    (ht : edgeRows r.x (block E A) (pad A a) = 0) :
    Tangent u r.s r.x (pad A a) := by
  apply he.tangent
  funext p
  by_cases hp : p.val.1 ∈ A
  · exact congrFun ht ⟨p.val,mem_filter.mpr ⟨p.property,hp⟩⟩
  have hp' := mt (ha.closed p.val p.property).mpr hp
  change ⟪r.x p.val.1 - r.x p.val.2, pad A a p.val.1 - pad A a p.val.2⟫ = 0
  rw [pad_out a hp,pad_out a hp',sub_zero,inner_zero_right]

theorem translates (ha : Component r.s E A) (he : TightSet u r.s r.x E)
    (hv : r.Valid u) {a : ↥A → Plane} (ht : Tangent u r.s r.x (pad A a))
    (hb : baseRows r A (pad A a) = 0) : Translates r (pad A a) := by
  intro i hi ho
  obtain ⟨hi',hj',hd,_⟩ := hv.pin i hi
  by_cases hp : (r.P i).a ∈ A
  · have hmem : i ∈ carriers r A := mem_filter.mpr ⟨Trial.mem_sliders.mpr ⟨hi,ho⟩,hp⟩
    have hc : cross (r.x (r.P i).a - r.x (r.P i).b) (pad A a (r.P i).a - pad A a (r.P i).b) = 0 :=
      congrFun hb ⟨i,hmem⟩
    have hp' := pythagoras (r.x (r.P i).a - r.x (r.P i).b)
      (pad A a (r.P i).a - pad A a (r.P i).b)
    rw [hc,ht _ hi' _ hj' hd,← dist_eq_norm,hd] at hp'
    have hne := (u.pos ho.1).ne'
    simpa [hne,eq_comm (a := (0 : ℝ)),mul_eq_zero,sub_eq_zero] using hp'
  have hq := mt (ha.tight he hi' hj' hd).mpr hp
  rw [pad_out a hp,pad_out a hq]

theorem lower (ha : Component r.s E A) (he : TightSet u r.s r.x E)
    (h : MotionData u v W r Z F) :
    2 * A.card + F.card ≤ (block E A).card + (carriers r A).card + 3 := by
  obtain ⟨i,hi⟩ := ha.nonempty
  let X : (↥A → Plane) →ₗ[ℝ] (L → Plane) := pad A
  let B := ((edgeRows r.x (block E A)).prod ((baseRows r A).prod (evalPlane i))).comp X
  have ht (a : ↥A → Plane) (hz : B a = 0) : Tangent u r.s r.x (X a) ∧ Translates r (X a) := by
    have h1 := ha.tangent he (a := a) (congrArg Prod.fst hz)
    exact ⟨h1,ha.translates he h.best.toValid h1 (congrArg (fun v => v.2.1) hz)⟩
  have hk (a : ↥A → Plane) (hz : B a = 0) (hc : ∀ i ∈ r.s, ∀ j ∈ r.s,
      dist (r.x i) (r.x j) = u.d i j → X a i = X a j) : a = 0 := by
    have hi' : X a i = 0 := congrArg (fun v => v.2.2) hz
    have go (e : L × L) (h' : e ∈ block E A) : X a e.1 = 0 ↔ X a e.2 = 0 := by
      have hmem := (mem_filter.mp h').1
      obtain ⟨hj,hk⟩ := he.1 e hmem
      rw [hc _ hj _ hk ((he.2.2 _ hj _ hk (he.2.1 _ hmem).1).mpr (.inl hmem))]
    funext j
    exact (pad_in a j.property).symm.trans
      ((ha.link (fun j => X a j = 0) go i hi j j.property).mp hi')
  have hr := h.rank X B ht hk
  rw [dim_plane,finrank_prod,dim_scalar,finrank_prod,dim_scalar,
    show finrank ℝ Plane = 2 from finrank_euclideanSpace_fin] at hr
  omega

end Component

theorem MotionData.edge_lower [Fintype L] (h : MotionData u v W r Z F)
    (he : TightSet u r.s r.x E) (hc : Linked r.s E) :
    2 * r.s.card ≤ E.card + 4 := by
  obtain ⟨i,hi⟩ := h.best.marked
  have ha := Component.all hc he.1 ⟨_,(h.best.pin i hi).1⟩
  have hr := ha.lower he h
  rw [Component.all_block he.1,Component.all_carriers h.best.toValid] at hr
  have := h.free.lost
  omega

end GP.Even
