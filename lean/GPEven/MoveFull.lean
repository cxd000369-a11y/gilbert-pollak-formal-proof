import GP.MotionBalance

/-!
# Full trivalent trees including a single rod, GP-199 §§4.3–4.5

The ordinary trial API singles out at least three leaves. Here the exceptional
two-leaf case must remain in the comparison. Its space of internal velocities
is zero dimensional, and the sole compatibility row is the rod row.
-/

noncomputable section
namespace GP.Even
open GP135 Motion Finset Module
open scoped RealInnerProductSpace

variable {L : Type}

/-- Every internal degree is three, all marked vertices are leaves,
and all tree rods are positive. This includes the two-leaf tree. -/
structure MildFull (r : Trial L) : Prop where
  pos : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2
  edges : r.E.card + 1 = r.V.card
  count : r.I.card + 2 = r.k
  leaf : ∀ i ∈ r.K, (neighbors r.E i).card = 1
  inner : ∀ i ∈ r.I, (neighbors r.E i).card = 3

namespace MildFull
variable {r : Trial L}

theorem of_full (h : r.Full) : MildFull r :=
  ⟨h.pos, h.edges, h.count, h.leaf, h.inner⟩

theorem full (h : MildFull r) (hm : 3 ≤ r.k) : r.Full :=
  ⟨hm, h.pos, h.edges, h.count, h.leaf, h.inner⟩

theorem two_le (h : MildFull r) : 2 ≤ r.k := h.count ▸ Nat.le_add_left _ _

theorem pos_adj (h : MildFull r) {i j : ℕ} (hj : j ∈ neighbors r.E i) :
    r.z i ≠ r.z j := by
  rcases mem_neighbors.mp hj with h'|h'
  · exact h.pos _ h'
  exact (h.pos _ h').symm

theorem dim_rods (h : MildFull r) (hk : r.K ⊆ r.V) :
    finrank ℝ (↥r.E → ℝ) = 2 * r.I.card + 1 := by
  rw [dim_scalar]
  have he := h.edges
  have hc : r.I.card + 2 = r.K.card := h.count
  have hs : r.I.card + r.K.card = r.V.card := card_sdiff_add_card_eq_card hk
  omega

theorem fixed (h : MildFull r) (hb : r.Balanced) (ht : GTree r.V r.E) {v : ℕ → Plane}
    (hp : Parallel r.z v r.E) (hz : ∀ i ∈ r.K, v i = 0) : ∀ i ∈ r.V, v i = 0 := by
  by_cases hm : 3 ≤ r.k
  · exact hb.fixed (h.full hm) ht hp hz
  have hI : r.I = ∅ := card_eq_zero.mp (by have := h.count; omega)
  intro i hi
  apply hz
  by_contra hn
  have hi' : i ∈ r.I := mem_sdiff.mpr ⟨hi,hn⟩
  simp [hI] at hi'

/-- GP-199 (4.2). The rod parallelism equations can be solved exactly for
a prescribed leaf velocity field iff the single weighted row vanishes. -/
theorem compatible (h : MildFull r) (hb : r.Balanced) (ht : GTree r.V r.E)
    (hk : r.K ⊆ r.V) (v : ℕ → Plane) :
    (∃ w : ℕ → Plane, (∀ i ∈ r.K, w i = v i) ∧ Parallel r.z w r.E) ↔
      ∑ i ∈ r.K, ⟪spin (r.tip i),v i⟫ = 0 := by
  by_cases hm : 3 ≤ r.k
  · exact hb.compatible (h.full hm) ht hk v
  constructor
  · rintro ⟨w,hw,hp⟩
    have he := (hb.flux ht hk w).symm
    rw [rows_zero.mpr hp,map_zero] at he
    exact (sum_congr rfl (fun i hi => congrArg (fun y => ⟪spin (r.tip i), y⟫) (hw i hi))).symm.trans he
  intro he
  refine ⟨v,fun _ _ => rfl,?_⟩
  have hE : r.E.card = 1 := by
    have ha := h.dim_rods hk
    rw [dim_scalar] at ha
    have := h.count
    omega
  obtain ⟨e,hs⟩ := card_eq_one.mp hE
  have hflux' : r.weighted (rows r.z r.E v) = 0 := (hb.flux ht hk v).trans he
  let p : ↥r.E := ⟨e,by simp [hs]⟩
  have hp : ∀ q : ↥r.E, q = p := by
    intro q
    apply Subtype.ext
    simpa only [hs,mem_singleton] using q.property
  change (∑ d : ↥r.E, (dist (r.z d.val.1) (r.z d.val.2))⁻¹ * rows r.z r.E v d) = 0 at hflux'
  rw [sum_eq_single_of_mem p (mem_univ _) (by intro a _ ha; exact False.elim (ha (hp a)))] at hflux'
  rw [← rows_zero]
  funext a
  rw [hp a]
  exact (mul_eq_zero.mp hflux').resolve_left (inv_ne_zero (dist_pos.mpr (h.pos p.val p.property)).ne')

end MildFull
end GP.Even
