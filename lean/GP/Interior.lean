import GP.InteriorBody
import GP.HullPlane

/-! §5.1. Strict interior by a maximum argument on the abstract tree.
Each nonzero real linear functional increases along some incident rod at
every inner junction, as supplied by GP.star. -/

noncomputable section
namespace GP.Trial
open GP135 MST Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {r : Trial L}
    {E : Finset (L × L)}

private theorem pin_le (hr : r.Valid u) {i : ℕ} (hi : i ∈ r.K) (l : Hull.Form) :
    ∃ a ∈ r.s, l (r.z i) ≤ l (r.x a) := by
  have hp := hr.pin i hi
  rw [hr.placed i hi, Pin.pt, AffineMap.lineMap_apply_module, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases le_total (l (r.x (r.P i).a)) (l (r.x (r.P i).b)) with h|h
  · refine ⟨_,hp.2.1,?_⟩
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.2.2.2.2)]
  · refine ⟨_,hp.1,?_⟩
    linarith only [mul_le_mul_of_nonneg_left h hp.2.2.2.1]

private theorem support_max (hr : r.Valid u) (ht : GTree r.V r.E)
    (hs : ∀ i ∈ r.I, ∀ l : Hull.Form, l ≠ 0 →
      ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j)) (l : Hull.Form) (hl : l ≠ 0) :
    ∃ a ∈ r.s, (∀ i ∈ r.V, l (r.z i) ≤ l (r.x a)) ∧
      ∀ i ∈ r.I, l (r.z i) < l (r.x a) := by
  obtain ⟨k,hk,hmax⟩ := r.V.exists_max_image (fun i => l (r.z i)) (hr.marked.mono hr.sub)
  have hlt (i : ℕ) (hi : i ∈ r.I) : l (r.z i) < l (r.z k) := by
    obtain ⟨j,hj,he⟩ := hs i hi l hl
    exact he.trans_le (hmax j (ht.neighbor_mem hj))
  have hleaf : k ∈ r.K := by
    by_contra hn
    exact lt_irrefl _ (hlt k (mem_sdiff.mpr ⟨hk,hn⟩))
  obtain ⟨a,ha,hle⟩ := pin_le hr hleaf l
  exact ⟨a,ha,fun i hi => (hmax i hi).trans hle,fun i hi => (hlt i hi).trans_le hle⟩

/-- Every unmarked junction, and every point of each open rod, lies
strictly inside the hull in the linear-functional sense. -/
theorem body_inside (hr : r.Valid u) (hf : r.Full) (ht : GTree r.V r.E)
    (hs : ∀ i ∈ r.I, ∀ l : Hull.Form, l ≠ 0 →
      ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j)) :
    ∀ z ∈ r.body, Hull.InsideAll r.s r.x z := by
  intro z hz l hl
  obtain ⟨a,ha,hle,hlt⟩ := support_max hr ht hs l hl
  refine ⟨a,ha,?_⟩
  rcases hz with ⟨i,hi,rfl⟩|⟨i,j,hij,t,ht',rfl⟩
  · exact hlt i hi
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨hi,hj⟩ := hij.ends ht.ends
  rcases hf.inner_end hr hij with hm|hm
  · linarith only [mul_lt_mul_of_pos_left (hlt _ hm) (sub_pos.mpr ht'.2),
      mul_le_mul_of_nonneg_left (hle _ hj) ht'.1.le]
  · linarith only [mul_le_mul_of_nonneg_left (hle _ hi) (sub_nonneg.mpr ht'.2.le),
      mul_lt_mul_of_pos_left (hlt _ hm) ht'.1]

theorem support_three (hr : r.Valid u) (hf : r.Full) (ht : GTree r.V r.E)
    (hs : ∀ i ∈ r.I, ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 →
      ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j)) : 3 ≤ r.s.card := by
  obtain ⟨i,hi⟩ := hf.inner_exists
  exact (body_inside hr hf ht hs _ (inner_in_body r i hi)).card

/-- Input for the simultaneous face count. The original trial supplies
the avoidance hypotheses, separately for junctions and open rods. -/
theorem interior (hr : r.Valid u) (hf : r.Full) (hn : r.Trim) (ht : GTree r.V r.E)
    (hs : ∀ i ∈ r.I, ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 →
      ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j))
    (hi : ∀ i ∈ r.I, ¬ OnGraph u r.s r.x (r.z i))
    (ho : ∀ e ∈ r.E, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ¬ OnGraph u r.s r.x (AffineMap.lineMap (r.z e.1) (r.z e.2) t))
    (he : TightSet u r.s r.x E) :
    ∃ C : Set Plane, IsConnected C ∧ (∀ z ∈ C, ¬ OnDrawing r.s E r.x z) ∧
      SeesAll r.s E r.x C ∧ (∀ z ∈ C, Hull.InsideAll r.s r.x z) ∧ (∀ i ∈ r.I, r.z i ∈ C) :=
  ⟨r.body,body_connected hr hf,fun z hz h => body_avoid hi ho z hz (he.onGraph h),
    seesAll hr hn he hf.leaf_closure,body_inside hr hf ht hs,inner_in_body r⟩

end GP.Trial
