import GPEven.FlexTrident
import GPEven.MoveCompare

/-!
# The two leaves of an axis-parallel rod

A coordinate constant on the two leaves must be strictly between its two
support levels. Every supporting label is used with positive weight. Thus
both leaves are on open edges, and the active bases vary in this coordinate.
-/
noncomputable section
namespace GP.Even.Flex
open GP135 Motion Trial Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
    {r : Trial L} {p : Plane →ₗ[ℝ] ℝ} {F : Finset ℕ}

theorem projection_gt {l : ℝ} (hr : r.Valid u) (hn : r.Trim)
    (bound : ∀ i ∈ r.s, l ≤ p (r.x i)) {b : L} (hb : b ∈ r.s) (hlt : l < p (r.x b)) :
    ∃ i ∈ r.K, l < p (r.z i) := by
  obtain ⟨i,hi,hu⟩ := hn.used b hb
  refine ⟨i,hi,?_⟩
  rw [hr.placed i hi]
  rcases hn.norm i hi with ⟨a,ha⟩|hop
  · rw [ha] at hu ⊢
    have hab : a = b := hu.elim (fun e => e) (fun e => e)
    rwa [Pin.vertex_pt,hab]
  obtain ⟨ha,hb',_⟩ := hr.pin i hi
  have hx := bound _ ha
  have hy := bound _ hb'
  have h₁ := hop.2.1
  have h₂ := sub_pos.mpr hop.2.2
  simp only [Pin.pt,AffineMap.lineMap_apply_module,map_add,map_smul,smul_eq_mul]
  rcases hu with h|h
  · rw [←h] at hlt
    linarith only [mul_lt_mul_of_pos_left hlt h₂,mul_le_mul_of_nonneg_left hy h₁.le]
  rw [←h] at hlt
  linarith only [mul_lt_mul_of_pos_left hlt h₁,mul_le_mul_of_nonneg_left hx h₂.le]

theorem Flat.diff (h : Flat r p) (hp : Binary r p) (hr : r.Valid u) (hn : r.Trim)
    (i : ℕ) (hi : i ∈ r.K) (j : L) (hj : j ∈ r.s) : p (r.z i) ≠ p (r.x j) := by
  obtain ⟨d,he⟩ := h
  obtain ⟨a,ha,b,hb,hgap,levels⟩ := hp
  have hgt : p (r.x a) < p (r.x b) := by linarith only [hgap]
  have hmin : ∀ k ∈ r.s, p (r.x a) ≤ p (r.x k) := by
    intro k hk
    rcases levels k hk with e | e <;> rw [e]; exact hgt.le
  have hmax : ∀ k ∈ r.s, -p (r.x b) ≤ (-p) (r.x k) := by
    intro k hk
    rw [LinearMap.neg_apply,neg_le_neg_iff]
    rcases levels k hk with e | e <;> rw [e]; exact hgt.le
  obtain ⟨k,hk,hlo⟩ := projection_gt hr hn hmin hb hgt
  obtain ⟨m,hm,hup⟩ := projection_gt hr hn hmax ha (by simpa using neg_lt_neg hgt)
  rw [he k hk] at hlo
  rw [LinearMap.neg_apply,he m hm,neg_lt_neg_iff] at hup
  rw [he i hi]
  rcases levels j hj with e | e
  · exact e ▸ hlo.ne'
  exact e ▸ hup.ne

theorem Flat.open_pins (h : Flat r p) (hp : Binary r p) (hr : r.Valid u) (hn : r.Trim)
    (i : ℕ) (hi : i ∈ r.K) : (r.P i).Open ∧ p (r.baseVec i) ≠ 0 := by
  have hd := h.diff hp hr hn i hi _ (hr.pin i hi).1
  have hne : p (r.baseVec i) ≠ 0 := by
    intro hzero
    rw [baseVec,map_sub,sub_eq_zero] at hzero
    apply hd
    rw [hr.placed i hi]
    simp only [Pin.pt,AffineMap.lineMap_apply_module,map_add,map_smul,smul_eq_mul,hzero]
    ring
  refine ⟨?_,hne⟩
  rcases hn.norm i hi with ⟨a,ha⟩|ho
  · exact (hne (by simp [baseVec,ha,Pin.vertex])).elim
  exact ho

theorem Flat.free (h : Flat r p) (hp : Binary r p) (hr : r.Valid u) (hn : r.Trim)
    (hf : FreeSet u v W r F) (hk : r.k = 2) (hv : r.V ⊆ r.K) (ht : GTree r.V r.E) :
    ∃ i ∈ F, p (r.baseVec i) ≠ 0 ∧
      ∀ j ∈ neighbors r.E i, p (r.z i-r.z j) = 0 := by
  have hs : r.sliders = r.K := by
    ext i
    exact ⟨fun hi => (Trial.mem_sliders.mp hi).1,fun hi =>
      Trial.mem_sliders.mpr ⟨hi,(h.open_pins hp hr hn i hi).1⟩⟩
  have hh := hf.lost
  rw [hs,show r.K.card = 2 from hk] at hh
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.card by omega)
  have hm := (Trial.mem_sliders.mp (hf.sub hi)).1
  refine ⟨i,hi,(h.open_pins hp hr hn i hm).2,?_⟩
  intro j hj
  obtain ⟨d,he⟩ := h
  rw [map_sub,he i hm,he j (hv (ht.neighbor_mem hj)),sub_self]

theorem Rods.mixed {f : Axes} (h : Rods r f) (hx : Box u r f) (hr : r.Valid u)
    (hn : r.Trim) (hm : MildFull r) (ht : GTree r.V r.E) (hb : r.Balanced)
    (hf : FreeSet u v W r F) :
    ∃ i ∈ F, ∀ j ∈ neighbors r.E i,
      f.p (r.z i-r.z j)*f.q (r.baseVec i) + f.q (r.z i-r.z j)*f.p (r.baseVec i) ≠ 0 := by
  obtain ⟨hk,hv⟩ := h.two hm hb
  rcases h.flat hm hb ht with h₁|h₂
  · obtain ⟨i,hi,hb,hp⟩ := h₁.free hx.p hr hn hf hk hv ht
    refine ⟨i,hi,?_⟩
    intro j hj
    have hq := (f.nonzero (sub_ne_zero.mpr (hm.pos_adj hj))).resolve_left
      (not_ne_iff.mpr (hp j hj))
    rw [hp j hj,zero_mul,zero_add]
    exact mul_ne_zero hq hb
  obtain ⟨i,hi,hb,hq⟩ := h₂.free hx.q hr hn hf hk hv ht
  refine ⟨i,hi,?_⟩
  intro j hj
  have hp := (f.nonzero (sub_ne_zero.mpr (hm.pos_adj hj))).resolve_right
    (not_ne_iff.mpr (hq j hj))
  rw [hq j hj,zero_mul,add_zero]
  exact mul_ne_zero hp hb

end GP.Even.Flex
