import GP.Chord
import GP.Fees
import GP.Reduce

/-! §2.4 and the trimming step of §3.2. Endpoint limits are processed
after attainment. Only the active support coordinates are restricted.
The label type, full ultrametric and all groups remain fixed. -/

noncomputable section
namespace GP
open GP135 Finset

variable {L : Type} [DecidableEq L] {u : Ultra L} {s : Finset L} {x : L → Plane}

namespace Pin

/-- Replace each endpoint description by the corresponding vertex. -/
def normPin (p : Pin L) : Pin L :=
  if p.a = p.b ∨ p.t = 0 then vertex p.a else if p.t = 1 then vertex p.b else p

theorem Valid.normPin {p : Pin L} (h : p.Valid u s x) :
    p.normPin.Valid u s x ∧ p.normPin.pt x = p.pt x ∧
    ((∃ a, p.normPin = vertex a) ∨ p.normPin.Open) ∧
    (u.d p.normPin.a p.normPin.b)^2 * p.normPin.t * (1-p.normPin.t) =
    (u.d p.a p.b)^2 * p.t * (1-p.t) := by
  unfold Pin.normPin
  by_cases ha : p.a = p.b ∨ p.t = 0
  · rw [if_pos ha]
    refine ⟨vertex_valid h.1,?_,.inl ⟨_,rfl⟩,?_⟩
    · rcases ha with he|he <;> simp [pt,vertex,he]
    · rcases ha with he|he <;> simp [vertex,he,u.self]
  rw [if_neg ha]
  by_cases hb : p.t = 1
  · rw [if_pos hb]
    exact ⟨vertex_valid h.2.1,by simp [pt,vertex,hb],.inl ⟨_,rfl⟩,by simp [vertex,hb]⟩
  rw [if_neg hb]
  exact ⟨h,rfl,.inr ⟨fun hn => ha (.inl hn),
    lt_of_le_of_ne h.2.2.2.1 (fun hn => ha (.inr hn.symm)),lt_of_le_of_ne h.2.2.2.2 hb⟩,rfl⟩

end Pin

namespace Trial

variable [Fintype L] {r : Trial L} {f : Fees u}

/-- The three extremal costs, node count, lengths and mark locations
are preserved under support trimming. -/
theorem Best.trim (h : r.Best f) (ht : GTree r.V r.E) :
    ∃ w : Trial L, w.Best f ∧ w.Trim ∧ GTree w.V w.E := by
  let P : ℕ → Pin L := fun i => (r.P i).normPin
  let S : Finset L := r.K.biUnion fun i => {(P i).a,(P i).b}
  have mem (a : L) : a ∈ S ↔ ∃ i ∈ r.K, (P i).a = a ∨ (P i).b = a := by
    simp [S,eq_comm]
  have hP (i : ℕ) (hi : i ∈ r.K) : (P i).Valid u r.s r.x := (h.pin i hi).normPin.1
  have hS : S ⊆ r.s := by
    intro a ha
    obtain ⟨i,hi,he|he⟩ := (mem a).mp ha
    · exact he ▸ (hP i hi).1
    · exact he ▸ (hP i hi).2.1
  let w : Trial L := {r with P := P, s := S}
  have hw : w.Valid u := by
    refine ⟨h.ends,h.link,h.sub,h.marked,h.groups,h.disj,h.cover,?_,?_,?_⟩
    · exact fun i hi j hj => h.spaced i (hS hi) j (hS hj)
    · intro i hi
      exact ⟨(mem _).mpr ⟨i,hi,.inl rfl⟩,(mem _).mpr ⟨i,hi,.inr rfl⟩,(hP i hi).2.2⟩
    · intro i hi
      exact (h.placed i hi).trans (h.pin i hi).normPin.2.1.symm
  have hR : w.R f = r.R f := by
    refine congrArg (f.H + ·) (sum_congr rfl ?_)
    intro i hi
    exact pin_cost_unique f h.spaced (hP i hi) (h.pin i hi) (h.pin i hi).normPin.2.1 (r.B i)
  have hD : w.D f = r.D f := by rw [D,D,hR]; rfl
  have hA : w.A u = r.A u := sum_congr rfl fun i hi => (h.pin i hi).normPin.2.2.2
  refine ⟨w,h.copy hw rfl hD rfl hA rfl,?_,ht⟩
  exact ⟨fun i hi => (h.pin i hi).normPin.2.2.1,fun a => (mem a).mp⟩

/-- The single-mark cost vanishes exactly. -/
theorem Valid.one_R (h : r.Valid u) (f : Fees u) (hk : r.k = 1) : r.R f = 0 := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hk
  have hB := h.cover
  rw [hi,singleton_biUnion] at hB
  have hp := h.pin i (by simp [hi])
  rw [R,hi,sum_singleton,hB,((r.P i).cost_rules f hp.2.2.2).full,add_neg_cancel]

/-- The two-mark identity uses the original full complement, even for partial supports. -/
theorem Valid.two_R (h : r.Valid u) (f : Fees u) {i j : ℕ} (hne : i ≠ j) (hk : r.K = {i,j}) :
    r.R f = (r.P i).cost f (r.B i) - (r.P j).cost f (r.B i) := by
  have hi : i ∈ r.K := by simp [hk]
  have hj : j ∈ r.K := by simp [hk]
  have hB := h.cover
  rw [hk,biUnion_insert,singleton_biUnion] at hB
  have hc := union_sdiff_cancel_left (h.disj i hi j hj hne)
  rw [hB] at hc
  have he := ((r.P j).cost_rules f (h.pin j hj).2.2.2).compl (r.B i)
  rw [hc] at he
  rw [R,hk,sum_insert (by simpa using hne),sum_singleton]
  linarith only [he]

/-- No trial with fewer than three marks violates the desired bound. -/
theorem Valid.few (h : r.Valid u) (f : Fees u) (hk : r.k ≤ 2) : r.D f ≤ 0 := by
  rw [D,sub_nonpos]
  have hpos : 0 < r.k := card_pos.mpr h.marked
  rcases show r.k = 1 ∨ r.k = 2 from by omega with h₁|h₂
  · rw [h.one_R f h₁,mul_zero]
    exact total_nonneg _ _
  obtain ⟨i,j,hne,he⟩ := card_eq_two.mp h₂
  have hi : i ∈ r.K := by simp [he]
  have hj : j ∈ r.K := by simp [he]
  have hc := chord f h.spaced (h.pin i hi) (h.pin j hj) (r.B i)
  rw [← h.placed i hi,← h.placed j hj] at hc
  rw [h.two_R f hne he]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) q_pos.le).trans
    (hc.trans (h.link.dist_le_total h.ends r.z (h.sub hi) (h.sub hj)))

theorem Best.many (h : r.Best f) : 3 ≤ r.k :=
  Nat.le_of_not_gt fun hk => (not_le_of_gt h.bad) (h.toValid.few f (Nat.le_of_lt_succ hk))

end Trial
end GP

