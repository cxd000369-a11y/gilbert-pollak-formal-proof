import GP.Base

/-! §2.1. Intersections of tight segments. A squared distance identity also
handles the equality case of the nearest-endpoint argument, so no separate
case split on collinear lines is necessary. -/

noncomputable section
namespace GP
open GP135

variable {L : Type} {u : Ultra L} {s : Finset L} {x : L → Plane}

theorem Spaced.injOn (hx : Spaced u s x) : Set.InjOn x s := by
  intro i hi j hj he
  by_contra h
  have ht := (u.pos h).trans_le (hx i hi j hj)
  rw [he, dist_self] at ht
  exact lt_irrefl _ ht

theorem Spaced.two_step (hx : Spaced u s x) {i j k : L} (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (ht : dist (x i) (x j) = u.d i j) :
    dist (x i) (x j) ≤ dist (x k) (x i) ∨ dist (x i) (x j) ≤ dist (x k) (x j) := by
  rw [ht, dist_comm (x k) (x i), ← le_max_iff]
  exact (u.tri i j k).trans (max_le_max (hx i hi k hk) (hx k hk j hj))

/-- The variance identity for a segment in the Euclidean plane. -/
theorem dist_line_sq (X A B : Plane) (t : ℝ) :
    dist X (AffineMap.lineMap A B t) ^ 2 =
      (1-t) * dist X A ^ 2 + t * dist X B ^ 2 - t * (1-t) * dist A B ^ 2 := by
  rw [AffineMap.lineMap_apply_module]
  simp only [dist_eq_norm, norm_sub_sq_real, inner_add_right, norm_add_sq_real,
    real_inner_smul_right, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

namespace Pin

def rev (P : Pin L) : Pin L := ⟨P.b,P.a,1-P.t⟩

@[simp] theorem rev_a (P : Pin L) : P.rev.a = P.b := rfl
@[simp] theorem rev_b (P : Pin L) : P.rev.b = P.a := rfl
@[simp] theorem rev_t (P : Pin L) : P.rev.t = 1 - P.t := rfl
@[simp] theorem rev_rev (P : Pin L) : P.rev.rev = P := by
  cases P
  simp [rev]

@[simp] theorem rev_pt (P : Pin L) (x : L → Plane) : P.rev.pt x = P.pt x := by
  simp only [pt, rev_a, rev_b, rev_t, AffineMap.lineMap_apply_module,
    sub_sub_cancel, add_comm]

@[simp] theorem rev_cost [Fintype L] [DecidableEq L] (P : Pin L) (f : Fees u)
    (B : Finset L) : P.rev.cost f B = P.cost f B := by
  simp only [cost, rev_a, rev_b, rev_t, sub_sub_cancel, add_comm]

variable {P : Pin L}

theorem Valid.rev (hp : P.Valid u s x) : P.rev.Valid u s x := by
  refine ⟨hp.2.1,hp.1,?_,?_,?_⟩
  · rw [rev_a, rev_b, dist_comm, hp.2.2.1, u.symm]
  · exact sub_nonneg.mpr hp.2.2.2.2
  · exact sub_le_self _ hp.2.2.2.1

theorem Open.rev (hop : P.Open) : P.rev.Open := by
  exact ⟨hop.1.symm,sub_pos.mpr hop.2.2,sub_lt_self _ hop.2.1⟩

theorem Valid.dist_a (hp : P.Valid u s x) :
    dist (P.pt x) (x P.a) = P.t * dist (x P.a) (x P.b) := by
  rw [pt, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hp.2.2.2.1]

theorem Valid.dist_b (hp : P.Valid u s x) :
    dist (P.pt x) (x P.b) = (1 - P.t) * dist (x P.a) (x P.b) := by
  rw [pt, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.2.2.2)]

theorem Valid.endpoint (hp : P.Valid u s x) (h : ¬ P.Open) :
    P.pt x = x P.a ∨ P.pt x = x P.b := by
  by_cases ha : P.a = P.b
  · left
    simp [pt, ha]
  have he : P.t = 0 ∨ P.t = 1 := by
    rcases hp.2.2.2.1.eq_or_lt with ht|ht
    · exact .inl ht.symm
    rcases hp.2.2.2.2.eq_or_lt with hy|hy
    · exact .inr hy
    exact False.elim (h ⟨ha,ht,hy⟩)
  rcases he with he|he <;> simp [pt,he]

end Pin

theorem noVertex (hx : Spaced u s x) {P : Pin L} (hp : P.Valid u s x)
    (hop : P.Open) {i : L} (hi : i ∈ s) : P.pt x ≠ x i := by
  have ht := hx.two_step hp.1 hp.2.1 hi hp.2.2.1
  have hl : 0 < dist (x P.a) (x P.b) := by rw [hp.2.2.1]; exact u.pos hop.1
  intro he
  rw [← he, hp.dist_a, hp.dist_b] at ht
  rcases ht with ht|ht
  · exact not_le.mpr (mul_lt_of_lt_one_left hl hop.2.2) ht
  · exact not_le.mpr (mul_lt_of_lt_one_left hl (sub_lt_self _ hop.2.1)) ht

/-- If the opposite endpoint is far, the near endpoint is no farther
than any other support. At equality that support is the near endpoint. -/
private theorem near_left (hx : Spaced u s x) {P : Pin L} (hp : P.Valid u s x)
    (hop : P.Open) {i : L} (hi : i ∈ s)
    (hnear : dist (P.pt x) (x i) ≤ dist (P.pt x) (x P.a))
    (hfar : dist (x P.a) (x P.b) ≤ dist (x i) (x P.b)) : i = P.a := by
  apply hx.injOn hi hp.1
  by_contra he
  have hlt := mul_pos (sub_pos.mpr hop.2.2) (sq_pos_of_pos (dist_pos.mpr he))
  have hb := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hfar) hop.2.1.le
  have ha := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hnear
  rw [hp.dist_a, dist_comm (P.pt x), Pin.pt, dist_line_sq] at ha
  linarith only [ha, hb, hlt]

theorem nearest_endpoint (hx : Spaced u s x) {P : Pin L} (hp : P.Valid u s x)
    (hop : P.Open) {i : L} (hi : i ∈ s)
    (hnear : dist (P.pt x) (x i) ≤ min (dist (P.pt x) (x P.a)) (dist (P.pt x) (x P.b))) :
    i = P.a ∨ i = P.b := by
  rcases le_min_iff.mp hnear with ⟨ha,hb⟩
  rcases hx.two_step hp.1 hp.2.1 hi hp.2.2.1 with h|h
  · right
    apply near_left hx hp.rev hop.rev hi
    · simpa only [Pin.rev_pt, Pin.rev_a] using hb
    · rw [Pin.rev_a, Pin.rev_b, dist_comm (x P.b)]
      exact h
  · exact .inl (near_left hx hp hop hi ha h)

private theorem cancel_line {A B C : Plane} {t : ℝ} (ht : t ≠ 0)
    (he : AffineMap.lineMap A B t = AffineMap.lineMap A C t) : B = C := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at he
  exact smul_right_injective Plane ht (add_left_cancel he)

private theorem meet_time_le (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (hop : P.Open) (hoq : Q.Open)
    (he : P.pt x = Q.pt x) (ha : P.a = Q.a) : P.t ≤ Q.t := by
  by_contra! h
  let R : Pin L := ⟨Q.a, Q.b, Q.t / P.t⟩
  have hro : R.Open := ⟨hoq.1, div_pos hoq.2.1 hop.2.1, (div_lt_one hop.2.1).mpr h⟩
  have hr : R.Valid u s x := ⟨hq.1,hq.2.1,hq.2.2.1,hro.2.1.le,hro.2.2.le⟩
  apply noVertex hx hr hro hp.2.1
  apply cancel_line (A := x Q.a) hop.2.1.ne'
  change AffineMap.lineMap (x Q.a) (AffineMap.lineMap (x Q.a) (x Q.b) (Q.t / P.t)) P.t =
    AffineMap.lineMap (x Q.a) (x P.b) P.t
  rw [AffineMap.lineMap_lineMap_right, mul_div_cancel₀ _ hop.2.1.ne']
  simpa only [Pin.pt, ha] using he.symm

private theorem meet_same (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (hop : P.Open) (hoq : Q.Open)
    (he : P.pt x = Q.pt x) (ha : P.a = Q.a) : P = Q := by
  have ht := le_antisymm (meet_time_le hx hp hq hop hoq he ha)
    (meet_time_le hx hq hp hoq hop he.symm ha.symm)
  have hb : P.b = Q.b := by
    apply hx.injOn hp.2.1 hq.2.1
    apply cancel_line (A := x Q.a) hoq.2.1.ne'
    simpa only [Pin.pt, ha, ht] using he
  exact Pin.mk.injEq P.a P.b P.t Q.a Q.b Q.t ▸ (show P.a=Q.a ∧ P.b=Q.b ∧ P.t=Q.t from ⟨ha,hb,ht⟩)

/-- At a common interior point, the segment with the smaller endpoint
distance has an endpoint in common with the other one. -/
private theorem meet_min (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (hop : P.Open) (hoq : Q.Open)
    (he : P.pt x = Q.pt x)
    (h : min (dist (P.pt x) (x P.a)) (dist (P.pt x) (x P.b)) ≤
      min (dist (Q.pt x) (x Q.a)) (dist (Q.pt x) (x Q.b))) : P = Q ∨ P = Q.rev := by
  rw [he] at h
  rcases min_le_iff.mp h with h|h
  · rcases nearest_endpoint hx hq hoq hp.1 h with ha|ha
    · exact .inl (meet_same hx hp hq hop hoq he ha)
    · exact .inr (meet_same hx hp hq.rev hop hoq.rev (by simp [he]) ha)
  · rcases nearest_endpoint hx hq hoq hp.2.1 h with hb|hb
    · have H := meet_same hx hp.rev hq hop.rev hoq (by simp [he]) hb
      right
      simpa only [Pin.rev_rev] using congrArg Pin.rev H
    · have H := meet_same hx hp.rev hq.rev hop.rev hoq.rev (by simp [he]) hb
      left
      simpa only [Pin.rev_rev] using congrArg Pin.rev H

/-- No crossing and no overlap: a point of an open tight edge has exactly
its two descriptions coming from the two orientations of that same edge. -/
theorem planar (hx : Spaced u s x) {P Q : Pin L} (hp : P.Valid u s x) (hq : Q.Valid u s x)
    (hop : P.Open) (he : P.pt x = Q.pt x) : P = Q ∨ P = Q.rev := by
  have hoq : Q.Open := by
    by_contra hn
    rcases hq.endpoint hn with h|h
    · exact noVertex hx hp hop hq.1 (he.trans h)
    · exact noVertex hx hp hop hq.2.1 (he.trans h)
  rcases le_total (min (dist (P.pt x) (x P.a)) (dist (P.pt x) (x P.b)))
      (min (dist (Q.pt x) (x Q.a)) (dist (Q.pt x) (x Q.b))) with h|h
  · exact meet_min hx hp hq hop hoq he h
  · rcases meet_min hx hq hp hoq hop he.symm h with h|h
    · exact .inl h.symm
    · right
      simpa only [Pin.rev_rev] using congrArg Pin.rev h.symm

end GP
