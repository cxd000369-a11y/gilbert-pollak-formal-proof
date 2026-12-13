import GP.ChordVertex

/-! §2.3. A chord between two moving pins. Linear dependence of three
vectors gives a line through the parameter square, including the case
of parallel sides. The fifth nonnegative coordinate is the scale of the
displacement vector. Its possible zero is included among the boundary cases. -/

noncomputable section
namespace GP
open GP135 Finset

private theorem parallel_direction (V W D : Plane) (hD : D ≠ 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • V - b • W = c • D := by
  let v : Fin 3 → Plane := ![V,W,D]
  have hn : ¬LinearIndependent ℝ v := by
    intro h
    have he := h.fintype_card_le_finrank
    simp [Plane,finrank_euclideanSpace_fin] at he
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  rw [Fin.sum_univ_three] at hg
  change g 0 • V + g 1 • W + g 2 • D = 0 at hg
  refine ⟨g 0, -g 1, -g 2, ?_, ?_⟩
  · by_contra! he
    have hz : g 1 = 0 := neg_eq_zero.mp he.2
    rw [he.1, hz, zero_smul, zero_smul, add_zero, zero_add] at hg
    have hd := (smul_eq_zero.mp hg).resolve_right hD
    fin_cases i
    · exact hi he.1
    · exact hi hz
    · exact hi hd
  · rw [neg_smul, neg_smul, sub_neg_eq_add]
    exact eq_neg_of_add_eq_zero_left hg

/-- First boundary hit along a ray in a positive orthant. -/
private theorem first_hit {ι : Type} [Fintype ι] (y v : ι → ℝ) (hy : ∀ i, 0 < y i)
    (hv : ∃ i, v i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ y i + t * v i) ∧ ∃ i, y i + t * v i = 0 := by
  let S := univ.filter fun i => v i < 0
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun i => y i / (-v i)) hs
  have hneg := (mem_filter.mp hj).2
  have ht := div_pos (hy j) (neg_pos.mpr hneg)
  refine ⟨_, ht, ?_, j, ?_⟩
  · intro i
    rcases lt_or_ge (v i) 0 with hv'|hv'
    · have hbound := (le_div_iff₀ (neg_pos.mpr hv')).mp
        (hmin i (mem_filter.mpr ⟨mem_univ i,hv'⟩))
      linarith only [hbound]
    · exact add_nonneg (hy i).le (mul_nonneg ht.le hv')
  · have he := div_mul_cancel₀ (y j) (neg_ne_zero.mpr hneg.ne)
    linarith only [he]

private theorem hit_square {s u a b : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    ∃ t : ℝ, 0 < t ∧ s + t*a ∈ Set.Icc (0 : ℝ) 1 ∧ u + t*b ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ 1 + t*c ∧ (s+t*a = 0 ∨ s+t*a = 1 ∨ u+t*b = 0 ∨ u+t*b = 1 ∨ 1+t*c = 0) := by
  let y : Fin 5 → ℝ := ![s,1-s,u,1-u,1]
  let v : Fin 5 → ℝ := ![a,-a,b,-b,c]
  have hy : ∀ i, 0 < y i := by
    intro i
    fin_cases i
    · exact hs.1
    · exact sub_pos.mpr hs.2
    · exact hu.1
    · exact sub_pos.mpr hu.2
    · exact one_pos
  have hv : ∃ i, v i < 0 := by
    rcases hab with ha|hb
    · rcases lt_or_gt_of_ne ha with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,neg_neg_of_pos h⟩
    · rcases lt_or_gt_of_ne hb with h|h
      · exact ⟨2,h⟩
      · exact ⟨3,neg_neg_of_pos h⟩
  obtain ⟨t,ht,hn,i,hi⟩ := first_hit y v hy hv
  refine ⟨t,ht,⟨hn 0,?_⟩,⟨hn 2,?_⟩,hn 4,?_⟩
  · have h1 : 0 ≤ 1 - s + t*(-a) := hn 1
    linarith only [h1]
  · have h3 : 0 ≤ 1 - u + t*(-b) := hn 3
    linarith only [h3]
  · fin_cases i
    · exact .inl hi
    · right; left
      change 1 - s + t*(-a) = 0 at hi
      linarith only [hi]
    · exact .inr (.inr (.inl hi))
    · right; right; right; left
      change 1 - u + t*(-b) = 0 at hi
      linarith only [hi]
    · exact .inr (.inr (.inr (.inr hi)))

private theorem interp_abs {C V R c t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hp : q * |C + t*V| ≤ (1+t*c) * R)
    (hm : q * |C + r*(-V)| ≤ (1+r*(-c)) * R) : q * |C| ≤ R := by
  have hp' := mul_le_mul_of_nonneg_left hp hr.le
  have hm' := mul_le_mul_of_nonneg_left hm ht.le
  have h := mul_le_mul_of_nonneg_left (abs_add_le (r*(C+t*V)) (t*(C+r*(-V)))) q_pos.le
  rw [show r*(C+t*V) + t*(C+r*(-V)) = (r+t)*C by ring, abs_mul, abs_mul, abs_mul,
    abs_of_pos (add_pos hr ht), abs_of_pos hr, abs_of_pos ht] at h
  apply le_of_mul_le_mul_left _ (add_pos hr ht)
  linarith only [h,hp',hm']

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {s : Finset L} {x : L → Plane}

theorem Pin.Valid.as_vertex {P : Pin L} (hp : P.Valid u s x) (hn : ¬P.Open) :
    ∃ i ∈ s, P.pt x = x i ∧ ∀ (f : Fees u) (B : Finset L), P.cost f B = f.p i B := by
  by_cases e : P.a = P.b
  · refine ⟨P.a,hp.1,by simp [Pin.pt,e],?_⟩
    intro f B
    rw [Pin.cost,e]
    ring
  rcases hp.2.2.2.1.eq_or_lt with ht|ht
  · exact ⟨P.a,hp.1,by simp [Pin.pt,← ht],by simp [Pin.cost,← ht]⟩
  rcases hp.2.2.2.2.eq_or_lt with hu|hu
  · exact ⟨P.b,hp.2.1,by simp [Pin.pt,hu],by simp [Pin.cost,hu]⟩
  exact (hn ⟨e,ht,hu⟩).elim

private theorem endpoint_left (f : Fees u) (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (B : Finset L) (hn : ¬P.Open) :
    q * |P.cost f B - Q.cost f B| ≤ dist (P.pt x) (Q.pt x) := by
  obtain ⟨i,hi,hx',hc⟩ := hp.as_vertex hn
  rw [hx', hc]
  exact vertex_chord f hx hi hq B

private theorem endpoint_either (f : Fees u) (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (B : Finset L)
    (he : ¬P.Open ∨ ¬Q.Open ∨ P.pt x = Q.pt x) :
    q * |P.cost f B - Q.cost f B| ≤ dist (P.pt x) (Q.pt x) := by
  rcases he with hn|hn|he
  · exact endpoint_left f hx hp hq B hn
  · rw [abs_sub_comm, dist_comm]
    exact endpoint_left f hx hq hp B hn
  · by_cases ho : P.Open
    · rcases planar hx hp hq ho he with h|h <;> simp [h]
    · exact endpoint_left f hx hp hq B ho

private def shifted (P : Pin L) (a t : ℝ) : Pin L := ⟨P.a, P.b, P.t + t*a⟩

omit [Fintype L] [DecidableEq L] in
private theorem shifted_pt (P : Pin L) (a t : ℝ) (x : L → Plane) :
    (shifted P a t).pt x = P.pt x + t • (a • (x P.b - x P.a)) := by
  simp only [shifted, Pin.pt, AffineMap.lineMap_apply_module', add_smul, mul_smul,
    add_right_comm]

private theorem shifted_cost (P : Pin L) (a t : ℝ) (f : Fees u) (B : Finset L) :
    (shifted P a t).cost f B = P.cost f B + t * (a * (f.p P.b B - f.p P.a B)) := by
  simp only [shifted, Pin.cost]
  ring

private theorem ray_estimate (f : Fees u) (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (B : Finset L)
    (hop : P.Open) (hoq : Q.Open) {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (he : a • (x P.b - x P.a) - b • (x Q.b - x Q.a) = c • (P.pt x - Q.pt x)) :
    ∃ t : ℝ, 0 < t ∧
      q * |P.cost f B - Q.cost f B +
        t * (a * (f.p P.b B - f.p P.a B) - b * (f.p Q.b B - f.p Q.a B))| ≤
      (1 + t*c) * dist (P.pt x) (Q.pt x) := by
  obtain ⟨t,ht,hs,hu,hc,hh⟩ := hit_square hop.2 hoq.2 hab c
  have hs' : (shifted P a t).Valid u s x := ⟨hp.1,hp.2.1,hp.2.2.1,hs⟩
  have hu' : (shifted Q b t).Valid u s x := ⟨hq.1,hq.2.1,hq.2.2.1,hu⟩
  have hd : (shifted P a t).pt x - (shifted Q b t).pt x = (1+t*c) • (P.pt x - Q.pt x) := by
    rw [shifted_pt, shifted_pt, add_sub_add_comm, ← smul_sub, he, add_smul, one_smul, mul_smul]
  have hend : ¬(shifted P a t).Open ∨ ¬(shifted Q b t).Open ∨
      (shifted P a t).pt x = (shifted Q b t).pt x := by
    rcases hh with h|h|h|h|h
    · exact .inl (fun ho => ho.2.1.ne' h)
    · exact .inl (fun ho => ho.2.2.ne h)
    · exact .inr (.inl (fun ho => ho.2.1.ne' h))
    · exact .inr (.inl (fun ho => ho.2.2.ne h))
    · exact .inr (.inr (sub_eq_zero.mp (by rw [hd,h,zero_smul])))
  have h := endpoint_either f hx hs' hu' B hend
  rw [dist_eq_norm, hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    shifted_cost, shifted_cost, add_sub_add_comm, ← mul_sub, ← dist_eq_norm] at h
  exact ⟨t,ht,h⟩

/-- §2.3. Every two pins, including degenerate pins at isolated vertices. -/
theorem chord (f : Fees u) (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (B : Finset L) :
    q * |P.cost f B - Q.cost f B| ≤ dist (P.pt x) (Q.pt x) := by
  by_cases he : ¬P.Open ∨ ¬Q.Open ∨ P.pt x = Q.pt x
  · exact endpoint_either f hx hp hq B he
  push_neg at he
  obtain ⟨hop,hoq,hd⟩ := he
  obtain ⟨a,b,c,hab,hdir⟩ :=
    parallel_direction (x P.b - x P.a) (x Q.b - x Q.a) _ (sub_ne_zero.mpr hd)
  obtain ⟨t,ht,hp'⟩ := ray_estimate f hx hp hq B hop hoq hab hdir
  have hdir' : (-a) • (x P.b - x P.a) - (-b) • (x Q.b - x Q.a) =
      (-c) • (P.pt x - Q.pt x) := by
    rw [neg_smul, neg_smul, neg_smul, ← hdir, neg_sub]
    abel
  obtain ⟨r,hr,hm'⟩ := ray_estimate f hx hp hq B hop hoq
    (show -a ≠ 0 ∨ -b ≠ 0 by simpa using hab) hdir'
  apply interp_abs ht hr hp'
  rw [neg_mul,neg_mul] at hm'
  simpa only [neg_sub, neg_sub_neg] using hm'

end GP
