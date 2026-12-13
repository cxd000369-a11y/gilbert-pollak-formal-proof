import GPEven.MoveSlope

/-!
# Slope comparison for a tied second placement, GP-199 §4.10

Choose the same free leaf in both placements, moving it by opposite signed
amounts. Its two costs sum exactly to twice the original cost. A quadratic
upper support for each distance shows that the directional derivatives of
the two terminal rods agree. The second placement is only a valid trial of
equal length and need not be a counterexample or attain any secondary
extremum.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Trial Finset Filter Topology
open scoped RealInnerProductSpace

private theorem dist_upper {p z : Plane} (hz : z ≠ p) (d : Plane) (t : ℝ) :
    dist (p + t • d) z - dist p z ≤
      t * ⟪arm z p,d⟫ + t^2 * (‖d‖^2 / (2 * dist p z)) := by
  have hl := dist_pos.mpr hz.symm
  have hid : p + t • d - z = p - z + t • d := by abel
  have he : ⟪p - z,d⟫ = dist p z * ⟪arm z p,d⟫ := by
    rw [dist_comm,← real_inner_smul_left,arm_smul hz]
  have hs : dist (p + t • d) z ^ 2 =
      dist p z ^ 2 + 2 * t * (dist p z * ⟪arm z p,d⟫) + t^2 * ‖d‖^2 := by
    rw [dist_eq_norm (p + t • d) z,hid,norm_add_sq_real,real_inner_smul_right,he,
      ← dist_eq_norm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hs,sq_nonneg (dist (p + t • d) z - dist p z)]

private theorem meet_zero {a b c : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (a-b) + t^2*c) : a = b := by
  rcases lt_trichotomy a b with hl | he | hg
  · have hc : ∀ᶠ t in 𝓝 (0 : ℝ), t*c < b-a :=
      (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
        (by simpa using sub_pos.mpr hl)
    obtain ⟨t,ht,_,⟨h',hc'⟩,_⟩ := positive_small (h.and hc)
    linarith only [h',mul_lt_mul_of_pos_left hc' ht]
  · exact he
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), t*c < a-b :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using sub_pos.mpr hg)
  obtain ⟨t,ht,_,⟨_,hc'⟩,h'⟩ := positive_small (h.and hc)
  linarith only [h',mul_lt_mul_of_pos_left hc' ht]

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
  {r : Trial L} {i j : ℕ} {F : Finset ℕ}

private theorem leaf_cost_copy (h : Top u v W r) (hn : r.Trim) (ht : GTree r.V r.E)
    (hi : i ∈ r.K) (ho : (r.P i).Open) (hj : neighbors r.E i = {j})
    {y : L → Plane} {z : ℕ → Plane}
    (hw : ({r with x := y, z := z}).Valid u) (he : ({r with x := y, z := z}).T = r.T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), dist (z i) (z j) +
        (edgeF u v W ((r.P i).slide 1 t) (r.B i) - edgeF u v W (r.P i) (r.B i)) ≤
      dist (z i + t • ({r with x := y, z := z}).baseVec i) (z j) := by
  let s := {r with x := y, z := z}
  have tan : Tangent u s.s s.x 0 := by intro a _ b _ _; simp
  have hs : s.SlideRate (unitAt i) := by
    intro k _ hk
    have hki : k ≠ i := by rintro rfl; exact hk ho
    simp [unitAt,hki]
  have hfit : s.Fit 0 (unitAt i) (moveAt i (s.baseVec i)) := by
    intro k _
    by_cases hki : k = i <;> simp [rate,moveAt,unitAt,hki,baseVec]
  filter_upwards [hw.small ⟨hn.norm,hn.used⟩ tan (zero_fixed s) hs hfit] with t hm
  have hh := h.maxD _ hm.1 rfl rfl W h.parity
  have hbound : defect u v W r = defect u v W s := by
    unfold defect
    change R u v W r - r.T = R u v W r - s.T
    rw [show s.T = r.T from he]
  rw [hbound] at hh
  unfold defect at hh
  change dist (s.z i) (s.z j) +
    (edgeF u v W ((s.P i).slide 1 t) (s.B i) - edgeF u v W (s.P i) (s.B i)) ≤
      dist (s.z i + t • s.baseVec i) (s.z j)
  linarith only [hh,R_leaf (r := s) (i := i) hi u v W (s.baseVec i) t,
    T_leaf (r := s) (i := i) (j := j) ht hj (s.baseVec i) t]

theorem Top.stationary_pair_pos (h : Top u v W r) (hn : r.Trim) (hm : MildFull r)
    (ht : GTree r.V r.E) (hf : FreeSet u v W r F) (hi : i ∈ F)
    {y : L → Plane} {z : ℕ → Plane}
    (hw : ({r with x := y, z := z}).Valid u) (he : ({r with x := y, z := z}).T = r.T)
    (hz : ∀ e ∈ r.E, z e.1 ≠ z e.2) :
    ⟪({r with x := y, z := z}).tip i,({r with x := y, z := z}).baseVec i⟫ =
      ⟪r.tip i,r.baseVec i⟫ := by
  let s := {r with x := y, z := z}
  obtain ⟨hk,ho⟩ := Trial.mem_sliders.mp (hf.sub hi)
  obtain ⟨j,hj⟩ := card_eq_one.mp (hm.leaf i hk)
  have hj' : j ∈ neighbors r.E i := by simp [hj]
  have h1 := (hm.pos_adj hj').symm
  have h2 : z j ≠ z i := by
    rcases mem_neighbors.mp hj' with ha|ha
    · exact (hz _ ha).symm
    exact hz _ ha
  have hg := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) from by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto).eventually
        (h.leaf_cost hn ht hk ho hj)
  change ⟪s.tip i,s.baseVec i⟫ = ⟪r.tip i,r.baseVec i⟫
  rw [tip_eq (r := s) (i := i) (j := j) hj,tip_eq hj]
  change ⟪arm (z j) (z i),s.baseVec i⟫ = ⟪arm (r.z j) (r.z i),r.baseVec i⟫
  apply meet_zero (c := ‖s.baseVec i‖^2 / (2 * dist (z i) (z j)) +
    ‖r.baseVec i‖^2 / (2 * dist (r.z i) (r.z j)))
  filter_upwards [hg,leaf_cost_copy h hn ht hk ho hj hw he,hf.mid i hi 1] with t hg' hl hm'
  linarith only [hg',hl,hm',dist_upper h1 (r.baseVec i) (-t),dist_upper h2 (s.baseVec i) t]

theorem Top.stationary_pair (h : Top u v W r) (hn : r.Trim) (hm : MildFull r)
    (ht : GTree r.V r.E) (hf : FreeSet u v W r F) (hi : i ∈ F)
    {y : L → Plane} {z : ℕ → Plane}
    (hw : ({r with x := y, z := z}).Valid u) (he : ({r with x := y, z := z}).T = r.T)
    (hk : r.k = 2) :
    ⟪({r with x := y, z := z}).tip i,({r with x := y, z := z}).baseVec i⟫ =
      ⟪r.tip i,r.baseVec i⟫ := by
  apply h.stationary_pair_pos hn hm ht hf hi hw he
  have hE : r.E.card = 1 := by
    have ha := hm.dim_rods h.sub
    rw [dim_scalar] at ha
    have := hm.count
    omega
  obtain ⟨d,hd⟩ := card_eq_one.mp hE
  intro e hmem
  have hp := dist_pos.mpr (hm.pos e hmem)
  rw [hd,mem_singleton] at hmem
  subst e
  change total r.E z = total r.E r.z at he
  rw [total,total,hd,sum_singleton,sum_singleton] at he
  exact dist_pos.mp (he.symm ▸ hp)

end GP.Even
