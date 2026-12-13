import GP.MotionBalance
import GP.Surgery

/-! §4.2. Move just one open leaf and compare expansions of squared lengths.
This proves (8) without differentiating the total network functional. -/
noncomputable section
namespace GP
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace

namespace Motion

/-- A linear lower support at a nonzero displacement has the distance slope.
The comparison is needed on both sides of zero. -/
theorem touch {p z d : Plane} {b : ℝ} (hz : z ≠ p)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), dist p z + t*b ≤ dist (p + t • d) z) :
    ⟪arm z p,d⟫ = b := by
  have hl := dist_pos.mpr hz.symm
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < dist p z + t*b :=
    continuousAt_const.eventually_lt (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by simpa using hl)
  let A := 2 * dist p z * (b - ⟪arm z p,d⟫)
  let B := ‖d‖^2 - b^2
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), t*A ≤ t*(t*B) := by
    filter_upwards [h,hp] with t ht hpt
    have hs := (sq_le_sq₀ hpt.le dist_nonneg).mpr ht
    have hid : p + t • d - z = p - z + t • d := by abel
    have he : ⟪p - z,d⟫ = dist p z * ⟪arm z p,d⟫ := by
      rw [dist_comm,← real_inner_smul_left,arm_smul hz]
    rw [dist_eq_norm (p + t • d) z,hid,norm_add_sq_real,real_inner_smul_right,he,
      ← dist_eq_norm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
    unfold A B
    linarith only [hs]
  have he : A = 0 := by
    have hc : ContinuousAt (fun t : ℝ => t * B) 0 := continuousAt_id.mul continuousAt_const
    rcases lt_trichotomy A 0 with ha|ha|ha
    · have hs : ∀ᶠ t in 𝓝 (0 : ℝ), A < t * B :=
        continuousAt_const.eventually_lt hc (by simpa using ha)
      obtain ⟨t,ht,_,_,⟨ht',ht''⟩⟩ := positive_small (hs.and hq)
      exact False.elim (not_lt.mpr ht'' (mul_lt_mul_of_neg_left ht' (neg_neg_of_pos ht)))
    · exact ha
    · have hs : ∀ᶠ t in 𝓝 (0 : ℝ), t * B < A :=
        hc.eventually_lt continuousAt_const (by simpa using ha)
      obtain ⟨t,ht,_,⟨ht',ht''⟩,_⟩ := positive_small (hs.and hq)
      exact False.elim (not_lt.mpr ht'' (mul_lt_mul_of_pos_left ht' ht))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_pos (by norm_num) hl).ne')).symm

end Motion

namespace Trial

def unitAt (i k : ℕ) : ℝ := if k = i then 1 else 0
def moveAt (i : ℕ) (d : Plane) (k : ℕ) : Plane := if k = i then d else 0
def baseVec {L : Type} (r : Trial L) (i : ℕ) := r.x (r.P i).b - r.x (r.P i).a
def baseDir {L : Type} (r : Trial L) (i : ℕ) := arm (r.x (r.P i).a) (r.x (r.P i).b)

variable {L : Type} {r : Trial L} {i j : ℕ}

theorem T_leaf (ht : GTree r.V r.E) (hj : neighbors r.E i = {j}) (d : Plane) (t : ℝ) :
    (r.act 0 (unitAt i) (moveAt i d) t).T - r.T =
      dist (r.z i + t • d) (r.z j) - dist (r.z i) (r.z j) := by
  let z' := move r.z (moveAt i d) t
  have hm (k : ℕ) (hk : k ≠ i) : z' k = r.z k := by simp [z',move,moveAt,hk]
  have hr : total (rest r.E i) z' = total (rest r.E i) r.z := by
    apply sum_congr rfl
    intro e he
    have hn := (mem_filter.mp he).2
    rw [hm e.1 (fun h => hn (.inl h)),hm e.2 (fun h => hn (.inr h))]
  have hji : j ≠ i := by
    intro he
    apply ht.not_mem_neighbors i
    simp [hj,he]
  change total r.E z' - total r.E r.z = _
  rw [ht.star i z',ht.star i r.z,hr,hj,sum_singleton,sum_singleton,hm _ hji,add_sub_add_right_eq_sub]
  simp [z',move,moveAt]

variable [Fintype L] [DecidableEq L] {u : Ultra L} {f : Fees u}

def baseCost (r : Trial L) (f : Fees u) (i : ℕ) :=
  f.p (r.P i).b (r.B i) - f.p (r.P i).a (r.B i)

theorem R_leaf (hi : i ∈ r.K) (f : Fees u) (d : Plane) (t : ℝ) :
    (r.act 0 (unitAt i) (moveAt i d) t).R f - r.R f = t * r.baseCost f i := by
  have hr : (∑ k ∈ r.K.erase i, ((r.P k).slide (unitAt i k) t).cost f (r.B k)) =
      ∑ k ∈ r.K.erase i, (r.P k).cost f (r.B k) := by
    apply sum_congr rfl
    intro k hk
    simp [unitAt,(mem_erase.mp hk).1]
  simp only [R,act,add_sub_add_left_eq_sub]
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun k => (r.P k).cost f (r.B k)) hi,hr,
    add_sub_add_right_eq_sub]
  simp only [unitAt,if_true,Pin.cost,Pin.slide_t,Pin.slide_a,Pin.slide_b,baseCost]
  ring

/-- First-order stationarity along the actual base vector. -/
theorem TopD.stationary (h : r.TopD f) (hv : r.Valid u) (hn : r.Trim) (hf : r.Full)
    (ht : GTree r.V r.E) (hi : i ∈ r.K) (ho : (r.P i).Open) :
    ⟪r.tip i,r.baseVec i⟫ = q * r.baseCost f i := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (hf.leaf i hi)
  have hne := (hf.pos_adj (i := i) (j := j) (by simp [hj])).symm
  have tan : Tangent u r.s r.x 0 := by intro a _ b _ _; simp
  have hs : r.SlideRate (unitAt i) := by
    intro k _ hk
    have hki : k ≠ i := by rintro rfl; exact hk ho
    simp [unitAt,hki]
  have hfit : r.Fit 0 (unitAt i) (moveAt i (r.baseVec i)) := by
    intro k _
    by_cases hki : k = i <;> simp [rate,moveAt,unitAt,hki,baseVec]
  rw [tip_eq hj]
  apply touch hne
  filter_upwards [hv.small hn tan (zero_fixed r) hs hfit] with t hm
  have hh := h _ hm.1 rfl
  unfold D at hh
  have hp := congrArg (q * ·) (R_leaf hi f (r.baseVec i) t)
  dsimp only at hp
  linarith only [hh,hp,T_leaf ht hj (r.baseVec i) t]

/-- Formula (8). The slope is the endpoint cost difference divided by the
length of the tight base. The transverse coefficient has modulus ≥ 1/2. -/
theorem TopD.slope (h : r.TopD f) (hv : r.Valid u) (hn : r.Trim) (hf : r.Full)
    (ht : GTree r.V r.E) (hi : i ∈ r.K) (ho : (r.P i).Open) :
    ⟪r.tip i,r.baseDir i⟫ = q * (r.baseCost f i / u.d (r.P i).a (r.P i).b) ∧
    |⟪r.tip i,r.baseDir i⟫| ≤ q ∧ 1/2 ≤ |⟪spin (r.tip i),r.baseDir i⟫| := by
  obtain ⟨ha,hb,hedge,_⟩ := hv.pin i hi
  have hpos := u.pos ho.1
  have he : ⟪r.tip i,r.baseDir i⟫ = q * (r.baseCost f i / u.d (r.P i).a (r.P i).b) := by
    rw [baseDir,arm,real_inner_smul_right,hedge]
    change _ * ⟪r.tip i,r.baseVec i⟫ = _
    rw [h.stationary hv hn hf ht hi ho,div_eq_mul_inv]
    ring
  have hd : |r.baseCost f i| ≤ u.d (r.P i).a (r.P i).b := by
    rw [baseCost,u.symm]
    exact f.diff _ _ _
  have hbnd : |⟪r.tip i,r.baseDir i⟫| ≤ q := by
    rw [he,abs_mul,abs_of_pos q_pos,abs_div,abs_of_pos hpos]
    exact mul_le_of_le_one_right q_pos.le ((div_le_one hpos).mpr hd)
  refine ⟨he,hbnd,?_⟩
  obtain ⟨j,hj⟩ := card_eq_one.mp (hf.leaf i hi)
  have hu : ‖r.tip i‖ = 1 := by
    rw [tip_eq hj]
    exact arm_norm (hf.pos_adj (i := i) (j := j) (by simp [hj])).symm
  have hx : ‖r.baseDir i‖ = 1 :=
    arm_norm (fun h' => ho.1 (hv.spaced.injOn ha hb h'))
  have hs := pythagoras (r.tip i) (r.baseDir i)
  rw [hu,hx,cross_inner] at hs
  have hq : q^2 = 3/4 := by
    rw [q,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hh := (sq_le_sq₀ (abs_nonneg _) q_pos.le).mpr hbnd
  rw [sq_abs,hq] at hh
  apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
  rw [sq_abs]
  linarith only [hs,hh]

/-- At any D-maximizing balanced record with at most one slide the pure
kernel vanishes. This step only uses the maximum of D. -/
theorem TopD.locked (h : r.TopD f) (hv : r.Valid u) (hn : r.Trim) (hf : r.Full)
    (ht : GTree r.V r.E) (hb : r.Balanced)
    (hone : ∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j) :
    r.Locked := by
  intro σ v hs hfit hp
  have hh := (hb.compatible hf ht hv.sub v).mp ⟨v,fun _ _ => rfl,hp⟩
  have hz : ∀ i ∈ r.K, σ i = 0 := by
    intro k hk
    by_cases ho : (r.P k).Open
    · have hne : ⟪spin (r.tip k),r.baseVec k⟫ ≠ 0 := by
        intro he
        have he' : ⟪spin (r.tip k),r.baseDir k⟫ = 0 := by
          rw [baseDir,arm,real_inner_smul_right]
          exact mul_eq_zero_of_right _ he
        have ht' := (h.slope hv hn hf ht hk ho).2.2
        rw [he',abs_zero] at ht'
        norm_num at ht'
      have hother (j : ℕ) (hj : j ∈ r.K) (hne' : j ≠ k) : ⟪spin (r.tip j),v j⟫ = 0 := by
        have ho' : ¬(r.P j).Open := fun h' => hne' (hone j hj k hk h' ho)
        simp [hfit j hj,rate,hs j hj ho']
      rw [sum_eq_single_of_mem k hk hother,hfit k hk,rate,Pi.zero_apply,zero_add,
        real_inner_smul_right] at hh
      exact (mul_eq_zero.mp hh).resolve_right hne
    exact hs k hk ho
  exact ⟨hz,hb.fixed hf ht hp (fun k hk => by simp [hfit k hk,rate,hz k hk])⟩

/-- The edge lemma in the full paper scope for a positive trivalent
balanced tree. Only global maximality, trimmed supports, distinct leaves
and at most one sliding leaf are used beyond the network geometry. -/
theorem TopD.edge_lemma (h : r.TopD f) (hv : r.Valid u) (hn : r.Trim) (hf : r.Full)
    (ht : GTree r.V r.E) (hb : r.Balanced) (hz : Set.InjOn r.z r.K)
    (hone : ∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j)
    {e : Finset (L × L)} (he : TightSet u r.s r.x e) :
    2 * r.s.card ≤ e.card + 3 ∧ Linked r.s e := by
  have hr : r.Ready f := ⟨hv,hf,hn,hz,h,h.locked hv hn hf ht hb hone⟩
  exact ⟨hr.edge_lower he,hr.linked he⟩

/-- The original optimizer has no free slides by the third choice.
The fixed-leaf velocity kernel vanishes by balance and the tree peel. -/
theorem Best.locked (h : r.Best f) (hn : r.Trim) (hf : r.Full) (ht : GTree r.V r.E)
    (hb : r.Balanced) : r.Locked := by
  intro σ v hs hv hp
  have hσ := h.no_slide hn hf σ v hs hv hp
  exact ⟨hσ, hb.fixed hf ht hp (fun i hi => by simp [hv i hi,rate,hσ i hi])⟩

/-- Apply the compatibility and slope equations (7) and (8) to the
original optimizer before invoking the two connectivity arguments. -/
theorem Best.motion_balanced (h : r.Best f) (hn : r.Trim) (hf : r.Full) (ht : GTree r.V r.E)
    (hb : r.Balanced) (hz : Set.InjOn r.z r.K) {e : Finset (L × L)} (he : TightSet u r.s r.x e) :
    (2 * r.s.card ≤ e.card + 3 ∧ Linked r.s e) ∧
      (∀ i ∈ r.K, ∀ j ∈ r.K, (r.P i).Open → (r.P j).Open → i = j) := by
  have hone := (h.locked hn hf ht hb).one hf h.sub
  exact ⟨TopD.edge_lemma h.maxD h.toValid hn hf ht hb hz hone he,hone⟩

end Trial
end GP

