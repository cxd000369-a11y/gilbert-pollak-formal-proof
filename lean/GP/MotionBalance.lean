import GP.Motion
import GP.Star

/-! Proof of the compatibility equation (7). This part
works for a positive, balanced trivalent tree with arbitrary prescribed
leaf velocities. -/
noncomputable section
namespace GP
open GP135 Motion Finset Module
open scoped RealInnerProductSpace

namespace Motion

theorem cross_inner (a b : Plane) : cross a b = ⟪spin a,b⟫ := by
  simp [cross,spin,PiLp.inner_apply,Fin.sum_univ_two]
  ring

theorem pythagoras (a b : Plane) :
    cross a b ^ 2 + ⟪a,b⟫ ^ 2 = ‖a‖^2 * ‖b‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp [cross,PiLp.inner_apply,Fin.sum_univ_two]
  ring

def across (v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun d := cross d v
  map_add' x y := by simp only [cross,PiLp.add_apply]; ring
  map_smul' c x := smul_cross x v c

theorem two_fixed {a b c v : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hs : a + b + c = 0) (h1 : cross a v = 0) (h2 : cross b v = 0) : v = 0 := by
  have he : a + b = -c := eq_neg_of_add_eq_zero_left hs
  have ht : ‖a+b‖^2 = 1 := by rw [he,norm_neg,hc,one_pow]
  rw [norm_add_sq_real,ha,hb] at ht
  have hangle : ⟪a,b⟫ = -(1:ℝ)/2 := by linarith only [ht]
  have hspan := (arm_pair_independent ha hb hangle).span_eq_top_of_card_eq_finrank
    (by simp [Plane,finrank_euclideanSpace_fin])
  have hz : across v = 0 := by
    apply LinearMap.ext_on_range hspan
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have hh : cross (spin v) v = 0 := by
    change across v _ = 0
    rw [hz]
    rfl
  have hneg : cross (spin v) v = -‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [cross,spin,PiLp.inner_apply,Fin.sum_univ_two]
    ring
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hh,hneg]))

theorem Parallel.fixed {E : Finset (ℕ × ℕ)} {z v : ℕ → Plane} (hp : Parallel z v E)
    {i j : ℕ} (h : j ∈ neighbors E i) (hj : v j = 0) :
    cross (arm (z i) (z j)) (v i) = 0 := by
  unfold arm
  rw [smul_cross]
  suffices cross (z j - z i) (v i) = 0 by rw [this,mul_zero]
  rcases mem_neighbors.mp h with h|h
  · have e : cross (z i - z j) (v i - v j) = 0 := hp _ h
    rw [hj,sub_zero] at e
    rw [← neg_sub, ← neg_one_smul ℝ, smul_cross,e,mul_zero]
  · have e : cross (z j - z i) (v j - v i) = 0 := hp _ h
    rw [hj,zero_sub,← neg_one_smul ℝ,cross_smul] at e
    simpa using e

/-- A nonempty subset of a finite tree cannot have two neighbors within the
subset at every one of its vertices. Peel the last attached leaf. -/
theorem peel {V : Finset ℕ} {E : Finset (ℕ × ℕ)} (ht : GTree V E) (bad : ℕ → Prop)
    (hh : ∀ i ∈ V, bad i → ∃ j k, j ≠ k ∧ MST.Adj E i j ∧ MST.Adj E i k ∧ bad j ∧ bad k) :
    ∀ i ∈ V, ¬bad i := by
  induction ht with
  | single i =>
    intro j hj hb
    obtain ⟨a,b,_,ha,_⟩ := hh _ hj hb
    simp [MST.Adj] at ha
  | @grow V E a b h ha hb ih =>
    have hne : a ≠ b := ne_of_mem_of_not_mem ha hb
    have hn (j : ℕ) (had : MST.Adj (insert (a,b) E) b j) : j = a := by
      rcases had with h'|h'
      · rcases mem_insert.mp h' with he|he
        · exact False.elim (hne (congrArg Prod.fst he).symm)
        exact False.elim (hb (h.rodEnds _ he).1)
      rcases mem_insert.mp h' with he|he
      · exact congrArg Prod.fst he
      exact False.elim (hb (h.rodEnds _ he).2)
    have hn' : ¬bad b := by
      intro h'
      obtain ⟨j,k,hjk,hj,hk,_⟩ := hh b (mem_insert_self _ _) h'
      exact hjk ((hn j hj).trans (hn k hk).symm)
    have back {i j : ℕ} (hi : bad i) (hj : bad j) (had : MST.Adj (insert (a,b) E) i j) :
        MST.Adj E i j := by
      rcases had with h'|h'
      · rcases mem_insert.mp h' with he|he
        · have hjb : j = b := congrArg Prod.snd he
          exact False.elim (hn' (hjb ▸ hj))
        exact .inl he
      rcases mem_insert.mp h' with he|he
      · have hib : i = b := congrArg Prod.snd he
        exact False.elim (hn' (hib ▸ hi))
      exact .inr he
    intro i hi
    rcases mem_insert.mp hi with he|he
    · exact he.symm ▸ hn'
    refine ih ?_ i he
    intro t ht ht'
    obtain ⟨j,k,hjk,hj,hk,hj',hk'⟩ := hh _ (mem_insert_of_mem ht) ht'
    exact ⟨j,k,hjk,back ht' hj' hj,back ht' hk' hk,hj',hk'⟩

end Motion

namespace Trial
variable {L : Type} {r : Trial L}

/-- Each internal node has zero sum of the outgoing unit directions. -/
def Balanced (r : Trial L) : Prop :=
  ∀ i ∈ r.I, ∑ j ∈ neighbors r.E i, arm (r.z i) (r.z j) = 0

theorem Full.pos_adj (hf : r.Full) {i j : ℕ} (hj : j ∈ neighbors r.E i) :
    r.z i ≠ r.z j := by
  rcases mem_neighbors.mp hj with h|h
  · exact hf.pos _ h
  exact (hf.pos _ h).symm

theorem Balanced.fixed (h : r.Balanced) (hf : r.Full) (ht : GTree r.V r.E) {v : ℕ → Plane}
    (hp : Parallel r.z v r.E) (hz : ∀ i ∈ r.K, v i = 0) : ∀ i ∈ r.V, v i = 0 := by
  suffices hzero : ∀ i ∈ r.V, ¬v i ≠ 0 from fun i hi => not_not.mp (hzero i hi)
  apply peel ht (fun i => v i ≠ 0)
  intro i hi hn
  have hI : i ∈ r.I := mem_sdiff.mpr ⟨hi,fun hk => hn (hz i hk)⟩
  obtain ⟨a,b,c,hab,hac,hbc,hset⟩ := card_eq_three.mp (hf.inner i hI)
  have ha : a ∈ neighbors r.E i := by simp [hset]
  have hb : b ∈ neighbors r.E i := by simp [hset]
  have hc : c ∈ neighbors r.E i := by simp [hset]
  have h₁ := arm_norm (hf.pos_adj ha)
  have h₂ := arm_norm (hf.pos_adj hb)
  have h₃ := arm_norm (hf.pos_adj hc)
  have hsum := h i hI
  rw [hset,sum_insert (by simp [hab,hac]),sum_pair hbc,← add_assoc] at hsum
  by_cases va : v a = 0
  · have vb : v b ≠ 0 := fun vb => hn (two_fixed h₁ h₂ h₃ hsum (hp.fixed ha va) (hp.fixed hb vb))
    have vc : v c ≠ 0 := fun vc => hn (two_fixed h₁ h₃ h₂ (by rw [add_right_comm,hsum])
      (hp.fixed ha va) (hp.fixed hc vc))
    exact ⟨b,c,hbc,mem_neighbors.mp hb,mem_neighbors.mp hc,vb,vc⟩
  by_cases vb : v b = 0
  · have vc : v c ≠ 0 := fun vc => hn (two_fixed h₂ h₃ h₁ (by
      rw [add_comm _ (arm (r.z i) (r.z a)),← add_assoc,hsum]) (hp.fixed hb vb) (hp.fixed hc vc))
    exact ⟨a,c,hac,mem_neighbors.mp ha,mem_neighbors.mp hc,va,vc⟩
  exact ⟨a,b,hab,mem_neighbors.mp ha,mem_neighbors.mp hb,va,vb⟩

end Trial

/-- Double-count incident ends in the abstract tree, preserving multiplicities. -/
theorem GTree.incident_sum {V : Finset ℕ} {E : Finset (ℕ × ℕ)} (ht : GTree V E)
    (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ V, ∑ j ∈ neighbors E i, F i j) = ∑ e ∈ E, (F e.1 e.2 + F e.2 e.1) := by
  induction ht with
  | single => simp [neighbors]
  | @grow V E a b h ha hb ih =>
    have hba : a ≠ b := ne_of_mem_of_not_mem ha hb
    have hbn (i : ℕ) : b ∉ neighbors E i := fun hh => hb (h.neighbor_mem hh)
    have hbh : neighbors (insert (a,b) E) b = {a} := by
      ext j
      have hx : ¬ MST.Adj E b j := fun hj => hb (hj.ends h.ends).1
      rw [mem_neighbors]
      simp [MST.Adj,hba,hba.symm] at hx ⊢
      tauto
    have hah : neighbors (insert (a,b) E) a = insert b (neighbors E a) := by
      ext j
      rw [mem_neighbors,mem_insert,mem_neighbors]
      simp [MST.Adj,hba,hba.symm,or_assoc]
    have hout (i : ℕ) (hi : i ∈ V.erase a) :
        neighbors (insert (a,b) E) i = neighbors E i := by
      obtain ⟨hia,hi⟩ := mem_erase.mp hi
      have hib := ne_of_mem_of_not_mem hi hb
      ext j
      simp [mem_neighbors,MST.Adj,hia,hib]
    rw [sum_insert hb,hbh,sum_singleton,← add_sum_erase _ _ ha,hah,
      sum_insert (hbn a),sum_insert (h.fresh hb)]
    rw [sum_congr (s₂ := V.erase a) (g := fun i => ∑ j ∈ neighbors E i, F i j)
      rfl (fun i hi => by rw [hout i hi])]
    rw [← add_sum_erase _ _ ha] at ih
    simp only
    linarith only [ih]

namespace Trial
variable {L : Type} {r : Trial L}

/-- At a leaf this is exactly the direction of its incoming rod. -/
def tip (r : Trial L) (i : ℕ) : Plane :=
  ∑ j ∈ neighbors r.E i, arm (r.z j) (r.z i)

theorem tip_eq {i j : ℕ} (hn : neighbors r.E i = {j}) :
    r.tip i = arm (r.z j) (r.z i) := by simp [tip,hn]

theorem Balanced.tip (h : r.Balanced) {i : ℕ} (hi : i ∈ r.I) : r.tip i = 0 := by
  unfold Trial.tip
  have he (j : ℕ) : arm (r.z j) (r.z i) = -arm (r.z i) (r.z j) := by
    rw [arm,arm,dist_comm,← smul_neg,neg_sub]
  simp_rw [he, sum_neg_distrib,h i hi,neg_zero]

def weighted (r : Trial L) : (↥r.E → ℝ) →ₗ[ℝ] ℝ where
  toFun b := ∑ e : ↥r.E, (dist (r.z e.val.1) (r.z e.val.2))⁻¹ * b e
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' c b := by simp [mul_sum,mul_left_comm]

theorem weighted_rows (r : Trial L) (ht : GTree r.V r.E) (v : ℕ → Plane) :
    r.weighted (rows r.z r.E v) = ∑ i ∈ r.V, cross (r.tip i) (v i) := by
  let F := fun i j => cross (arm (r.z j) (r.z i)) (v i)
  have hs (i) : cross (r.tip i) (v i) = ∑ j ∈ neighbors r.E i, F i j :=
    map_sum (across (v i)) _ _
  rw [sum_congr rfl (fun i _ => hs i),ht.incident_sum]
  rw [sum_subtype r.E (p := fun e => e ∈ r.E) (fun _ => Iff.rfl)]
  change (∑ e : ↥r.E, (dist (r.z e.val.1) (r.z e.val.2))⁻¹ *
      cross (r.z e.val.1 - r.z e.val.2) (v e.val.1 - v e.val.2)) = _
  apply sum_congr rfl
  intro e _
  unfold F arm
  rw [smul_cross,smul_cross,dist_comm (r.z e.val.2),← neg_sub (r.z e.val.1) (r.z e.val.2),
    ← neg_one_smul ℝ,smul_cross]
  simp only [cross,PiLp.sub_apply]
  ring

/-- The sum of the transverse components over the rods equals the single
leaf expression in (7), by balance at every internal node. -/
theorem Balanced.flux (h : r.Balanced) (ht : GTree r.V r.E) (hk : r.K ⊆ r.V) (v : ℕ → Plane) :
    r.weighted (rows r.z r.E v) = ∑ i ∈ r.K, ⟪spin (r.tip i), v i⟫ := by
  rw [r.weighted_rows ht v,← sum_sdiff hk]
  have hi : ∑ i ∈ r.V \ r.K, cross (r.tip i) (v i) = 0 :=
    sum_eq_zero fun _ hj => by simp [h.tip hj,cross]
  rw [hi,zero_add]
  exact sum_congr rfl fun _ _ => cross_inner _ _

def internalRows (r : Trial L) : (↥r.I → Plane) →ₗ[ℝ] (↥r.E → ℝ) :=
  (rows r.z r.E).comp (pad r.I)

theorem Full.weighted_surj (hf : r.Full) (hk : r.K ⊆ r.V) : Function.Surjective r.weighted := by
  have hc := hf.dim_rods hk
  rw [dim_scalar] at hc
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < r.E.card from by omega)
  intro a
  let p : ↥r.E := ⟨e,he⟩
  let b : ↥r.E → ℝ := fun d => if d = p then dist (r.z e.1) (r.z e.2) * a else 0
  refine ⟨b,?_⟩
  change (∑ d : ↥r.E, (dist (r.z d.val.1) (r.z d.val.2))⁻¹ * b d) = a
  rw [sum_eq_single_of_mem p (mem_univ p) (by intro d _ hd; simp [b,hd])]
  simp only [b,if_true]
  exact inv_mul_cancel_left₀ (dist_pos.mpr (hf.pos e he)).ne' a

theorem Balanced.image (h : r.Balanced) (hf : r.Full) (ht : GTree r.V r.E)
    (hk : r.K ⊆ r.V) : LinearMap.range r.internalRows = LinearMap.ker r.weighted := by
  have h0 (w : ↥r.I → Plane) (i : ℕ) (hi : i ∈ r.K) : pad r.I w i = 0 :=
    pad_out w (fun he => (mem_sdiff.mp he).2 hi)
  have hinj : Function.Injective r.internalRows := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hp : Parallel r.z (pad r.I w) r.E := rows_zero.mp hw
    have hh := h.fixed hf ht hp (h0 w)
    funext i
    exact (pad_in w i.property).symm.trans (hh i (mem_sdiff.mp i.property).1)
  apply Submodule.eq_of_le_of_finrank_le
  · intro b hb
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hb
    rw [LinearMap.mem_ker, internalRows,LinearMap.comp_apply,h.flux ht hk]
    exact sum_eq_zero fun i hi => by rw [h0 w i hi,inner_zero_right]
  rw [LinearMap.finrank_range_of_inj hinj,dim_plane]
  have he := r.weighted.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hf.weighted_surj hk),finrank_top,finrank_self,hf.dim_rods hk] at he
  omega

/-- Formula (7), both directions. The input v prescribes only leaf values.
Every balancing hypothesis is local, and each orientation in E is counted once. -/
theorem Balanced.compatible (h : r.Balanced) (hf : r.Full) (ht : GTree r.V r.E)
    (hk : r.K ⊆ r.V) (v : ℕ → Plane) :
    (∃ w : ℕ → Plane, (∀ i ∈ r.K, w i = v i) ∧ Parallel r.z w r.E) ↔
      ∑ i ∈ r.K, ⟪spin (r.tip i),v i⟫ = 0 := by
  constructor
  · rintro ⟨w,hw,hp⟩
    have he := (h.flux ht hk w).symm
    rw [rows_zero.mpr hp,map_zero] at he
    exact (sum_congr rfl (fun i hi => congrArg (fun y => ⟪spin (r.tip i), y⟫) (hw i hi))).symm.trans he
  intro he
  have hm : rows r.z r.E v ∈ LinearMap.range r.internalRows := by
    rw [h.image hf ht hk,LinearMap.mem_ker,h.flux ht hk,he]
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hm
  refine ⟨v - pad r.I y,?_,?_⟩
  · intro i hi
    rw [Pi.sub_apply,pad_out _ (show i ∉ r.I from fun h' => (mem_sdiff.mp h').2 hi),sub_zero]
  · rw [← rows_zero,map_sub]
    exact sub_eq_zero.mpr hy.symm

end Trial
end GP

