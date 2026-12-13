import GP.Select
import GPEven.Contest
import GPEven.EdgeFeeUnique

/-! The compact comparison in §4. Every abstract index is a natural
number. A change of numbering preserves the exact geometric image. -/
noncomputable section
namespace GP.Even
open GP135 Finset
variable {L : Type} {r : Trial L}

theorem mem_trace {p : Plane} :
    p ∈ trace r ↔ (∃ i ∈ r.V, r.z i = p) ∨
      ∃ e ∈ r.E, p ∈ segment ℝ (r.z e.1) (r.z e.2) :=
  or_congr Iff.rfl mem_rodUnion

theorem trace_sub {Z : Set Plane} :
    trace r ⊆ Z ↔ (∀ i ∈ r.V, r.z i ∈ Z) ∧
      ∀ e ∈ r.E, segment ℝ (r.z e.1) (r.z e.2) ⊆ Z := by
  refine ⟨fun h => ⟨fun i hi => h (Or.inl ⟨i,hi,rfl⟩),
    fun e he p hp => h (Or.inr (mem_rodUnion.mpr ⟨e,he,hp⟩))⟩, ?_⟩
  rintro ⟨hv,he⟩ p hp
  rcases mem_trace.mp hp with ⟨i,hi,rfl⟩ | ⟨e,hh,hp⟩
  · exact hv i hi
  exact he e hh hp

variable [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}

theorem numbered (hr : r.Valid u) (v : Ultra L) (W : Finset L) :
    ∃ w : Trial L, w.Valid u ∧ w.V = range r.V.card ∧ w.k = r.k ∧ w.T = r.T ∧
      R u v W w = R u v W r ∧ w.A u = r.A u ∧
      w.s = r.s ∧ w.x = r.x ∧ trace w = trace r := by
  obtain ⟨φ,ψ,hψ,hinj,hV⟩ := finite_numbering r.V
  have hψK (i : ℕ) (hi : i ∈ r.K) : ψ (φ i) = i := hψ i (hr.sub hi)
  have hK : Set.InjOn φ (↑r.K : Set ℕ) := hinj.mono (coe_subset.mpr hr.sub)
  let w : Trial L := {
    r with V := r.V.image φ
           E := remap φ r.E
           K := r.K.image φ
           B := r.B ∘ ψ
           P := r.P ∘ ψ
           z := r.z ∘ ψ
  }
  refine ⟨w,?_,hV,card_image_of_injOn hK,?_,?_,?_,rfl,rfl,?_⟩
  · refine ⟨hr.ends.remap _,hr.link.remap _,image_mono φ hr.sub,hr.marked.image φ,
      ?_,?_,?_,hr.spaced,?_,?_⟩
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (r.B (ψ (φ i))).Nonempty
      rw [hψK i hi]
      exact hr.groups _ hi
    · intro n hn m hm hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      change Disjoint (r.B (ψ (φ i))) (r.B (ψ (φ j)))
      rw [hψK i hi,hψK j hj]
      exact hr.disj i hi j hj (mt (congrArg φ) hne)
    · apply eq_univ_of_forall
      intro a
      have ha : a ∈ r.K.biUnion r.B := hr.cover.symm ▸ mem_univ a
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp ha
      apply mem_biUnion.mpr
      refine ⟨φ i,mem_image_of_mem _ hi,?_⟩
      change a ∈ r.B (ψ (φ i))
      rw [hψK i hi]
      exact hb
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (r.P (ψ (φ i))).Valid u r.s r.x
      rw [hψK i hi]
      exact hr.pin _ hi
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change r.z (ψ (φ i)) = (r.P (ψ (φ i))).pt r.x
      rw [hψK i hi]
      exact hr.placed _ hi
  · change total (remap φ r.E) (r.z ∘ ψ) = total r.E r.z
    rw [total_remap hr.ends hinj]
    apply sum_congr rfl
    intro e he
    obtain ⟨ha,hb⟩ := hr.ends e he
    simp only [Function.comp_apply,hψ _ ha,hψ _ hb]
  · simp only [R,w,sum_image hK,Function.comp_apply]
    apply congrArg (bound v + ·)
    exact sum_congr rfl fun i hi => by rw [hψK i hi]
  · simp only [Trial.A,w,sum_image hK,Function.comp_apply]
    exact sum_congr rfl fun i hi => by rw [hψK i hi]
  · ext p
    rw [mem_trace,mem_trace]
    apply or_congr
    · constructor
      · rintro ⟨j,hj,hp⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact ⟨i,hi,by simpa only [w,Function.comp_apply,hψ _ hi] using hp⟩
      rintro ⟨i,hi,hp⟩
      exact ⟨φ i,mem_image_of_mem _ hi,by simpa only [w,Function.comp_apply,hψ _ hi] using hp⟩
    constructor
    · rintro ⟨d,hd,hp⟩
      obtain ⟨e,he,rfl⟩ := mem_image.mp hd
      obtain ⟨hi,hj⟩ := hr.ends e he
      exact ⟨e,he,by simpa only [w,Function.comp_apply,hψ _ hi,hψ _ hj] using hp⟩
    rintro ⟨e,he,hp⟩
    obtain ⟨hi,hj⟩ := hr.ends e he
    exact ⟨(φ e.1,φ e.2),mem_image_of_mem (fun d : ℕ × ℕ => (φ d.1, φ d.2)) he,
      by simpa only [w,Function.comp_apply,hψ _ hi,hψ _ hj] using hp⟩

theorem total_bound (h : r.Valid u) (hd : 0 ≤ defect u v W r) : r.T ≤ bound v :=
  (sub_nonneg.mp hd).trans (add_le_of_nonpos_right
    (sum_nonpos fun i hi => edgeF_nonpos u v W (h.pin i hi).2.2.2 (r.B i)))

theorem node_bound (h : r.Valid u) (hd : 0 ≤ defect u v W r)
    {c i : ℕ} (hc : c ∈ r.V) (hi : i ∈ r.V) : dist (r.z i) (r.z c) ≤ bound v :=
  (h.link.dist_le_total h.ends r.z hi hc).trans (total_bound h hd)

theorem end_bound (h : r.Valid u) (hd : 0 ≤ defect u v W r)
    {c : ℕ} (hc : c ∈ r.V) {a : L} (ha : a ∈ r.usedEnds) :
    dist (r.x a) (r.z c) ≤ (bound v + u.topLevel) := by
  have hh (i : ℕ) (hi : i ∈ r.K) :
      dist ((r.P i).pt r.x) (r.z c) ≤ bound v := by
    rw [← h.placed _ hi]
    exact node_bound h hd hc (h.sub hi)
  have hb (i : ℕ) (hi : i ∈ r.K) :
      dist (r.x (r.P i).a) (r.x (r.P i).b) ≤ u.topLevel := by
    rw [(h.pin i hi).2.2.1]
    exact u.le_topLevel (u.d_mem_levels _ _)
  rw [dist_comm]
  rcases mem_union.mp ha with ha|ha <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp ha <;>
    refine (dist_triangle _ ((r.P i).pt r.x) _).trans
      (add_le_add (by rw [dist_comm]; exact hh i hi) ?_)
  · rw [(h.pin i hi).dist_a]
    exact (mul_le_of_le_one_left dist_nonneg (h.pin i hi).2.2.2.2).trans (hb i hi)
  · rw [(h.pin i hi).dist_b]
    exact (mul_le_of_le_one_left dist_nonneg
      (sub_le_self _ (h.pin i hi).2.2.2.1)).trans (hb i hi)


theorem shifted_box (h : r.Valid u) (hd : 0 ≤ defect u v W r)
    {c : ℕ} (hc : c ∈ r.V) : r.shifted c ∈ Scheme.box L (bound v + u.topLevel) := by
  have hle : bound v ≤ (bound v + u.topLevel) :=
    le_add_of_nonneg_right (u.le_topLevel u.zero_mem_levels)
  have hzero : 0 ≤ (bound v + u.topLevel) :=
    dist_nonneg.trans ((node_bound h hd hc hc).trans hle)
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [Metric.mem_closedBall]
    by_cases ha : a ∈ r.usedEnds
    · simpa only [Trial.shifted,if_pos ha,dist_zero_right,← dist_eq_norm] using
        (end_bound h hd hc ha)
    simp [Trial.shifted,ha,hzero]
  · intro i
    rw [Metric.mem_closedBall]
    by_cases hi : i ∈ r.V
    · simpa only [Trial.shifted,if_pos hi,dist_zero_right,← dist_eq_norm] using
        ((node_bound h hd hc hi).trans hle)
    simp [Trial.shifted,hi,hzero]
  · intro i
    by_cases hi : i ∈ r.K
    · simpa only [Trial.shifted,if_pos hi] using (h.pin i hi).2.2.2
    simp [Trial.shifted,hi]

variable {n : ℕ}

theorem record_defect (h : r.Valid u) (hv : r.V ⊆ range n)
    (c : ℕ) (v : Ultra L) (W : Finset L) : defect u v W (h.record hv c) = defect u v W r := by
  let w := h.record hv c
  have he (i : ℕ) (hi : i ∈ r.V) (j : ℕ) (hj : j ∈ r.V) :
      dist (w.z i) (w.z j) = dist (r.z i) (r.z j) := by
    dsimp only [w]
    rw [h.record_node hv c hi,h.record_node hv c hj,dist_sub_right]
  have hp (i : ℕ) (hi : i ∈ r.K) : w.P i = r.P i := (h.record_mark hv c hi).2
  have hb (i : ℕ) (hi : i ∈ r.K) : w.B i = r.B i := (h.record_mark hv c hi).1
  have ht : w.T = r.T :=
    sum_congr rfl fun e hu => he _ (h.ends e hu).1 _ (h.ends e hu).2
  have hr : R u v W w = R u v W r := by
    unfold R
    apply congrArg (bound v + ·)
    refine sum_congr rfl ?_
    intro i hi
    rw [hp _ hi,hb _ hi]
  change R u v W w - w.T = _
  rw [hr,ht]
  rfl

theorem cont_edge (u v : Ultra L) (W U : Finset L) (a b : L) :
    Continuous fun t : ℝ => edgeF u v W ⟨a,b,t⟩ U := by
  simp only [edgeF,edgeK,Pin.cost]
  split_ifs <;> fun_prop

theorem cont_defect (u v : Ultra L) (W : Finset L) (d : Scheme L n) :
    Continuous fun y => defect u v W (d.make y) := by
  unfold defect R
  exact (continuous_const.add (continuous_finset_sum d.marks.val fun i _ =>
    (cont_edge u v W _ (d.left i) (d.right i)).comp (Scheme.ct i))).sub d.cT

end GP.Even
