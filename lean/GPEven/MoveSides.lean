import GPEven.MoveExpose

/-!
# Both sides of a leaf ray are occupied

At an uncarried exposed vertex the inward rod points strictly into the
supporting half plane. No tight incident edge can be collinear with the
inward rod, since the open rod avoids the graph. If all incident edges
lay strictly on one side, a perturbation of the perpendicular direction
would shorten the rod.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology MST
open scoped RealInnerProductSpace

variable {L : Type} {u : Ultra L} {s A : Finset L} {x : L → Plane}
  {a b : L} {r : Trial L} {E : Finset (L × L)} {q : Plane}

/-- A certificate used in the local face argument. -/
structure Fork (A : Finset L) (E : Finset (L × L)) (x : L → Plane)
    (C : Set Plane) (a : L) (q : Plane) : Prop where
  mem : a ∈ A
  inside : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x a + t • q ∈ C
  outside : ∀ t : ℝ, 0 < t → x a - t • q ∈ StrictOutside A x
  pos : ∃ b ∈ A, b ≠ a ∧ Adj E a b ∧ 0 < cross q (x b - x a)
  neg : ∃ b ∈ A, b ≠ a ∧ Adj E a b ∧ cross q (x b - x a) < 0

theorem Fork.many {C : Set Plane} (h : Fork A E x C a q) : 3 ≤ A.card := by
  classical
  obtain ⟨b,hb,hba,_,bp⟩ := h.pos
  obtain ⟨c,hc,hca,_,cp⟩ := h.neg
  have hbc : b ≠ c := by rintro rfl; exact (not_lt_of_ge bp.le) cp
  have hs : ({a,b,c} : Finset L) ⊆ A := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact h.mem
    · exact hb
    exact hc
  simpa [hba.symm,hca.symm,hbc] using card_le_card hs

theorem strict_polar {f : Plane} (hne : q ≠ 0)
    (hp : ∀ d, (∀ b ∈ s, b ≠ a → dist (x a) (x b) = u.d a b → ⟪d,x b - x a⟫ ≤ 0) →
      ⟪d,q⟫ ≤ 0)
    (hf : ∀ b ∈ s, b ≠ a → dist (x a) (x b) = u.d a b → ⟪f,x b - x a⟫ < 0) :
    ⟪f,q⟫ < 0 := by
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b ∈ s, b ≠ a → dist (x a) (x b) = u.d a b →
      ⟪f + t • q,x b - x a⟫ ≤ 0 := by
    apply (eventually_all_finset _).mpr
    intro b hb
    by_cases ht : b ≠ a ∧ dist (x a) (x b) = u.d a b
    · have hc : ContinuousAt (fun t : ℝ => ⟪f + t • q,x b - x a⟫) 0 :=
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).inner continuousAt_const
      exact (hc.eventually_lt continuousAt_const (by simpa using hf b hb ht.1 ht.2)).mono
        fun _ h _ _ => h.le
    exact Eventually.of_forall fun _ hn he => False.elim (ht ⟨hn,he⟩)
  obtain ⟨t,ht,_,ha,_⟩ := positive_small hv
  have h := hp _ ha
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hne)))) h

theorem no_ray_overlap (ha : a ∈ s) (hb : b ∈ s) (ht : dist (x a) (x b) = u.d a b)
    {C : Set Plane} (hc : ∀ p ∈ C, ¬ OnGraph u s x p)
    (hin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x a + t • q ∈ C) {f : Plane}
    (hqb : ⟪f,q⟫ < 0) (hfb : ⟪f,x b - x a⟫ < 0) :
    cross q (x b - x a) ≠ 0 := by
  intro he
  have hne : q ≠ 0 := by rintro rfl; simp at hqb
  obtain ⟨z,hz⟩ := of_cross_zero hne he
  have hz' : 0 < z := by
    rw [hz,real_inner_smul_right] at hfb
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn hqb.le)) hfb
  let t := min z 1 / 2
  have hpos : 0 < t := by unfold t; positivity
  have hlt : t < 1 := by unfold t; linarith only [min_le_right z 1]
  have hle : t ≤ z := by unfold t; linarith only [min_le_left z 1,hz']
  apply hc _ (hin _ ⟨hpos,hlt⟩)
  refine ⟨⟨a,b,t/z⟩,⟨ha,hb,ht,div_nonneg hpos.le hz'.le,(div_le_one hz').mpr hle⟩,?_⟩
  change AffineMap.lineMap (x a) (x b) (t/z) = x a + t • q
  rw [AffineMap.lineMap_apply_module',hz,smul_smul,div_mul_cancel₀ _ hz'.ne',add_comm]

namespace Component
variable [Fintype L] [DecidableEq L] {v : Ultra L} {W : Finset L}

theorem fork (ha : Component r.s E A) (he : TightSet u r.s r.x E)
    (h : Top u v W r) (hn : r.Trim) (hm : MildFull r)
    (hd : Set.InjOn r.z r.K) (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p)
    (hma : a ∈ A) {f : Plane} (hf : Exposes A r.x a f) (hu : Uncarried r a) :
    ∃ q, Fork A (block E A) r.x r.body a q := by
  obtain ⟨i,hi,hei⟩ := hu.leaf hn (ha.sub hma)
  obtain ⟨j,hj⟩ := card_eq_one.mp (hm.leaf i hi)
  have hj' : j ∈ neighbors r.E i := by simp [hj]
  have hij := hm.pos_adj hj'
  have hij' : i ≠ j := fun he' => hij (congrArg r.z he')
  let q := r.z j - r.z i
  have hne : q ≠ 0 := sub_ne_zero.mpr hij.symm
  have hi' : r.z i = r.x a := by rw [h.placed _ hi,hei,Pin.vertex_pt]
  have hin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, r.x a + t • q ∈ r.body := by
    intro t ht
    have hp := Trial.open_in_body (r := r) (mem_neighbors.mp hj') ht
    rw [AffineMap.lineMap_apply_module',add_comm] at hp
    rw [← hi']
    exact hp
  have mem (b : L) (hb : b ∈ r.s) (he' : dist (r.x a) (r.x b) = u.d a b) : b ∈ A :=
    (ha.tight he (ha.sub hma) hb he').mp hma
  have adj (b : L) (hb : b ∈ r.s) (hba : b ≠ a)
      (he' : dist (r.x a) (r.x b) = u.d a b) : Adj (block E A) a b :=
    ((ha.tightSet he).2.2 _ hma _ (mem b hb he') hba.symm).mp he'
  have hp : ∀ d, (∀ b ∈ r.s, b ≠ a → dist (r.x a) (r.x b) = u.d a b →
      ⟪d,r.x b - r.x a⟫ ≤ 0) → ⟪d,q⟫ ≤ 0 :=
    fun _ he' => h.polar hn hd hu hi hei hj hij' he'
  have hq : ⟪f,q⟫ < 0 := strict_polar hne hp (fun b hb hba ht => hf b (mem _ hb ht) hba)
  have hneq (b : L) (hb : b ∈ r.s) (hba : b ≠ a)
      (he' : dist (r.x a) (r.x b) = u.d a b) : cross q (r.x b - r.x a) ≠ 0 :=
    no_ray_overlap (ha.sub hma) hb he' hc hin hq (hf b (mem _ hb he') hba)
  have hs : ⟪spin q,q⟫ = 0 := by rw [real_inner_comm,spin_orthog]
  refine ⟨q,hma,hin,?_,?_,?_⟩
  · intro t ht
    refine ⟨innerₗ Plane f,?_⟩
    intro b hb
    change ⟪f,r.x b⟫ < ⟪f,r.x a - t • q⟫
    rw [inner_sub_right,real_inner_smul_right]
    have hl := mul_neg_of_pos_of_neg ht hq
    by_cases hn' : b = a
    · rw [hn']; linarith only [hl]
    have hf' := hf b hb hn'
    rw [inner_sub_right] at hf'
    linarith only [hl,hf']
  · by_contra! hbad
    have hlt : ⟪spin q,q⟫ < 0 := by
      apply strict_polar hne hp
      intro b hb hba ht
      rw [← cross_inner]
      exact lt_of_le_of_ne (hbad _ (mem b hb ht) hba (adj b hb hba ht)) (hneq b hb hba ht)
    exact (ne_of_lt hlt) hs
  by_contra! hbad
  have hlt : ⟪-spin q,q⟫ < 0 := by
    apply strict_polar hne hp
    intro b hb hba ht
    rw [inner_neg_left,← cross_inner]
    exact neg_neg_of_pos (lt_of_le_of_ne (hbad _ (mem b hb ht) hba (adj b hb hba ht))
      (hneq b hb hba ht).symm)
  simp [hs] at hlt

end Component
end GP.Even
