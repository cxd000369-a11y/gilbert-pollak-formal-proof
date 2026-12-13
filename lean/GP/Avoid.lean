import GP.Cut

/-! Terminal rods can be shortened at a second contact. This argument uses
both the global maximum of D and the minimum of T among all maximizers. -/

noncomputable section
namespace GP.Trial
open GP135 Finset Cut MST

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
  {r : Trial L} {f : Fees u} {P : Pin L} {i j : ℕ}

/-- Only one mark and its node are moved. Positions in the support do not change. -/
def retarget (r : Trial L) (i : ℕ) (P : Pin L) : Trial L :=
  { r with P := Function.update r.P i P, z := Function.update r.z i (P.pt r.x) }

theorem Valid.retarget (hr : r.Valid u) (i : ℕ) (hp : P.Valid u r.s r.x) :
    (r.retarget i P).Valid u := by
  refine ⟨hr.ends,hr.link,hr.sub,hr.marked,hr.groups,hr.disj,hr.cover,hr.spaced,?_,?_⟩
  · intro a ha
    dsimp [Trial.retarget]
    by_cases h : a = i
    · rw [h,Function.update_self]
      exact hp
    rw [Function.update_of_ne h]
    exact hr.pin a ha
  · intro a ha
    dsimp [Trial.retarget]
    by_cases h : a = i
    · rw [h,Function.update_self,Function.update_self]
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact hr.placed a ha

theorem Valid.retarget_R (hr : r.Valid u) (f : Fees u) (hi : i ∈ r.K)
    (hp : P.Valid u r.s r.x) :
    q * r.R f - q * (r.retarget i P).R f ≤ dist (P.pt r.x) (r.z i) := by
  have hc := chord f hr.spaced (hr.pin i hi) hp (r.B i)
  rw [← hr.placed i hi,dist_comm] at hc
  have he : (r.retarget i P).R f = f.H + (P.cost f (r.B i) +
      ∑ a ∈ r.K.erase i, (r.P a).cost f (r.B a)) := by
    dsimp only [R,Trial.retarget]
    rw [← add_sum_erase _ _ hi, Function.update_self]
    congr 2
    apply sum_congr rfl
    intro a ha
    rw [Function.update_of_ne (mem_erase.mp ha).1]
  rw [he,R,← add_sum_erase _ _ hi]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (le_abs_self _) q_pos.le).trans hc)
  ring

omit [Fintype L] [DecidableEq L] in
theorem retarget_T (r : Trial L) (t : Spanning r.V r.E) (h : Adj r.E i j)
    (hd : (neighbors r.E i).card = 1) (P : Pin L)
    (hyp : dist (P.pt r.x) (r.z j) + dist (P.pt r.x) (r.z i) = dist (r.z i) (r.z j)) :
    (r.retarget i P).T + dist (P.pt r.x) (r.z i) = r.T := by
  have he : neighbors r.E i = {j} := by
    obtain ⟨l,hl⟩ := card_eq_one.mp hd
    have hj := mem_neighbors.mpr h
    rw [hl,mem_singleton] at hj
    exact hj.symm ▸ hl
  have hu (z : ℕ → Plane) : total r.E z = total (limb r.V r.E i j) z := by
    have hm := fan_total t (h.ends t.valid).1 z
    rw [he,sum_singleton] at hm
    exact hm.symm
  change total r.E (Function.update r.z i (P.pt r.x)) + _ = total r.E r.z
  rw [hu,hu r.z,limb_total_update t h, limb_total t h]
  linarith only [hyp]

theorem Best.avoid_terminal (hr : r.Best f) (t : Spanning r.V r.E)
    (h : Adj r.E i j) (hi : i ∈ r.K) (hd : (neighbors r.E i).card = 1)
    {x : Plane} (hx : dist x (r.z j) + dist x (r.z i) = dist (r.z i) (r.z j))
    (hp : 0 < dist x (r.z i)) : ¬ OnGraph u r.s r.x x := by
  rintro ⟨P,hP,rfl⟩
  have hval := hr.toValid.retarget i hP
  have hR := hr.toValid.retarget_R f hi hP
  have hT := r.retarget_T t h hd P hx
  have hD : (r.retarget i P).D f = r.D f := by
    refine le_antisymm (hr.maxD _ hval rfl) ?_
    unfold D
    linarith only [hR,hT]
  have hle := hr.minT _ hval rfl hD
  linarith only [hT,hle,hp]

/-- Avoidance of every open rod, with no assumption of an ambient
noncrossing realization of the trial network. -/
theorem Best.avoid_open (hr : r.Best f) (ht : GTree r.V r.E)
    (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card) (hk : 3 ≤ r.k)
    (hp : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2) :
    ∀ e ∈ r.E, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ¬ OnGraph u r.s r.x (AffineMap.lineMap (r.z e.1) (r.z e.2) t) := by
  intro e he t ht'
  let x := AffineMap.lineMap (r.z e.1) (r.z e.2) t
  have hadj : Adj r.E e.1 e.2 := Or.inl he
  have hp' := dist_pos.mpr (hp e he)
  have hx : dist x (r.z e.1) = t * dist (r.z e.1) (r.z e.2) := by
    unfold x
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht'.1]
  have hy : dist x (r.z e.2) = (1-t) * dist (r.z e.1) (r.z e.2) := by
    unfold x
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht'.2)]
  have hs : dist x (r.z e.2) + dist x (r.z e.1) = dist (r.z e.1) (r.z e.2) := by
    rw [hx,hy]
    ring
  by_cases hi : e.1 ∈ r.K
  · exact hr.avoid_terminal ht.spanning hadj hi (hr.leaves ht hd hk _ hi) hs
      (hx.symm ▸ mul_pos ht'.1 hp')
  by_cases hj : e.2 ∈ r.K
  · have hs' : dist x (r.z e.1) + dist x (r.z e.2) = dist (r.z e.2) (r.z e.1) := by
      rw [add_comm, hs, dist_comm]
    exact hr.avoid_terminal ht.spanning hadj.symm hj (hr.leaves ht hd hk _ hj) hs'
      (hy.symm ▸ mul_pos (sub_pos.mpr ht'.2) hp')
  exact hr.avoid_between ht.spanning hd hadj (mem_sdiff.mpr ⟨(hr.ends e he).1,hi⟩)
    (mem_sdiff.mpr ⟨(hr.ends e he).2,hj⟩) hs

end GP.Trial
