import GPEven.HullOrder

/-!
# Four real sides, strict convexity and no interior support

For the ordered wedge the two edges at its first endpoint are true tight
edges. A scalar product of the signed-area identity with the diagonal
forces the fourth signed area to be strictly positive, ruling out a flat
corner as well. At a further point the bisector of the directions toward
the first and third corners separates it from all four.
-/
noncomputable section
namespace GP.Even.Rim
open GP135 Motion Hull Finset
open scoped RealInnerProductSpace

theorem bisector {a b c d : Plane}
    (hab : 0 < ⟪a,b⟫) (hcb : 0 < ⟪c,b⟫) (had : 0 < ⟪a,d⟫) (hcd : 0 < ⟪c,d⟫) :
    ∃ n : Plane, 0 < ⟪n,a⟫ ∧ 0 < ⟪n,b⟫ ∧ 0 < ⟪n,c⟫ ∧ 0 < ⟪n,d⟫ := by
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (by intro h; rw [h,inner_zero_left] at hab; exact lt_irrefl _ hab)
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (by intro h; rw [h,inner_zero_left] at hcb; exact lt_irrefl _ hcb)
  let t := ‖a‖ / ‖c‖
  have ht : 0 < t := div_pos ha hc
  let n := a + t • c
  have hnb : 0 < ⟪n,b⟫ := by
    unfold n
    rw [inner_add_left,real_inner_smul_left]
    exact add_pos hab (mul_pos ht hcb)
  have hnd : 0 < ⟪n,d⟫ := by
    unfold n
    rw [inner_add_left,real_inner_smul_left]
    exact add_pos had (mul_pos ht hcd)
  have hn : n ≠ 0 := by intro h; rw [h,inner_zero_left] at hnb; exact lt_irrefl _ hnb
  have he : ‖t • c‖ = ‖a‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ _ hc.ne'
  have hsame : ⟪n,a⟫ = ⟪n,t • c⟫ := by
    unfold n
    rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,he]
    rw [real_inner_comm (t • c) a,add_comm]
  have hp : 0 < ⟪n,a⟫ + ⟪n,t • c⟫ := by
    rw [← inner_add_right]
    change 0 < ⟪n,n⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hp' : 0 < ⟪n,t • c⟫ := by linarith only [hp,hsame]
  refine ⟨n,by rw [hsame]; exact hp',hnb,?_,hnd⟩
  rw [real_inner_smul_right] at hp'
  exact pos_of_mul_pos_right hp' ht.le

variable {L : Type} [DecidableEq L] {s : Finset L} {E : Finset (L × L)}
  {x : L → Plane} {a b c d : L} {z : Plane} {u : Ultra L}

theorem no_extra_four (hx : Spaced u s x) (hw : wall s x = {a,b,c,d})
    (hab : dist (x a) (x b) = u.d a b) (hbc : dist (x b) (x c) = u.d b c)
    (hcd : dist (x c) (x d) = u.d c d) (hda : dist (x d) (x a) = u.d d a) :
    s = {a,b,c,d} := by
  rw [← hw]
  apply Subset.antisymm _ (wall_subset _ _)
  intro k hk
  by_contra hn
  have ma : a ∈ wall s x := by simp [hw]
  have mb : b ∈ wall s x := by simp [hw]
  have mc : c ∈ wall s x := by simp [hw]
  have md : d ∈ wall s x := by simp [hw]
  have hh {i j : L} (hi : i ∈ wall s x) (hj : j ∈ wall s x)
      (ht : dist (x i) (x j) = u.d i j) : 0 < ⟪x i - x k,x j - x k⟫ :=
    acute_inner hx (wall_subset _ _ hi) (wall_subset _ _ hj) hk ht
      (fun e => hn (e.symm ▸ hi)) (fun e => hn (e.symm ▸ hj))
  obtain ⟨n,ha,hb,hc,hd⟩ := bisector (hh ma mb hab)
    (hh mc mb (by rw [dist_comm,u.symm]; exact hbc))
    (hh ma md (by rw [dist_comm,u.symm]; exact hda)) (hh mc md hcd)
  apply no_outside (x := x) ⟨_,ma⟩ hk
  refine ⟨innerₗ Plane (-n),?_⟩
  intro i hi
  have h : 0 < ⟪n,x i - x k⟫ := by
    simp only [hw,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  change ⟪-n,x i⟫ < ⟪-n,x k⟫
  rw [inner_neg_left,inner_neg_left,neg_lt_neg_iff]
  rw [inner_sub_right] at h
  exact sub_pos.mp h

omit [DecidableEq L] in
/-- The final signed area is positive by testing the affine relation at
the opposite corner. This also rules out a collinear boundary point. -/
theorem fourth (hx : Spaced u s x) (ma : a ∈ s) (mb : b ∈ s) (mc : c ∈ s) (md : d ∈ s)
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d)
    (hab : dist (x a) (x b) = u.d a b) (had : dist (x a) (x d) = u.d a d)
    (hb : 0 < area (x a) (x c) (x d)) (hd : 0 < area (x a) (x b) (x c)) :
    0 < area (x b) (x c) (x d) := by
  have hp := acute_inner hx ma mb mc hab hac.symm hbc.symm
  have hq := acute_inner hx ma md mc had hac.symm hcd
  have h : 0 < ⟪x a - x c,area (x a) (x c) (x d) • (x b - x c) +
      area (x a) (x b) (x c) • (x d - x c)⟫ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_pos (mul_pos hb hp) (mul_pos hd hq)
  rw [area_vector,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)

end GP.Even.Rim
