import GPEven.TableD

/-! Consistency of the boundary table for all presentations of a graph point. -/

noncomputable section
namespace GP.Even
open Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
    {U W s : Finset L} {P Q : Pin L} {x : L → Plane}

omit [Fintype L] in
theorem vertexK_bounds (W U : Finset L) (i : L) :
    vertexK W U i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases chi_cases W U with h|h <;> rcases bit_cases U i with e|e <;>
    norm_num [vertexK,h,e]

theorem edgeK_bounds (u v : Ultra L) (W U : Finset L) (ht : P.t ∈ Set.Icc (0 : ℝ) 1) :
    edgeK u v W P U ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : P.a = P.b
  · rw [edgeK,if_pos hp]
    exact vertexK_bounds W U _
  have aux {t b : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) (hb : 2 ≤ b) (i : L) :
      (1-t) * bit U i + chi W U * ((1-2*bit U i) * max 0 (1-b*t)) ∈ Set.Icc 0 (1-t) := by
    have h₁ := sub_nonneg.mpr h.2
    have h₂ : max 0 (1-b*t) ≤ 1-t :=
      max_le h₁ (by linarith only [h.1,mul_le_mul_of_nonneg_right hb h.1])
    have h₃ : 0 ≤ max 0 (1-b*t) := le_max_left _ _
    rcases chi_cases W U with p|p <;> rcases bit_cases U i with e|e <;>
      rw [p,e] <;> constructor <;> linarith only [h₁,h₂,h₃]
  have ha := aux ht (slopeB_lower u v U hp) P.a
  have hb := aux (show 1 - P.t ∈ Set.Icc (0 : ℝ) 1 from
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩) (slopeB_lower u v U (Ne.symm hp)) P.b
  rw [edgeK,if_neg hp]
  constructor
  · linarith only [ha.1,hb.1]
  · linarith only [ha.2,hb.2]

theorem edgeK_compl (u v : Ultra L) (hw : W.card % 2 = 0) (P : Pin L) (U : Finset L) :
    edgeK u v W P U + edgeK u v W P (univ \ U) = 1 := by
  simp only [edgeK,slopeB,delta_compl,vertexK,bit_compl,chi_compl hw]
  split <;> ring

theorem edgeF_compl (u v : Ultra L) (hw : W.card % 2 = 0)
    (ht : P.t ∈ Set.Icc (0 : ℝ) 1) (U : Finset L) :
    edgeF u v W P U + edgeF u v W P (univ \ U) = -bound v := by
  unfold edgeF bound
  rw [← add_div,← neg_div]
  congr 1
  have he := (P.cost_rules v.fees ht).compl U
  change P.cost v.fees U + P.cost v.fees (univ \ U) = -v.H at he
  linarith only [edgeK_compl u v hw P U,congrArg (ell v * ·) he]

theorem ell_nonneg (v : Ultra L) (i : L) : 0 ≤ ell v := by
  have hr := v.p_rules i
  have h := hr.nonpos univ
  rw [hr.full] at h
  unfold ell
  linarith

theorem denom_pos (v : Ultra L) : 0 < Real.sqrt ((ell v)^2 + 4) :=
  Real.sqrt_pos.mpr (by positivity)

theorem edgeF_nonpos (u v : Ultra L) (W : Finset L)
    (ht : P.t ∈ Set.Icc (0 : ℝ) 1) (U : Finset L) : edgeF u v W P U ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (ell_nonneg v P.a)
      ((P.cost_rules v.fees ht).nonpos U)).trans (edgeK_bounds u v W U ht).1)) (denom_pos v).le

theorem edgeF_empty (u v : Ultra L) (W : Finset L) (P : Pin L) : edgeF u v W P ∅ = 0 := by
  simp [edgeF,Pin.cost,Ultra.fees,(v.p_rules _).empty,edgeK,vertexK,chi,bit]

theorem edgeF_full (u v : Ultra L) (hw : W.card % 2 = 0)
    (ht : P.t ∈ Set.Icc (0 : ℝ) 1) : edgeF u v W P univ = -bound v := by
  simpa only [edgeF_empty,sdiff_empty,zero_add] using edgeF_compl u v hw ht ∅

theorem edgeF_vertex (u v : Ultra L) (W : Finset L) (i : L) (U : Finset L) :
    edgeF u v W (Pin.vertex i) U =
      (ell v * v.p i U - vertexK W U i) / Real.sqrt ((ell v)^2+4) := by
  simp [edgeF,edgeK,Pin.vertex,Pin.cost,Ultra.fees]

theorem edgeF_vertex_singleton (u v : Ultra L) (i : L) :
    edgeF u v univ (Pin.vertex i) {i} = 0 := by
  rw [edgeF_vertex,v.p_singleton]
  norm_num [vertexK,bit,chi]

theorem edgeK_rev (u v : Ultra L) (W : Finset L) (P : Pin L) (U : Finset L) :
    edgeK u v W P.rev U = edgeK u v W P U := by
  by_cases h : P.a = P.b
  · simp [edgeK,h]
  simp only [edgeK,Pin.rev_a,Pin.rev_b,Pin.rev_t,if_neg (Ne.symm h),if_neg h,sub_sub_cancel]
  ring

theorem edgeF_rev (u v : Ultra L) (W : Finset L) (P : Pin L) (U : Finset L) :
    edgeF u v W P.rev U = edgeF u v W P U := by
  rw [edgeF,edgeF,edgeK_rev,Pin.rev_cost]

theorem edgeF_zero (u v : Ultra L) (W : Finset L) (i j : L) (U : Finset L) :
    edgeF u v W ⟨i,j,0⟩ U = edgeF u v W (Pin.vertex i) U := by
  by_cases h : i = j
  · subst j
    rfl
  have hb : max 0 (1 - slopeB u v U j i) = 0 := max_eq_left
    (by linarith only [slopeB_lower u v U (Ne.symm h)])
  simp [edgeF,edgeK,Pin.cost,Pin.vertex,h,hb,vertexK]

theorem edgeF_one (u v : Ultra L) (W : Finset L) (i j : L) (U : Finset L) :
    edgeF u v W ⟨i,j,1⟩ U = edgeF u v W (Pin.vertex j) U := by
  rw [← edgeF_rev]
  simpa [Pin.rev] using edgeF_zero u v W j i U

theorem edgeF_self (u v : Ultra L) (W : Finset L) (i : L) (t : ℝ) (U : Finset L) :
    edgeF u v W ⟨i,i,t⟩ U = edgeF u v W (Pin.vertex i) U := by
  simp only [edgeF,Pin.cost,edgeK,ite_true,Pin.vertex]
  ring

theorem edgeF_endpoint (v : Ultra L) (W : Finset L) (hp : P.Valid u s x) (ho : ¬ P.Open) :
    ∃ i ∈ s, P.pt x = x i ∧ ∀ U, edgeF u v W P U = edgeF u v W (Pin.vertex i) U := by
  rcases P with ⟨i,j,t⟩
  by_cases he : i = j
  · subst j
    exact ⟨i,hp.1,by simp [Pin.pt],edgeF_self u v W i t⟩
  rcases hp.2.2.2.1.eq_or_lt with ht|ht
  · change (0 : ℝ) = t at ht
    subst t
    exact ⟨i,hp.1,by simp [Pin.pt],edgeF_zero u v W i j⟩
  rcases hp.2.2.2.2.eq_or_lt with hu|hu
  · change t = 1 at hu
    subst t
    exact ⟨j,hp.2.1,by simp [Pin.pt],edgeF_one u v W i j⟩
  exact (ho ⟨he,ht,hu⟩).elim

theorem edgeF_pin_unique (v : Ultra L) (W : Finset L) (hx : Spaced u s x)
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (he : P.pt x = Q.pt x) (U : Finset L) :
    edgeF u v W P U = edgeF u v W Q U := by
  by_cases ho : P.Open
  · rcases planar hx hp hq ho he with h|h
    · rw [h]
    · rw [h,edgeF_rev]
  obtain ⟨i,hi,ei,ci⟩ := edgeF_endpoint v W hp ho
  have hoq : ¬ Q.Open := fun h => noVertex hx hq h hi (he.symm.trans ei)
  obtain ⟨j,hj,ej,cj⟩ := edgeF_endpoint v W hq hoq
  have e : i = j := hx.injOn hi hj (ei.symm.trans (he.trans ej))
  rw [ci,cj,e]

end GP.Even
