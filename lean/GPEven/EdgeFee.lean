import GPEven.TableD

/-! Local affine behavior and removal of a break by a parity change. -/

noncomputable section
namespace GP.Even
open Filter Topology Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {W W' U : Finset L} {P : Pin L}

/-- We count any potential kink of an odd group.  The definition deliberately
also covers the case where the two truncations meet and the kink cancels. -/
def peak (u v : Ultra L) (W : Finset L) (P : Pin L) (U : Finset L) : Prop :=
  chi W U = 1 ∧ (1 - slopeB u v U P.a P.b * P.t = 0 ∨
    1 - slopeB u v U P.b P.a * (1 - P.t) = 0)

theorem edgeF_congr_chi (u v : Ultra L) (P : Pin L) (h : chi W U = chi W' U) :
    edgeF u v W P U = edgeF u v W' P U := by
  simp only [edgeF,edgeK,vertexK,h]

theorem peak_congr_chi (u v : Ultra L) (P : Pin L) (h : chi W U = chi W' U) :
    peak u v W P U ↔ peak u v W' P U := by
  simp only [peak,h]

private theorem other_clip_zero {a b t : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ht : 1 - a * t = 0) : max 0 (1 - b * (1-t)) = 0 := by
  have ht' : 0 ≤ t := le_of_not_gt (fun hn =>
    (not_lt_of_ge (show 0 ≤ a*t by linarith)) (mul_neg_of_pos_of_neg (by linarith) hn))
  have ht'' : t ≤ 1/2 := by linarith only [ht,mul_le_mul_of_nonneg_right ha ht']
  have hge := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1-t by linarith only [ht''])
  exact max_eq_left (by linarith only [ht'',hge])

theorem peak_deactivate (hp : peak u v W P U) (h : chi W' U = 0) (hu : P.a ≠ P.b) :
    edgeF u v W P U = edgeF u v W' P U ∧ ¬ peak u v W' P U := by
  refine ⟨?_, fun h' => zero_ne_one (h.symm.trans h'.1)⟩
  have ha := slopeB_lower u v U hu
  have hb := slopeB_lower u v U hu.symm
  rcases hp.2 with e|e
  · simp only [edgeF,edgeK,if_neg hu,e,max_self,other_clip_zero ha hb e,h,mul_zero,
      add_zero,zero_mul]
  · have en := other_clip_zero hb ha e
    rw [sub_sub_cancel] at en
    simp only [edgeF,edgeK,if_neg hu,e,max_self,en,h,mul_zero,add_zero,zero_mul]

private theorem clip_mid {a b : ℝ} (h : a ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, max 0 (a + t * b) + max 0 (a + (-t) * b) = 2 * max 0 a := by
  have hp : ContinuousAt (fun t : ℝ => a + t*b) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hn : ContinuousAt (fun t : ℝ => a + (-t)*b) 0 :=
    continuousAt_const.add (continuousAt_id.neg.mul continuousAt_const)
  rcases lt_or_gt_of_ne h with ha|ha
  · have h₁ : ∀ᶠ t : ℝ in 𝓝 0, a + t*b < 0 :=
      hp.eventually_lt continuousAt_const (by simpa using ha)
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, a + (-t)*b < 0 :=
      hn.eventually_lt continuousAt_const (by simpa using ha)
    filter_upwards [h₁,h₂] with t ht ht'
    rw [max_eq_left ht.le,max_eq_left ht'.le,max_eq_left ha.le,mul_zero,zero_add]
  · have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + t*b :=
      continuousAt_const.eventually_lt hp (by simpa using ha)
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + (-t)*b :=
      continuousAt_const.eventually_lt hn (by simpa using ha)
    filter_upwards [h₁,h₂] with t ht ht'
    rw [max_eq_right ht.le,max_eq_right ht'.le,max_eq_right ha.le]
    ring

private theorem cost_mid (v : Ultra L) (P : Pin L) (U : Finset L) (σ t : ℝ) :
    ({P with t := P.t + t * σ}).cost v.fees U +
    ({P with t := P.t + (-t) * σ}).cost v.fees U = 2 * P.cost v.fees U := by
  simp only [Pin.cost]
  ring

theorem nonpeak_mid (hn : ¬ peak u v W P U) (σ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, edgeF u v W {P with t := P.t + t * σ} U +
      edgeF u v W {P with t := P.t + (-t) * σ} U = 2 * edgeF u v W P U := by
  suffices h : ∀ᶠ t : ℝ in 𝓝 0, edgeK u v W {P with t := P.t + t * σ} U +
      edgeK u v W {P with t := P.t + (-t) * σ} U = 2 * edgeK u v W P U by
    filter_upwards [h] with t ht
    unfold edgeF
    rw [← add_div, ← mul_div_assoc]
    congr 1
    linarith only [ht,congrArg (ell v * ·) (cost_mid v P U σ t)]
  by_cases e : P.a = P.b
  · exact Eventually.of_forall (fun t => by simp [edgeK,e,two_mul])
  rcases chi_cases W U with x|x
  · exact Eventually.of_forall (fun t => by simp only [edgeK,if_neg e,x,zero_mul]; ring)
  have ha := clip_mid (a := 1 - slopeB u v U P.a P.b * P.t)
    (b := -(slopeB u v U P.a P.b) * σ) (fun he => hn ⟨x,.inl he⟩)
  have hb := clip_mid (a := 1 - slopeB u v U P.b P.a * (1 - P.t))
    (b := slopeB u v U P.b P.a * σ) (fun he => hn ⟨x,.inr he⟩)
  filter_upwards [ha,hb] with t h₁ h₂
  simp only [edgeK,if_neg e,x,one_mul]
  ring_nf at h₁ h₂ ⊢
  linarith only [congrArg ((1 - 2*bit U P.a) * ·) h₁,congrArg ((1 - 2*bit U P.b) * ·) h₂]

end GP.Even
