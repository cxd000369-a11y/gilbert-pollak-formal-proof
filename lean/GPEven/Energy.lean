import GPEven.EnergyGeometry

/-! Lemma 31. Strict positivity of both diagonal coefficients and the
resulting inequality for any admissible motion of the supporting corners. -/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [DecidableEq L] {u v : Ultra L} {r : Trial L} {W : Finset L}
    {P Q : Pin L} {a b c d : L}

namespace RodEnergy

theorem indicator_nonneg (i k : L) : 0 ≤ indicator i k := by
  unfold indicator
  split <;> norm_num

theorem weight_nonneg (hp : P.Valid u r.s r.x) (k : L) : 0 ≤ weight P k :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.2.2.2) (indicator_nonneg _ _))
    (mul_nonneg hp.2.2.2.1 (indicator_nonneg _ _))

theorem weight_mem (hp : 0 < weight P a) : P.a = a ∨ P.b = a := by
  by_contra! h
  simp [weight,indicator,h.1,h.2] at hp

theorem mass_nonneg (hp : P.Valid u r.s r.x) (hq : Q.Valid u r.s r.x) (a b : L) :
    0 ≤ mass P Q a b :=
  add_nonneg (mul_nonneg (weight_nonneg hp a) (weight_nonneg hq b))
    (mul_nonneg (weight_nonneg hp b) (weight_nonneg hq a))

theorem exists_weight (hm : r.Trim) (ha : a ∈ r.s) : ∃ i ∈ r.K, 0 < weight (r.P i) a := by
  obtain ⟨i,hi,hp⟩ := hm.used a ha
  refine ⟨i,hi,?_⟩
  rcases hm.norm i hi with ⟨k,hk⟩|ho
  · rw [hk] at hp ⊢
    have he : k = a := hp.elim id id
    simp [weight,indicator,Pin.vertex,he]
  rcases hp with he|he
  · have hn : (r.P i).b ≠ a := fun e => ho.1 (he.trans e.symm)
    simpa [weight,indicator,he,hn] using ho.2.2
  have hn : (r.P i).a ≠ a := fun e => ho.1 (e.trans he.symm)
  simpa [weight,indicator,he,hn] using ho.2.1

theorem weight_exclusive (hp : P.Valid u r.s r.x) (hs : u.d a c < dist (r.x a) (r.x c))
    (ha : 0 < weight P a) (hc : 0 < weight P c) : False := by
  apply hs.ne'
  rcases weight_mem ha with he|he <;> rcases weight_mem hc with hf|hf <;> rw [← he,← hf]
  · rw [dist_self,u.self]
  · exact hp.2.2.1
  · rw [dist_comm,u.symm P.b]; exact hp.2.2.1
  rw [dist_self,u.self]

namespace Measures
variable (m : Measures r)

/-- Coefficient in twice the minimized energy, using ordered leaf pairs. -/
def diagonal (a c : L) : ℝ :=
  ∑ i ∈ r.K, ∑ j ∈ r.K, m.coeff i j * mass (r.P i) (r.P j) a c

variable [Fintype L]

theorem diagonal_pos (h : Frame r) (hv : r.Valid u) (hm : r.Trim) (ha : a ∈ r.s)
    (hc : c ∈ r.s) (hs : u.d a c < dist (r.x a) (r.x c)) : 0 < m.diagonal a c := by
  obtain ⟨i,hi,hi'⟩ := exists_weight hm ha
  obtain ⟨j,hj,hj'⟩ := exists_weight hm hc
  have hne : i ≠ j := by
    rintro rfl
    exact weight_exclusive (hv.pin i hi) hs hi' hj'
  have hp : 0 < mass (r.P i) (r.P j) a c :=
    add_pos_of_pos_of_nonneg (mul_pos hi' hj')
      (mul_nonneg (weight_nonneg (hv.pin _ hi) c) (weight_nonneg (hv.pin _ hj) a))
  have hn : ∀ i ∈ r.K, ∀ j ∈ r.K, 0 ≤ m.coeff i j * mass (r.P i) (r.P j) a c :=
    fun _ hi _ hj => mul_nonneg (m.coeff_nonneg h hi hj)
      (mass_nonneg (hv.pin _ hi) (hv.pin _ hj) _ _)
  exact (mul_pos (m.coeff_pos h hi hj hne) hp).trans_le
    ((single_le_sum (hn i hi) hj).trans (single_le_sum (fun _ hk => sum_nonneg (hn _ hk)) hi))

theorem pair_change (hv : r.Valid u) (hq : FlexQuad u r a b c d) {y : L → Plane}
    (hy : Keeps u r y) :
    m.pairEnergy (pins r y) - m.pairEnergy (pins r r.x) =
      m.diagonal a c * delta r.x y a c + m.diagonal b d * delta r.x y b d := by
  unfold pairEnergy diagonal
  simp only [← sum_sub_distrib,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [← mul_sub,pins,pins,pins,pins,pin_delta hq hy (hv.pin i hi) (hv.pin j hj)]
  ring

end Measures
end RodEnergy

open RodEnergy

theorem energyComparison [Fintype L] (ht : Top u v W r) (hm : r.Trim)
    (hf : MildFull r) (hg : GTree r.V r.E) (hb : r.Balanced)
    (hq : FlexQuad u r a b c d) : EnergyComparison u r a b c d := by
  have h : Frame r := ⟨hg,hf,ht.sub⟩
  let m := h.measures
  refine ⟨m.diagonal a c,m.diagonal b d,
    m.diagonal_pos h ht.toValid hm (by simp [hq.support]) (by simp [hq.support]) hq.ac,
    m.diagonal_pos h ht.toValid hm (by simp [hq.support]) (by simp [hq.support]) hq.bd,?_⟩
  intro y hs hy
  have he := sub_nonneg.mpr (m.compare h ht hb hs hy)
  rw [m.pair_change ht.toValid hq hy,RodEnergy.delta,RodEnergy.delta] at he
  linarith only [he]

end GP.Even
