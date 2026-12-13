import GPEven.ChargeCompact

/-! The feasible domain is midpoint convex in squared prices. Taking the
pointwise quadratic mean strictly increases the objective over the mean of
two different admissible assignments. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {τ σ : Finset L → ℝ}

/-- Quadratic mean on prices, including the zero extension. -/
def rmsPrice (τ σ : Finset L → ℝ) (C : Finset L) : ℝ :=
  Real.sqrt ((τ C ^ 2 + σ C ^ 2) / 2)

omit [Fintype L] [DecidableEq L] in
theorem rmsPrice_sq (τ σ : Finset L → ℝ) (C : Finset L) :
    rmsPrice τ σ C ^ 2 = (τ C ^ 2 + σ C ^ 2) / 2 :=
  Real.sq_sqrt (by positivity)

omit [Fintype L] [DecidableEq L] in
theorem rmsPrice_ge (τ σ : Finset L → ℝ) (C : Finset L) :
    (τ C + σ C)/2 ≤ rmsPrice τ σ C := by
  have hp : 0 ≤ rmsPrice τ σ C := Real.sqrt_nonneg _
  by_contra! hn
  have hsq := (sq_lt_sq₀ hp (hp.trans hn.le)).mpr hn
  rw [rmsPrice_sq] at hsq
  nlinarith only [hsq,sq_nonneg (τ C - σ C)]

omit [Fintype L] [DecidableEq L] in
theorem rmsPrice_gt (τ σ : Finset L → ℝ) {C : Finset L} (hne : τ C ≠ σ C) :
    (τ C + σ C)/2 < rmsPrice τ σ C := by
  apply (rmsPrice_ge τ σ C).lt_of_ne
  intro he
  have hs := rmsPrice_sq τ σ C
  rw [← he] at hs
  nlinarith only [hs,sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

theorem Feasible.rms (hτ : u.Feasible τ) (hσ : u.Feasible σ) :
    u.Feasible (rmsPrice τ σ) where
  off C hc := by simp [rmsPrice,hτ.off C hc,hσ.off C hc]
  lower C hc := (by linarith only [hτ.lower C hc,hσ.lower C hc] :
    q * u.height C ≤ (τ C + σ C)/2).trans (rmsPrice_ge τ σ C)
  fixed C hc hm := by
    have hh : 0 ≤ q * u.height C := mul_nonneg q_pos.le (u.height_nonneg _)
    unfold rmsPrice
    rw [hτ.fixed C hc hm,hσ.fixed C hc hm,add_self_div_two,Real.sqrt_sq hh]
  pair C hc D hd hcd := by
    rw [rmsPrice_sq,rmsPrice_sq]
    rw [show (τ C ^ 2 + σ C ^ 2) / 2 / (u.height C)^2 =
      (τ C ^ 2 / (u.height C)^2 + σ C ^ 2 / (u.height C)^2) / 2 by ring]
    rw [show (τ D ^ 2 + σ D ^ 2) / 2 / (4 * (u.height D)^2 - (u.height C)^2) =
      (τ D ^ 2 / (4 * (u.height D)^2 - (u.height C)^2) +
       σ D ^ 2 / (4 * (u.height D)^2 - (u.height C)^2)) / 2 by ring]
    linarith only [hτ.pair C hc D hd hcd,hσ.pair C hc D hd hcd]

theorem Feasible.cost_rms (hτ : u.Feasible τ) (hσ : u.Feasible σ) (hne : τ ≠ σ) :
    (u.cost τ + u.cost σ)/2 < u.cost (rmsPrice τ σ) := by
  have he : (u.cost τ + u.cost σ)/2 = u.cost (fun C => (τ C + σ C)/2) := by
    rw [cost,cost,cost,← sum_add_distrib,sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  apply u.cost_strict (fun C _ => rmsPrice_ge τ σ C)
  obtain ⟨C,hc⟩ := Function.ne_iff.mp hne
  have hn : C ∈ u.nodes := by
    by_contra h
    exact hc ((hτ.off _ h).trans (hσ.off _ h).symm)
  exact ⟨_,hn,rmsPrice_gt τ σ hc⟩

variable (u)

theorem Bstar_achieved (hn : 3 ≤ Fintype.card L) :
    ∃! τ, u.Feasible τ ∧ u.cost τ = u.Bstar := by
  obtain ⟨τ,hτ,hc⟩ := (u.cost_isGreatest hn).1
  refine ⟨τ,⟨hτ,hc⟩,?_⟩
  rintro σ ⟨hσ,hd⟩
  by_contra hne
  have hs := hσ.cost_rms hτ hne
  have hl := u.cost_le_Bstar hn (hσ.rms hτ)
  linarith only [hs,hl,hc,hd]

end GP.Ultra
