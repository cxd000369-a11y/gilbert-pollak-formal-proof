import GPEven.ChargeUnique
import GPEven.MergeMetric

/-! Binary nodes give strict improvement. The two-label convention is kept
out of both the compactness theorem and the perturbation argument. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset Filter Topology

variable {L : Type} [Fintype L] [DecidableEq L] (u : Ultra L)

theorem H_two (hn : Fintype.card L = 2) : u.H = u.rho := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hn' : 2 ≤ Fintype.card L := hn.ge
  have he : ∀ C ∈ u.nodes, C = univ := by
    intro C hc
    apply eq_of_subset_of_card_le (subset_univ C)
    rw [card_univ,hn]
    exact u.two_le_node hc
  obtain ⟨i,j,hij,hρ⟩ := u.rho_attained hn'
  have hh : u.height univ = u.rho := by
    rw [← he _ (u.joinNode_mem hij),u.height_joinNode,hρ]
  rw [u.H_eq_cost,cost]
  calc
    _ = ∑ C ∈ u.nodes, (((u.children C).card : ℝ) - 1) * u.rho :=
      sum_congr rfl fun C hc => by rw [he C hc,hh]
    _ = u.rho := by rw [← sum_mul,u.multiplicities,hn]; norm_num

theorem Bstar_two (hn : Fintype.card L = 2) : u.Bstar = q * u.rho :=
  if_pos hn

theorem Bstar_lower (hn : 2 ≤ Fintype.card L) : q * u.H ≤ u.Bstar := by
  rcases hn.eq_or_lt with he|hlt
  · rw [u.H_two he.symm,u.Bstar_two he.symm]
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  rw [← u.cost_ordinary]
  exact u.cost_le_Bstar hlt u.ordinary_feasible

theorem Bstar_pos (hn : 2 ≤ Fintype.card L) : 0 < u.Bstar := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hp : 0 < (Fintype.card L : ℝ) - 1 := by
    have hc : (2:ℝ) ≤ Fintype.card L := by exact_mod_cast hn
    linarith
  exact (mul_pos q_pos ((mul_pos hp (u.rho_pos hn)).trans_le u.H_lower)).trans_le (u.Bstar_lower hn)

/-- Perturb a single variable and impose every strict ancestral constraint
simultaneously. This includes distant ancestors and descendants. -/
theorem improve_price {A : Finset L} (ha : A ∈ u.nodes) (hm : (u.children A).card = 2) :
    ∃ τ, u.Feasible τ ∧ u.cost u.ordinaryPrice < u.cost τ := by
  let f (x : ℝ) (C : Finset L) := u.ordinaryPrice C + if C = A then x else 0
  have hf (C : Finset L) : Continuous (fun x => f x C) := by
    by_cases he : C = A
    · simp only [f,he,if_true]
      exact continuous_const.add continuous_id
    simp only [f,if_neg he,add_zero]
    exact continuous_const
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), ∀ C ∈ u.nodes, ∀ D ∈ u.nodes, C ⊂ D →
      (f x C)^2 / (u.height C)^2 +
        (f x D)^2 / (4 * (u.height D)^2 - (u.height C)^2) ≤ 1 := by
    apply (eventually_all_finset u.nodes).mpr
    intro C hc
    apply (eventually_all_finset u.nodes).mpr
    intro D hd
    by_cases hcd : C ⊂ D
    · have hb : Continuous (fun x => (f x C)^2 / (u.height C)^2 +
          (f x D)^2 / (4 * (u.height D)^2 - (u.height C)^2)) :=
        (((hf C).pow 2).div_const _).add (((hf D).pow 2).div_const _)
      have hl := hb.continuousAt (x := 0) |>.eventually (gt_mem_nhds
        (show (f 0 C)^2 / (u.height C)^2 +
          (f 0 D)^2 / (4 * (u.height D)^2 - (u.height C)^2) < 1 by
            simpa [f] using u.ordinary_strict hc hd hcd))
      exact hl.mono fun _ hx _ => hx.le
    exact Eventually.of_forall fun _ h => (hcd h).elim
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hp⟩ := (hpos.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hle (C : Finset L) : u.ordinaryPrice C ≤ f x C :=
    le_add_of_nonneg_right (by split <;> first | exact hx.le | exact le_rfl)
  refine ⟨f x,⟨?_,?_,?_,hp⟩,u.cost_strict (fun C _ => hle C) ⟨A,ha,?_⟩⟩
  · intro C hc
    have hne : C ≠ A := fun he => hc (he.symm ▸ ha)
    simp only [f,if_neg hne,add_zero,ordinaryPrice,if_neg hc]
  · intro C hc
    exact (u.ordinaryPrice_on hc).ge.trans (hle C)
  · intro C hc hm'
    have hne : C ≠ A := by rintro rfl; omega
    simp only [f,if_neg hne,add_zero,u.ordinaryPrice_on hc]
  simp [f,hx]

theorem Bstar_gt (hn : 3 ≤ Fintype.card L) (hb : u.HasBinary) : q * u.H < u.Bstar := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,ha,hm⟩ := hb
  obtain ⟨τ,ht,hc⟩ := u.improve_price ha hm
  rw [← u.cost_ordinary]
  exact hc.trans_le (u.cost_le_Bstar hn ht)

theorem Bstar_eq_iff (hn : 3 ≤ Fintype.card L) : u.Bstar = q * u.H ↔ ¬ u.HasBinary := by
  constructor
  · exact fun he hb => (u.Bstar_gt hn hb).ne' he
  intro hb
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨τ,ht,hc⟩ := (u.cost_isGreatest hn).1
  change u.Feasible τ at ht
  have he : τ = u.ordinaryPrice := by
    funext C
    by_cases hm : C ∈ u.nodes
    · have hm' : (u.children C).card ≠ 2 := fun hv => hb ⟨C,hm,hv⟩
      rw [u.ordinaryPrice_on hm, ht.fixed C hm (by have := u.two_le_children hm; omega)]
    rw [ht.off _ hm,ordinaryPrice,if_neg hm]
  rw [← hc,he,u.cost_ordinary]

end GP.Ultra
