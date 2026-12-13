import GPEven.Tier

/-! Compactness of the exact all-pairs feasible set for at least three labels. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] (u : Ultra L)

theorem ordinaryPrice_on {C : Finset L} (hc : C ∈ u.nodes) :
    u.ordinaryPrice C = q * u.height C := if_pos hc

theorem ordinary_strict {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.nodes)
    (hcd : C ⊂ D) :
    (u.ordinaryPrice C)^2 / (u.height C)^2 +
      (u.ordinaryPrice D)^2 / (4 * (u.height D)^2 - (u.height C)^2) < 1 := by
  rw [u.ordinaryPrice_on hc,u.ordinaryPrice_on hd]
  exact ordinary_pair_strict (u.height_pos hc) (u.height_lt_of_ssubset hc hd hcd)

theorem ordinary_feasible : u.Feasible u.ordinaryPrice where
  off _ hc := if_neg hc
  lower _ hc := (u.ordinaryPrice_on hc).ge
  fixed _ hc _ := u.ordinaryPrice_on hc
  pair _ hc _ hd hcd := (u.ordinary_strict hc hd hcd).le

theorem has_proper_node (hn : 3 ≤ Fintype.card L)
    (hc : (u.children univ).card = 2) : ∃ D ∈ u.nodes, D ⊂ (univ : Finset L) := by
  by_contra! h
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have he : u.nodes = {univ} := by
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨u.univ_node (by omega),fun C hC => Subset.antisymm (subset_univ C)
      (by by_contra hn'; exact h C hC ⟨subset_univ C,hn'⟩)⟩
  have hm := u.multiplicities
  rw [he,sum_singleton,hc] at hm
  have hr : (3 : ℝ) ≤ Fintype.card L := by exact_mod_cast hn
  norm_num at hm
  linarith

namespace Feasible
variable {u} {τ : Finset L → ℝ} (h : u.Feasible τ)
include h

theorem upper (hn : 3 ≤ Fintype.card L) {C : Finset L} (hc : C ∈ u.nodes) :
    τ C ≤ u.height C := by
  have hn' := u.univ_node (by omega)
  by_cases hC : C = univ
  · subst C
    by_cases hm : 3 ≤ (u.children univ).card
    · rw [h.fixed _ hn' hm]
      apply mul_le_of_le_one_left (u.height_nonneg _)
      nlinarith only [q_sq,sq_nonneg (q-1)]
    obtain ⟨D,hd,hdu⟩ := u.has_proper_node hn (by have := u.two_le_children hn'; omega)
    apply (sq_le_sq₀ (h.pos hn').le (u.height_pos hn').le).mp
    exact (pair_upper_sq (u.height_pos hd) (u.height_lt_of_ssubset hd hn' hdu) (h.lower D hd)
      (h.pair _ hd _ hn' hdu)).trans (sub_le_self _ (by positivity))
  have hs : C ⊂ (univ : Finset L) := ⟨subset_univ C,fun h => hC (Subset.antisymm (subset_univ C) h)⟩
  exact (sq_le_sq₀ (h.pos hc).le (u.height_pos hc).le).mp
    (pair_low_sq (u.height_pos hc) (u.height_lt_of_ssubset hc hn' hs) (h.pair _ hc _ hn' hs))

theorem bounded (hn : 3 ≤ Fintype.card L) (C : Finset L) : τ C ∈ Set.Icc 0 (u.height C) := by
  by_cases hc : C ∈ u.nodes
  · exact ⟨(h.pos hc).le,h.upper hn hc⟩
  rw [h.off _ hc]
  exact ⟨le_rfl,u.height_nonneg _⟩

end Feasible


theorem continuous_cost : Continuous u.cost := by
  unfold cost
  exact continuous_finset_sum _ fun C _ => continuous_const.mul (continuous_apply C)

private theorem closed_forall {ι : Sort*} {X : Type*} [TopologicalSpace X]
    {F : ι → X → Prop} (hc : ∀ i, IsClosed {x | F i x}) :
    IsClosed {x | ∀ i, F i x} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter hc

theorem feasible_closed : IsClosed {τ | u.Feasible τ} := by
  let A := {τ : Finset L → ℝ | ∀ C, C ∉ u.nodes → τ C = 0}
  let B := {τ : Finset L → ℝ | ∀ C ∈ u.nodes, q * u.height C ≤ τ C}
  let F := {τ : Finset L → ℝ | ∀ C ∈ u.nodes, 3 ≤ (u.children C).card → τ C = q * u.height C}
  let P := {τ : Finset L → ℝ | ∀ C ∈ u.nodes, ∀ D ∈ u.nodes, C ⊂ D →
    (τ C)^2 / (u.height C)^2 + (τ D)^2 / (4 * (u.height D)^2 - (u.height C)^2) ≤ 1}
  have hA : IsClosed A := closed_forall fun C => closed_forall fun _ =>
    isClosed_eq (continuous_apply C) continuous_const
  have hB : IsClosed B := closed_forall fun C => closed_forall fun _ =>
    isClosed_le continuous_const (continuous_apply C)
  have hF : IsClosed F := closed_forall fun C => closed_forall fun _ => closed_forall fun _ =>
    isClosed_eq (continuous_apply C) continuous_const
  have hP : IsClosed P := closed_forall fun C => closed_forall fun _ => closed_forall fun D =>
    closed_forall fun _ => closed_forall fun _ =>
      isClosed_le ((((continuous_apply C).pow 2).div_const _).add
        (((continuous_apply D).pow 2).div_const _)) continuous_const
  have he : {τ | u.Feasible τ} = A ∩ (B ∩ (F ∩ P)) := by
    ext τ
    exact ⟨fun h : u.Feasible τ => ⟨h.off,h.lower,h.fixed,h.pair⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩
  rw [he]
  exact hA.inter (hB.inter (hF.inter hP))

theorem feasible_compact (hn : 3 ≤ Fintype.card L) : IsCompact {τ | u.Feasible τ} := by
  have h : IsCompact {τ : Finset L → ℝ | ∀ C, τ C ∈ Set.Icc 0 (u.height C)} :=
    isCompact_pi_infinite fun C => isCompact_Icc
  exact h.of_isClosed_subset u.feasible_closed (fun _ ht => Feasible.bounded ht hn)

theorem cost_isGreatest (hn : 3 ≤ Fintype.card L) :
    IsGreatest (u.cost '' {τ | u.Feasible τ}) u.Bstar := by
  obtain ⟨τ,ht,hmax⟩ := (u.feasible_compact hn).exists_isMaxOn
    ⟨_,u.ordinary_feasible⟩ u.continuous_cost.continuousOn
  have hg : IsGreatest (u.cost '' {σ | u.Feasible σ}) (u.cost τ) := by
    refine ⟨⟨_,ht,rfl⟩,?_⟩
    rintro _ ⟨σ,hσ,rfl⟩
    exact hmax hσ
  rw [Bstar,if_neg (show Fintype.card L ≠ 2 by omega),hg.csSup_eq]
  exact hg

theorem cost_le_Bstar (hn : 3 ≤ Fintype.card L) {τ : Finset L → ℝ}
    (h : u.Feasible τ) : u.cost τ ≤ u.Bstar :=
  (u.cost_isGreatest hn).2 ⟨_,h,rfl⟩

end GP.Ultra
