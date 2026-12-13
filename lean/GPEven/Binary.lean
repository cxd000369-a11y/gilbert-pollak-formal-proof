import GPEven.BinaryBound

/-! Lemma 33, the algebraic implication of a critical pair across the root. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {τ : Finset L → ℝ}

namespace Feasible
variable (h : u.Feasible τ)
include h

/-- Only the distance and price of one crossing pair are needed. -/
theorem binaryRoot_of_critical {i j : L} (hn : 3 ≤ Fintype.card L)
    (hu : u.rho = 1) (hT : 1 < u.height univ)
    (hij : u.d i j = u.height univ)
    (hcrit : h.priced.d i j = Real.sqrt ((u.height univ)^2 - 1/4)) :
    u.BinaryRoot (u.height univ) := by
  have hr := u.univ_node (by omega)
  rw [h.priced_d,(u.joinNode_eq_univ_iff _ _).mpr hij] at hcrit
  refine ⟨hn,hT,rfl,?_,?_⟩
  · have hm := u.two_le_children hr
    by_contra hne
    exact (root_high_gt hT).ne ((h.fixed _ hr (by omega)).symm.trans hcrit)
  intro C hc hC
  have hs : C ⊂ (univ : Finset L) := ⟨subset_univ _,fun e => hC (Subset.antisymm (subset_univ _) e)⟩
  have hp := pair_upper_sq (u.height_pos hc) (u.height_lt_of_ssubset hc hr hs)
    (h.lower C hc) (h.pair C hc _ hr hs)
  rw [hcrit,root_high_sq hT] at hp
  have hρ : 1 ≤ u.height C := hu.symm.trans_le (u.rho_le_height hc)
  exact le_antisymm (by nlinarith only [hρ,hp]) hρ

theorem critical_root {i j : L} (hn : 4 ≤ Fintype.card L)
    (hu : u.rho = 1) (hT : 1 < u.height univ)
    (hij : u.d i j = u.height univ)
    (hcrit : h.priced.d i j = Real.sqrt ((u.height univ)^2 - 1/4)) :
    ∃ A : Finset L, A.Nonempty ∧ (univ \ A).Nonempty ∧ ∀ a b, a ≠ b →
      (u.d a b = if (a ∈ A ↔ b ∈ A) then 1 else u.height univ) ∧
      (h.priced.d a b =
        if (a ∈ A ↔ b ∈ A) then q else Real.sqrt ((u.height univ)^2 - 1/4)) := by
  have hm := h.binaryRoot_of_critical (by omega) hu hT hij hcrit
  rw [h.priced_d,(u.joinNode_eq_univ_iff _ _).mpr hij] at hcrit
  let A := u.below (u.height univ) i
  have ht := u.height_pos hm.root
  have hA (a : L) : a ∈ A ↔ u.d i a < u.height univ := u.mem_below
  have hB (a : L) : a ∉ A ↔ u.d i a = u.height univ :=
    ⟨fun ha => le_antisymm (u.d_le_height (mem_univ i) (mem_univ a))
      (le_of_not_gt (mt (hA a).mpr ha)), fun he ha => ((hA a).mp ha).ne he⟩
  refine ⟨A,⟨i,u.self_mem_below ht i⟩,⟨j,mem_sdiff.mpr ⟨mem_univ _,(hB j).mpr hij⟩⟩,?_⟩
  intro a b hab
  have he : (a ∈ A ↔ b ∈ A) ↔ u.d a b < u.height univ := by
    constructor
    · intro he
      by_cases ha : a ∈ A
      · exact (u.tri a b i).trans_lt (max_lt ((u.symm _ _).trans_lt ((hA a).mp ha))
          ((hA b).mp (he.mp ha)))
      by_contra hne
      have hd := le_antisymm (u.d_le_height (mem_univ a) (mem_univ b)) (le_of_not_gt hne)
      have hh := u.children_three hm.root (mem_univ i) (mem_univ a) (mem_univ b)
        ((hB a).mp ha) ((hB b).mp (mt he.mpr ha)) hd
      rw [hm.arity] at hh
      omega
    intro hl
    have e := (u.below_eq_iff ht a b).mpr hl
    rw [hA,hA,← u.below_eq_iff ht,← u.below_eq_iff ht,e]
  rw [h.priced_d]
  by_cases hsame : a ∈ A ↔ b ∈ A
  · rw [if_pos hsame,if_pos hsame]
    have hc := u.joinNode_mem hab
    have hC := mt (u.joinNode_eq_univ_iff a b).mp (he.mp hsame).ne
    have hl := hm.below _ hc hC
    have hlow := h.lower _ hc
    rw [hl,mul_one] at hlow
    have hh := hm.price_loss h hc hC
    rw [hcrit] at hh
    exact ⟨(u.height_joinNode a b).symm.trans hl,by linarith only [hlow,hh]⟩
  rw [if_neg hsame,if_neg hsame]
  have hd := le_antisymm (u.d_le_height (mem_univ a) (mem_univ b)) (le_of_not_gt (mt he.mpr hsame))
  rw [(u.joinNode_eq_univ_iff _ _).mpr hd]
  exact ⟨hd,hcrit⟩

end Feasible
end GP.Ultra
