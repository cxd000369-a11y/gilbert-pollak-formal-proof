import GPEven.Main
import GPEven.Interfaces

/-! # Quantifiers for equality and numbers of optimal images

For prescribed data, existence of a competitor at the bound and optimal
value at the bound are equivalent. For fixed coordinates the counted
objects are subsets of the plane, with no quotient by symmetries.
-/
noncomputable section
namespace GP199
open Finset

theorem attainable_iff {I : Type} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (x : I → Plane) (hn : 4 ≤ Fintype.card I)
    (he : _root_.Even (Fintype.card I)) (hd : PositiveUltra d)
    (hx : ∀ i j, d i j ≤ dist (x i) (x j)) :
    (∃ N, lengthOn (univ.image x) N (Real.sqrt (Bstar d ^ 2 + rho d ^ 2 / 4))) ↔
      extremalData d x := by
  obtain ⟨_,hl,⟨N,hN⟩,h,_⟩ := theoremA I d x hn he hd hx
  rw [← h]
  constructor
  · rintro ⟨D,hD⟩
    letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    refine le_antisymm ?_ hl
    rw [GP.Even.library_S (univ_nonempty.image _)]
    exact GP.Even.S_le_lengthOn hD
  intro hs
  rw [← hs]
  exact ⟨N,hN⟩

variable {X : Finset Plane}

theorem unique_six (hn : 6 ≤ X.card) (he : _root_.Even X.card)
    (h : 4 * (S X)^2 = 4 * (Bstar (bottleneck X))^2 + (spacing X)^2) :
    ∃! N, lengthOn X N (S X) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,_⟩ := theoremE X (by omega) he
  have hh := (hc h).2
  have hx : ¬ exceptionalFour (bottleneck X) := by
    intro hx
    have hn' := hx.1
    rw [Fintype.card_coe] at hn'
    omega
  rw [if_neg hx] at hh
  obtain ⟨N,hN⟩ := Set.ncard_eq_one.mp hh
  exact ⟨N,Set.eq_singleton_iff_unique_mem.mp hN⟩

theorem four_count (hn : X.card = 4)
    (h : 4 * (S X)^2 = 4 * (Bstar (bottleneck X))^2 + (spacing X)^2) :
    let d := bottleneck X
    let two := (∀ i j, i ≠ j → d i j = spacing X) ∨
      (∃ i, ∀ j, i ≠ j → spacing X < d i j)
    (two → ∃ U V, U ≠ V ∧ optima X = {U,V}) ∧
    (¬two → ∃! N, lengthOn X N (S X)) := by
  obtain ⟨_,_,_,_,hr,_,_,_,_,_,hc,_⟩ := theoremE X (by omega) (by rw [hn]; decide)
  have h' := (hc h).2
  dsimp only
  have hn' : Fintype.card ↥X = 4 := by rw [Fintype.card_coe,hn]
  simp only [exceptionalFour,hn',true_and,hr] at h'
  constructor
  · intro ht
    rw [if_pos ht] at h'
    exact Set.ncard_eq_two.mp h'
  intro ht
  rw [if_neg ht] at h'
  obtain ⟨N,hN⟩ := Set.ncard_eq_one.mp h'
  exact ⟨N,Set.eq_singleton_iff_unique_mem.mp hN⟩

end GP199
