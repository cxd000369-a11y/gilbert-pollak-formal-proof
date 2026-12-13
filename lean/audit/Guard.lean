import GP

/-!
Type and non-vacuity checks. These tests are downstream of the proof.
The two-point identities below use the triangle inequality alone.
-/
namespace Audit
open Finset GP GP135

theorem literal : ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ X.card →
    sInf {r : ℝ | ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), X ⊆ Y ∧ M Y = r} ≥
      (Real.sqrt 3 / 2) * M X := GP.gilbert_pollak

theorem library : OrdinaryGilbertPollak := GP.gilbert_pollak_library

theorem lower {X : Finset Plane} {a b : Plane} (ha : a ∈ X) (hb : b ∈ X) :
    dist a b ≤ S X := by
  apply le_S
  intro Y h
  obtain ⟨E,t,he⟩ := M_attained (show Y.Nonempty from ⟨a,h ha⟩)
  exact (t.dist_le_total id _ (h ha) _ (h hb)).trans_eq he

theorem positive (X : Finset Plane) (h : 2 ≤ X.card) : 0 < S X ∧ 0 < M X := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h
  have hs := lt_of_lt_of_le (dist_pos.mpr hab) (lower ha hb)
  exact ⟨hs,lt_of_lt_of_le hs (S_le (Finset.Subset.refl _))⟩

theorem pair (a b : Plane) (h : a ≠ b) :
    ({a,b} : Finset Plane).card = 2 ∧ M {a,b} = dist a b ∧ S {a,b} = dist a b := by
  have ht : GTree ({a,b} : Finset Plane) {(b,a)} :=
    GTree.grow (GTree.single b) (mem_singleton_self _) (by simpa using h)
  have hu : M {a,b} ≤ dist a b := by
    simpa only [sum_singleton,dist_comm b a] using M_le ht.spanning
  have hl : dist a b ≤ S {a,b} :=
    lower (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
  have hsm : S {a,b} ≤ M {a,b} := S_le (Finset.Subset.refl _)
  exact ⟨by simp [h],le_antisymm hu (hl.trans hsm),le_antisymm (hsm.trans hu) hl⟩

theorem witness : ∃ X : Finset (EuclideanSpace ℝ (Fin 2)),
    X.card = 2 ∧ M X = 1 ∧ S X = 1 := by
  let b : Plane := EuclideanSpace.single (0 : Fin 2) 1
  have hd : dist (0 : Plane) b = 1 := by
    rw [plane_distance]
    norm_num [b, EuclideanSpace.single_apply]
  have hn : (0 : Plane) ≠ b := dist_pos.mp (hd.symm ▸ zero_lt_one)
  exact ⟨{0,b},by simpa only [hd] using pair 0 b hn⟩

#print axioms literal
#print axioms library
#print axioms lower
#print axioms positive
#print axioms pair
#print axioms witness
end Audit