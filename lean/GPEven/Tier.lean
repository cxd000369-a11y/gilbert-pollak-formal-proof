import GPEven.TierCount

/-! Two prescribed merge contributions and one contribution for each remaining connection. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] (u : Ultra L)

theorem weight_ge_one {C : Finset L} (hc : C ∈ u.nodes) :
    1 ≤ ((u.children C).card : ℝ) - 1 := by
  have hh : (2 : ℝ) ≤ (u.children C).card := by exact_mod_cast u.two_le_children hc
  linarith

theorem weight_pos {C : Finset L} (hc : C ∈ u.nodes) :
    0 < ((u.children C).card : ℝ) - 1 :=
  zero_lt_one.trans_le (u.weight_ge_one hc)

theorem cost_mono {σ τ : Finset L → ℝ} (h : ∀ C ∈ u.nodes, σ C ≤ τ C) :
    u.cost σ ≤ u.cost τ :=
  sum_le_sum fun _ hc => mul_le_mul_of_nonneg_left (h _ hc) (u.weight_pos hc).le

theorem cost_strict {σ τ : Finset L → ℝ} (h : ∀ C ∈ u.nodes, σ C ≤ τ C)
    (hd : ∃ C ∈ u.nodes, σ C < τ C) : u.cost σ < u.cost τ := by
  obtain ⟨C,hc,hh⟩ := hd
  exact sum_lt_sum (fun _ hm => mul_le_mul_of_nonneg_left (h _ hm) (u.weight_pos hm).le)
    ⟨C,hc,mul_lt_mul_of_pos_left hh (u.weight_pos hc)⟩

theorem cost_ordinary [Nonempty L] : u.cost u.ordinaryPrice = q * u.H := by
  rw [u.H_eq_cost,cost,cost,mul_sum]
  apply sum_congr rfl
  intro C hc
  rw [ordinaryPrice,if_pos hc]
  ring

theorem H_lower [Nonempty L] :
    ((Fintype.card L : ℝ) - 1) * u.rho ≤ u.H := by
  rw [u.H_eq_cost,cost,← u.multiplicities,sum_mul]
  exact sum_le_sum fun _ h => mul_le_mul_of_nonneg_left (u.rho_le_height h) (u.weight_pos h).le

theorem H_triple {i j k : L} (a : i ≠ j) (b : u.d i j ≤ u.d i k)
    (c : u.d i k = u.d j k) (hn : 1 ≤ u.rho) :
    (Fintype.card L : ℝ) - 3 + u.d i j + u.d i k ≤ u.H := by
  letI : Nonempty L := ⟨i⟩
  have hik : i ≠ k := mt (u.d_eq_zero_iff i k).mpr ((u.pos a).trans_le b).ne'
  let A := u.joinNode i j
  let B := u.joinNode i k
  have ha : A ∈ u.nodes := u.joinNode_mem a
  have hb : B ∈ u.nodes := u.joinNode_mem hik
  have ht : A = B → 3 ≤ (u.children A).card := by
    intro he
    have ha' : u.d i k = u.height A := by rw [he,u.height_joinNode]
    exact u.children_three ha (u.left_mem_joinNode _ _) (u.right_mem_joinNode _ _)
      (show k ∈ A by rw [he]; exact u.right_mem_joinNode _ _)
      (u.height_joinNode _ _).symm ha' (c.symm.trans ha')
  let w (C : Finset L) := ((u.children C).card : ℝ) - 1
  let f (C : Finset L) (E : Finset L) := if E = C then u.height E - 1 else 0
  have hf {C : Finset L} (hc : C ∈ u.nodes) : ∑ D ∈ u.nodes, f C D = u.height C - 1 := by
    simp [f,hc]
  have hl : ∑ D ∈ u.nodes, (w D + f A D + f B D) ≤ u.H := by
    rw [u.H_eq_cost,cost]
    apply sum_le_sum
    intro D hd
    have hm : 1 ≤ w D := u.weight_ge_one hd
    have hh := hn.trans (u.rho_le_height hd)
    dsimp [f]
    split_ifs with ho hp hp
    · have ht' : (3:ℝ) ≤ (u.children D).card := by
        rw [ho]
        exact_mod_cast ht (ho.symm.trans hp)
      have ht'' : 2 ≤ w D := by dsimp [w]; linarith
      exact show w D + (u.height D - 1) + (u.height D - 1) ≤ w D * u.height D from by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht'') (sub_nonneg.mpr hh)]
    all_goals
      change _ ≤ w D * u.height D
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hh),hh]
  rw [sum_add_distrib,sum_add_distrib,hf ha,hf hb] at hl
  dsimp only [A,B,w] at hl
  rw [u.multiplicities,u.height_joinNode,u.height_joinNode] at hl
  linarith only [hl]

namespace Feasible
variable {u} {τ : Finset L → ℝ} (h : u.Feasible τ)
include h

theorem cost_lower [Nonempty L] : q * u.H ≤ u.cost τ := by
  rw [← u.cost_ordinary]
  apply u.cost_mono
  intro C hc
  rw [ordinaryPrice,if_pos hc]
  exact h.lower _ hc

theorem priced_triple {i j k : L} (a : i ≠ j) (b : u.d i j ≤ u.d i k)
    (c : u.d i k = u.d j k) (hn : 1 ≤ u.rho) :
    q * ((Fintype.card L : ℝ) - 3 + u.d i j + u.d i k) ≤ h.priced.H := by
  letI : Nonempty L := ⟨i⟩
  rw [h.priced_H]
  exact (mul_le_mul_of_nonneg_left (u.H_triple a b c hn) q_pos.le).trans h.cost_lower

end Feasible
end GP.Ultra
