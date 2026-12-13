import GPEven.MergeNodes
import GPEven.PricePair

/-! The ultrametric induced by a feasible price on the original hierarchy. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {τ : Finset L → ℝ}

namespace Feasible
variable (h : u.Feasible τ)
include h

theorem pos {C : Finset L} (hc : C ∈ u.nodes) : 0 < τ C :=
  (mul_pos q_pos (u.height_pos hc)).trans_le (h.lower C hc)

theorem join_self (i : L) : τ (u.joinNode i i) = 0 := by
  apply h.off
  intro hc
  have hp := u.height_pos hc
  rw [u.height_joinNode,u.self] at hp
  exact lt_irrefl _ hp

theorem gap {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.nodes) (hcd : C ⊂ D) :
    (4 * Real.sqrt 3 / 9) * (u.height D - u.height C) ≤ τ D - τ C :=
  pair_gap (u.height_pos hc) (u.height_lt_of_ssubset hc hd hcd) (h.lower D hd) (h.pair C hc D hd hcd)

theorem strict {C D : Finset L} (hc : C ∈ u.nodes) (hd : D ∈ u.nodes) (hcd : C ⊂ D) :
    τ C < τ D :=
  sub_pos.mp ((mul_pos (by positivity)
    (sub_pos.mpr (u.height_lt_of_ssubset hc hd hcd))).trans_le (h.gap hc hd hcd))

theorem join_lt {i j k : L} (hjk : u.d i j < u.d i k) :
    τ (u.joinNode i j) < τ (u.joinNode i k) := by
  have hik : i ≠ k := by
    rintro rfl
    rw [u.self] at hjk
    exact (not_lt.mpr (u.nonneg _ _)) hjk
  by_cases hne : i = j
  · rw [← hne,h.join_self]
    exact h.pos (u.joinNode_mem hik)
  exact h.strict (u.joinNode_mem hne) (u.joinNode_mem hik)
    (u.joinNode_ssubset_joinNode hjk)

theorem join_le {i j k : L} (hjk : u.d i j ≤ u.d i k) :
    τ (u.joinNode i j) ≤ τ (u.joinNode i k) := by
  rcases hjk.eq_or_lt with he|hlt
  · rw [joinNode,joinNode,he]
  exact (h.join_lt hlt).le

/-- The price distance between distinct labels uses the fee of their
least common cluster. -/
def priced : Ultra L where
  d i j := τ (u.joinNode i j)
  self := h.join_self
  symm i j := congrArg τ (u.joinNode_comm i j)
  pos := fun hne => h.pos (u.joinNode_mem hne)
  tri i j k := by
    rcases le_max_iff.mp (u.tri i j k) with ha|ha
    · exact le_max_of_le_left (h.join_le ha)
    rw [u.joinNode_comm i j,u.joinNode_comm k j]
    rw [u.symm i j,u.symm k j] at ha
    exact le_max_of_le_right (h.join_le ha)


theorem priced_d (i j : L) : h.priced.d i j = τ (u.joinNode i j) := rfl

theorem priced_le_iff (i j k : L) : h.priced.d i j ≤ h.priced.d i k ↔ u.d i j ≤ u.d i k :=
  ⟨fun ha => le_of_not_gt fun hb => (not_lt.mpr ha) (h.join_lt hb),h.join_le⟩

theorem priced_lt_iff (i j k : L) : h.priced.d i j < h.priced.d i k ↔ u.d i j < u.d i k := by
  rw [← not_le,← not_le,h.priced_le_iff]

theorem priced_eq_iff (i j k : L) : h.priced.d i j = h.priced.d i k ↔ u.d i j = u.d i k := by
  rw [le_antisymm_iff,le_antisymm_iff,h.priced_le_iff,h.priced_le_iff]

theorem priced_lower (i j : L) : q * u.d i j ≤ h.priced.d i j := by
  by_cases he : i = j
  · rw [he,u.self,h.priced.self,mul_zero]
  simpa only [u.height_joinNode] using h.lower _ (u.joinNode_mem he)

theorem priced_pair {i j k : L} (a : i ≠ j) (b : u.d i j < u.d i k) :
    (h.priced.d i j)^2 / (u.d i j)^2 + (h.priced.d i k)^2 / (4 * (u.d i k)^2 - (u.d i j)^2) ≤ 1 := by
  have ne := mt (u.d_eq_zero_iff i k).mpr ((u.pos a).trans b).ne'
  simpa only [u.height_joinNode] using h.pair _ (u.joinNode_mem a) _
    (u.joinNode_mem ne) (u.joinNode_ssubset_joinNode b)

theorem priced_gap {i j k : L} (a : i ≠ j) (b : u.d i j < u.d i k) :
    (4 * Real.sqrt 3 / 9) * (u.d i k - u.d i j) ≤ h.priced.d i k - h.priced.d i j :=
  pair_gap (u.pos a) b (h.priced_lower i k) (h.priced_pair a b)

theorem priced_equilateral {i j k : L} (a : i ≠ j)
    (e : u.d i j = u.d i k) (f : u.d i j = u.d j k) :
    h.priced.d i j = q * u.d i j := by
  have he := u.height_joinNode i j
  have ha := u.joinNode_mem a
  have hc := u.children_three ha (u.left_mem_joinNode i j) (u.right_mem_joinNode i j)
    (u.mem_joinNode.mpr e.ge) he.symm (e.symm.trans he.symm) (f.symm.trans he.symm)
  exact (h.fixed _ ha hc).trans (congrArg (q * ·) he)

theorem priced_upper_sq {i j k : L} (a : i ≠ j) (b : u.d i j < u.d i k) :
    (h.priced.d i k)^2 ≤ (u.d i k)^2 - (u.d i j)^2/4 :=
  pair_upper_sq (u.pos a) b (h.priced_lower i j) (h.priced_pair a b)

theorem priced_joinNode (i j : L) : h.priced.joinNode i j = u.joinNode i j := by
  ext k
  rw [mem_joinNode,mem_joinNode,h.priced_le_iff]

theorem priced_nodes : h.priced.nodes = u.nodes := by
  simp only [nodes,h.priced_joinNode]


theorem priced_height {C : Finset L} (hc : C ∈ u.nodes) : h.priced.height C = τ C := by
  obtain ⟨i,j,_,rfl⟩ := u.mem_nodes.mp hc
  have e := h.priced.height_joinNode i j
  rw [h.priced_joinNode] at e
  exact e

theorem priced_children {C : Finset L} (hc : C ∈ u.nodes) :
    h.priced.children C = u.children C := by
  apply image_congr
  intro i hi
  have he : ∃ j, u.d i j = u.height C := by
    obtain ⟨a,b,_,rfl⟩ := u.mem_nodes.mp hc
    have ha := u.d_le_height hi (u.left_mem_joinNode a b)
    have hb := u.d_le_height hi (u.right_mem_joinNode a b)
    have ht := u.tri a b i
    rw [u.symm a i,← u.height_joinNode a b] at ht
    rcases le_max_iff.mp ht with ht|ht
    · exact ⟨a,le_antisymm ha ht⟩
    · exact ⟨b,le_antisymm hb ht⟩
  obtain ⟨j,hj⟩ := he
  have he' : h.priced.d i j = h.priced.height C := by
    rw [h.priced_height hc,h.priced_d,joinNode,hj,u.cls_node hc hi]
  ext k
  rw [mem_below,mem_below,← he',← hj,h.priced_lt_iff]

end Feasible
end GP.Ultra
