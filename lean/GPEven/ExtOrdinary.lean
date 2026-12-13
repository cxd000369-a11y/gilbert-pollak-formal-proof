import GPEven.ExtThreshold

/-! # Charging one and the same direction class at all occupied levels -/

noncomputable section
namespace GP.Even
open Finset

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {i j : L} {X Y Z U : Finset L} {r h : ℝ}

theorem Part3.fee_le (s : Part3 X Y Z) (C : Finset L) :
    fee C univ ≤ fee C X + fee C Y + fee C Z := by
  rw [← s.cover]
  exact (fee.subadd C _ _).trans (add_le_add_right (fee.subadd C _ _) _)

theorem Part3.sdiff (s : Part3 X Y Z) : univ \ X = Y ∪ Z := by
  ext i
  simp only [mem_sdiff,mem_univ,true_and,mem_union]
  exact ⟨fun h => (s.mem i).resolve_left h,fun h hi =>
    h.elim (s.cross hi) (s.flip.cross hi)⟩

theorem Part3.fee_eq_of_miss (s : Part3 X Y Z) {C : Finset L}
    (hc : C.Nonempty) (hd : Disjoint C Z) :
    fee C X + fee C Y + fee C Z = 1 := by
  have he := fee.compl hc X
  rw [s.sdiff,fee.union_of_disjoint Y hd] at he
  rwa [fee.of_disjoint hd,add_zero]

/-- At a level, the entire surplus comes from classes meeting all three groups. -/
theorem Part3.triple_fee (s : Part3 X Y Z) {C : Finset L} (hc : C.Nonempty) :
    fee C X + fee C Y + fee C Z - fee C univ =
      if ¬ Disjoint C X ∧ ¬ Disjoint C Y ∧ ¬ Disjoint C Z then (1:ℝ)/2 else 0 := by
  rw [fee.of_subset hc (subset_univ C)]
  by_cases hx : Disjoint C X
  · rw [if_neg (fun h => h.1 hx)]
    linarith only [s.rot.fee_eq_of_miss hc hx]
  by_cases hy : Disjoint C Y
  · rw [if_neg (fun h => h.2.1 hy)]
    linarith only [s.flip.fee_eq_of_miss hc hy]
  by_cases hz : Disjoint C Z
  · rw [if_neg (fun h => h.2.2 hz)]
    linarith only [s.fee_eq_of_miss hc hz]
  have hm {A B : Finset L} (ha : ¬ Disjoint C A) (hb : ¬ Disjoint C B)
      (hd : Disjoint A B) : fee C A = 1/2 := by
    have hs : ¬ C ⊆ A := fun h => hb (hd.mono_left h)
    rw [fee,if_neg ha,if_neg hs]
  rw [if_pos ⟨hx,hy,hz⟩,hm hx hy s.xy,hm hy hz s.yz,hm hz hx s.xz.symm]
  norm_num

theorem Part3.charge_le (s : Part3 X Y Z) (v : Ultra L) (j : L) (r : ℝ) :
    v.charge j univ r ≤ v.charge j X r + v.charge j Y r + v.charge j Z r := by
  simp only [Ultra.charge,← sum_add_distrib]
  exact sum_le_sum fun C _ => s.fee_le C

theorem Part3.charge_half (s : Part3 X Y Z) (v : Ultra L) (i j : L)
    (hr : 0 ≤ r) (hh : r < v.d i j) (hm : tripleCut v X Y Z i (v.d i j) ≤ r) :
    1/2 ≤ v.charge j X r + v.charge j Y r + v.charge j Z r - v.charge j univ r := by
  have hmem : v.cls r i ∈ (v.classes r).erase (v.cls r j) :=
    mem_erase.mpr ⟨fun he => not_le.mpr hh ((v.cls_eq_iff hr i j).mp he),v.cls_mem_classes _ _⟩
  simp only [tripleCut,max_le_iff] at hm
  have he := s.triple_fee (show (v.cls r i).Nonempty from ⟨_,v.self_mem_cls hr i⟩)
  rw [if_pos ⟨cls_meets v X i hr hh hm.1,cls_meets v Y i hr hh hm.2.1,
    cls_meets v Z i hr hh hm.2.2⟩] at he
  simp only [Ultra.charge,← sum_add_distrib,← sum_sub_distrib]
  exact he.ge.trans (single_le_sum (fun C _ => sub_nonneg.mpr (s.fee_le C)) hmem)

def reserve (v : Ultra L) (X Y Z : Finset L) (j : L) : ℝ :=
  v.p j univ - (v.p j X + v.p j Y + v.p j Z)

theorem Part3.reserve_nonneg (s : Part3 X Y Z) (v : Ultra L) (j : L) :
    0 ≤ reserve v X Y Z j := by
  have he := v.p_rules j
  unfold reserve
  rw [← s.cover]
  exact sub_nonneg.mpr ((add_le_add_right (he.union X Y s.xy) _).trans
    (he.union (X ∪ Y) Z (disjoint_union_left.mpr ⟨s.xz,s.yz⟩)))

theorem reserve_int (v : Ultra L) (X Y Z : Finset L) (j : L) :
    reserve v X Y Z j = v.int (fun r =>
      v.charge j X r + v.charge j Y r + v.charge j Z r - v.charge j univ r) := by
  rw [reserve,v.int_sub,v.int_add,v.int_add]
  unfold Ultra.p
  ring

theorem Part3.reserve_cut (s : Part3 X Y Z) (v : Ultra L) (i j : L) :
    (v.d i j - tripleCut v X Y Z i (v.d i j)) / 2 ≤ reserve v X Y Z j := by
  have hm := tripleCut_level v X Y Z i j
  rw [reserve_int]
  conv_lhs =>
    arg 1
    lhs
    rw [← v.int_lt i j]
  conv_lhs =>
    arg 1
    rhs
    rw [← v.int_lt_level hm]
  rw [← v.int_sub,← v.int_div]
  apply v.int_mono
  intro r hr
  have hn := s.charge_le v j r
  by_cases hh : r < v.d i j
  · rw [if_pos hh]
    by_cases hc : r < tripleCut v X Y Z i (v.d i j)
    · rw [if_pos hc]
      linarith only [hn]
    · rw [if_neg hc,sub_zero]
      exact s.charge_half v i j hr hh (le_of_not_gt hc)
  · rw [if_neg hh]
    split <;> linarith only [hn]

/-- The price gap pays for the increment using exactly the same partition. -/
theorem Part3.pay (s : Part3 X Y Z) (g : Geom u v) (hij : i ≠ j) :
    D (tripleCut u X Y Z i (u.d i j)) (u.d i j) (v.d i j) - 1 ≤
      ell v * reserve v X Y Z j := by
  refine (g.D_pay3 X Y Z hij).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (s.reserve_cut v i j) (ell_nonneg v i)

theorem p_le_half (v : Ultra L) (i : L) (hj : j ∈ U) :
    v.p i U ≤ -v.d i j / 2 := by
  have h : v.int (fun r => (if r < v.d i j then (1:ℝ) else 0) / 2) ≤
      v.int (v.charge i U) := by
    apply v.int_mono
    intro r hr
    by_cases he : r < v.d i j
    · rw [if_pos he]
      have hm : v.cls r j ∈ (v.classes r).erase (v.cls r i) :=
        mem_erase.mpr ⟨fun hf => not_le.mpr he ((v.cls_eq_iff hr i j).mp hf.symm),
          v.cls_mem_classes _ _⟩
      have hd : ¬ Disjoint (v.cls r j) U := not_disjoint_iff.mpr ⟨_,v.self_mem_cls hr j,hj⟩
      exact (fee.half_le hd).trans (single_le_sum (fun C _ => fee.nonneg C U) hm)
    · rw [if_neg he,zero_div]
      exact v.charge_nonneg _ _ _
  rw [v.int_div,v.int_lt] at h
  unfold Ultra.p
  linarith only [h]

end GP.Even
