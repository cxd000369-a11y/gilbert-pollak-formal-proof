import GPEven.TableDelta

/-! # First split evaluation of a potential difference (lemma 11)

All labels take part in the class and split computations.  Below the
first split the centered fee is the membership sign.  Once the class
has split the centered fee vanishes.
-/

noncomputable section
namespace GP.Even
open Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L]
  (v : Ultra L) (U : Finset L) (i j : L) {t h : ℝ}

theorem delta_mem_levels (hh : h ∈ v.levels) : delta v U i h ∈ v.levels := by
  rcases delta_eq_or v U i h with e|⟨k,_,e⟩
  · rwa [e]
  · rw [e]
    exact v.d_mem_levels i k

theorem fee_before_delta (ht : 0 ≤ t) (hd : t < delta v U i h) :
    fee (v.cls t i) U = bit U i := by
  have hi : ∀ j ∈ v.cls t i, bit U i = bit U j := by
    intro j hj
    by_contra hn
    exact (not_le.mpr hd) ((delta_le_d v hn h).trans (v.mem_cls.mp hj))
  by_cases hU : i ∈ U
  · rw [bit,if_pos hU]
    apply fee.of_subset ⟨i,v.self_mem_cls ht i⟩
    intro j hj
    by_cases hj' : j ∈ U
    · exact hj'
    · simpa [bit,hU,hj'] using hi j hj
  · rw [bit,if_neg hU]
    apply fee.of_disjoint
    rw [disjoint_left]
    intro j hj hmem
    simpa [bit,hU,hmem] using hi j hj

theorem fee_after_delta (ht : 0 ≤ t) (th : t < h) (hd : delta v U i h ≤ t) :
    fee (v.cls t i) U = 1/2 := by
  rcases delta_eq_or v U i h with e|⟨k,hk,e⟩
  · exact False.elim ((not_le.mpr th) (e ▸ hd))
  have hi := v.self_mem_cls ht i
  have hx : k ∈ v.cls t i := v.mem_cls.mpr (e ▸ hd)
  rw [fee,if_neg,if_neg]
  · intro hs
    exact hk (by simp [bit,hs hi,hs hx])
  · intro hdj
    exact hk (by simp [bit,disjoint_left.mp hdj hi,disjoint_left.mp hdj hx])


theorem fee_centered (ht : 0 ≤ t) (th : t < h) :
    2*fee (v.cls t i) U - 1 =
      (2*bit U i-1)*(if t < delta v U i h then 1 else 0) := by
  rcases lt_or_ge t (delta v U i h) with hd|hd
  · rw [fee_before_delta v U i ht hd,if_pos hd,mul_one]
  · rw [fee_after_delta v U i ht th hd,if_neg (not_lt.mpr hd),mul_zero]
    norm_num

omit [DecidableEq L] in
theorem int_scalar (r : ℝ) (f : ℝ → ℝ) : v.int (fun t => r*f t) = r*v.int f := by
  unfold Ultra.int
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem p_delta (hh : h ∈ v.levels) (hij : v.d i j ≤ h) :
    2*(v.p i U-v.p j U) =
      (2*bit U i-1)*delta v U i h-(2*bit U j-1)*delta v U j h := by
  have e := v.int_lt_level (delta_mem_levels v U i hh)
  have f := v.int_lt_level (delta_mem_levels v U j hh)
  rw [v.p_sub,← e,← f,← int_scalar,← int_scalar,← int_scalar,← v.int_sub]
  apply v.int_congr
  intro t ht
  rcases lt_or_ge t h with th|th
  · linarith only [fee_centered v U i ht th,fee_centered v U j ht th]
  · rw [v.cls_eq_of_le (hij.trans th),sub_self,
      if_neg (not_lt.mpr ((delta_le v U i h).trans th)),
      if_neg (not_lt.mpr ((delta_le v U j h).trans th)),mul_zero,mul_zero,mul_zero,sub_self]

end GP.Even
