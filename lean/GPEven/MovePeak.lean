import GPEven.MoveRates
import GPEven.EdgeFee

/-!
# Paired removal of exceptional leaves, GP-199 §4.4

We count every vanishing argument of a truncation in an odd group as
exceptional. This also covers an upward kink or a removable kink. Erasing
one mark in each of two such groups preserves the value of the *same*
global table on the whole partition. At most one exceptional leaf remains.
-/

noncomputable section
namespace GP.Even
open GP135 Finset Motion

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W B U : Finset L}
  {r : Trial L} {Z : Set Plane}

theorem Best.replace (h : Best u v W r Z) (hp : B.card % 2 = 0)
    (he : defect u v B r = defect u v W r) : Best u v B r Z := by
  refine ⟨⟨h.toValid, hp, ?_, h.least, h.leastM, ?_, ?_⟩, h.inside, ?_, ?_⟩
  · unfold Bad; rw [he]; exact h.bad
  · rw [he]; exact h.maxD
  · rw [he]; exact h.minE
  · rw [he]; exact h.optT
  · rw [he]; exact h.minA

theorem StableBad.replace (h : StableBad u v W r)
    (he : defect u v B r = defect u v W r) : StableBad u v B r := by
  unfold StableBad; rw [he]; exact h

omit [Fintype L] in
theorem odd_has_mark (h : chi W U = 1) : ∃ a ∈ U, a ∈ W := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (U ∩ W).card by
    by_contra! he
    simp [chi,Nat.eq_zero_of_le_zero he] at h)
  exact ⟨a,mem_inter.mp ha⟩

omit [Fintype L] in
theorem chi_erase_out {a : L} (ha : a ∉ U) :
    chi (W.erase a) U = chi W U := by
  have e : U ∩ W.erase a = U ∩ W := by
    ext i
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun he => ha (he ▸ h.1),h.2⟩⟩
  simp only [chi,e]

omit [Fintype L] in
theorem chi_erase_odd {a : L} (ha : a ∈ U) (hw : a ∈ W) (h : chi W U = 1) :
    chi (W.erase a) U = 0 := by
  have e : U ∩ W.erase a = (U ∩ W).erase a := by
    ext i
    simp only [mem_inter,mem_erase,and_left_comm]
  have hs := card_erase_add_one (mem_inter.mpr ⟨ha,hw⟩)
  simp only [chi,e,Nat.cast_eq_zero,Nat.cast_eq_one] at h ⊢
  omega

open scoped Classical in
def kinks (u v : Ultra L) (W : Finset L) (r : Trial L) : Finset ℕ :=
  r.sliders.filter (fun i => peak u v W (r.P i) (r.B i))

theorem mem_kinks {i : ℕ} : i ∈ kinks u v W r ↔
    i ∈ r.sliders ∧ peak u v W (r.P i) (r.B i) := by
  classical
  exact mem_filter

theorem Top.unmark (h : Top u v W r) (hm : 1 < (kinks u v W r).card) :
    ∃ B : Finset L, B.card % 2 = 0 ∧ defect u v B r = defect u v W r ∧
      (kinks u v B r).card < (kinks u v W r).card := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hm
  obtain ⟨hsi,hpi⟩ := mem_kinks.mp hi
  obtain ⟨hsj,hpj⟩ := mem_kinks.mp hj
  obtain ⟨hki,hoi⟩ := Trial.mem_sliders.mp hsi
  obtain ⟨hkj,hoj⟩ := Trial.mem_sliders.mp hsj
  obtain ⟨a,hua,hwa⟩ := odd_has_mark hpi.1
  obtain ⟨b,hub,hwb⟩ := odd_has_mark hpj.1
  have no {i j : ℕ} {c : L} (hi : i ∈ r.K) (hj : j ∈ r.K) (hn : i ≠ j)
      (hc : c ∈ r.B i) : c ∉ r.B j := disjoint_left.mp (h.disj i hi j hj hn) hc
  have hnej := no hki hkj hij hua
  have hnei := no hkj hki hij.symm hub
  have hba : b ≠ a := by rintro rfl; exact hnej hub
  have hwb' := mem_erase.mpr ⟨hba,hwb⟩
  let B := (W.erase a).erase b
  have zi : chi B (r.B i) = 0 :=
    (chi_erase_out hnei).trans (chi_erase_odd hua hwa hpi.1)
  have zj : chi B (r.B j) = 0 := chi_erase_odd hub hwb' ((chi_erase_out hnej).trans hpj.1)
  have ei := peak_deactivate hpi zi hoi.1
  have ej := peak_deactivate hpj zj hoj.1
  have co (k : ℕ) (hk : k ∈ r.K) (ki : k ≠ i) (kj : k ≠ j) : chi B (r.B k) = chi W (r.B k) :=
    (chi_erase_out (no hkj hk kj.symm hub)).trans (chi_erase_out (no hki hk ki.symm hua))
  refine ⟨B,?_,?_,card_lt_card ⟨?_,fun hsub => ei.2 (mem_kinks.mp (hsub hi)).2⟩⟩
  · have hp := h.parity
    have ha := card_erase_add_one hwa
    have hb := card_erase_add_one hwb'
    unfold B
    omega
  · have hsum : R u v B r = R u v W r := by
      unfold R
      congr 1
      apply sum_congr rfl
      intro k hk
      by_cases ki : k = i
      · subst k; exact ei.1.symm
      by_cases kj : k = j
      · subst k; exact ej.1.symm
      exact edgeF_congr_chi u v _ (co _ hk ki kj)
    simp only [defect,hsum]
  intro k hk
  obtain ⟨hs,hp⟩ := mem_kinks.mp hk
  have ki : k ≠ i := by rintro rfl; exact ei.2 hp
  have kj : k ≠ j := by rintro rfl; exact ej.2 hp
  exact mem_kinks.mpr ⟨hs,(peak_congr_chi u v _ (co _ (Trial.mem_sliders.mp hs).1 ki kj)).mp hp⟩

/-- One even table, chosen once for all leaves. -/
theorem Best.free (h : Best u v W r Z) :
    ∃ B F, Best u v B r Z ∧ defect u v B r = defect u v W r ∧ FreeSet u v B r F := by
  classical
  let C := (univ : Finset (Finset L)).filter fun B =>
    B.card % 2 = 0 ∧ defect u v B r = defect u v W r
  have hw : W ∈ C := mem_filter.mpr ⟨mem_univ _,h.parity,rfl⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image C (fun B => (kinks u v B r).card) ⟨_,hw⟩
  obtain ⟨_,hp,he⟩ := mem_filter.mp hB
  have hb := h.replace hp he
  have hk : (kinks u v B r).card ≤ 1 := by
    by_contra! ha
    obtain ⟨A,hp',he',hlt⟩ := hb.toTop.unmark ha
    exact (not_le_of_gt hlt) (hmin A (mem_filter.mpr ⟨mem_univ _,hp',he'.trans he⟩))
  have hs : kinks u v B r ⊆ r.sliders := fun _ hi => (mem_kinks.mp hi).1
  refine ⟨B,r.sliders \ kinks u v B r,hb,he,sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hs
    omega
  intro i hi s
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hi
  exact nonpeak_mid (fun hp => hn (mem_kinks.mpr ⟨ha,hp⟩)) s

end GP.Even
