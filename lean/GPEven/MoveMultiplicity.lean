import GPEven.MoveFan

/-!
# A saturated drawing cannot have both directions in the common face

Every vertex in the closure of the common face has local incidence at
least two. At a fork, if the inward rod and the opposite ray enter this
same face, the two open half planes supply at least four. This contradicts
edge saturation.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology Wind Wind.Chart Sector
open scoped RealInnerProductSpace Classical

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {D : Chart s E x} {A : Tag s E} {i : L} {q : Plane} {C : Set Plane}

theorem Fork.four (hf : Fork s E x C i q) (hc : C ⊆ D.carrier A)
    (ho : ∀ w ∈ StrictOutside s x, w ∈ D.carrier A) : 4 ≤ D.localDegree A i := by
  let l := innerₗ Plane (spin q)
  have hl : l q = 0 := by
    change ⟪spin q,q⟫ = 0
    rw [real_inner_comm,spin_orthog]
  have ha : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x i + t • q ∈ D.carrier A ∧ x i - t • q ∈ D.carrier A :=
    fun t ht => ⟨hc (hf.inside _ ht),ho _ (hf.outside t ht.1)⟩
  have hq : q ≠ 0 := by
    intro hn
    obtain ⟨b,_,_,_,hp⟩ := hf.pos
    simp [hn,cross] at hp
  have hp : 2 ≤ (sideHits D A i l).card := by
    apply both_hits hf.mem hq hl _ ha
    obtain ⟨b,_,_,had,hb⟩ := hf.pos
    rw [cross_inner] at hb
    change 0 < l (x b - x i) at hb
    rcases had with hb'|hb'
    · exact ⟨⟨(i,b),hb'⟩,.inl rfl,by simpa [ray] using hb⟩
    exact ⟨⟨(b,i),hb'⟩,.inr rfl,by simpa [ray] using hb⟩
  have hn : 2 ≤ (sideHits D A i (-l)).card := by
    apply both_hits hf.mem hq (by simp [hl]) _ ha
    obtain ⟨b,_,_,had,hb⟩ := hf.neg
    rw [cross_inner] at hb
    change l (x b - x i) < 0 at hb
    rcases had with hb'|hb'
    · exact ⟨⟨(i,b),hb'⟩,.inl rfl,by simpa [ray] using hb⟩
    exact ⟨⟨(b,i),hb'⟩,.inr rfl,by simpa [ray] using hb⟩
  have hs : sideHits D A i l ∪ sideHits D A i (-l) ⊆ univ.filter (D.Hit A i) := by
    intro p hm
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hm).elim
      (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2.1)⟩
  have hd : Disjoint (sideHits D A i l) (sideHits D A i (-l)) := by
    apply disjoint_left.mpr
    intro p hu hv
    have hw := (mem_filter.mp hv).2.2
    rw [LinearMap.neg_apply,neg_pos] at hw
    exact (not_lt_of_ge (mem_filter.mp hu).2.2.le) hw
  have hsum := card_le_card hs
  rw [card_union_of_disjoint hd] at hsum
  exact le_trans (Nat.add_le_add hp hn) hsum

theorem Fork.nonouter (hf : Fork s E x C i q) (hn : NoIsolates s E)
    (hc : C ⊆ D.carrier A) (hcl : ∀ j ∈ s, x j ∈ closure (D.carrier A))
    (hs : 2 * s.card ≤ E.card + 3) :
    ¬ ∀ w ∈ StrictOutside s x, w ∈ D.carrier A := by
  intro ho
  have hbig := hf.four hc ho
  have hsmall (j : L) (hj : j ∈ s) : 2 ≤ D.localDegree A j := by
    obtain ⟨e,he,hje⟩ := hn j hj
    obtain ⟨p,q,hpq,hp,hq⟩ := D.two_at hj ⟨⟨e,he⟩,hje⟩ (hcl j hj)
    exact one_lt_card.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,q,
      mem_filter.mpr ⟨mem_univ _,hq⟩,hpq⟩
  have hsum : ∑ _j ∈ s, 2 < ∑ j ∈ s, D.localDegree A j :=
    sum_lt_sum hsmall ⟨i,hf.mem,by omega⟩
  rw [sum_const,smul_eq_mul,D.incidence_count] at hsum
  have hdeg := D.degree_of_closure hn (Subset.refl s) hcl
  have ha := D.significant_iff.mpr (hf.many.trans hdeg)
  have hr := D.euler_lower hf.mem ha
  have hb := D.count_except ha
  omega

end GP.Even
