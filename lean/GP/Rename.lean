import GP.Surgery

/-!
All trial nodes, including auxiliary and zero-length ones, are renumbered.
Only the finite vertex set is used to establish injectivity and inversion.
Off this set the chosen extensions are irrelevant.
-/

namespace GP
open Finset

theorem finite_numbering {ι : Type} [DecidableEq ι] [Inhabited ι] (V : Finset ι) :
    ∃ φ : ι → ℕ, ∃ ψ : ℕ → ι, (∀ i ∈ V, ψ (φ i) = i) ∧
      Set.InjOn φ (↑V : Set ι) ∧ V.image φ = range V.card := by
  let e := V.equivFin
  let φ (i : ι) : ℕ := if h : i ∈ V then (e ⟨i,h⟩).val else 0
  let ψ (n : ℕ) : ι := if h : n < V.card then (e.symm ⟨n,h⟩).val else default
  have hφ (i : ι) (hi : i ∈ V) : φ i = (e ⟨i,hi⟩).val := dif_pos hi
  have hψ (i : ι) (hi : i ∈ V) : ψ (φ i) = i := by
    rw [hφ i hi]
    simp only [ψ,dif_pos (e ⟨i,hi⟩).isLt,Fin.eta,Equiv.symm_apply_apply]
  have hinj : Set.InjOn φ (↑V : Set ι) := by
    intro i hi j hj he
    exact (hψ i hi).symm.trans ((congrArg ψ he).trans (hψ j hj))
  refine ⟨φ,ψ,hψ,hinj,eq_of_subset_of_card_le ?_ ?_⟩
  · apply image_subset_iff.mpr
    intro i hi
    rw [hφ i hi,mem_range]
    exact (e ⟨i,hi⟩).isLt
  rw [card_image_of_injOn hinj,card_range]

namespace Trial
variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {r : Trial L}

/-- One bounded set of vertex indices suffices for the compactness argument.
All objective values, including node count, are unchanged. -/
theorem Valid.rename (hr : r.Valid u) (f : Fees u) :
    ∃ w : Trial L, w.Valid u ∧ w.V = range r.V.card ∧ w.k = r.k ∧ w.T = r.T ∧
      w.R f = r.R f ∧ w.A u = r.A u := by
  obtain ⟨φ,ψ,hψ,hinj,hV⟩ := finite_numbering r.V
  have hψK (i : ℕ) (hi : i ∈ r.K) : ψ (φ i) = i := hψ i (hr.sub hi)
  have hK : Set.InjOn φ (↑r.K : Set ℕ) := hinj.mono (coe_subset.mpr hr.sub)
  let w : Trial L := {
    r with V := r.V.image φ
           E := remap φ r.E
           K := r.K.image φ
           B := r.B ∘ ψ
           P := r.P ∘ ψ
           z := r.z ∘ ψ
  }
  refine ⟨w,?_,hV,card_image_of_injOn hK,?_,?_,?_⟩
  · refine ⟨hr.ends.remap _,hr.link.remap _,image_mono φ hr.sub,hr.marked.image φ,
      ?_,?_,?_,hr.spaced,?_,?_⟩
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (r.B (ψ (φ i))).Nonempty
      rw [hψK i hi]
      exact hr.groups _ hi
    · intro n hn m hm hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      change Disjoint (r.B (ψ (φ i))) (r.B (ψ (φ j)))
      rw [hψK i hi,hψK j hj]
      exact hr.disj i hi j hj (mt (congrArg φ) hne)
    · apply eq_univ_of_forall
      intro a
      have ha : a ∈ r.K.biUnion r.B := hr.cover.symm ▸ mem_univ a
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp ha
      apply mem_biUnion.mpr
      refine ⟨φ i,mem_image_of_mem _ hi,?_⟩
      change a ∈ r.B (ψ (φ i))
      rw [hψK i hi]
      exact hb
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (r.P (ψ (φ i))).Valid u r.s r.x
      rw [hψK i hi]
      exact hr.pin _ hi
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change r.z (ψ (φ i)) = (r.P (ψ (φ i))).pt r.x
      rw [hψK i hi]
      exact hr.placed _ hi
  · change total (remap φ r.E) (r.z ∘ ψ) = total r.E r.z
    rw [total_remap hr.ends hinj]
    apply sum_congr rfl
    intro e he
    obtain ⟨ha,hb⟩ := hr.ends e he
    simp only [Function.comp_apply,hψ _ ha,hψ _ hb]
  · simp only [R,w,sum_image hK,Function.comp_apply]
    apply congrArg (f.H + ·)
    exact sum_congr rfl fun i hi => by rw [hψK i hi]
  · simp only [A,w,sum_image hK,Function.comp_apply]
    exact sum_congr rfl fun i hi => by rw [hψK i hi]

end Trial
end GP
