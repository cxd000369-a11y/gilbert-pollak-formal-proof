import GPEven.Actual
import GPEven.Contest

/-!
# Adding marked occurrences to a geometric graph without altering its image

A separate marked vertex and a zero-length rod will be used for every
contact, including repeated contacts at the same point. The underlying
graph is allowed to have cycles and isolated zero-length rods at a vertex.
-/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {ι : Type} {V : Finset ℕ} {E : Finset (ℕ × ℕ)}

theorem attach_contacts (he : Ends V E) (hl : Linked V E)
    (K : Finset ι) (host mark : ι → ℕ) (z : ℕ → Plane)
    (hv : ∀ i ∈ K, host i ∈ V) (hz : ∀ i ∈ K, z (mark i) = z (host i)) :
    ∃ W F, Ends W F ∧ Linked W F ∧ K.image mark ⊆ W ∧
      total F z = total E z ∧ plot W F z = plot V E z := by
  let M := K.image (fun i => (host i,mark i))
  let W := V ∪ K.image mark
  let F := E ∪ M
  have hw : V ⊆ W := subset_union_left
  have hf : E ⊆ F := subset_union_left
  have hm (i : ι) (hi : i ∈ K) : (host i,mark i) ∈ F :=
    mem_union_right _ (mem_image_of_mem _ hi)
  have hk : K.image mark ⊆ W := subset_union_right
  refine ⟨W,F,?_,?_,hk,?_,?_⟩
  · intro e h
    rcases mem_union.mp h with h|h
    · exact ⟨hw (he e h).1,hw (he e h).2⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨hw (hv i hi),hk (mem_image_of_mem _ hi)⟩
  · intro c hc
    have hbase := hl c (fun e h => hc e (hf h))
    have aux (a : ℕ) (ha : a ∈ W) : ∃ b ∈ V, c a ↔ c b := by
      rcases mem_union.mp ha with h|h
      · exact ⟨a,h,Iff.rfl⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨host i,hv i hi,(hc _ (hm i hi)).symm⟩
    intro a ha b hb
    obtain ⟨a',ha',ea⟩ := aux a ha
    obtain ⟨b',hb',eb⟩ := aux b hb
    exact ea.trans ((hbase a' ha' b' hb').trans eb.symm)
  · unfold total
    symm
    apply sum_subset hf
    intro e h hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_union.mp h).resolve_left hn)
    exact dist_eq_zero.mpr (hz i hi).symm
  · ext p
    rw [mem_plot,mem_plot]
    constructor
    · rintro (⟨i,hi,rfl⟩|⟨e,hh,hp⟩)
      · rcases mem_union.mp hi with ht|ht
        · exact Or.inl ⟨i,ht,rfl⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
        exact Or.inl ⟨host j,hv j hj,(hz j hj).symm⟩
      · rcases mem_union.mp hh with ht|ht
        · exact Or.inr ⟨e,ht,hp⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
        change p ∈ segment ℝ (z (host j)) (z (mark j)) at hp
        rw [hz j hj,segment_same,Set.mem_singleton_iff] at hp
        exact Or.inl ⟨host j,hv j hj,hp.symm⟩
    · rintro (⟨i,hi,hp⟩|⟨e,hh,hp⟩)
      · exact Or.inl ⟨i,hw hi,hp⟩
      · exact Or.inr ⟨e,hf hh,hp⟩

end GP.Even
