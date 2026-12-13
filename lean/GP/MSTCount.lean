import GP.MSTExchange

/-!
Counting threshold components by adjoining one fresh leaf. The component
names are arbitrary, so the same argument applies after any number of tied
weights have appeared and to classes defined on a subtype.
-/

noncomputable section
namespace GP
open Finset MST

variable {L A : Type} [DecidableEq L] [DecidableEq A]
    {v : Finset L} {E : Finset (L × L)} {x y a b : L}

omit [DecidableEq L] in
theorem MST.Reach.mem (r : Reach E x y) (he : E ⊆ v ×ˢ v) (hx : x ∈ v) : y ∈ v :=
  r.closed (P := fun i => i ∈ v) hx fun _ _ ha _ => (ha.ends he).2

variable [MetricSpace L] {h : ℝ}

theorem MST.Reach.without_leaf (r : Reach (thin (insert (a,b) E) h) x y)
    (he : E ⊆ v ×ˢ v) (hb : b ∉ v) (hx : x ∈ v) (hy : y ∈ v) :
    Reach (thin E h) x y := by
  have ht : thin E h ⊆ v ×ˢ v := (filter_subset _ _).trans he
  rw [thin,filter_insert] at r
  split at r
  · rcases r.insert_cases with r | ⟨_,r⟩ | ⟨r,_⟩
    · exact r
    · exact (hb (r.symm.mem ht hy)).elim
    · exact (hb (r.mem ht hx)).elim
  exact r

theorem GTree.count_components (t : GTree v E) (c : L → A)
    (heq : ∀ i ∈ v, ∀ j ∈ v, c i = c j ↔ Reach (thin E h) i j) :
    (v.image c).card = (E.filter fun e => h < weight e).card + 1 := by
  induction t with
  | single => simp
  | @grow v E a b t ha hb ih =>
    have hold : ∀ i ∈ v, ∀ j ∈ v, c i = c j ↔ Reach (thin E h) i j := by
      intro i hi j hj
      rw [heq i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)]
      refine ⟨fun r => r.without_leaf t.ends hb hi hj,?_⟩
      intro r
      apply r.mono
      intro f hf
      obtain ⟨hf,hf'⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_insert_of_mem hf,hf'⟩
    have hcount := ih hold
    have hab := heq a (mem_insert_of_mem ha) b (mem_insert_self _ _)
    rw [image_insert, filter_insert]
    by_cases hgt : h < weight (a,b)
    · have hnew : c b ∉ v.image c := by
        intro hc
        obtain ⟨i,hi,hc⟩ := mem_image.mp hc
        have r := (heq i (mem_insert_of_mem hi) b (mem_insert_self _ _)).mp hc
        rw [thin,filter_insert,if_neg (not_le.mpr hgt)] at r
        exact hb (r.mem ((filter_subset _ E).trans t.ends) hi)
      have hnf : (a,b) ∉ E.filter (fun e => h < weight e) :=
        fun hf => t.fresh hb (mem_filter.mp hf).1
      rw [if_pos hgt,card_insert_of_not_mem hnew,card_insert_of_not_mem hnf,hcount]
    · have he : (a,b) ∈ thin (insert (a,b) E) h :=
        mem_filter.mpr ⟨mem_insert_self _ _,le_of_not_gt hgt⟩
      have hmem : c b ∈ v.image c :=
        mem_image.mpr ⟨a,ha,hab.mpr (Reach.step (Or.inl he))⟩
      rw [if_neg hgt,insert_eq_of_mem hmem,hcount]

/-- The count is unchanged by an arbitrary initial orientation of a
minimizing tree. The relation used to name components is the bottleneck
relation in the complete graph, independent of the chosen tree. -/
theorem MST.Spanning.count_components (t : Spanning v E) (hmin : length E = minimum v)
    (hv : v.Nonempty) (hh : 0 ≤ h) (c : L → A)
    (heq : ∀ i ∈ v, ∀ j ∈ v, c i = c j ↔ bottleneck (v ×ˢ v) i j ≤ h) :
    (v.image c).card = (E.filter fun e => h < weight e).card + 1 := by
  obtain ⟨F,tF,j,hj,hF,hor⟩ := t.rooted hv
  have hlen : length F = minimum v := by
    rw [← reorient_length j hj hor,hF,hmin]
  have hcount := tF.count_components c (h := h) fun i hi k hk =>
    (heq i hi k hk).trans (tF.spanning.threshold hlen hi hk hh)
  have hfilter : (F.filter fun f => h < weight (j f)) = (F.filter fun f => h < weight f) := by
    apply filter_congr
    intro f _
    rcases hor f with hf | hf
    · rw [hf]
    · rw [hf,show weight f.swap = weight f from dist_comm _ _]
  rw [← hF,filter_image,hfilter,card_image_of_injOn (hj.mono (coe_subset.mpr (filter_subset _ _)))]
  exact hcount

end GP
