import GP.Rod

/-! Network contractions preserve abstract connectivity, even when positions
coincide. -/
noncomputable section
namespace GP
open Finset GP135 MST

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  {V K : Finset ι} {E : Finset (ι × ι)} {i a : ι}

def remap (φ : ι → κ) (E : Finset (ι × ι)) : Finset (κ × κ) :=
  E.image (fun e => (φ e.1, φ e.2))

omit [DecidableEq ι] in
theorem Ends.remap (h : Ends V E) (φ : ι → κ) : Ends (V.image φ) (GP.remap φ E) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  exact ⟨mem_image_of_mem φ (h d hd).1,mem_image_of_mem φ (h d hd).2⟩

omit [DecidableEq ι] in
theorem Linked.remap (h : Linked V E) (φ : ι → κ) :
    Linked (V.image φ) (GP.remap φ E) := by
  intro c hc i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact h (c ∘ φ) (fun d hd => hc _ (mem_image_of_mem _ hd)) a ha b hb

omit [DecidableEq ι] in
theorem total_remap_le (E : Finset (ι × ι)) (φ : ι → κ) (z : κ → Plane) :
    total (remap φ E) z ≤ total E (z ∘ φ) :=
  sum_image_le_of_nonneg (fun _ _ => dist_nonneg)

omit [DecidableEq ι] in
theorem total_remap (he : Ends V E) {φ : ι → κ} (hφ : Set.InjOn φ (↑V : Set ι))
    (z : κ → Plane) : total (remap φ E) z = total E (z ∘ φ) := by
  unfold total remap
  rw [sum_image]
  · rfl
  intro e he' d hd' hed
  exact Prod.ext (hφ (he _ he').1 (he _ hd').1 (congrArg Prod.fst hed))
    (hφ (he _ he').2 (he _ hd').2 (congrArg Prod.snd hed))

def rest (E : Finset (ι × ι)) (i : ι) := E.filter fun e => ¬(e.1 = i ∨ e.2 = i)
def otherEnd (i : ι) (e : ι × ι) := if e.1 = i then e.2 else e.1

theorem GTree.star (h : GTree V E) (i : ι) (z : ι → Plane) :
    total E z = (∑ j ∈ neighbors E i, dist (z i) (z j)) + total (rest E i) z := by
  have ho (e : ι × ι) (he : e ∈ E.filter (fun e => e.1 = i ∨ e.2 = i)) :
      e = (i,otherEnd i e) ∨ e = (otherEnd i e,i) := by
    rcases e with ⟨a,b⟩
    unfold otherEnd
    rcases (mem_filter.mp he).2 with hh|hh <;> simp only at hh <;> subst_vars <;> simp
    by_cases hi : a = b <;> simp [hi]
  unfold total rest
  rw [← sum_filter_add_sum_filter_not E (fun e => e.1 = i ∨ e.2 = i)]
  apply congrArg (· + _)
  refine sum_bij (fun e _ => otherEnd i e) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_neighbors]
    rcases ho e he with ho'|ho'
    · exact Or.inl (ho' ▸ (mem_filter.mp he).1)
    · exact Or.inr (ho' ▸ (mem_filter.mp he).1)
  · intro e he d hd heq
    have hh := ho e he
    change otherEnd i e = otherEnd i d at heq
    rw [heq] at hh
    have hne := h.simple (mem_filter.mp he).1
    have hdn := (mem_filter.mp hd).1
    rcases hh with hh|hh <;> rcases ho d hd with hh'|hh'
    · exact hh.trans hh'.symm
    · rw [hh] at hne; rw [hh'] at hdn; exact (hne hdn).elim
    · rw [hh] at hne; rw [hh'] at hdn; exact (hne hdn).elim
    · exact hh.trans hh'.symm


  · intro j hj
    have hn : j ≠ i := by rintro rfl; exact h.not_mem_neighbors j hj
    rcases mem_neighbors.mp hj with hij|hij
    · exact ⟨(i,j), mem_filter.mpr ⟨hij,Or.inl rfl⟩, by simp [otherEnd]⟩
    · exact ⟨(j,i), mem_filter.mpr ⟨hij,Or.inr rfl⟩, by simp [otherEnd, hn]⟩
  · intro e he
    have hd := ho e he
    change dist (z e.1) (z e.2) = dist (z i) (z (otherEnd i e))
    generalize otherEnd i e = j at *
    rcases hd with rfl|rfl
    · rfl
    · exact dist_comm _ _

def crush (i a j : ι) := if j = i then a else j

theorem crush_image (ha : a ∈ V) (hai : a ≠ i) : V.image (crush i a) = V.erase i := by
  ext j
  constructor
  · intro hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    by_cases h : b = i
    · simpa [crush,h] using (mem_erase.mpr ⟨hai,ha⟩ : a ∈ V.erase i)
    · simpa [crush,h] using (mem_erase.mpr ⟨h,hb⟩ : b ∈ V.erase i)
  · intro hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_image.mpr ⟨_,hj,by simp [crush,hne]⟩

theorem collapse (h : GTree V E) (ha : a ∈ V) (hai : a ≠ i)
    (z : ι → Plane) (hc : total E (z ∘ crush i a) ≤ total E z) :
    ∃ F, Ends (V.erase i) F ∧ Linked (V.erase i) F ∧ total F z ≤ total E z := by
  refine ⟨remap (crush i a) E, ?_, ?_, (total_remap_le _ _ _).trans hc⟩
  · rw [← crush_image ha hai]
    exact h.rodEnds.remap _
  · rw [← crush_image ha hai]
    exact h.connected.linked.remap _

theorem collapse_coincident (h : GTree V E) (ha : a ∈ V) (hai : a ≠ i)
    (z : ι → Plane) (hz : z i = z a) :
    ∃ F, Ends (V.erase i) F ∧ Linked (V.erase i) F ∧ total F z ≤ total E z := by
  refine collapse h ha hai z ?_
  have he : z ∘ crush i a = z := by
    funext j
    by_cases hji : j = i <;> simp [crush,hji,hz]
  rw [he]


theorem collapse_small (h : GTree V E) (hi : i ∈ V)
    (hv : 2 ≤ V.card) (hd : (neighbors E i).card ≤ 2) (z : ι → Plane) :
    ∃ F, Ends (V.erase i) F ∧ Linked (V.erase i) F ∧ total F z ≤ total E z := by
  obtain ⟨a,ha⟩ := card_pos.mp (h.degree_pos hv hi)
  have hai : a ≠ i := ne_of_mem_of_not_mem ha (h.not_mem_neighbors i)
  refine collapse h (h.neighbor_mem ha) hai z ?_
  rw [h.star i, h.star i z]
  apply add_le_add
  · rw [← add_sum_erase _ _ ha, ← add_sum_erase _ (fun j => dist (z i) (z j)) ha]
    have hm : ∀ j ∈ neighbors E i, (z ∘ crush i a) j = z j := by
      intro j hj
      simp [crush, ne_of_mem_of_not_mem hj (h.not_mem_neighbors i)]
    have hc : (z ∘ crush i a) i = z a := by simp [crush]
    rw [hc,hm a ha,dist_self,zero_add]
    calc
      _ ≤ ∑ j ∈ (neighbors E i).erase a, (dist (z i) (z a) + dist (z i) (z j)) := by
        refine sum_le_sum ?_
        intro j hj
        rw [hm j (mem_of_mem_erase hj),dist_comm (z i) (z a)]
        exact dist_triangle _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
        refine add_le_add ?_ le_rfl
        have hcard := card_erase_add_one ha
        have hle : ((↑((neighbors E i).erase a).card) : ℝ) ≤ 1 := by
          exact_mod_cast (show ((neighbors E i).erase a).card ≤ 1 by omega)
        exact mul_le_of_le_one_left dist_nonneg hle
  · apply le_of_eq
    refine sum_congr rfl ?_
    intro e he
    obtain ⟨ha,hb⟩ := not_or.mp (mem_filter.mp he).2
    simp [crush,ha,hb]
end GP

