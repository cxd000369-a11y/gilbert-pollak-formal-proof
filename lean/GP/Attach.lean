import GP.Rename

/-! Convert arbitrary marks on a geometric tree to a trial. Add a
fresh leaf for every occurrence at its exact location. Multiple marks
may therefore occupy the same point. -/
noncomputable section
namespace GP
open GP135 Finset

theorem GTree.reindex {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {V : Finset ι}
    {E : Finset (ι × ι)} (h : GTree V E) {φ : ι → κ} (hf : Set.InjOn φ (↑V : Set ι)) :
    GTree (V.image φ) (remap φ E) := by
  induction h with
  | single i =>
    rw [image_singleton,remap,image_empty]
    exact .single _
  | @grow V E a b ht ha hb ih =>
    have hV : Set.InjOn φ (↑V : Set ι) := hf.mono (coe_subset.mpr (subset_insert _ _))
    have hnew : φ b ∉ V.image φ := by
      intro hm
      obtain ⟨x,hx,he⟩ := mem_image.mp hm
      exact hb ((hf (mem_insert_of_mem hx) (mem_insert_self _ _) he) ▸ hx)
    rw [image_insert,remap,image_insert]
    exact .grow (ih hV) (mem_image_of_mem _ ha) hnew

variable {ι : Type}

theorem add_markers {V : Finset ℕ} {E : Finset (ℕ × ℕ)} (ht : GTree V E)
    (K : Finset ι) (p h : ι → ℕ) (z : ℕ → Plane)
    (hp : Set.InjOn p (↑K : Set ι))
    (hh : ∀ i ∈ K, h i ∈ V) (hf : ∀ i ∈ K, p i ∉ V)
    (hz : ∀ i ∈ K, z (h i) = z (p i)) :
    ∃ W F, GTree W F ∧ K.image p ⊆ W ∧ total F z = total E z ∧
      W = V ∪ K.image p := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨V,E,ht,by simp,rfl,by simp⟩
  | @insert i K hi ih =>
    have hin (j : ι) (hj : j ∈ K) : j ∈ insert i K := mem_insert_of_mem hj
    obtain ⟨W,F,t,hsub,hl,hW⟩ := ih (hp.mono (coe_subset.mpr (subset_insert _ _)))
      (fun j hj => hh _ (hin j hj)) (fun j hj => hf _ (hin j hj))
      (fun j hj => hz _ (hin j hj))
    have hii := mem_insert_self i K
    have hu : h i ∈ W := by rw [hW]; exact mem_union_left _ (hh _ hii)
    have hv : p i ∉ W := by
      rw [hW,mem_union]
      rintro (he|he)
      · exact hf i hii he
      obtain ⟨j,hj,he⟩ := mem_image.mp he
      exact hi (hp (hin j hj) hii he ▸ hj)
    refine ⟨_,_,t.grow hu hv,?_,?_,?_⟩
    · rw [image_insert]; exact insert_subset_insert (p i) hsub
    · rw [total,sum_insert (t.fresh hv)]
      change dist (z (h i)) (z (p i)) + total F z = _
      rw [hz i hii,dist_self,zero_add,hl]
    · rw [hW,image_insert,union_insert]

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
    {s : Finset L} {x : L → Plane} {Y : Finset Plane} {E : Finset (Plane × Plane)}

/-- The comparison tree remembers the groups and all occurrences explicitly.
Zero rods are counted just like any other rod in the finite sum. -/
theorem mark_tree (f : Fees u) (hsp : Spaced u s x) (ht : GTree Y E)
    (K : Finset ι) (B : ι → Finset L) (P : ι → Pin L) (hk : K.Nonempty)
    (hg : ∀ i ∈ K, (B i).Nonempty)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (B i) (B j))
    (hc : K.biUnion B = univ)
    (hP : ∀ i ∈ K, (P i).Valid u s x) (hY : ∀ i ∈ K, (P i).pt x ∈ Y) :
    ∃ r : Trial L, r.Valid u ∧ GTree r.V r.E ∧ r.k = K.card ∧ r.s = s ∧ r.x = x ∧
      r.R f = f.H + ∑ i ∈ K, (P i).cost f (B i) ∧ r.T = total E id := by
  classical
  letI : Inhabited ι := ⟨hk.choose⟩
  obtain ⟨φ,Z,hZ,hφ,hV⟩ := finite_numbering Y
  obtain ⟨ψ,I,hI,hψ,_⟩ := finite_numbering K
  let p (i : ι) := Y.card + ψ i
  let h (i : ι) := φ ((P i).pt x)
  let l (n : ℕ) := I (n - Y.card)
  let z (n : ℕ) := if n < Y.card then Z n else (P (l n)).pt x
  have hl (i : ι) (hi : i ∈ K) : l (p i) = i := by simp [l,p,hI i hi]
  have hz (i : ι) (hi : i ∈ K) : z (p i) = (P i).pt x := by
    have hle : Y.card ≤ p i := Nat.le_add_right _ _
    rw [show z (p i) = _ from if_neg (not_lt_of_ge hle),hl i hi]
  have hz' (a) (ha : a ∈ Y) : z (φ a) = a := by
    have hlt : φ a < Y.card := mem_range.mp (hV ▸ mem_image_of_mem φ ha)
    exact (if_pos hlt).trans (hZ _ ha)
  have hp : Set.InjOn p (↑K : Set ι) := fun _ hi _ hj he => hψ hi hj (Nat.add_left_cancel he)
  have ha (i : ι) (hi : i ∈ K) : h i ∈ Y.image φ := mem_image_of_mem _ (hY _ hi)
  have hf (i : ι) (_ : i ∈ K) : p i ∉ Y.image φ := by
    rw [hV,mem_range]
    exact not_lt_of_ge (Nat.le_add_right _ _)
  have hzz (i : ι) (hi : i ∈ K) : z (h i) = z (p i) :=
    (hz' _ (hY i hi)).trans (hz _ hi).symm
  obtain ⟨W,F,t,hsub,hlen,_⟩ := add_markers (ht.reindex hφ) K p h z hp ha hf hzz
  let r : Trial L := ⟨W,F,K.image p,B ∘ l,P ∘ l,s,x,z⟩
  refine ⟨r,?_,t,card_image_of_injOn hp,rfl,rfl,?_,?_⟩

  · refine ⟨t.rodEnds,t.connected.linked,hsub,hk.image p,?_,?_,?_,hsp,?_,?_⟩
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (B (l (p i))).Nonempty
      rw [hl i hi]
      exact hg i hi
    · intro n hn m hm hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      change Disjoint (B (l (p i))) (B (l (p j)))
      rw [hl i hi,hl j hj]
      exact hd i hi j hj (mt (congrArg p) hne)
    · apply eq_univ_of_forall
      intro a
      have hmem : a ∈ K.biUnion B := hc.symm ▸ mem_univ _
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hmem
      refine mem_biUnion.mpr ⟨p i,mem_image_of_mem p hi,?_⟩
      change a ∈ B (l (p i))
      rwa [hl i hi]
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (P (l (p i))).Valid u s x
      rw [hl i hi]
      exact hP i hi
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change z (p i) = (P (l (p i))).pt x
      rw [hl i hi,hz i hi]
  · simp only [Trial.R,r,sum_image hp,Function.comp_apply]
    exact congrArg (f.H + ·) (sum_congr rfl (fun i hi => by rw [hl i hi]))
  · change total F z = total E id
    rw [hlen,total_remap ht.rodEnds hφ]
    refine sum_congr rfl ?_
    intro e he
    obtain ⟨h₁,h₂⟩ := ht.rodEnds e he
    simp only [Function.comp_apply,hz' _ h₁,hz' _ h₂,id]

end GP

