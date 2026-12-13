import GPEven.EveryNetworkGraph

/-! # Encoding the actual contacts as a valid comparison on the same support -/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {ι : Type} {L : Type} [Fintype L] [DecidableEq L]
variable {u : Ultra L} {s : Finset L} {x : L → Plane}
variable {V : Finset Plane} {E : Finset (Plane × Plane)}

theorem trial_of_plot (he : Ends V E) (hl : Linked V E) (hs : Spaced u s x)
    (K : Finset ι) (B : ι → Finset L) (P : ι → Pin L) (hk : K.Nonempty)
    (hg : ∀ i ∈ K, (B i).Nonempty)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (B i) (B j))
    (hc : K.biUnion B = univ) (hp : ∀ i ∈ K, (P i).Valid u s x)
    (hv : ∀ i ∈ K, (P i).pt x ∈ V) :
    ∃ r : Trial L, r.Valid u ∧ r.s = s ∧ r.x = x ∧
      trace r = plot V E id ∧ r.T = total E id ∧ r.k = K.card ∧
      ∀ v W, R u v W r = bound v + ∑ i ∈ K, edgeF u v W (P i) (B i) := by
  classical
  letI : Inhabited ι := ⟨hk.choose⟩
  obtain ⟨φ,Z,hZ,hφ,hV⟩ := finite_numbering V
  obtain ⟨ψ,I,hI,hψ,_⟩ := finite_numbering K
  let host (i : ι) := φ ((P i).pt x)
  let mark (i : ι) := V.card + ψ i
  let l (n : ℕ) := I (n - V.card)
  let z (n : ℕ) := if n < V.card then Z n else (P (l n)).pt x
  have hm : Set.InjOn mark (↑K : Set ι) :=
    fun _ hi _ hj e => hψ hi hj (Nat.add_left_cancel e)
  have hh (i) (hi : i ∈ K) : host i ∈ V.image φ := mem_image_of_mem φ (hv i hi)
  have hindex (i) (hi : i ∈ K) : l (mark i) = i := by simp [l,mark,hI i hi]
  have hmark (i) (hi : i ∈ K) : z (mark i) = (P i).pt x := by
    have hge : V.card ≤ mark i := Nat.le_add_right _ _
    rw [show z (mark i) = _ from if_neg (not_lt_of_ge hge),hindex i hi]
  have hbase (p) (ha : p ∈ V) : z (φ p) = p := by
    have hn : φ p < V.card := mem_range.mp (hV ▸ mem_image_of_mem φ ha)
    exact (if_pos hn).trans (hZ p ha)
  have hz (i) (hi : i ∈ K) : z (mark i) = z (host i) :=
    (hmark i hi).trans (hbase _ (hv i hi)).symm
  obtain ⟨Y,F,hY,hF,hsub,ht,hplot⟩ :=
    attach_contacts (he.remap φ) (hl.remap φ) K host mark z hh hz
  let r : Trial L := ⟨Y,F,K.image mark,B ∘ l,P ∘ l,s,x,z⟩
  refine ⟨r,?_,rfl,rfl,?_,?_,card_image_of_injOn hm,?_⟩
  · refine ⟨hY,hF,hsub,hk.image mark,?_,?_,?_,hs,?_,?_⟩
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (B (l (mark i))).Nonempty
      rw [hindex i hi]
      exact hg i hi
    · intro n hn m hmn hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmn
      change Disjoint (B (l (mark i))) (B (l (mark j)))
      rw [hindex i hi,hindex j hj]
      exact hd i hi j hj (mt (congrArg mark) hne)
    · apply eq_univ_of_forall
      intro a
      have ha : a ∈ K.biUnion B := hc.symm ▸ mem_univ _
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp ha
      refine mem_biUnion.mpr ⟨mark i,mem_image_of_mem mark hi,?_⟩
      change a ∈ B (l (mark i))
      rwa [hindex i hi]
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change (P (l (mark i))).Valid u s x
      rw [hindex i hi]
      exact hp i hi
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      change z (mark i) = (P (l (mark i))).pt x
      rw [hindex i hi,hmark i hi]
  · change plot Y F z = _
    rw [hplot,plot_image]
    exact plot_congr he hbase
  · change total F z = _
    rw [ht,total_remap he hφ]
    apply sum_congr rfl
    intro e hh
    exact congrArg₂ dist (hbase _ (he e hh).1) (hbase _ (he e hh).2)
  · intro v W
    simp only [R,r,sum_image hm,Function.comp_apply]
    exact congrArg (bound v + ·) (sum_congr rfl fun i hi => by rw [hindex i hi])

variable {κ : Type}

/-- Conversion of the indexed geometric network. The image and all
contact occurrences are preserved, and the length can only decrease. -/
theorem trial_of_network (hs : Spaced u s x)
    (K : Finset ι) (B : ι → Finset L) (P : ι → Pin L) (hk : K.Nonempty)
    (hg : ∀ i ∈ K, (B i).Nonempty)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (B i) (B j))
    (hc : K.biUnion B = univ) (hp : ∀ i ∈ K, (P i).Valid u s x)
    (F : Finset κ) (a b : κ → Plane) (hl : IsConnected (rodUnion F a b))
    (hv : ∀ i ∈ K, (P i).pt x ∈ rodUnion F a b) :
    ∃ r : Trial L, r.Valid u ∧ r.s = s ∧ r.x = x ∧
      trace r = rodUnion F a b ∧ r.T ≤ (∑ j ∈ F, dist (a j) (b j)) ∧ r.k = K.card ∧
      ∀ v W, R u v W r = bound v + ∑ i ∈ K, edgeF u v W (P i) (B i) := by
  classical
  let Y := K.image (fun i => (P i).pt x)
  have hy : ∀ p ∈ Y, p ∈ rodUnion F a b := by
    intro p hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact hv i hi
  obtain ⟨V,E,hV,he,hg',hplot,hcost⟩ := actual_plot F a b hl Y hy
  obtain ⟨r,hr,rs,rx,htrace,hT,rk,hR⟩ :=
    trial_of_plot he hg' hs K B P hk hg hd hc hp (fun i hi => hV (mem_image_of_mem _ hi))
  exact ⟨r,hr,rs,rx,htrace.trans hplot,hT.trans_le hcost,rk,hR⟩

end GP.Even
