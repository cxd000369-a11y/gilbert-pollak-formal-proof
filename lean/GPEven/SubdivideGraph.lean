import GPEven.SubdivideCut

/-!
# Retaining prescribed points of an optimal network

The set Y of points retained in the representation may properly contain
the prescribed terminal set X. All length comparisons still refer to S X.
Contraction minimizes the vertex count with the *same* geometric image.
-/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {X Y : Finset Plane} {N : Set Plane}

/-- A subdivision of the given network, trivalent away from the selected
set, with no sampled point left in the interior of any rod. -/
theorem OptNetwork.clean_on (ho : OptNetwork X N) (hn : X.Nonempty) (hxy : X ⊆ Y)
    (hy : ∀ p ∈ Y, p ∈ N) :
    ∃ (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (z : ℕ → Plane),
      GTree V E ∧ Y ⊆ V.image z ∧ Set.InjOn z V ∧ total E z = S X ∧ plot V E z = N ∧
      (∀ i ∈ V, z i ∉ Y → (neighbors E i).card = 3) ∧
      (∀ i j, Adj E i j → ∀ p ∈ openSegment ℝ (z i) (z j), p ∉ Y) := by
  classical
  obtain ⟨ι,A,a,b,rfl,hc,_,hl⟩ := ho
  obtain ⟨V,E,hY,he,hconn,hp,hcost⟩ := actual_plot A a b hc Y hy
  obtain ⟨φ,z,hz,hφ,_⟩ := finite_numbering V
  let W := V.image φ
  let F := remap φ E
  let K := Y.image φ
  have hk : K.Nonempty := (hn.mono hxy).image _
  have hs : K ⊆ W := image_subset_image hY
  have hK : K.image z = Y := by
    apply Subset.antisymm
    · intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      rwa [hz _ (hY hq)]
    intro p h
    exact mem_image.mpr ⟨_,mem_image_of_mem φ h,hz _ (hY h)⟩
  have hinj : Set.InjOn z K := by
    intro i hi j hj h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact congrArg φ ((hz _ (hY hp)).symm.trans (h.trans (hz _ (hY hq))))
  have hfixed : Short K z (S X) := short_of_covered hn (hK.symm ▸ hxy)
  have he' : Ends W F := he.remap _
  have hl' : Linked W F := hconn.remap _
  have hp' : plot W F z = rodUnion A a b :=
    (plot_image V E φ z).trans ((plot_congr he hz).trans hp)
  have hcost' : total F z = total E id := by
    rw [show F = remap φ E from rfl,total_remap he hφ]
    exact sum_congr rfl fun e he' => congrArg₂ dist (hz _ (he e he').1) (hz _ (he e he').2)
  have hlen : total F z = S X := le_antisymm (hcost'.trans_le (hcost.trans_eq hl))
    (hfixed _ _ z hs he' hl' (fun _ _ => rfl))
  have hmin : Short K z (total F z) := hlen.symm ▸ hfixed
  obtain ⟨W',F',hs',ht,heq,hplot,hsmall⟩ := hmin.clean he' hl' hs hk
  have hm' : Short K z (total F' z) := heq.symm ▸ hmin
  have hz' := hsmall.inj ht hm' hs' hinj
  have hY' : Y ⊆ W'.image z := hK ▸ image_subset_image hs'
  refine ⟨W',F',z,ht,hY',hz',heq.trans hlen,hplot.trans hp',?_,?_⟩
  · intro i hi hn'
    have hi' : i ∉ K := fun h => hn' (hK ▸ mem_image_of_mem z h)
    exact (hm'.star ht hs' hz' i hi
      (hsmall.degree ht hm' hs' hk hinj i (mem_sdiff.mpr ⟨hi,hi'⟩))).1
  intro i j hij p hp' hpY
  obtain ⟨k,hk',rfl⟩ := mem_image.mp (hY' hpY)
  exact hm'.no_between ht hs' hz' hij hk' hp'

end GP.Even
