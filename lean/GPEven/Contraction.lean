import GPEven.Plot
import GP.Reduce

/-! Contractions preserving the whole geometric image of a shortest
graph, including a prescribed exceptional point, §4.2. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST
variable {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i a b : ℕ} {z : ℕ → Plane}

theorem plot_star (E : Finset (ℕ × ℕ)) (hi : i ∈ V) (z : ℕ → Plane) :
    plot V E z = plot (V.erase i) (rest E i) z ∪
      (insert (z i) (⋃ j ∈ neighbors E i, segment ℝ (z i) (z j))) := by
  ext p
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_iUnion]
  constructor
  · intro hp
    rcases mem_plot.mp hp with ⟨j,hj,rfl⟩ | ⟨⟨j,k⟩,he,hp⟩
    · by_cases h : j = i
      · exact Or.inr (Or.inl (congrArg z h))
      exact Or.inl (plot_point (mem_erase.mpr ⟨h,hj⟩))
    change p ∈ segment ℝ (z j) (z k) at hp
    by_cases hj : j = i
    · subst j
      exact Or.inr (Or.inr ⟨k,mem_neighbors.mpr (.inl he),hp⟩)
    by_cases hk : k = i
    · subst k
      rw [segment_symm] at hp
      exact Or.inr (Or.inr ⟨j,mem_neighbors.mpr (.inr he),hp⟩)
    exact Or.inl (plot_segment (e := (j,k)) (mem_filter.mpr ⟨he,not_or.mpr ⟨hj,hk⟩⟩) hp)
  rintro (h|rfl|⟨j,hj,hp⟩)
  · rcases mem_plot.mp h with ⟨j,hj,rfl⟩ | ⟨e,he,hp⟩
    · exact plot_point (mem_of_mem_erase hj)
    exact plot_segment (mem_filter.mp he).1 hp
  · exact plot_point hi
  exact plot_adj (mem_neighbors.mp hj) hp

theorem plot_star_two (hi : i ∈ V) (hne : neighbors E i = {a,b}) (z : ℕ → Plane) :
    plot V E z = plot (V.erase i) (rest E i) z ∪
      (segment ℝ (z a) (z i) ∪ segment ℝ (z i) (z b)) := by
  rw [plot_star E hi,hne,show segment ℝ (z a) (z i) = segment ℝ (z i) (z a) from by rw [segment_symm]]
  have h : z i ∈ segment ℝ (z i) (z a) ∪ segment ℝ (z i) (z b) :=
    Or.inl (left_mem_segment _ _ _)
  simp only [Finset.set_biUnion_insert,Finset.set_biUnion_singleton,Set.insert_eq_of_mem h]

/-- Universal minimality with all marked locations fixed, even when
changing the number of nodes and the graph. -/
def Short (K : Finset ℕ) (z : ℕ → Plane) (l : ℝ) : Prop :=
  ∀ (W : Finset ℕ) (F : Finset (ℕ × ℕ)) (y : ℕ → Plane),
    K ⊆ W → Ends W F → Linked W F → (∀ i ∈ K, y i = z i) → l ≤ total F y

def TightImage (V K : Finset ℕ) (E : Finset (ℕ × ℕ)) (z : ℕ → Plane) : Prop :=
  ∀ W F, K ⊆ W → Ends W F → Linked W F → total F z = total E z →
    plot W F z = plot V E z → V.card ≤ W.card

theorem fixed_rest (ht : GTree V E) (i : ℕ) : Ends (V.erase i) (rest E i) := by
  intro e he
  obtain ⟨he,hne⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := ht.rodEnds e he
  exact ⟨mem_erase.mpr ⟨(not_or.mp hne).1,ha⟩,mem_erase.mpr ⟨(not_or.mp hne).2,hb⟩⟩

theorem TightImage.no_crush (h : TightImage V K E z) (ht : GTree V E)
    (hmin : Short K z (total E z)) (hs : K ⊆ V)
    (hi : i ∈ V) (hi' : i ∉ K) (ha : a ∈ V) (hai : a ≠ i)
    (hl : total E (z ∘ crush i a) ≤ total E z)
    (hp : plot V E (z ∘ crush i a) = plot V E z) : False := by
  have hy : K ⊆ V.image (crush i a) := by
    rw [crush_image ha hai]
    exact subset_erase.mpr ⟨hs,hi'⟩
  have he := ht.rodEnds.remap (crush i a)
  have hc := ht.connected.linked.remap (crush i a)
  have hh := le_antisymm ((total_remap_le _ _ _).trans hl)
    (hmin _ _ z hy he hc (fun _ _ => rfl))
  have hle := h _ _ hy he hc hh ((plot_image _ _ _ _).trans hp)
  rw [crush_image ha hai] at hle
  exact not_le.mpr (card_erase_lt_of_mem hi) hle

theorem TightImage.inj (h : TightImage V K E z) (ht : GTree V E)
    (hmin : Short K z (total E z)) (hs : K ⊆ V) (hz : Set.InjOn z K) : Set.InjOn z V := by
  have hm (i a) (hi : i ∈ V) (hi' : i ∉ K) (ha : a ∈ V)
      (hai : a ≠ i) (he : z i = z a) : False := by
    have eq : z ∘ crush i a = z := by
      funext j
      by_cases hh : j = i <;> simp [crush,hh,he]
    exact h.no_crush ht hmin hs hi hi' ha hai (by rw [eq]) (by rw [eq])
  intro i hi a ha he
  by_contra hai
  by_cases hi' : i ∈ K
  · by_cases ha' : a ∈ K
    · exact hai (hz hi' ha' he)
    exact hm a i ha ha' hi hai he.symm
  exact hm i a hi hi' ha (Ne.symm hai) he

theorem TightImage.degree (h : TightImage V K E z) (ht : GTree V E)
    (hmin : Short K z (total E z)) (hs : K ⊆ V) (hk : K.Nonempty)
    (hz : Set.InjOn z K) (i : ℕ) (hi : i ∈ V \ K) : 3 ≤ (neighbors E i).card := by
  obtain ⟨hvi,hki⟩ := mem_sdiff.mp hi
  have hinj := h.inj ht hmin hs hz
  have hcv : 2 ≤ V.card := by
    have hne := card_pos.mpr (hk.mono (subset_erase.mpr ⟨hs,hki⟩))
    have := card_erase_add_one hvi
    omega
  have hp := ht.degree_pos hcv hvi
  by_contra! hlt
  obtain ⟨a,ha⟩ := card_pos.mp hp
  have hai := ne_of_mem_of_not_mem ha (ht.not_mem_neighbors i)
  let y := z ∘ crush i a
  have hyi : y i = z a := by simp [y,crush]
  have hy (j) (hj : j ≠ i) : y j = z j := by simp [y,crush,hj]
  have hmin' : total E z ≤ total E y := hmin _ _ y hs ht.rodEnds ht.connected.linked
    (fun j hj => hy _ (ne_of_mem_of_not_mem hj hki))
  have he := fixed_rest ht i
  have ht' : total (rest E i) y = total (rest E i) z := sum_congr rfl fun e hh =>
    congrArg₂ dist (hy _ (mem_erase.mp (he _ hh).1).1) (hy _ (mem_erase.mp (he _ hh).2).1)
  rw [ht.star i,ht.star i y,ht'] at hmin'
  have hs' := (add_le_add_iff_right _).mp hmin'
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ (fun j => dist (y i) (y j)) ha,
    hyi,hy _ hai,dist_self,zero_add] at hs'
  have hcard := card_erase_add_one ha
  have hpos := dist_pos.mpr (show z i ≠ z a from
    fun e => hai (hinj (ht.neighbor_mem ha) hvi e.symm))
  by_cases hc : ((neighbors E i).erase a).card = 0
  · rw [card_eq_zero.mp hc,sum_empty,sum_empty,add_zero] at hs'
    exact not_le.mpr hpos hs'
  obtain ⟨b,hb⟩ := card_eq_one.mp (show ((neighbors E i).erase a).card = 1 by omega)
  have hbin : b ∈ neighbors E i := mem_of_mem_erase (hb.symm ▸ mem_singleton_self b)
  have hbi := ne_of_mem_of_not_mem hbin (ht.not_mem_neighbors i)
  rw [hb,sum_singleton,sum_singleton,hy b hbi,dist_comm (z i) (z a)] at hs'
  have hab : z a ≠ z b := by
    intro heq
    have eq := hinj (ht.neighbor_mem hbin) (ht.neighbor_mem ha) heq.symm
    exact (mem_erase.mp (show b ∈ (neighbors E i).erase a from hb.symm ▸ mem_singleton_self b)).1 eq
  have hseg := segment_of_triangle_eq hab (le_antisymm hs' (dist_triangle _ _ _))
  have hpair : neighbors E i = {a,b} := by rw [← hb,insert_erase ha]
  apply h.no_crush ht hmin hs hvi hki (ht.neighbor_mem ha) hai
  · change total E y ≤ total E z
    rw [ht.star i, ht.star i z,ht']
    refine add_le_add ?_ le_rfl
    rw [← add_sum_erase _ _ ha,← add_sum_erase _ (fun j => dist (z i) (z j)) ha,
      hb,sum_singleton,sum_singleton,hyi,hy _ hai,hy _ hbi,dist_self,zero_add,
      dist_comm (z i) (z a)]
    exact dist_triangle _ _ _
  change plot V E y = plot V E z
  have hplot : plot (V.erase i) (rest E i) y = plot (V.erase i) (rest E i) z :=
    plot_congr he (fun j hj => hy _ (mem_erase.mp hj).1)
  rw [plot_star_two hvi hpair y,plot_star_two hvi hpair z,hplot,hyi,hy _ hai,hy _ hbi,
    split_segment hseg,split_segment (left_mem_segment _ _ _)]

theorem Short.clean (hmin : Short K z (total E z)) (he : Ends V E)
    (hc : Linked V E) (hs : K ⊆ V) (hk : K.Nonempty) :
    ∃ W F, K ⊆ W ∧ GTree W F ∧ total F z = total E z ∧ plot W F z = plot V E z ∧
      TightImage W K F z := by
  classical
  have hex : ∃ n, ∃ W G, K ⊆ W ∧ Ends W G ∧ Linked W G ∧
      total G z = total E z ∧ plot W G z = plot V E z ∧ W.card = n :=
    ⟨_,V,E,hs,he,hc,rfl,rfl,rfl⟩
  obtain ⟨W,G,hw,he',hl',ht',hp',hn⟩ := Nat.find_spec hex
  obtain ⟨F,t,hg⟩ := extract (hk.mono hw) he'.subset hl'.connected
  have hle := hmin _ F z hw t.rodEnds t.connected.linked (fun _ _ => rfl)
  have ht := le_antisymm ((t.total_le hg z).trans_eq ht') hle
  have hp := (plot_of_tree he' t hg (ht'.trans_le hle)).trans hp'
  refine ⟨W,F,hw,t,ht,hp,?_⟩
  intro Y H hy hey hly hty hpy
  rw [hn]
  exact Nat.find_min' hex ⟨Y,H,hy,hey,hly,hty.trans ht,hpy.trans hp,rfl⟩

theorem small_of_degree (t : GTree V E) (hs : K ⊆ V)
    (hk : K.Nonempty) (hd : ∀ i ∈ V \ K, 3 ≤ (neighbors E i).card) : V.card ≤ 2*K.card := by
  by_cases hv : 2 ≤ V.card
  · have h₁ : ∑ _i ∈ (V \ K), 3 ≤ ∑ i ∈ V \ K, (neighbors E i).card :=
      sum_le_sum hd
    have h₂ : ∑ _i ∈ K, 1 ≤ ∑ i ∈ K, (neighbors E i).card :=
      sum_le_sum (fun _ hi => t.degree_pos hv (hs hi))
    simp only [sum_const,smul_eq_mul,mul_one] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := t.count_sides hs
    have := t.card
    omega
  · have := card_pos.mpr hk
    omega

end GP.Even
