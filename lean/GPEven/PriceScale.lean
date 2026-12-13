import GPEven.Charge

/-! Similarities preserve the merge hierarchy, the feasible assignment
problem and the optimal value. This includes any relabelling of the data. -/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L M : Type} (u : Ultra L) (v : Ultra M) (F : L ≃ M) {r : ℝ}

def rescale (s : ℝ) (hs : 0 < s) : Ultra L where
  d i j := s * u.d i j
  self i := by rw [u.self,mul_zero]
  symm i j := by rw [u.symm i j]
  pos h := mul_pos hs (u.pos h)
  tri i j k := by
    rcases le_max_iff.mp (u.tri i j k) with h|h
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h hs.le)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h hs.le)

@[simp] theorem rescale_d (s : ℝ) (hs : 0 < s) (a b : L) :
    (u.rescale s hs).d a b = s * u.d a b := rfl

variable [Fintype L] [Fintype M]

section
variable (hr : 0 < r) (hd : ∀ a b, u.d a b = r * v.d (F a) (F b))
include hr hd

theorem rho_similarity (hn : 2 ≤ Fintype.card L) : u.rho = r * v.rho := by
  apply le_antisymm
  · obtain ⟨i,j,hij,h⟩ := v.rho_attained ((Fintype.card_congr F) ▸ hn)
    have h' := u.rho_le (F.symm.injective.ne hij)
    rw [hd,F.apply_symm_apply,F.apply_symm_apply,h] at h'
    exact h'
  obtain ⟨i,j,hij,h⟩ := u.rho_attained hn
  rw [← h,hd]
  exact mul_le_mul_of_nonneg_left (v.rho_le (F.injective.ne hij)) hr.le

theorem joinNode_similarity (i j : L) :
    F.finsetCongr (u.joinNode i j) = v.joinNode (F i) (F j) := by
  ext y
  obtain ⟨k,rfl⟩ := F.surjective y
  rw [Equiv.finsetCongr_apply,mem_map_equiv,F.symm_apply_apply,mem_joinNode,mem_joinNode,
    hd,hd,mul_le_mul_iff_of_pos_left hr]

theorem below_similarity (t : ℝ) (i : L) :
    F.finsetCongr (u.below (r*t) i) = v.below t (F i) := by
  ext y
  obtain ⟨k,rfl⟩ := F.surjective y
  rw [Equiv.finsetCongr_apply,mem_map_equiv,F.symm_apply_apply,mem_below,mem_below,
    hd,mul_lt_mul_iff_of_pos_left hr]

variable [DecidableEq L] [DecidableEq M]

theorem mem_nodes_similarity {C : Finset L} : F.finsetCongr C ∈ v.nodes ↔ C ∈ u.nodes := by
  constructor
  · intro hc
    obtain ⟨a,b,hab,he⟩ := v.mem_nodes.mp hc
    obtain ⟨i,rfl⟩ := F.surjective a
    obtain ⟨j,rfl⟩ := F.surjective b
    rw [← u.joinNode_similarity v F hr hd] at he
    exact u.mem_nodes.mpr ⟨i,j,mt (congrArg F) hab,F.finsetCongr.injective he⟩
  intro hc
  obtain ⟨i,j,hij,rfl⟩ := u.mem_nodes.mp hc
  rw [u.joinNode_similarity v F hr hd]
  exact v.joinNode_mem (F.injective.ne hij)

theorem nodes_similarity : u.nodes.map F.finsetCongr.toEmbedding = v.nodes := by
  ext D
  obtain ⟨C,rfl⟩ := F.finsetCongr.surjective D
  rw [mem_map_equiv,Equiv.symm_apply_apply,u.mem_nodes_similarity v F hr hd]

omit [DecidableEq M] in
theorem height_similarity {C : Finset L} (hc : C ∈ u.nodes) :
    u.height C = r * v.height (F.finsetCongr C) := by
  obtain ⟨i,j,_,rfl⟩ := u.mem_nodes.mp hc
  rw [u.joinNode_similarity v F hr hd,height_joinNode,height_joinNode,hd]

theorem children_similarity {C : Finset L} (hc : C ∈ u.nodes) :
    (u.children C).map F.finsetCongr.toEmbedding = v.children (F.finsetCongr C) := by
  ext D
  rw [children,children,mem_map,mem_image]
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    refine ⟨F i,mem_map_of_mem F.toEmbedding hi,?_⟩
    rw [u.height_similarity v F hr hd hc]
    exact (u.below_similarity v F hr hd _ i).symm
  rintro ⟨y,hy,rfl⟩
  obtain ⟨i,rfl⟩ := F.surjective y
  rw [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply] at hy
  refine ⟨_,u.below_mem_children hy,?_⟩
  rw [u.height_similarity v F hr hd hc]
  exact u.below_similarity v F hr hd _ i

theorem children_card_similarity {C : Finset L} (hc : C ∈ u.nodes) :
    (u.children C).card = (v.children (F.finsetCongr C)).card := by
  rw [← u.children_similarity v F hr hd hc,card_map]


theorem hasBinary_similarity : u.HasBinary ↔ v.HasBinary := by
  constructor
  · rintro ⟨C,hc,he⟩
    exact ⟨_,(u.mem_nodes_similarity v F hr hd).mpr hc,
      (u.children_card_similarity v F hr hd hc).symm.trans he⟩
  rintro ⟨D,hD,he⟩
  obtain ⟨C,rfl⟩ := F.finsetCongr.surjective D
  have hc := (u.mem_nodes_similarity v F hr hd).mp hD
  exact ⟨C,hc,(u.children_card_similarity v F hr hd hc).trans he⟩

theorem cost_similarity {τ : Finset L → ℝ} {σ : Finset M → ℝ}
    (ht : ∀ C ∈ u.nodes, τ C = r * σ (F.finsetCongr C)) :
    u.cost τ = r * v.cost σ := by
  rw [cost,cost,← u.nodes_similarity v F hr hd,sum_map,mul_sum]
  refine sum_congr rfl fun C hc => ?_
  rw [ht C hc,u.children_card_similarity v F hr hd hc]
  exact mul_left_comm _ _ _

theorem H_similarity (hn : 2 ≤ Fintype.card L) : u.H = r * v.H := by
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty M := ⟨F (Classical.arbitrary L)⟩
  rw [u.H_eq_cost,v.H_eq_cost]
  exact u.cost_similarity v F hr hd (fun _ hc => u.height_similarity v F hr hd hc)

theorem feasible_similarity {σ : Finset M → ℝ} (h : v.Feasible σ) :
    u.Feasible (fun C => r * σ (F.finsetCongr C)) where
  off C hc := by rw [h.off _ (mt (u.mem_nodes_similarity v F hr hd).mp hc),mul_zero]
  lower C hc := by
    rw [u.height_similarity v F hr hd hc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.lower _ ((u.mem_nodes_similarity v F hr hd).mpr hc)) hr.le
  fixed C hc hm := by
    rw [u.children_card_similarity v F hr hd hc] at hm
    rw [u.height_similarity v F hr hd hc,h.fixed _ ((u.mem_nodes_similarity v F hr hd).mpr hc) hm]
    exact mul_left_comm _ _ _
  pair C hc D hD hcd := by
    have hs : F.finsetCongr C ⊂ F.finsetCongr D :=
      (map_ssubset_map (f := F.toEmbedding)).mpr hcd
    have he : 4 * (r * v.height (F.finsetCongr D)) ^ 2 - (r * v.height (F.finsetCongr C)) ^ 2 =
        r^2 * (4 * v.height (F.finsetCongr D)^2 - v.height (F.finsetCongr C)^2) := by ring
    rw [u.height_similarity v F hr hd hc,u.height_similarity v F hr hd hD,he,mul_pow,mul_pow,mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne'),mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
    exact h.pair _ ((u.mem_nodes_similarity v F hr hd).mpr hc)
      _ ((u.mem_nodes_similarity v F hr hd).mpr hD) hs

theorem Bstar_similarity_ge (hn : 2 ≤ Fintype.card L) : r * v.Bstar ≤ u.Bstar := by
  have he := Fintype.card_congr F
  by_cases hn' : Fintype.card L = 2
  · rw [u.Bstar_two hn',v.Bstar_two (by omega),u.rho_similarity v F hr hd hn,mul_left_comm]
  obtain ⟨σ,⟨hσ,hv⟩,_⟩ := v.Bstar_achieved (by omega)
  have h := u.cost_le_Bstar (by omega) (u.feasible_similarity v F hr hd hσ)
  rw [u.cost_similarity v F hr hd (σ := σ) (fun _ _ => rfl),hv] at h
  exact h

theorem Bstar_similarity (hn : 2 ≤ Fintype.card L) : u.Bstar = r * v.Bstar := by
  refine le_antisymm ?_ (u.Bstar_similarity_ge v F hr hd hn)
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  have hd' : ∀ a b, v.d a b = r⁻¹ * u.d (F.symm a) (F.symm b) := by
    intro a b
    rw [hd,Equiv.apply_symm_apply,Equiv.apply_symm_apply,inv_mul_cancel_left₀ hr.ne']
  have hv := v.Bstar_similarity_ge u F.symm hr' hd' ((Fintype.card_congr F) ▸ hn)
  rw [← mul_le_mul_iff_of_pos_left hr,mul_inv_cancel_left₀ hr.ne'] at hv
  exact hv

end


variable (s : ℝ) (hs : 0 < s)

theorem rescale_rho (hn : 2 ≤ Fintype.card L) : (u.rescale s hs).rho = s * u.rho :=
  (u.rescale s hs).rho_similarity u (Equiv.refl _) hs (fun _ _ => rfl) hn

theorem rescale_H [DecidableEq L] (hn : 2 ≤ Fintype.card L) : (u.rescale s hs).H = s * u.H :=
  (u.rescale s hs).H_similarity u (Equiv.refl _) hs (fun _ _ => rfl) hn

theorem rescale_Bstar [DecidableEq L] (hn : 2 ≤ Fintype.card L) :
    (u.rescale s hs).Bstar = s * u.Bstar :=
  (u.rescale s hs).Bstar_similarity u (Equiv.refl _) hs (fun _ _ => rfl) hn

theorem rescale_hasBinary [DecidableEq L] :
    (u.rescale s hs).HasBinary ↔ u.HasBinary :=
  (u.rescale s hs).hasBinary_similarity u (Equiv.refl _) hs (fun _ _ => rfl)

end GP.Ultra
