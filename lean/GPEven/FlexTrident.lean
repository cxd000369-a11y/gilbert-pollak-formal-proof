import GPEven.FlexLength
import GPEven.MoveFull

/-! # A balanced trivalent vertex needs at least three directions -/
noncomputable section
namespace GP.Even.Flex
open GP135 Motion Finset

variable {L : Type} {r : Trial L} {f : Axes}

theorem no_trident {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hs : a + b + c = 0) (h₁ : cross a f.U = 0 ∨ cross a f.V = 0)
    (h₂ : cross b f.U = 0 ∨ cross b f.V = 0)
    (h₃ : cross c f.U = 0 ∨ cross c f.V = 0) : False := by
  have s₁ : a+c+b = 0 := by rw [add_right_comm,hs]
  have s₂ : b+c+a = 0 := by rw [add_comm,←add_assoc,hs]
  rcases h₁ with h₁|h₁
  · have h₂' := h₂.resolve_left (fun h => f.U_ne (two_fixed ha hb hc hs h₁ h))
    have h₃' := h₃.resolve_left (fun h => f.U_ne (two_fixed ha hc hb s₁ h₁ h))
    exact f.V_ne (two_fixed hb hc ha s₂ h₂' h₃')
  have h₂' := h₂.resolve_right (fun h => f.V_ne (two_fixed ha hb hc hs h₁ h))
  have h₃' := h₃.resolve_right (fun h => f.V_ne (two_fixed ha hc hb s₁ h₁ h))
  exact f.U_ne (two_fixed hb hc ha s₂ h₂' h₃')

theorem Rods.arm_along (h : Rods r f) {i j : ℕ} (hj : j ∈ neighbors r.E i) :
    cross (arm (r.z i) (r.z j)) f.U = 0 ∨ cross (arm (r.z i) (r.z j)) f.V = 0 := by
  have h₀ := h.neighbor hj
  rw [←neg_sub,map_neg,map_neg,neg_mul_neg] at h₀
  unfold arm
  rw [smul_cross,smul_cross]
  rcases mul_eq_zero.mp h₀ with hp|hq
  · right
    rw [f.along_V hp,mul_zero]
  left
  rw [f.along_U hq,mul_zero]

theorem Rods.no_inner (h : Rods r f) (hm : MildFull r) (hb : r.Balanced) : r.I = ∅ := by
  by_contra hne
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := card_eq_three.mp (hm.inner i hi)
  have ha : a ∈ neighbors r.E i := by simp [hs]
  have hb' : b ∈ neighbors r.E i := by simp [hs]
  have hc : c ∈ neighbors r.E i := by simp [hs]
  have he := hb i hi
  rw [hs,sum_insert (by simp [hab,hac]),sum_pair hbc,←add_assoc] at he
  exact no_trident (arm_norm (hm.pos_adj ha)) (arm_norm (hm.pos_adj hb'))
    (arm_norm (hm.pos_adj hc)) he (h.arm_along ha) (h.arm_along hb') (h.arm_along hc)

theorem Rods.two (h : Rods r f) (hm : MildFull r) (hb : r.Balanced) :
    r.k = 2 ∧ r.V ⊆ r.K := by
  have h₀ := h.no_inner hm hb
  constructor
  · rw [←hm.count,h₀,card_empty,zero_add]
  exact sdiff_eq_empty_iff_subset.mp h₀

def Flat (r : Trial L) (p : Plane →ₗ[ℝ] ℝ) : Prop := ∃ d : ℝ, ∀ i ∈ r.K, p (r.z i) = d

theorem Rods.flat (h : Rods r f) (hm : MildFull r) (hb : r.Balanced)
    (ht : GTree r.V r.E) : Flat r f.p ∨ Flat r f.q := by
  obtain ⟨hk,hv⟩ := h.two hm hb
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hk
  have hi : i ∈ r.K := by simp [he]
  have hj : j ∈ neighbors r.E i := by
    obtain ⟨k,hk⟩ := card_eq_one.mp (hm.leaf i hi)
    have hmem : k ∈ neighbors r.E i := by simp [hk]
    have h₁ := hv (ht.neighbor_mem hmem)
    rw [he,mem_insert,mem_singleton] at h₁
    rcases h₁ with rfl|rfl
    · exact (ht.not_mem_neighbors _ hmem).elim
    exact hmem
  have hw (p : Plane →ₗ[ℝ] ℝ) (heq : p (r.z i-r.z j) = 0) : Flat r p := by
    rw [map_sub] at heq
    refine ⟨p (r.z i),?_⟩
    rw [he]
    simp [sub_eq_zero.mp heq]
  exact (mul_eq_zero.mp (h.neighbor hj)).imp (hw _) (hw _)

end GP.Even.Flex
