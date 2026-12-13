import GP.Surgery

/-! A universal comparison domain: all finite connected networks with marked
vertices. Suppress unmarked vertices of low degree before taking extrema. -/
noncomputable section
namespace GP
open Finset GP135 MST

variable {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → Plane}

def Irreducible (V K : Finset ℕ) (E : Finset (ℕ × ℕ)) (z : ℕ → Plane) : Prop :=
  ∀ W F, K ⊆ W → Ends W F → Linked W F → total F z ≤ total E z → V.card ≤ W.card

theorem reduce_rods (hk : K.Nonempty) (hs : K ⊆ V) (he : Ends V E)
    (hc : Linked V E) (z : ℕ → Plane) :
    ∃ W F, K ⊆ W ∧ GTree W F ∧ total F z ≤ total E z ∧
      W.card ≤ V.card ∧ Irreducible W K F z := by
  classical
  let P (n : ℕ) : Prop := ∃ W F, K ⊆ W ∧ Ends W F ∧ Linked W F ∧
    total F z ≤ total E z ∧ W.card = n
  have hex : ∃ n, P n := ⟨V.card,V,E,hs,he,hc,le_rfl,rfl⟩
  obtain ⟨W,F,hkW,hw,hl,ht,hcard⟩ := Nat.find_spec hex
  obtain ⟨G,t,hg⟩ := extract (hk.mono hkW) hw.subset hl.connected
  have hlen := (t.total_le hg z).trans ht
  refine ⟨W,G,hkW,t,hlen,?_,?_⟩
  · rw [hcard]
    exact Nat.find_min' hex ⟨V,E,hs,he,hc,le_rfl,rfl⟩
  intro V' E' hs' he' hl' hd'
  rw [hcard]
  exact Nat.find_min' hex ⟨V',E',hs',he',hl',hd'.trans hlen,rfl⟩

theorem Irreducible.degree (hir : Irreducible V K E z) (ht : GTree V E)
    (hk : K.Nonempty) (hs : K ⊆ V) :
    ∀ i ∈ V \ K, 3 ≤ (neighbors E i).card := by
  intro i hi
  obtain ⟨hvi,hki⟩ := mem_sdiff.mp hi
  have hsub : K ⊆ V.erase i := subset_erase.mpr ⟨hs,hki⟩
  have hcv : 2 ≤ V.card := by
    have hne := card_pos.mpr (hk.mono hsub)
    have := card_erase_add_one hvi
    omega
  by_contra! h
  obtain ⟨F,he,hc,hl⟩ := collapse_small ht hvi hcv (by omega) z
  have hmin := hir _ _ hsub he hc hl
  exact not_le.mpr (card_erase_lt_of_mem hvi) hmin

theorem Irreducible.injOn (hir : Irreducible V K E z) (ht : GTree V E) (hs : K ⊆ V)
    (hk : Set.InjOn z (↑K : Set ℕ)) : Set.InjOn z (↑V : Set ℕ) := by
  have elim {i a} (hi : i ∈ V) (hki : i ∉ K) (ha : a ∈ V) (hai : a ≠ i) (hz : z i = z a) :
      False := by
    obtain ⟨F,he,hc,hl⟩ := collapse_coincident ht ha hai z hz
    exact not_le.mpr (card_erase_lt_of_mem hi) (hir _ _ (subset_erase.mpr ⟨hs,hki⟩) he hc hl)
  intro i hi j hj he
  apply Classical.byContradiction
  intro hn
  by_cases hki : i ∈ K
  · by_cases hkj : j ∈ K
    · exact hn (hk hki hkj he)
    exact elim hj hkj hi hn he.symm
  exact elim hi hki hj (Ne.symm hn) he

theorem GTree.count_sides (ht : GTree V E) (hs : K ⊆ V) :
    (∑ i ∈ V \ K, (neighbors E i).card) + (∑ i ∈ K, (neighbors E i).card) =
        2 * E.card ∧ (V \ K).card + K.card = V.card :=
  ⟨(sum_sdiff hs).trans ht.degree_sum, card_sdiff_add_card_eq_card hs⟩

theorem Irreducible.bound (hir : Irreducible V K E z) (ht : GTree V E)
    (hk : K.Nonempty) (hs : K ⊆ V) : V.card ≤ 2 * K.card := by
  by_cases hv : 2 ≤ V.card
  · have h₁ : ∑ _i ∈ (V \ K), 3 ≤ ∑ i ∈ V \ K, (neighbors E i).card :=
      sum_le_sum (hir.degree ht hk hs)
    have h₂ : ∑ _i ∈ K, 1 ≤ ∑ i ∈ K, (neighbors E i).card :=
      sum_le_sum (fun _ hi => ht.degree_pos hv (hs hi))
    simp only [sum_const,smul_eq_mul,mul_one] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := ht.count_sides hs
    have := ht.card
    omega
  · have := card_pos.mpr hk
    omega

theorem GTree.trivalent_count (ht : GTree V E) (hs : K ⊆ V)
    (h₁ : ∀ i ∈ V \ K, (neighbors E i).card = 3)
    (h₂ : ∀ i ∈ K, (neighbors E i).card = 1) :
    (V \ K).card + 2 = K.card := by
  obtain ⟨h,hcard⟩ := ht.count_sides hs
  rw [sum_congr rfl h₁, sum_congr rfl h₂] at h
  simp only [sum_const,smul_eq_mul,mul_one] at h
  have := ht.card
  omega

namespace Trial
variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {r : Trial L} {f : Fees u}

theorem Valid.regraph (h : r.Valid u) (hs : r.K ⊆ V) (he : Ends V E) (hc : Linked V E) :
    ({r with V := V, E := E} : Trial L).Valid u :=
  ⟨he,hc,hs,h.marked,h.groups,h.disj,h.cover,h.spaced,h.pin,h.placed⟩

theorem Valid.reduce (h : r.Valid u) (f : Fees u) :
    ∃ w : Trial L, w.Valid u ∧ w.k = r.k ∧ w.R f = r.R f ∧ w.A u = r.A u ∧
      w.T ≤ r.T ∧ w.V.card ≤ 2 * r.k := by
  by_cases hsmall : r.V.card ≤ 2 * r.k
  · exact ⟨r,h,rfl,rfl,rfl,le_rfl,hsmall⟩
  obtain ⟨W,F,hk,t,hlen,_,hir⟩ := reduce_rods h.marked h.sub h.ends h.link r.z
  refine ⟨{ r with V := W, E := F }, h.regraph hk t.rodEnds t.connected.linked,
    rfl,rfl,rfl,hlen,hir.bound t h.marked hk⟩

theorem Best.copy (h : r.Best f) {w : Trial L} (hw : w.Valid u) (hk : w.k = r.k)
    (hD : w.D f = r.D f) (hT : w.T = r.T) (hA : w.A u = r.A u)
    (hV : w.V.card = r.V.card) : w.Best f := by
  refine ⟨hw, hD.symm ▸ h.bad, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]; exact h.least
  · rw [hk,hD]; exact h.maxD
  · rw [hk,hD,hT]; exact h.minT
  · rw [hk,hD,hT,hA]; exact h.minA
  · rw [hk,hD,hT,hA,hV]; exact h.minV

theorem Best.shortest (h : r.Best f) {w : Trial L} (hw : w.Valid u) (hk : w.k = r.k)
    (hR : w.R f = r.R f) : r.T ≤ w.T := by
  have hh := h.maxD w hw hk
  rw [D,D,hR] at hh
  exact (sub_le_sub_iff_left _).mp hh

theorem Best.irreducible (h : r.Best f) : Irreducible r.V r.K r.E r.z := by
  intro W F hs he hc ht
  let w := {r with V := W, E := F}
  have hw : w.Valid u := h.toValid.regraph hs he hc
  have heq : w.T = r.T := le_antisymm ht (h.shortest hw rfl rfl)
  exact h.minV w hw rfl (congrArg (q * r.R f - ·) heq) heq rfl

theorem Best.tree (h : r.Best f) : ∃ w : Trial L, w.Best f ∧ GTree w.V w.E ∧
    w.P = r.P ∧ w.K = r.K ∧ w.s = r.s := by
  obtain ⟨E,t,hs⟩ := extract (h.marked.mono h.sub) h.ends.subset h.link.connected
  let w := {r with E := E}
  have hw : w.Valid u := h.toValid.regraph h.sub t.rodEnds t.connected.linked
  have heq : w.T = r.T := le_antisymm (t.total_le hs r.z) (h.shortest hw rfl rfl)
  exact ⟨w,h.copy hw rfl (congrArg (q * r.R f - ·) heq) heq rfl rfl,t,rfl,rfl,rfl⟩

end Trial
end GP

