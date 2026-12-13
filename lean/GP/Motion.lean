import GP.Rank

/-! §4.4. First apply the absence of isolated supports after independent
rotations. Then apply connectivity itself after an arbitrary admissible
motion. Finally count rows, omitting the fixed base row in the sliding case. -/
noncomputable section
namespace GP
open GP135 Motion Finset Module
open scoped Classical RealInnerProductSpace

variable {L : Type} {u : Ultra L} {s : Finset L} {x : L → Plane} {e : Finset (L × L)}

namespace Motion

def coeff (c : L → Prop) (a : ℝ × ℝ) (i : L) : ℝ := if c i then a.1 else a.2

def twist (c : L → Prop) (x : L → Plane) : (ℝ × ℝ) →ₗ[ℝ] (L → Plane) where
  toFun a i := coeff c a i • spin (x i)
  map_add' a b := by
    funext i
    by_cases h : c i <;> simp [coeff,h,add_smul]
  map_smul' d a := by
    funext i
    by_cases h : c i <;> simp [coeff,h,smul_smul]

theorem twist_apply (c : L → Prop) (x : L → Plane) (a : ℝ × ℝ) (i : L) :
    twist c x a i = coeff c a i • spin (x i) := rfl

def pinRows (r : Trial L) (c : L → Prop) : (ℝ × ℝ) →ₗ[ℝ] (↥r.sliders → ℝ) where
  toFun a k := coeff c a (r.P k).a
  map_add' a b := by
    funext k
    by_cases h : c (r.P k).a <;> simp [coeff,h]
  map_smul' d a := by
    funext k
    by_cases h : c (r.P k).a <;> simp [coeff,h]

/-- Rows for the support tangency equations, one per geometric tight edge. -/
def edgeRows (x : L → Plane) (e : Finset (L × L)) :
    (L → Plane) →ₗ[ℝ] (↥e → ℝ) where
  toFun W p := ⟪x p.val.1 - x p.val.2, W p.val.1 - W p.val.2⟫
  map_add' a b := by
    funext p
    simp only [Pi.add_apply, ← sub_add_sub_comm, inner_add_right]
  map_smul' d a := by
    funext p
    simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

def evalPlane (i : L) : (L → Plane) →ₗ[ℝ] Plane where
  toFun W := W i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Motion

theorem TightSet.tangent (he : TightSet u s x e) {W : L → Plane} (hh : edgeRows x e W = 0) :
    Tangent u s x W := by
  intro i hi j hj ht
  by_cases hn : i = j
  · simp [hn]
  rcases (he.2.2 i hi j hj hn).mp ht with h|h
  · exact congrFun hh ⟨(i,j),h⟩
  · have he' : ⟪x j - x i, W j - W i⟫ = 0 := congrFun hh ⟨(j,i),h⟩
    rw [← neg_sub (x j) (x i), ← neg_sub (W j) (W i), inner_neg_neg, he']

namespace Trial

variable [Fintype L] [DecidableEq L] {f : Fees u} {r : Trial L}

namespace Ready

/-- First use. Every predicate constant on tight pairs is constant on s.
Each slide fixes the rotation coefficient of the component containing
its base. We count that single row against its own slide parameter. -/
theorem connected (h : r.Ready f) (c : L → Prop)
    (hc : ∀ i ∈ r.s, ∀ j ∈ r.s, dist (r.x i) (r.x j) = u.d i j → (c i ↔ c j)) :
    ∀ i ∈ r.s, ∀ j ∈ r.s, c i ↔ c j := by
  intro i hi j hj
  by_contra hn
  have hkill : ∀ a, pinRows r c a = 0 → ∀ σ v, r.SlideRate σ → r.Fit (twist c r.x a) σ v →
      Parallel r.z v r.E → a = 0 := by
    intro a ha σ v hs hv hp
    have same (k : L) (hk : k ∈ r.s) (l : L) (hl : l ∈ r.s)
        (he : dist (r.x k) (r.x l) = u.d k l) : coeff c a k = coeff c a l := by
      simp [coeff,hc k hk l hl he]
    have ht : Tangent u r.s r.x (twist c r.x a) := by
      intro k hk l hl he
      rw [twist_apply,twist_apply,same k hk l hl he,← smul_sub,← spin_sub,
        real_inner_smul_right,spin_orthog,mul_zero]
    have hb : r.FixedBases (twist c r.x a) := by
      intro k hk ho
      have hm : coeff c a (r.P k).a = 0 := congrFun ha ⟨k,mem_sliders.mpr ⟨hk,ho⟩⟩
      have hpin := h.valid.pin k hk
      rw [twist_apply,twist_apply,← same _ hpin.1 _ hpin.2.1 hpin.2.2.1,hm,zero_smul,zero_smul]
      exact ⟨rfl,rfl⟩
    have stop (k : L) (hk : k ∈ r.s) : coeff c a k = 0 := by
      obtain ⟨l,hl,hkl,he,hw⟩ := h.same_rate_neighbor ht hb hs hv hp k hk
      rw [twist_apply,twist_apply,← same k hk l hl he] at hw
      by_contra hne
      exact hkl (h.valid.spaced.injOn hk hl (spin_inj (smul_right_injective Plane hne hw)))
    have ei := stop _ hi
    have ej := stop _ hj
    by_cases ci : c i
    · have cj : ¬c j := fun hh => hn (iff_of_true ci hh)
      exact Prod.ext (by simpa [coeff,ci] using ei) (by simpa [coeff,cj] using ej)
    · have cj : c j := by_contra fun hh => hn (iff_of_false ci hh)
      exact Prod.ext (by simpa [coeff,cj] using ej) (by simpa [coeff,ci] using ei)
  have hle := h.locked.rank h.full h.valid.sub (twist c r.x) (pinRows r c) hkill
  rw [finrank_prod,finrank_self,dim_scalar] at hle
  omega

theorem linked (h : r.Ready f) (he : TightSet u r.s r.x e) : Linked r.s e := by
  intro c hc
  apply h.connected c
  intro i hi j hj ht
  by_cases hn : i = j
  · exact hn ▸ Iff.rfl
  rcases (he.2.2 i hi j hj hn).mp ht with h'|h'
  · exact hc _ h'
  · exact (hc _ h').symm

/-- Second use, now for arbitrary rates. Apply connectivity to the moved
record, whose tight pairs all have equal velocities in the original motion. -/
theorem constant (h : r.Ready f) {W : L → Plane} {σ : ℕ → ℝ} {v : ℕ → Plane}
    (ht : Tangent u r.s r.x W) (hb : r.FixedBases W) (hs : r.SlideRate σ)
    (hv : r.Fit W σ v) (hp : Parallel r.z v r.E) :
    ∀ i ∈ r.s, ∀ j ∈ r.s, W i = W j := by
  obtain ⟨t,ht0,_,⟨hh,hu,_⟩,_⟩ := positive_small (h.small ht hb hs hv hp)
  intro i hi j hj
  let c := fun k => W i = W k
  have hc : ∀ k ∈ r.s, ∀ l ∈ r.s, dist (move r.x W t k) (move r.x W t l) = u.d k l →
      (c k ↔ c l) := by
    intro k hk l hl he
    have hkl := ((hu k hk l hl).mp he).2.resolve_left ht0.ne'
    simp [c,hkl]
  exact (hh.connected c hc i hi j hj).mp rfl

private theorem zero_of_fixed (h : r.Ready f) (he : TightSet u r.s r.x e)
    {A : ↥r.s → Plane} {σ : ℕ → ℝ} {v : ℕ → Plane} {a : L} (ha : a ∈ r.s)
    (hz : pad r.s A a = 0) (ht : edgeRows r.x e (pad r.s A) = 0)
    (hb : r.FixedBases (pad r.s A)) (hs : r.SlideRate σ) (hv : r.Fit (pad r.s A) σ v)
    (hp : Parallel r.z v r.E) : A = 0 := by
  funext i
  exact (pad_in A i.property).symm.trans
    ((h.constant (he.tangent ht) hb hs hv hp i i.property a ha).trans hz)

private theorem without_slider (h : r.Ready f) (he : TightSet u r.s r.x e)
    (ho : ¬r.sliders.Nonempty) : 2 * r.s.card ≤ e.card + 3 := by
  obtain ⟨i,hi⟩ := h.valid.marked
  let a := (r.P i).a
  have ha : a ∈ r.s := (h.valid.pin i hi).1
  let W : (↥r.s → Plane) →ₗ[ℝ] (L → Plane) := pad r.s
  let B := ((edgeRows r.x e).prod (evalPlane a)).comp W
  have hkill : ∀ A, B A = 0 → ∀ σ v, r.SlideRate σ → r.Fit (W A) σ v →
      Parallel r.z v r.E → A = 0 := by
    intro A hA σ v hs hv hp
    have hz : W A a = 0 := congrArg Prod.snd hA
    have ht : edgeRows r.x e (W A) = 0 := congrArg Prod.fst hA
    have hb : r.FixedBases (W A) :=
      fun j hj hj' => False.elim (ho ⟨j,mem_sliders.mpr ⟨hj,hj'⟩⟩)
    exact h.zero_of_fixed he ha hz ht hb hs hv hp
  have hr := h.locked.rank h.full h.valid.sub W B hkill
  rw [dim_plane,finrank_prod,dim_scalar,show finrank ℝ Plane = 2 from finrank_euclideanSpace_fin] at hr
  omega

private theorem with_slider (h : r.Ready f) (he : TightSet u r.s r.x e)
    (ho : r.sliders.Nonempty) : 2 * r.s.card ≤ e.card + 3 := by
  have hn := card_pos.mpr ho
  obtain ⟨i,hi⟩ := ho
  obtain ⟨hki,hoi⟩ := mem_sliders.mp hi
  let a := (r.P i).a
  let b := (r.P i).b
  obtain ⟨ha,hb,ht,_⟩ := h.valid.pin i hki
  have hmem : ∃ p ∈ e, p = (a,b) ∨ p = (b,a) := by
    rcases (he.2.2 a ha b hb hoi.1).mp ht with h'|h'
    · exact ⟨_,h',.inl rfl⟩
    · exact ⟨_,h',.inr rfl⟩
  obtain ⟨p,hp,hor⟩ := hmem
  let W : (↥r.s → Plane) →ₗ[ℝ] (L → Plane) := pad r.s
  let B := ((edgeRows r.x (e.erase p)).prod ((evalPlane a).prod (evalPlane b))).comp W
  have hkill : ∀ A, B A = 0 → ∀ σ v, r.SlideRate σ → r.Fit (W A) σ v →
      Parallel r.z v r.E → A = 0 := by
    intro A hA σ v hs hv hpar
    have hza : W A a = 0 := congrArg (fun z => z.2.1) hA
    have hzb : W A b = 0 := congrArg (fun z => z.2.2) hA
    have ht' : edgeRows r.x (e.erase p) (W A) = 0 := congrArg Prod.fst hA
    have ht0 : edgeRows r.x e (W A) = 0 := by
      funext d
      by_cases hd : d.val = p
      · change ⟪r.x d.val.1 - r.x d.val.2, W A d.val.1 - W A d.val.2⟫ = 0
        rw [hd]
        rcases hor with h'|h' <;> simp [h',hza,hzb]
      exact congrFun ht' ⟨d.val,mem_erase.mpr ⟨hd,d.property⟩⟩
    have hb' : r.FixedBases (W A) := by
      intro j hj hj'
      rw [h.locked.one h.full h.valid.sub j hj i hki hj' hoi]
      exact ⟨hza,hzb⟩
    exact h.zero_of_fixed he ha hza ht0 hb' hs hv hpar
  have hr := h.locked.rank h.full h.valid.sub W B hkill
  rw [dim_plane,finrank_prod,dim_scalar,finrank_prod,
    show finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,card_erase_of_mem hp] at hr
  have hepos := card_pos.mpr (show e.Nonempty from ⟨p,hp⟩)
  omega

/-- Inequality (11). The count applies to any choice of one orientation
for each tight pair. -/
theorem edge_lower (h : r.Ready f) (he : TightSet u r.s r.x e) :
    2 * r.s.card ≤ e.card + 3 := by
  by_cases ho : r.sliders.Nonempty
  · exact h.with_slider he ho
  exact h.without_slider he ho

end Ready

end Trial
end GP

