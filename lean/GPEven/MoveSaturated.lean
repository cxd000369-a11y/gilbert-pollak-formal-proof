import GPEven.MoveBody
import GP.Hull

/-!
# Saturated proper components

If the common region is not the exterior tag, its points are strictly
inside the component hull. At saturation the ordinary two-face count
therefore gives a genuine tight triangle. Every foreign support is then
strictly separated from that triangle by a scalar product.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology Wind Wind.Chart
open scoped RealInnerProductSpace

variable {L : Type} {s A : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {u : Ultra L} {r : Trial L} {i : L} {C : Set Plane}

theorem region_inside {D : Chart s E x} (hk : D.K = ∅)
    {B : Tag s E} (hn : B ≠ outer s E) {p : Plane} (hp : p ∈ D.carrier B) :
    Hull.InsideAll s x p := by
  intro f hf
  by_contra! hm
  obtain ⟨d,hd⟩ : ∃ d : Plane, 0 < f d := by
    by_contra! h
    apply hf
    ext d
    exact le_antisymm (h d) (by simpa using h (-d))
  have hcont : ContinuousAt (fun t : ℝ => p + t • d) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have htg : ∀ᶠ t in 𝓝 (0 : ℝ), D.tag (p + t • d) = D.tag p := by
    refine hcont.eventually (show ∀ᶠ z in 𝓝 (p + (0 : ℝ) • d), D.tag z = D.tag p from ?_)
    simp only [zero_smul,add_zero]
    exact D.tag_const hp.1
  obtain ⟨t,ht,_,he,_⟩ := positive_small htg
  have ho : p + t • d ∈ StrictOutside s x := by
    refine ⟨f,fun i hi => (hm i hi).trans_lt ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos ht hd)
  exact hn (hp.2.symm.trans (he.symm.trans (D.outer_tag ⟨ho,by simp [hk]⟩).2))

theorem foreign_outside (hs : Spaced u s x) (hsub : A ⊆ s) (ha : A.Nonempty)
    (ht : ∀ a ∈ A, ∀ b ∈ A, dist (x a) (x b) = u.d a b)
    (hi : i ∈ s) (hn : i ∉ A) : x i ∈ StrictOutside A x := by
  obtain ⟨a,ha⟩ := ha
  refine ⟨innerₗ Plane (x i - x a),?_⟩
  intro b hb
  have h := acute_inner hs (hsub ha) (hsub hb) hi (ht _ ha _ hb)
    (fun e => hn (e.symm ▸ ha)) (fun e => hn (e.symm ▸ hb))
  change ⟪x i - x a,x b⟫ < ⟪x i - x a,x i⟫
  rw [← neg_sub (x a) (x i),inner_neg_left,inner_neg_left]
  rw [inner_sub_right] at h
  linarith only [h]

namespace Component
variable [DecidableEq L]

theorem not_fork (ha : Component s E A) (he : TightSet u s x E) (hx : Spaced u s x)
    (hproper : A ≠ s) (hc : IsConnected C) (hoff : ∀ p ∈ C, ¬ OnGraph u s x p)
    (hs : SeesAll s E x C) (hr : 2 * A.card ≤ (block E A).card + 3)
    {a : L} {q : Plane} (hf : Fork A (block E A) x C a q) : False := by
  have ht := ha.tightSet he
  have hsp : Spaced u A x := fun _ h _ h' => hx _ (ha.sub h) _ (ha.sub h')
  have G := ht.drawing hsp
  have hm := hf.many
  have hi := ha.link.noIsolates (by omega)
  have hoff' := ha.off he hoff
  have hs' := ha.sees hs
  obtain ⟨c,hgen⟩ := shear G
  let D : Chart A (block E A) x := ⟨G,c,hgen,∅,fun _ _ => Eventually.of_forall fun _ => Iff.rfl⟩
  obtain ⟨B,hc',hcl⟩ := D.common_face hc hoff' hs'
  have hn : B ≠ outer A (block E A) := by
    intro h
    apply hf.nonouter hi hc' hcl hr
    intro z hz
    rw [h]
    exact D.outer_tag ⟨hz,by simp [D]⟩
  have hin : ∀ z ∈ C, Hull.InsideAll A x z :=
    fun _ hz => region_inside (D := D) rfl hn (hc' hz)
  obtain ⟨_,b,p,_,hp,heq,hpair⟩ := G.tight_triangle hm hi hc hoff' hs' hin hr ht hsp
  have hp' : ∀ i ∈ A, ∀ j ∈ A, dist (x i) (x j) = u.d i j := by
    intro i hi j hj
    obtain ⟨k,rfl⟩ := hp i hi
    obtain ⟨l,rfl⟩ := hp j hj
    rw [← heq,← heq]
    exact hpair k l
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬ s ⊆ A from fun h => hproper (Subset.antisymm ha.sub h))
  have hm' := ha.foreign_mem (he.drawing hx) hs hc' hj hj'
  have ho := foreign_outside hx ha.sub ha.nonempty hp' hj hj'
  exact hn (hm'.2.symm.trans (D.outer_tag ⟨ho,by simp [D]⟩).2)

variable [Fintype L] {v : Ultra L} {W : Finset L} {Z : Set Plane} {F : Finset ℕ}

theorem small_saturated (ha : Component r.s E A) (he : TightSet u r.s r.x E)
    (h : MotionData u v W r Z F) (hd : Set.InjOn r.z r.K)
    (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) (hproper : A ≠ r.s)
    (hr : 2 * A.card ≤ (block E A).card + 3) (hl : (carriers r A).card ≤ 1) :
    A.card = 2 ∧ (carriers r A).card = 1 := by
  have hn : ¬(3 ≤ A.card ∨ (carriers r A).card = 0) := by
    intro hm
    obtain ⟨a,ha',f,hf,hu⟩ := ha.exposed he h.best.toValid hl hm
    obtain ⟨q,hfork⟩ := ha.fork he h.best.toTop h.trim h.full hd hc ha' hf hu
    have hs := Trial.seesAll h.best.toValid h.trim he h.full.leaf_closure
    exact ha.not_fork he h.best.spaced hproper (h.full.body_connected h.best.toValid) hc hs hr hfork
  have hcar : (carriers r A).card = 1 := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (carriers r A).card from by omega)
  obtain ⟨hsi,hai⟩ := mem_filter.mp hi
  obtain ⟨hki,hoi⟩ := Trial.mem_sliders.mp hsi
  obtain ⟨has,hbs,ht,_⟩ := h.best.pin i hki
  have hbi := (ha.tight he has hbs ht).mp hai
  have hm := one_lt_card.mpr ⟨_,hai,_,hbi,hoi.1⟩
  exact ⟨by omega,hcar⟩

theorem has_carrier (ha : Component r.s E A) (he : TightSet u r.s r.x E)
    (h : MotionData u v W r Z F) (hd : Set.InjOn r.z r.K)
    (hc : ∀ p ∈ r.body, ¬ OnGraph u r.s r.x p) (hproper : A ≠ r.s) :
    (carriers r A).Nonempty := by
  by_contra hn
  have hz : (carriers r A).card = 0 := by
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  have hr := ha.lower he h
  have hh := ha.small_saturated he h hd hc hproper (by omega) (by omega)
  omega

end Component
end GP.Even
