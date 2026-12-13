import GPEven.RigidPower

/-! # Support of a point common to two faces, or to a face and a tight edge -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped RealInnerProductSpace
variable {L : Type} {u : Ultra L} {s : Finset L} {x : L → Plane}
  {a b c d e f : L} {p : Plane} {P : Pin L}

theorem powerLine_le (hs : Spaced u s x) (hp : P.Valid u s x)
    {l : L} (hl : l ∈ s) : powerLine (x P.a) (x P.b) (x l) ≤ ‖x l‖ ^ 2 := by
  by_cases ha : l = P.a
  · rw [ha,powerLine_left]
  by_cases hb : l = P.b
  · rw [hb,powerLine_right]
  rw [← sub_nonneg,powerLine_eq]
  exact (sight hs hp.1 hp.2.1 hl ha hb hp.2.2.1).le

theorem pin_eval_le (hp : P.Valid u s x)
    (g : Plane →ᵃ[ℝ] ℝ) (hg : ∀ i ∈ s, g (x i) ≤ ‖x i‖ ^ 2) :
    g (P.pt x) ≤ powerLine (x P.a) (x P.b) (P.pt x) := by
  simp only [Pin.pt,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,
    powerLine_left,powerLine_right]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hg _ hp.1) (sub_nonneg.mpr hp.2.2.2.2))
    (mul_le_mul_of_nonneg_left (hg _ hp.2.1) hp.2.2.2.1)

namespace Drawn

theorem eval_le (h : Drawn u s x a b c) (hs : Spaced u s x)
    (g : Plane →ᵃ[ℝ] ℝ) (hg : ∀ i ∈ s, g (x i) ≤ ‖x i‖ ^ 2)
    (hz : p ∈ triangle (x a) (x b) (x c)) : g p ≤ powerFace (h.frame hs) p := by
  rw [affine_eval (h.frame hs) g,powerFace,extend_apply]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((h.inside_iff hs).mp hz i)
  rw [h.frame_corner hs i]
  exact hg _ (h.listed i)

theorem eval_eq_at (h : Drawn u s x a b c) (hs : Spaced u s x)
    (g : Plane →ᵃ[ℝ] ℝ) (hg : ∀ i ∈ s, g (x i) ≤ ‖x i‖ ^ 2)
    (hz : p ∈ triangle (x a) (x b) (x c)) (he : powerFace (h.frame hs) p ≤ g p)
    {i : Fin 3} (hi : 0 < (h.frame hs).coord i p) :
    g (x (corner a b c i)) = ‖x (corner a b c i)‖ ^ 2 := by
  refine le_antisymm (hg _ (h.listed i)) (le_of_not_gt ?_)
  intro hn
  apply not_lt_of_ge he
  rw [affine_eval (h.frame hs) g,powerFace,extend_apply]
  apply sum_lt_sum
  · intro j _
    apply mul_le_mul_of_nonneg_left _ ((h.inside_iff hs).mp hz j)
    rw [h.frame_corner hs j]
    exact hg _ (h.listed j)
  · refine ⟨i,mem_univ _,mul_lt_mul_of_pos_left ?_ hi⟩
    rw [h.frame_corner hs i]
    exact hn

/-- An interior-supporting label at a point of a tight edge is one of its endpoints. -/
theorem on_pin (h : Drawn u s x a b c) (hs : Spaced u s x)
    (hz : p ∈ triangle (x a) (x b) (x c)) (hp : P.Valid u s x) (he : P.pt x = p)
    {i : Fin 3} (hi : 0 < (h.frame hs).coord i p) :
    corner a b c i = P.a ∨ corner a b c i = P.b := by
  subst p
  have hh := h.eval_eq_at hs _ (fun _ => powerLine_le hs hp) hz
    (pin_eval_le hp _ (fun _ => h.power_le hs)) hi
  by_contra! hn
  have ht := sight hs hp.1 hp.2.1 (h.listed i) hn.1 hn.2 hp.2.2.1
  rw [← powerLine_eq,hh,sub_self] at ht
  exact lt_irrefl _ ht

theorem not_onGraph (h : Drawn u s x a b c) (hs : Spaced u s x)
    (hp : p ∈ interior (triangle (x a) (x b) (x c))) : ¬ OnGraph u s x p := by
  rintro ⟨P,hP,he⟩
  have hh (i : Fin 3) := h.on_pin hs (interior_subset hp) hP he ((h.strict_iff hs).mp hp i)
  have h₀ : a = P.a ∨ a = P.b := hh 0
  have h₁ : b = P.a ∨ b = P.b := hh 1
  have h₂ : c = P.a ∨ c = P.b := hh 2
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    first
      | exact h.ne (h₀.trans h₁.symm)
      | exact h.neAC (h₀.trans h₂.symm)
      | exact h.neBC (h₁.trans h₂.symm)

theorem on_side (h : Drawn u s x a b c) (hs : Spaced u s x)
    (hz : p ∈ triangle (x a) (x b) (x c)) (hp : OnGraph u s x p) :
    OnSide (h.frame hs) p := by
  have hn : ¬ ∀ i, 0 < (h.frame hs).coord i p :=
    fun he => h.not_onGraph hs ((h.strict_iff hs).mpr he) hp
  push_neg at hn
  obtain ⟨k,hk⟩ := hn
  have hm := (h.inside_iff hs).mp hz
  have hg := onSide_of_zero (h.frame hs) _ hm ((h.frame hs).sum_coord_apply_eq_one p)
    ⟨k,le_antisymm hk (hm k)⟩
  rwa [(h.frame hs).linear_combination_coord_eq_self] at hg

theorem onGraph_of_boundary (h : Drawn u s x a b c) (hs : Spaced u s x)
    (hz : p ∈ triangle (x a) (x b) (x c)) (hp : p ∉ interior (triangle (x a) (x b) (x c))) :
    OnGraph u s x p := by
  rw [h.strict_iff hs] at hp
  push_neg at hp
  obtain ⟨k,hk⟩ := hp
  have hm := (h.inside_iff hs).mp hz
  have hg := onSide_of_zero (h.frame hs) _ hm ((h.frame hs).sum_coord_apply_eq_one p)
    ⟨k,le_antisymm hk (hm k)⟩
  rw [(h.frame hs).linear_combination_coord_eq_self] at hg
  obtain ⟨i,j,_,t,ht,he⟩ := hg
  refine ⟨⟨corner a b c i,corner a b c j,t⟩,
    ⟨h.listed i,h.listed j,h.tied_corners i j,ht⟩,?_⟩
  rw [edge,h.frame_corner hs i,h.frame_corner hs j] at he
  exact he.symm

theorem meet_at (h : Drawn u s x a b c) (hs : Spaced u s x)
    (g : Drawn u s x d e f)
    (hz : p ∈ triangle (x a) (x b) (x c)) (hw : p ∈ triangle (x d) (x e) (x f))
    {i : Fin 3} (hi : 0 < (h.frame hs).coord i p) :
    ∃ j, corner a b c i = corner d e f j := by
  have hh := h.eval_eq_at hs _ (fun _ => g.power_le hs) hz
    (g.eval_le hs _ (fun _ => h.power_le hs) hw) hi
  by_contra hn
  exact (g.power_lt hs (h.listed i) (not_exists.mp hn)).ne hh

theorem meet (h : Drawn u s x a b c) (hs : Spaced u s x)
    (g : Drawn u s x d e f)
    (hz : p ∈ triangle (x a) (x b) (x c)) (hw : p ∈ triangle (x d) (x e) (x f)) :
    ∃ i j, corner a b c i = corner d e f j := by
  have hn : ∃ i, 0 < (h.frame hs).coord i p := by
    by_contra! hx
    have hh := sum_nonpos (s := (univ : Finset (Fin 3))) (fun i _ => hx i)
    rw [(h.frame hs).sum_coord_apply_eq_one] at hh
    exact not_le_of_gt one_pos hh
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,h.meet_at hs g hz hw hi⟩

end Drawn
end GP.Even
