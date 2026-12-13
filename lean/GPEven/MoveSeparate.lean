import GPEven.MovePair

/-!
# Direct shortening across a separating line

Move a whole support component by a small positive translation. Move every
tree vertex in the same open half plane by exactly that translation. A
rod entirely on one side has unchanged length. Every rod joining opposite
sides shortens, and connectivity supplies such a rod. Vertices on the line
are assigned to the stationary side. This is a trial in the first comparison
and does not need to preserve the selected face.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace

def halfMove (n : Plane) (w : ℝ) (p : Plane) : Plane := if ⟪n,p⟫ < w then n else 0

theorem halfMove_shorter (n : Plane) (w : ℝ) (p q : Plane) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      dist (p + t • halfMove n w p) (q + t • halfMove n w q) ≤ dist p q ∧
      (¬(⟪n,p⟫ < w ↔ ⟪n,q⟫ < w) →
        dist (p + t • halfMove n w p) (q + t • halfMove n w q) < dist p q) := by
  by_cases hp : ⟪n,p⟫ < w
  · by_cases hq : ⟪n,q⟫ < w
    · exact Eventually.of_forall fun _ _ => by simp only [halfMove,hp,hq]; simp
    have h : 0 < ⟪n,q-p⟫ := by rw [inner_sub_right]; exact sub_pos.mpr (hp.trans_le (le_of_not_gt hq))
    filter_upwards [shorter_small h] with t ht ht'
    simp only [halfMove,if_pos hp,if_neg hq,smul_zero,add_zero]
    exact ⟨(ht ht').le,fun _ => ht ht'⟩
  by_cases hq : ⟪n,q⟫ < w
  · have h : 0 < ⟪n,p-q⟫ := by rw [inner_sub_right]; exact sub_pos.mpr (hq.trans_le (le_of_not_gt hp))
    filter_upwards [shorter_small h] with t ht ht'
    have he := ht ht'
    rw [dist_comm,dist_comm q p] at he
    simp only [halfMove,if_pos hq,if_neg hp,smul_zero,add_zero]
    exact ⟨he.le,fun _ => he⟩
  exact Eventually.of_forall fun _ _ => by simp only [halfMove,hp,hq]; simp

variable {L : Type} [DecidableEq L] {s A B : Finset L} {E : Finset (L × L)}
  {x : L → Plane} {u v : Ultra L} {r : Trial L} {W : Finset L} {n : Plane} {w : ℝ}

theorem Component.side (ha : Component s E A) (hun : A ∪ B = s)
    (ht : TightSet u s x E) (hl : ∀ i ∈ A, ⟪n,x i⟫ < w) (hr : ∀ i ∈ B, w < ⟪n,x i⟫)
    {P : Pin L} (hp : P.Valid u s x) :
    ⟪n,P.pt x⟫ < w ↔ P.a ∈ A := by
  have hm := ha.tight ht hp.1 hp.2.1 hp.2.2.1
  have hpt := hp.2.2.2
  rw [Pin.pt,AffineMap.lineMap_apply_module,inner_add_right,real_inner_smul_right,
    real_inner_smul_right]
  constructor
  · intro h
    by_contra hn
    have mem (i : L) (hi : i ∈ s) (hi' : i ∉ A) : i ∈ B := by
      rw [← hun,mem_union] at hi
      exact hi.resolve_left hi'
    have h1 := hr P.a (mem _ hp.1 hn)
    have h2 := hr P.b (mem _ hp.2.1 (mt hm.mpr hn))
    linarith only [h,mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hpt.2),
      mul_le_mul_of_nonneg_left h2.le hpt.1]
  intro h
  have h1 := hl _ h
  have h2 := hl _ (hm.mp h)
  rcases hpt.1.eq_or_lt with hu|hu
  · simpa [← hu] using h1
  linarith only [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hpt.2),
    mul_lt_mul_of_pos_left h2 hu]

variable [Fintype L]

theorem Top.no_separation (h : Top u v W r) (hn : r.Trim) (ht : TightSet u r.s r.x E)
    (ha : Component r.s E A) (hb : Component r.s E B) (hab : A ≠ B) (hun : A ∪ B = r.s)
    (hl : ∀ i ∈ A, ⟪n,r.x i⟫ < w) (hr : ∀ i ∈ B, w < ⟪n,r.x i⟫) : False := by
  let X := fun a => if a ∈ A then n else 0
  let z := fun k => halfMove n w (r.z k)
  have hX (a : L) (ha' : a ∈ r.s) (b : L) (hb' : b ∈ r.s)
      (he : dist (r.x a) (r.x b) = u.d a b) : X a = X b := by
    simp [X,ha.tight ht ha' hb' he]
  have tan : Tangent u r.s r.x X := by
    intro a ha' b hb' he
    simp [hX _ ha' _ hb' he]
  have trans : Translates r X := by
    intro k hk _
    obtain ⟨hm,hm',he,_⟩ := h.pin k hk
    exact hX _ hm _ hm' he
  have sides (k : ℕ) (hk : k ∈ r.K) : ⟪n,r.z k⟫ < w ↔ (r.P k).a ∈ A := by
    rw [h.placed k hk]
    exact ha.side hun ht hl hr (h.pin k hk)
  have fit : r.Fit X 0 z := by
    intro k hk
    simp only [z,halfMove,X,Trial.rate,sides k hk,Pi.zero_apply,zero_smul,add_zero]
  have on_each (a : L) (hma : a ∈ r.s) : ∃ k ∈ r.V, (⟪n,r.z k⟫ < w ↔ a ∈ A) := by
    obtain ⟨k,hk,he⟩ := hn.used a hma
    obtain ⟨hp,hq,heq,_⟩ := h.pin k hk
    refine ⟨k,h.sub hk,(sides k hk).trans ?_⟩
    rcases he with he|he
    · rw [he]
    rw [ha.tight ht hp hq heq,he]
  have some_cross : ∃ e ∈ r.E, ¬(⟪n,r.z e.1⟫ < w ↔ ⟪n,r.z e.2⟫ < w) := by
    classical
    by_contra! hnone
    obtain ⟨a,hma⟩ := ha.nonempty
    obtain ⟨b,hmb⟩ := hb.nonempty
    obtain ⟨i,hi,hi'⟩ := on_each _ (ha.sub hma)
    obtain ⟨j,hj,hj'⟩ := on_each _ (hb.sub hmb)
    have eq := h.link (fun k => ⟪n,r.z k⟫ < w) hnone i hi j hj
    exact disjoint_left.mp (hb.split ha hab.symm) hmb (hj'.mp (eq.mp (hi'.mpr hma)))
  have hshort : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e ∈ r.E, 0 < t →
      dist (move r.z z t e.1) (move r.z z t e.2) ≤ dist (r.z e.1) (r.z e.2) ∧
      (¬(⟪n,r.z e.1⟫ < w ↔ ⟪n,r.z e.2⟫ < w) →
        dist (move r.z z t e.1) (move r.z z t e.2) < dist (r.z e.1) (r.z e.2)) :=
    (eventually_all_finset r.E).mpr fun e _ => halfMove_shorter n w (r.z e.1) (r.z e.2)
  obtain ⟨t,ht0,_,⟨⟨hs,_⟩,hs'⟩,_⟩ := positive_small ((tan.small h.spaced).and hshort)
  obtain ⟨e,he,he'⟩ := some_cross
  apply not_lt_of_ge (h.no_shrink hn trans fit hs)
  exact sum_lt_sum (fun d hd => (hs' d hd ht0).1) ⟨e,he,(hs' e he ht0).2 he'⟩

end GP.Even
