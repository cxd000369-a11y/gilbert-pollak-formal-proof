import GPEven.PassageA
import GP.Planar

/-!
# Two terminals

The key argument concerns three arbitrary marks of a connected finite
union of segments. Their perimeter is at most twice the charged length.
At optimum every point of the union therefore lies on the segment between
the two terminals. Connectedness forces the entire segment to be present.
-/
noncomputable section
namespace GP
open GP135 Finset

variable {a b p : Plane} {V : Finset Plane} {E : Finset (Plane × Plane)}

theorem GTree.perimeter (t : GTree V E) {x y z : Plane}
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    dist x y + dist y z + dist z x ≤ 2 * total E id := by
  induction t generalizing x y z with
  | single a =>
    rw [mem_singleton.mp hx,mem_singleton.mp hy,mem_singleton.mp hz]
    simp [total]
  | @grow V E a b t ha hb ih =>
    rw [total,sum_insert (t.fresh hb)]
    change _ ≤ 2 * (dist a b + total E id)
    have hd : 0 ≤ dist a b := dist_nonneg
    have h₁ (c : Plane) : dist b c ≤ dist a b + dist a c := by
      rw [dist_comm a b]
      exact dist_triangle _ _ _
    have h₂ (c : Plane) : dist c b ≤ dist c a + dist a b := dist_triangle _ _ _
    rw [mem_insert] at hx hy hz
    rcases hx with hₓ|hx <;> rcases hy with hᵧ|hy <;> rcases hz with hz0|hz
    all_goals
      try subst x
      try subst y
      try subst z
    · simp only [dist_self]
      linarith only [hd,total_nonneg E id]
    · linarith only [ih ha ha hz,h₁ z,h₂ z,dist_self a,dist_self b]
    · linarith only [ih ha hy ha,h₁ y,h₂ y,dist_self a,dist_self b]
    · linarith only [ih ha hy hz,h₁ y,h₂ z]
    · linarith only [ih hx ha ha,h₁ x,h₂ x,dist_self a,dist_self b]
    · linarith only [ih hx ha hz,h₁ z,h₂ x]
    · linarith only [ih hx hy ha,h₁ x,h₂ y]
    · linarith only [ih hx hy hz,hd]

theorem dist_le_S (ha : a ∈ V) (hb : b ∈ V) : dist a b ≤ S V := by
  apply le_S
  intro Y hY
  obtain ⟨F,ht,hl⟩ := M_attained (show Y.Nonempty from ⟨a,hY ha⟩)
  have h := ht.perimeter (hY ha) (hY hb) (hY ha)
  rw [dist_comm b a,dist_self] at h
  change total F id = M Y at hl
  linarith only [h,hl]

theorem geometric_perimeter {ι : Type} {F : Finset ι} {A B : ι → Plane}
    (hc : IsConnected (rodUnion F A B))
    (ha : a ∈ rodUnion F A B) (hp : p ∈ rodUnion F A B) (hb : b ∈ rodUnion F A B) :
    dist a p + dist p b + dist b a ≤ 2 * ∑ i ∈ F, dist (A i) (B i) := by
  have h : ∀ x ∈ ({a,p,b} : Finset Plane), x ∈ rodUnion F A B := by
    simp only [mem_insert,mem_singleton]
    rintro x (rfl | rfl | rfl)
    · exact ha
    · exact hp
    exact hb
  obtain ⟨_,_,hv,ht,he⟩ := geometric_tree F A B hc _ h
  exact (ht.perimeter (hv (by simp : a ∈ ({a,p,b} : Finset Plane)))
      (hv (by simp : p ∈ ({a,p,b} : Finset Plane)))
      (hv (by simp : b ∈ ({a,p,b} : Finset Plane)))).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

namespace Even

theorem segment_of_triangle_eq (hab : a ≠ b) (he : dist a p + dist p b = dist a b) :
    p ∈ segment ℝ a b := by
  let t := dist p a / dist a b
  have h := dist_pos.mpr hab
  rw [dist_comm a p] at he
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg dist_nonneg h.le,(div_le_iff₀ h).mpr (by
      linarith only [he,show 0 ≤ dist p b from dist_nonneg])⟩
  have h₁ : dist p a = t * dist a b := (div_mul_cancel₀ _ h.ne').symm
  have h₂ : dist p b = (1-t) * dist a b := by linarith only [h₁,he]
  rw [segment_eq_image_lineMap]
  refine ⟨t,ht,Eq.symm (dist_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  rw [dist_line_sq,h₁,h₂]
  ring

theorem connected_segment {N : Set Plane} (hc : IsConnected N) (ha : a ∈ N) (hb : b ∈ N)
    (hs : N ⊆ segment ℝ a b) : N = segment ℝ a b := by
  apply Set.Subset.antisymm hs
  intro p hp
  have hl : dist p a ∈ Set.Icc (dist a a) (dist b a) := by
    rw [dist_self,dist_comm b a]
    refine ⟨dist_nonneg,?_⟩
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t,ht,rfl⟩ := hp
    rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  have hd : ContinuousOn (fun x => dist x a) N :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨q,hq,he⟩ := hc.isPreconnected.intermediate_value ha hb hd hl
  change dist q a = dist p a at he
  have h : q = p := by
    apply dist_eq_zero.mp
    rw [Geometric.along (hs hq) hp,he,sub_self,abs_zero]
  exact h ▸ hq

theorem OptNetwork.segment {N : Set Plane} (hn : OptNetwork V N)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (hl : S V = dist a b) :
    N = segment ℝ a b := by
  obtain ⟨ι,F,A,B,rfl,hc,hx,he⟩ := hn
  apply connected_segment hc (hx ha) (hx hb)
  intro p hp
  have h := geometric_perimeter hc (hx ha) hp (hx hb)
  rw [he,hl,dist_comm b a] at h
  exact segment_of_triangle_eq hab (le_antisymm (by linarith only [h]) (dist_triangle a p b))

/-- The one-segment conclusion remains valid with arbitrary additional
terminals between the two endpoints. -/
theorem collinear_segment (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hs : ∀ x ∈ V, x ∈ segment ℝ a b) :
    S V = dist a b ∧ M V = dist a b ∧ optima V = {segment ℝ a b} := by
  obtain ⟨E,t,hl⟩ := Geometric.segment_tree ha hs
  have hm : M V ≤ dist a b := (M_le t.spanning).trans hl
  have hsm : S V ≤ M V := S_le (Subset.refl V)
  have h := dist_le_S ha hb
  have he := le_antisymm (hsm.trans hm) h
  refine ⟨he,le_antisymm hm (h.trans hsm),?_⟩
  ext N
  rw [Set.mem_singleton_iff]
  constructor
  · exact fun hn => OptNetwork.segment hn ha hb hab he
  rintro rfl
  refine ⟨Unit,{()},fun _ => a,fun _ => b,?_,?_,fun p hp => hs p hp,?_⟩
  · ext p
    simp [mem_rodUnion]
  · rw [segment_eq_image_lineMap]
    have hcon : Continuous (fun s : ℝ => AffineMap.lineMap a b s) := by
      simp only [AffineMap.lineMap_apply_module']
      exact (continuous_id.smul continuous_const).add continuous_const
    exact (isConnected_Icc zero_le_one).image _ hcon.continuousOn
  simp [he]

theorem two_points {X : Finset Plane} (h : X.card = 2) (ha : a ∈ X) (hb : b ∈ X)
    (hab : a ≠ b) :
    S X = dist a b ∧ M X = dist a b ∧ optima X = {segment ℝ a b} := by
  apply collinear_segment ha hb hab
  have hs : ({a,b} : Finset Plane) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hb)
  have he := eq_of_subset_of_card_le hs (by rw [h,card_pair hab])
  rw [← he]
  simp [left_mem_segment,right_mem_segment]

theorem statementTwo : StatementTwo :=
  fun _ h _ ha _ hb hab => two_points h ha hb hab

end Even
end GP
