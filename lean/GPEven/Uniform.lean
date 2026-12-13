import GPEven.UniformIntervals

/-! A single Lipschitz constant for all ordered carriers, even tables, subsets
and parameters of the fixed positive ultrametric pair. -/
noncomputable section
namespace GP.Even
open Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}

/-- The bound includes degenerate carriers and coinciding parameters. -/
def CommonSlope (u v : Ultra L) (σ : ℝ) : Prop :=
  ∀ {W : Finset L}, W.card % 2 = 0 → ∀ i j : L, ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ U : Finset L,
      |edgeF u v W ⟨i,j,s⟩ U - edgeF u v W ⟨i,j,t⟩ U| ≤ σ * |s-t| * u.d i j

theorem EdgeStrict.uniform (h : EdgeStrict u v) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ CommonSlope u v σ := by
  let P (k : Finset L × L × L × Finset L) (σ : ℝ) :=
    k.1.card % 2 = 0 → ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      |edgeF u v k.1 ⟨k.2.1,k.2.2.1,s⟩ k.2.2.2 - edgeF u v k.1 ⟨k.2.1,k.2.2.1,t⟩ k.2.2.2| ≤
        σ * |s-t| * u.d k.2.1 k.2.2.1
  have mono : ∀ k a b, a ≤ b → P k a → P k b := by
    intro k a b hab ha hw s hs t ht
    exact (ha hw s hs t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (abs_nonneg _)) (u.nonneg _ _))
  have hex : ∀ k, ∃ a, 0 ≤ a ∧ a < 1 ∧ P k a := by
    rintro ⟨W,i,j,U⟩
    by_cases hw : W.card % 2 = 0
    · by_cases hij : i = j
      · subst j
        refine ⟨0,le_rfl,zero_lt_one,?_⟩
        intro _ s _ t _
        have he : edgeF u v W ⟨i,i,s⟩ U = edgeF u v W ⟨i,i,t⟩ U := by
          simp only [edgeF,Pin.cost,edgeK,if_true]
          ring
        simp only [he,sub_self,abs_zero,zero_mul]
        exact le_rfl
      obtain ⟨a,ha,ha',hs⟩ := (Uniform.all h hw hij U).bound
      exact ⟨a,ha,ha',fun _ => hs⟩
    exact ⟨0,le_rfl,zero_lt_one,fun hw' => (hw hw').elim⟩
  obtain ⟨σ,hσ,hσ',hall⟩ := Uniform.finite P mono hex
  exact ⟨σ,hσ,hσ',fun {W} hw i j s hs t ht U => hall (W,i,j,U) hw s hs t ht⟩

theorem CommonSlope.carrier {σ : ℝ} (h : CommonSlope u v σ)
    {W s : Finset L} {x : L → Plane} {P Q : Pin L} {a b : L}
    (hw : W.card % 2 = 0) (hs : Spaced u s x)
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (ha : a ∈ s) (hb : b ∈ s)
    (he : dist (x a) (x b) = u.d a b)
    (hp' : P.pt x ∈ segment ℝ (x a) (x b)) (hq' : Q.pt x ∈ segment ℝ (x a) (x b))
    (U : Finset L) :
    |edgeF u v W P U - edgeF u v W Q U| ≤ σ * dist (P.pt x) (Q.pt x) := by
  rw [segment_eq_image_lineMap] at hp' hq'
  obtain ⟨r,hr,hpr⟩ := hp'
  obtain ⟨t,ht,hqt⟩ := hq'
  have hP : (⟨a,b,r⟩ : Pin L).Valid u s x := ⟨ha,hb,he,hr⟩
  have hQ : (⟨a,b,t⟩ : Pin L).Valid u s x := ⟨ha,hb,he,ht⟩
  rw [edgeF_pin_unique v W hs hp hP hpr.symm,
    edgeF_pin_unique v W hs hq hQ hqt.symm,← hpr,← hqt,
    dist_lineMap_lineMap,Real.dist_eq,he,← mul_assoc]
  exact h hw a b r hr t ht U

end GP.Even
