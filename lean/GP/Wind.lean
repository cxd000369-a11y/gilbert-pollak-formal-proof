import GP.WindStep

/-!
The values of the signed ray counts on all real circulations give a face
label. We may refine this label by one additional locally constant bit, to
distinguish the inside and outside of a closed convex hull. No Jordan or
Euler theorem is assumed.
-/

noncomputable section
namespace GP.Wind
open GP135 Finset Filter Topology
open scoped Classical

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}

def div (E : Finset (L × L)) (f : ↥E → ℝ) (i : L) : ℝ :=
  ∑ e, ((if i = e.val.1 then f e else 0) - (if i = e.val.2 then f e else 0))

theorem div_add (f g : ↥E → ℝ) (i : L) :
    div E (f+g) i = div E f i + div E g i := by
  rw [div,div,div,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem div_smul (f : ↥E → ℝ) (r : ℝ) (i : L) :
    div E (r • f) i = r * div E f i := by
  rw [div,div,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem div_sum (G : Drawing s E x) (f : ↥E → ℝ) (b : L → ℝ) :
    ∑ i ∈ s, b i * div E f i = ∑ e : ↥E, (b e.val.1 - b e.val.2) * f e := by
  simp only [div,mul_sum,mul_sub,mul_ite_zero]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨ha,hb,_⟩ := G.ends _ e.property
  simp [sum_sub_distrib,ha,hb,sub_mul]

theorem div_total (G : Drawing s E x) (f : ↥E → ℝ) :
    ∑ i ∈ s, div E f i = 0 := by
  simpa using div_sum G f (fun _ => 1)

def weight (E : Finset (L × L)) (x : L → Plane) (c : ℝ) (z : Plane) (f : ↥E → ℝ) : ℝ :=
  ∑ e : ↥E, crosses c (x e.val.1) (x e.val.2) z * f e

theorem weight_add (c : ℝ) (z : Plane) (f g : ↥E → ℝ) :
    weight E x c z (f+g) = weight E x c z f + weight E x c z g := by
  simp [weight,mul_add,sum_add_distrib]

theorem weight_smul (c : ℝ) (z : Plane) (f : ↥E → ℝ) (r : ℝ) :
    weight E x c z (r • f) = r * weight E x c z f := by
  rw [weight,weight,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

abbrev Flow (s : Finset L) (E : Finset (L × L)) :=
  {f : ↥E → ℝ // ∀ i ∈ s, div E f i = 0}

abbrev Tag (s : Finset L) (E : Finset (L × L)) := (Flow s E → ℝ) × Prop

def color (s : Finset L) (E : Finset (L × L)) (x : L → Plane)
    (c : ℝ) (K : Set Plane) (z : Plane) : Tag s E :=
  (fun f => weight E x c z f.val, z ∈ K)

theorem weight_adjust (G : Drawing s E x) (c : ℝ) (p z : Plane) (f : Flow s E) :
    weight E x c z f.val =
      ∑ e : ↥E, adjusted c p (x e.val.1) (x e.val.2) z * f.val e := by
  have h : ∑ e : ↥E,
      (correct c p (x e.val.1) z - correct c p (x e.val.2) z) * f.val e = 0 := by
    rw [← div_sum G f.val (fun i => correct c p (x i) z)]
    exact sum_eq_zero fun i hi => by rw [f.property i hi,mul_zero]
  rw [← sub_zero (weight E x c z f.val)]
  conv_lhs => rhs; rw [← h]
  rw [weight,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold adjusted
  ring

theorem joins_drawing (G : Drawing s E x) {z : Plane} {e : L × L} (he : e ∈ E)
    (hp : Joins (x e.1) (x e.2) z) : OnDrawing s E x z := by
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hp
  rcases ht.eq_or_lt with h|h
  · exact .inl ⟨_,(G.ends e he).1,by simp [← h]⟩
  rcases ht'.eq_or_lt with h'|h'
  · exact .inl ⟨_,(G.ends e he).2.1,by simp [h']⟩
  exact .inr ⟨e,he,t,⟨h,h'⟩,rfl⟩

theorem joins_other (G : Drawing s E x) {e d : L × L} (he : e ∈ E) (hd : d ∈ E)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Joins (x d.1) (x d.2) (AffineMap.lineMap (x e.1) (x e.2) t)) : e = d := by
  obtain ⟨u,⟨hu,hu'⟩,h⟩ := hp
  rcases hu.eq_or_lt with hl|hl
  · exact False.elim (G.clear e he _ (G.ends d hd).1 t ht (by simpa [← hl] using h.symm))
  rcases hu'.eq_or_lt with hr|hr
  · exact False.elim (G.clear e he _ (G.ends d hd).2.1 t ht (by simpa [hr] using h.symm))
  exact G.noCross e he d hd t ht u ⟨hl,hr⟩ h.symm


/-- The only non-geometric information in a choice of coordinates is the
shear and an optional locally constant inside/outside test. -/
structure Chart (s : Finset L) (E : Finset (L × L)) (x : L → Plane) where
  G : Drawing s E x
  c : ℝ
  gen : ∀ e ∈ E, X c (x e.1) ≠ X c (x e.2)
  K : Set Plane
  bit : ∀ z, ¬ OnDrawing s E x z → ∀ᶠ w in 𝓝 z, (w ∈ K ↔ z ∈ K)

theorem const_of_preconnected {A B : Type} [TopologicalSpace A] {S : Set A} {g : A → B}
    (hS : IsPreconnected S)
    (h : ∀ z ∈ S, ∀ᶠ w in 𝓝 z, g w = g z)
    {p q : A} (hp : p ∈ S) (hq : q ∈ S) : g p = g q := by
  letI : TopologicalSpace B := ⊥
  letI : DiscreteTopology B := ⟨rfl⟩
  exact hS.constant (fun z hz => (show g =ᶠ[𝓝 z] fun _ => g z from h z hz).continuousAt.continuousWithinAt) hp hq

/-- Either prescribed vertical displacement sign occurs arbitrarily close
to the supporting line, without changing the abscissa. -/
theorem vertical_pair {P : Plane → Prop} {c : ℝ} {a b z : Plane}
    (hz : height c a b z = 0) (hP : ∀ᶠ w in 𝓝 z, P w) :
    ∃ u v, P u ∧ P v ∧ X c u = X c z ∧ X c v = X c z ∧
      0 < height c a b u ∧ height c a b v < 0 := by
  have hp : Tendsto (fun t : ℝ => z + t • vertical c) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => z + t • vertical c) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hn : Tendsto (fun t : ℝ => z + (-t) • vertical c) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => z + (-t) • vertical c) :=
      continuous_const.add (continuous_id.neg.smul continuous_const)
    simpa using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hpos.and ((hp.eventually hP).and (hn.eventually hP))).exists
  exact ⟨_,_,h₁,h₂,by simp,by simp,by simp [height_push,hz,ht],by rw [height_push,hz,zero_add]; exact neg_neg_of_pos ht⟩

namespace Chart
variable (D : Chart s E x)

def tag (z : Plane) : Tag s E := color s E x D.c D.K z

theorem tag_const {z : Plane} (hz : ¬ OnDrawing s E x z) :
    ∀ᶠ w in 𝓝 z, D.tag w = D.tag z := by
  have h : ∀ᶠ w in 𝓝 z, ∀ e : ↥E,
      adjusted D.c z (x e.val.1) (x e.val.2) w =
        adjusted D.c z (x e.val.1) (x e.val.2) z := by
    apply eventually_all.mpr
    intro e
    exact adjusted_const (D.gen _ e.property) (fun h => hz (joins_drawing D.G e.property h))
  filter_upwards [h,D.bit z hz] with w hw hk
  refine Prod.ext ?_ (propext hk)
  funext f
  change weight E x D.c w f.val = weight E x D.c z f.val
  rw [weight_adjust D.G D.c z w f,weight_adjust D.G D.c z z f]
  refine sum_congr rfl fun e _ => ?_
  rw [hw e]

/-- Across an open edge, the two weight functionals can agree on a given
circulation only if this circulation vanishes there. -/
theorem jump (e : ↥E) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {A B : Tag s E}
    (h : ∀ᶠ w in 𝓝 (AffineMap.lineMap (x e.val.1) (x e.val.2) t),
      (0 < height D.c (x e.val.1) (x e.val.2) w → D.tag w = A) ∧
      (height D.c (x e.val.1) (x e.val.2) w < 0 → D.tag w = B))
    (f : Flow s E) (hf : A.1 f = B.1 f) : f.val e = 0 := by
  let z := AffineMap.lineMap (x e.val.1) (x e.val.2) t
  have hc : ∀ᶠ w in 𝓝 z, ∀ d : ↥E, d ≠ e →
      adjusted D.c z (x d.val.1) (x d.val.2) w =
        adjusted D.c z (x d.val.1) (x d.val.2) z := by
    apply eventually_all.mpr
    intro d
    by_cases hd : d = e
    · exact Eventually.of_forall fun _ h => (h hd).elim
    exact (adjusted_const (D.gen _ d.property) (fun h =>
      hd (Subtype.ext (joins_other D.G e.property d.property ht h).symm))).mono
        fun _ h _ => h
  have hx := D.gen _ e.property
  have hpar : par D.c (x e.val.1) (x e.val.2) z ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [z,par_line hx] using ht
  obtain ⟨u,v,⟨hu,hu'⟩,⟨hv,hv'⟩,hue,hve,hup,hdown⟩ :=
    vertical_pair (height_line hx t) (h.and hc)
  have hwt : weight E x D.c u f.val = weight E x D.c v f.val := by
    change (D.tag u).1 f = (D.tag v).1 f
    rw [hu.1 hup,hv.2 hdown,hf]
  rw [weight_adjust D.G D.c z u f,weight_adjust D.G D.c z v f] at hwt
  have hd := sub_eq_zero.mpr hwt
  rw [← sum_sub_distrib,sum_eq_single_of_mem e (mem_univ e)] at hd
  · rw [← sub_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr (adjusted_jump hx hpar hue hve hup hdown))
  · intro d _ hne
    rw [hu' d hne,hv' d hne,sub_self]

end Chart
end GP.Wind
