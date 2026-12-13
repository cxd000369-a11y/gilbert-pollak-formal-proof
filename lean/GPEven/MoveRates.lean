import GPEven.MoveCore

/-!
# Admissible motions for a table with piecewise-affine costs

A translating base need not be stationary. Slide rates are allowed only on
a selected set of open pins, where the same table supplies a midpoint
identity. No argument about moving supports uses the secondary extrema.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace

variable {L : Type} {r : Trial L} {F : Finset ℕ}
  {w : L → Plane} {σ : ℕ → ℝ} {z : ℕ → Plane} {t : ℝ}

/-- Both ends of each active base have the same velocity. -/
def Translates (r : Trial L) (w : L → Plane) : Prop :=
  ∀ i ∈ r.K, (r.P i).Open → w (r.P i).a = w (r.P i).b

/-- A pinned leaf may slide only at an index in F. -/
def Permitted (r : Trial L) (F : Finset ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ i ∈ r.K, i ∉ F → σ i = 0

theorem Permitted.slide (h : Permitted r F σ) (hs : F ⊆ r.sliders) : r.SlideRate σ :=
  fun i hi hn => h i hi fun h' => hn (Trial.mem_sliders.mp (hs h')).2

theorem slide_translate (P : Pin L) {x w : L → Plane}
    (ha : w P.a = w P.b) (s t : ℝ) :
    (P.slide s t).pt (move x w t) =
      P.pt x + t • (w P.a + s • (x P.b - x P.a)) := by
  simp only [Pin.pt, AffineMap.lineMap_apply_module, Pin.slide_a, Pin.slide_b,
    Pin.slide_t, move, ha]
  module

variable [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L} {Z : Set Plane}

/-- Free leaves remain in an affine piece for sufficiently small slides.
The comparison does not need a derivative at the other leaves. -/
structure FreeSet (u v : Ultra L) (W : Finset L) (r : Trial L) (F : Finset ℕ) : Prop where
  sub : F ⊆ r.sliders
  lost : r.sliders.card ≤ F.card + 1
  mid : ∀ i ∈ F, ∀ s : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
    edgeF u v W ((r.P i).slide s t) (r.B i) +
      edgeF u v W ((r.P i).slide s (-t)) (r.B i) = 2 * edgeF u v W (r.P i) (r.B i)

theorem acted_valid (h : r.Valid u) (hn : r.Trim)
    (hf : Translates r w) (hs : r.SlideRate σ) (hv : r.Fit w σ z)
    (hx : Spaced u r.s (move r.x w t)) (ho : r.SameOpen (r.act w σ z t)) :
    (r.act w σ z t).Valid u := by
  refine ⟨h.ends,h.link,h.sub,h.marked,h.groups,h.disj,h.cover,hx,?_,?_⟩
  · intro i hi
    have hp := h.pin i hi
    change ((r.P i).slide (σ i) t).Valid u r.s (move r.x w t)
    rcases hn.norm i hi with ⟨a,ha⟩ | hop
    · have hz := hs i hi (by rw [ha]; exact Pin.vertex_not_open a)
      rw [ha,hz,Pin.slide_zero]
      rw [ha] at hp
      exact Pin.vertex_valid hp.1
    · have hm := (ho i hi).mpr hop
      refine ⟨hp.1,hp.2.1,?_,hm.2.1.le,hm.2.2.le⟩
      simp only [Pin.slide_a, Pin.slide_b, move, hf i hi hop, dist_add_right, hp.2.2.1]
  · intro i hi
    change r.z i + t • z i = ((r.P i).slide (σ i) t).pt (move r.x w t)
    rw [h.placed i hi,hv i hi,Trial.rate]
    exact (slide_translate _ (by
      rcases hn.norm i hi with ⟨a,ha⟩|hop
      · rw [ha]; rfl
      exact hf i hi hop) _ _).symm

theorem FreeSet.midpoint (h : FreeSet u v W r F) (hs : Permitted r F σ)
    (w : L → Plane) (z : ℕ → Plane) :
    ∀ᶠ t in 𝓝 (0 : ℝ), R u v W (r.act w σ z t) + R u v W (r.act w σ z (-t)) =
      2 * R u v W r := by
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ r.K,
      edgeF u v W ((r.P i).slide (σ i) t) (r.B i) +
      edgeF u v W ((r.P i).slide (σ i) (-t)) (r.B i) = 2 * edgeF u v W (r.P i) (r.B i) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    by_cases hn : i ∈ F
    · exact h.mid i hn (σ i)
    exact Eventually.of_forall fun _ => by simp [hs i hi hn,two_mul]
  filter_upwards [hi] with t ht
  simp only [R,Trial.act]
  rw [add_add_add_comm,← sum_add_distrib,mul_add,mul_sum,← two_mul]
  exact congrArg _ (sum_congr rfl ht)

theorem Top.tied_moves (h : Top u v W r) (hn : r.Trim) (hm : MildFull r)
    (hf : FreeSet u v W r F) (hx : Tangent u r.s r.x w)
    (hb : Translates r w) (hs : Permitted r F σ) (hv : r.Fit w σ z)
    (hp : Parallel r.z z r.E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (r.act w σ z t).Valid u ∧ Survives u r.s r.x w t ∧
      defect u v W (r.act w σ z t) = defect u v W r := by
  have ha : ∀ᶠ t in 𝓝 (0 : ℝ), (r.act w σ z t).Valid u ∧ Survives u r.s r.x w t ∧
      Along r.z (move r.z z t) r.E := by
    filter_upwards [hx.small h.spaced,hn.small_open (hs.slide hf.sub) w z,hp.small hm.pos]
      with _ hh ho he
    exact ⟨acted_valid h.toValid hn hb (hs.slide hf.sub) hv hh.1 ho,hh.2,he⟩
  have hg := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) from by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto).eventually ha
  filter_upwards [ha,hg,hf.midpoint hs w z] with t p m hr
  refine ⟨p.1,p.2.1,?_⟩
  have hh : (r.act w σ z t).T + (r.act w σ z (-t)).T = 2 * r.T :=
    total_mid p.2.2 m.2.2 hm.pos
  have hg := h.maxD _ m.1 rfl rfl W h.parity
  apply le_antisymm (h.maxD _ p.1 rfl rfl W h.parity)
  unfold defect at *
  linarith only [hg,hr,hh]

theorem Best.no_slide (h : Best u v W r Z) (hn : r.Trim) (hm : MildFull r)
    (hf : FreeSet u v W r F) (hz : StableZone r Z)
    (hs : Permitted r F σ) (hv : r.Fit 0 σ z) (hp : Parallel r.z z r.E) :
    ∀ i ∈ r.K, σ i = 0 := by
  have ha : Tangent u r.s r.x 0 := by intro i _ j _ _; simp
  have hb : Translates r 0 := fun _ _ _ => rfl
  obtain ⟨t,ht0,_,⟨⟨vp,_,dp⟩,ap,zp⟩,⟨⟨vm,_,dm⟩,am,zm⟩⟩ := positive_small
    ((h.toTop.tied_moves hn hm hf ha hb hs hv hp).and
      ((hp.small hm.pos).and (hz _ _ (hs.slide hf.sub) hv hp)))
  have H (a : ℝ) : (r.act 0 σ z a).x = r.x := by funext i; simp [Trial.act,move]
  have tp := h.optT _ vp rfl rfl (H _) zp W h.parity dp
  have tm := h.optT _ vm rfl rfl (H _) zm W h.parity dm
  have he : (r.act 0 σ z t).T + (r.act 0 σ z (-t)).T = 2 * r.T :=
    total_mid ap am hm.pos
  have te : (r.act 0 σ z t).T = r.T ∧ (r.act 0 σ z (-t)).T = r.T := by
    rcases h.bad with hd|⟨hd,_⟩
    · constructor <;> linarith only [tp.1 hd,tm.1 hd,he]
    · constructor <;> linarith only [tp.2 hd,tm.2 hd,he]
  have cp := h.minA _ vp rfl rfl (H _) zp W h.parity dp te.1
  have cm := h.minA _ vm rfl rfl (H _) zm W h.parity dm te.2
  let C (i : ℕ) := 2 * (u.d (r.P i).a (r.P i).b * t * σ i)^2
  have cpos : ∀ i ∈ r.K, 0 ≤ C i := by intros; unfold C; positivity
  have ce := r.A_mid u 0 σ z t
  have cz : ∑ i ∈ r.K, C i = 0 := by
    apply le_antisymm _ (sum_nonneg cpos)
    unfold C
    linarith only [ce,cp,cm]
  intro i hi
  by_cases ho : (r.P i).Open
  · have e := (sum_eq_zero_iff_of_nonneg cpos).mp cz i hi
    unfold C at e
    simpa [mul_eq_zero,(u.pos ho.1).ne',ht0.ne'] using e
  exact hs.slide hf.sub i hi ho

theorem Top.no_loss (h : Top u v W r) (hn : r.Trim) (hm : MildFull r)
    (hf : FreeSet u v W r F) (hsb : StableBad u v W r)
    (hx : Tangent u r.s r.x w) (hb : Translates r w)
    (hs : Permitted r F σ) (hv : r.Fit w σ z) (hp : Parallel r.z z r.E) :
    ∀ i ∈ r.s, ∀ j ∈ r.s, dist (r.x i) (r.x j) = u.d i j → w i = w j := by
  obtain ⟨t,ht,_,⟨⟨htv,hts,htd⟩,hbad⟩,_⟩ := positive_small
    ((h.tied_moves hn hm hf hx hb hs hv hp).and (hsb w σ z))
  have hcount := h.minE _ htv rfl rfl W h.parity htd (hbad W htd)
  have hsub : tied u r.s (move r.x w t) ⊆ tied u r.s r.x := by
    intro p hmem
    obtain ⟨hh,he⟩ := mem_filter.mp hmem
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hh
    exact mem_filter.mpr ⟨hh,((hts _ hi _ hj).mp he).1⟩
  have heq := eq_of_subset_of_card_le hsub hcount
  intro i hi j hj hij
  by_cases hn : i = j
  · rw [hn]
  have hmem : (i,j) ∈ tied u r.s r.x :=
    mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi,hj,hn⟩,hij⟩
  rw [←heq] at hmem
  exact ((hts _ hi _ hj).mp (mem_filter.mp hmem).2).2.resolve_left ht.ne'

end GP.Even
