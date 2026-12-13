import GP.MotionBasic

/-! §4. Moving pins, supports and trial nodes in the comparison space. -/

noncomputable section
namespace GP
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace

variable {L : Type}

namespace Pin

def slide (p : Pin L) (s t : ℝ) : Pin L := ⟨p.a,p.b,p.t + t*s⟩

@[simp] theorem slide_a (p : Pin L) (s t : ℝ) : (p.slide s t).a = p.a := rfl
@[simp] theorem slide_b (p : Pin L) (s t : ℝ) : (p.slide s t).b = p.b := rfl
@[simp] theorem slide_t (p : Pin L) (s t : ℝ) : (p.slide s t).t = p.t + t*s := rfl
@[simp] theorem slide_zero (p : Pin L) (t : ℝ) : p.slide 0 t = p := by simp [slide]
@[simp] theorem vertex_not_open (a : L) : ¬ (vertex a).Open := by simp [Open,vertex]

theorem small_slide {p : Pin L} (hp : p.Open) (s : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.slide s t).Open := by
  have hc : ContinuousAt (fun t : ℝ => p.t + t*s) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hm := hc.eventually (isOpen_Ioo.eventually_mem (by
    simpa only [zero_mul, add_zero] using hp.2 : p.t + 0 * s ∈ Set.Ioo (0 : ℝ) 1))
  exact hm.mono fun _ ht => ⟨hp.1,ht⟩

theorem slide_pt (p : Pin L) {x W : L → Plane} (ha : W p.a = 0) (hb : W p.b = 0) (s t : ℝ) :
    (p.slide s t).pt (move x W t) =
      p.pt x + t • (W p.a + s • (x p.b - x p.a)) := by
  simp only [Pin.pt, AffineMap.lineMap_apply_module, slide_a, slide_b, slide_t, move, ha, hb,
    smul_zero, add_zero, zero_add]
  module

end Pin

namespace Trial

def act (r : Trial L) (W : L → Plane) (σ : ℕ → ℝ) (v : ℕ → Plane) (t : ℝ) : Trial L :=
  { r with x := move r.x W t, P := fun i => (r.P i).slide (σ i) t, z := move r.z v t }

/-- A coordinate of σ is a rate in fractional edge parameter. -/
def SlideRate (r : Trial L) (σ : ℕ → ℝ) : Prop :=
  ∀ i ∈ r.K, ¬(r.P i).Open → σ i = 0

def FixedBases (r : Trial L) (W : L → Plane) : Prop :=
  ∀ i ∈ r.K, (r.P i).Open → W (r.P i).a = 0 ∧ W (r.P i).b = 0

def rate (r : Trial L) (W : L → Plane) (σ : ℕ → ℝ) (i : ℕ) : Plane :=
  W (r.P i).a + σ i • (r.x (r.P i).b - r.x (r.P i).a)

def Fit (r : Trial L) (W : L → Plane) (σ : ℕ → ℝ) (v : ℕ → Plane) : Prop :=
  ∀ i ∈ r.K, v i = r.rate W σ i

def SameOpen (r r' : Trial L) : Prop :=
  ∀ i ∈ r.K, (r'.P i).Open ↔ (r.P i).Open

variable {r : Trial L} {W : L → Plane} {σ : ℕ → ℝ} {v : ℕ → Plane} {t : ℝ}

theorem zero_fixed (r : Trial L) : r.FixedBases 0 := fun _ _ _ => ⟨rfl,rfl⟩
theorem zero_slide (r : Trial L) : r.SlideRate 0 := fun _ _ _ => rfl

theorem Trim.small_open (hn : r.Trim) (hs : r.SlideRate σ) (W : L → Plane) (v : ℕ → Plane) :
    ∀ᶠ t in 𝓝 (0 : ℝ), r.SameOpen (r.act W σ v t) := by
  unfold SameOpen
  apply (eventually_all_finset r.K).mpr
  intro i hi
  rcases hn.norm i hi with ⟨a,ha⟩ | ho
  · have hz := hs i hi (by rw [ha]; exact Pin.vertex_not_open a)
    exact Eventually.of_forall fun t => by simp [act,hz]
  · exact (Pin.small_slide ho (σ i)).mono fun _ ht => iff_of_true ht ho

theorem Trim.acted (hn : r.Trim) (hs : r.SlideRate σ) (ho : r.SameOpen (r.act W σ v t)) :
    (r.act W σ v t).Trim := by
  refine ⟨?_,hn.used⟩
  intro i hi
  rcases hn.norm i hi with ⟨a,ha⟩ | hp
  · have hz := hs i hi (by rw [ha]; exact Pin.vertex_not_open a)
    exact .inl ⟨a,by simp [act,hz,ha]⟩
  exact .inr ((ho i hi).mpr hp)

theorem SameOpen.slide_pull (ho : r.SameOpen (r.act W σ v t)) {τ : ℕ → ℝ}
    (h : (r.act W σ v t).SlideRate τ) : r.SlideRate τ :=
  fun i hi hn => h i hi (mt (ho i hi).mp hn)

theorem Fit.zero_pull (hf : r.FixedBases W) (ho : r.SameOpen (r.act W σ v t))
    {τ : ℕ → ℝ} {w : ℕ → Plane} (hs : (r.act W σ v t).SlideRate τ)
    (h : (r.act W σ v t).Fit 0 τ w) : r.Fit 0 τ w := by
  intro i hi
  rw [h i hi]
  by_cases hop : (r.P i).Open
  · obtain ⟨ha,hb⟩ := hf i hi hop
    simp [rate,act,move,ha,hb]
  · simp [rate,ho.slide_pull hs i hi hop]

variable [Fintype L] [DecidableEq L] {u : Ultra L} {f : Fees u}

theorem Valid.acted (h : r.Valid u) (hn : r.Trim)
    (hf : r.FixedBases W) (hs : r.SlideRate σ) (hv : r.Fit W σ v)
    (hx : Spaced u r.s (move r.x W t)) (ho : r.SameOpen (r.act W σ v t)) :
    (r.act W σ v t).Valid u := by
  refine ⟨h.ends,h.link,h.sub,h.marked,h.groups,h.disj,h.cover,hx,?_,?_⟩
  · intro i hi
    have hp := h.pin i hi
    change ((r.P i).slide (σ i) t).Valid u r.s (move r.x W t)
    rcases hn.norm i hi with ⟨a,ha⟩ | hop
    · have hz := hs i hi (by rw [ha]; exact Pin.vertex_not_open a)
      rw [ha,hz,Pin.slide_zero]
      rw [ha] at hp
      exact Pin.vertex_valid hp.1
    · obtain ⟨ha,hb⟩ := hf i hi hop
      have hm := (ho i hi).mpr hop
      refine ⟨hp.1,hp.2.1,?_,hm.2.1.le,hm.2.2.le⟩
      simpa [move,ha,hb] using hp.2.2.1
  · intro i hi
    change r.z i + t • v i = ((r.P i).slide (σ i) t).pt (move r.x W t)
    rw [h.placed i hi,hv i hi,rate]
    rcases hn.norm i hi with ⟨a,ha⟩ | hop
    · have hz := hs i hi (by rw [ha]; exact Pin.vertex_not_open a)
      simp [ha,hz,Pin.vertex,Pin.pt,move]
    · obtain ⟨ha,hb⟩ := hf i hi hop
      exact (Pin.slide_pt _ ha hb _ _).symm

theorem Valid.small (h : r.Valid u) (hn : r.Trim) (ht : Tangent u r.s r.x W)
    (hf : r.FixedBases W) (hs : r.SlideRate σ) (hv : r.Fit W σ v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (r.act W σ v t).Valid u ∧ (r.act W σ v t).Trim ∧
      r.SameOpen (r.act W σ v t) ∧ Survives u r.s r.x W t := by
  filter_upwards [ht.small h.spaced, hn.small_open hs W v] with t hh ho
  exact ⟨h.acted hn hf hs hv hh.1 ho,hn.acted hs ho,ho,hh.2⟩

/-- Costs are affine in the slide parameters, including the zero-rate case. -/
theorem R_mid (r : Trial L) (f : Fees u) (W : L → Plane) (σ : ℕ → ℝ) (v : ℕ → Plane) (t : ℝ) :
    (r.act W σ v t).R f + (r.act W σ v (-t)).R f = 2 * r.R f := by
  simp only [R, act, Pin.cost, Pin.slide_t, Pin.slide_a, Pin.slide_b]
  rw [add_add_add_comm, ← sum_add_distrib, mul_add, mul_sum, ← two_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem R_still (r : Trial L) (f : Fees u) (W : L → Plane) (v : ℕ → Plane) (t : ℝ) :
    (r.act W 0 v t).R f = r.R f := by simp [R,act]

omit [Fintype L] [DecidableEq L] in
theorem T_mid (hf : r.Full) (W : L → Plane) (σ : ℕ → ℝ)
    (hp : Along r.z (move r.z v t) r.E) (hm : Along r.z (move r.z v (-t)) r.E) :
    (r.act W σ v t).T + (r.act W σ v (-t)).T = 2 * r.T :=
  total_mid hp hm hf.pos

theorem D_mid (hf : r.Full) (f : Fees u) (W : L → Plane) (σ : ℕ → ℝ)
    (hp : Along r.z (move r.z v t) r.E) (hm : Along r.z (move r.z v (-t)) r.E) :
    (r.act W σ v t).D f + (r.act W σ v (-t)).D f = 2 * r.D f := by
  unfold D
  rw [sub_add_sub_comm, ← mul_add, R_mid, T_mid hf W σ hp hm]
  ring

omit [Fintype L] [DecidableEq L] in
theorem A_mid (r : Trial L) (u : Ultra L) (W : L → Plane) (σ : ℕ → ℝ) (v : ℕ → Plane) (t : ℝ) :
    2 * r.A u - ((r.act W σ v t).A u + (r.act W σ v (-t)).A u) =
      ∑ i ∈ r.K, 2 * (u.d (r.P i).a (r.P i).b * t * σ i)^2 := by
  simp only [A, act, Pin.slide_t, Pin.slide_a, Pin.slide_b]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Fixed-support motions include possible slides and all internal velocities. -/
def Locked (r : Trial L) : Prop :=
  ∀ (σ : ℕ → ℝ) (v : ℕ → Plane), r.SlideRate σ → r.Fit 0 σ v → Parallel r.z v r.E →
    (∀ i ∈ r.K, σ i = 0) ∧ (∀ i ∈ r.V, v i = 0)

omit [Fintype L] [DecidableEq L] in
theorem Locked.acted (hl : r.Locked) (hf : r.FixedBases W)
    (ho : r.SameOpen (r.act W σ v t)) (ha : Along r.z (move r.z v t) r.E) :
    (r.act W σ v t).Locked := by
  intro τ w hs hfit hp
  exact hl _ _ (ho.slide_pull hs) (Fit.zero_pull hf ho hs hfit) (ha.pull hp)

/-- The only extremum used after the first movement is global maximality of D. -/
def TopD (r : Trial L) (f : Fees u) : Prop :=
  ∀ w : Trial L, w.Valid u → w.k = r.k → w.D f ≤ r.D f

theorem TopD.mid (hd : r.TopD f) (h : r.Full)
    (hp : Along r.z (move r.z v t) r.E) (hm : Along r.z (move r.z v (-t)) r.E)
    (vp : (r.act W σ v t).Valid u) (vm : (r.act W σ v (-t)).Valid u) :
    (r.act W σ v t).D f = r.D f ∧ (r.act W σ v (-t)).D f = r.D f := by
  have e := D_mid h f W σ hp hm
  have ep := hd _ vp rfl
  have em := hd _ vm rfl
  constructor <;> linarith only [e,ep,em]

theorem Best.no_slide (h : r.Best f) (hn : r.Trim) (hf : r.Full) :
    ∀ σ v, r.SlideRate σ → r.Fit 0 σ v → Parallel r.z v r.E → ∀ i ∈ r.K, σ i = 0 := by
  intro σ v hs hv hp
  have ht : Tangent u r.s r.x 0 := by
    intro i _ j _ _
    simp
  obtain ⟨t,ht0,_,⟨⟨vp,_⟩,ap⟩,⟨⟨vm,_⟩,am⟩⟩ := positive_small
    ((h.toValid.small hn ht (zero_fixed r) hs hv).and (hp.small hf.pos))
  obtain ⟨dp,dm⟩ := TopD.mid h.maxD hf ap am vp vm
  have tp := h.minT _ vp rfl dp
  have tm := h.minT _ vm rfl dm
  have te := T_mid hf 0 σ ap am
  have etp : (r.act 0 σ v t).T = r.T := by linarith only [tp,tm,te]
  have etm : (r.act 0 σ v (-t)).T = r.T := by linarith only [tp,tm,te]
  have cp := h.minA _ vp rfl dp etp
  have cm := h.minA _ vm rfl dm etm
  let C (i : ℕ) := 2 * (u.d (r.P i).a (r.P i).b * t * σ i)^2
  have cpos : ∀ i ∈ r.K, 0 ≤ C i := by intros; unfold C; positivity
  have ce := A_mid r u 0 σ v t
  have cz : ∑ i ∈ r.K, C i = 0 := by
    apply le_antisymm _ (sum_nonneg cpos)
    unfold C
    linarith only [ce,cp,cm]
  have hσ : ∀ i ∈ r.K, σ i = 0 := by
    intro i hi
    by_cases ho : (r.P i).Open
    · have e := (sum_eq_zero_iff_of_nonneg cpos).mp cz i hi
      unfold C at e
      simpa [mul_eq_zero,(u.pos ho.1).ne',ht0.ne'] using e
    exact hs i hi ho
  exact hσ

end Trial
end GP

