import GPEven.RankLocal
import GP.InteriorBody

/-!
# One-sided variations at uncarried vertices, GP-199 §§4.5 and 4.7

Only the maximum of the primary defect is used here. The competing trial
has no region or avoidance requirement and may indeed lose tight edges.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace

variable {L : Type} {u : Ultra L} {s : Finset L} {x w : L → Plane} {r : Trial L}

/-- A positive-time condition on the squared-distance derivatives suffices. -/
theorem expansive_small (hx : Spaced u s x)
    (ht : ∀ i ∈ s, ∀ j ∈ s, dist (x i) (x j) = u.d i j → 0 ≤ ⟪x i - x j,w i - w j⟫) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Spaced u s (move x w t) := by
  suffices ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, ∀ j ∈ s, 0 < t →
      u.d i j ≤ dist (move x w t i) (move x w t j) from
    this.mono fun _ h ht i hi j hj => h i hi j hj ht
  apply (eventually_all_finset s).mpr
  intro i hi
  apply (eventually_all_finset s).mpr
  intro j hj
  rcases (hx i hi j hj).eq_or_lt with he|hl
  · apply Eventually.of_forall
    intro t ht'
    rw [← sq_le_sq₀ (u.nonneg i j) dist_nonneg,move_sq,he]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (ht _ hi _ hj he.symm)))
      (le_add_of_nonneg_right (sq_nonneg _))
  have hc := ((move_cont x w i).dist (move_cont x w j)).continuousAt (x := (0 : ℝ))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), u.d i j < dist (move x w t i) (move x w t j) :=
    continuousAt_const.eventually_lt hc (by simpa using hl)
  exact hs.mono fun _ ht _ => ht.le

theorem shorter_small {p q d : Plane} (hd : 0 < ⟪d,q-p⟫) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → dist (p + t • d) q < dist p q := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), t * ‖d‖^2 < 2 * ⟪d,q-p⟫ :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using hd)
  filter_upwards [he] with t ht ht'
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm,
    show p + t • d - q = p - q + t • d by abel,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm,← neg_sub q p,inner_neg_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [mul_lt_mul_of_pos_left ht ht']

def Uncarried (r : Trial L) (a : L) : Prop :=
  ∀ i ∈ r.sliders, (r.P i).a ≠ a ∧ (r.P i).b ≠ a

theorem Uncarried.leaf {a : L} (hu : Uncarried r a) (hn : r.Trim) (ha : a ∈ r.s) :
    ∃ i ∈ r.K, r.P i = Pin.vertex a := by
  obtain ⟨i,hi,hpin⟩ := hn.used a ha
  refine ⟨i,hi,?_⟩
  rcases hn.norm i hi with ⟨c,hc⟩|ho
  · rw [hc] at hpin
    have e : c = a := hpin.elim id id
    rw [hc,e]
  obtain ⟨ha',hb'⟩ := hu _ (Trial.mem_sliders.mpr ⟨hi,ho⟩)
  exact False.elim (hpin.elim ha' hb')

variable [Fintype L] [DecidableEq L] {v : Ultra L} {W : Finset L}

theorem Top.no_shrink (h : Top u v W r) (hn : r.Trim)
    {w : L → Plane} {z : ℕ → Plane} {t : ℝ}
    (hf : Translates r w) (hv : r.Fit w 0 z) (hx : Spaced u r.s (move r.x w t)) :
    r.T ≤ total r.E (move r.z z t) := by
  have ho : r.SameOpen (r.act w 0 z t) := by
    intro i _
    simp [Trial.act]
  have hp := acted_valid h.toValid hn hf r.zero_slide hv hx ho
  have hr : R u v W (r.act w 0 z t) = R u v W r := by simp [R,Trial.act]
  have he := h.maxD _ hp rfl rfl W h.parity
  rw [defect,defect,hr] at he
  exact (sub_le_sub_iff_left _).mp he

/-- The inward direction of the rod is in the polar of every permitted
outward velocity. The carrier endpoints are excluded from this lemma. -/
theorem Top.polar (h : Top u v W r) (hn : r.Trim) (hd : Set.InjOn r.z r.K)
    {a : L} (hu : Uncarried r a) {i j : ℕ}
    (hi : i ∈ r.K) (hei : r.P i = Pin.vertex a) (hj : neighbors r.E i = {j}) (hij : i ≠ j)
    {d : Plane} (hw : ∀ b ∈ r.s, b ≠ a → dist (r.x a) (r.x b) = u.d a b →
      ⟪d,r.x b - r.x a⟫ ≤ 0) : ⟪d,r.z j - r.z i⟫ ≤ 0 := by
  by_contra! hpos
  have hui (k : ℕ) (hk : k ∈ r.K) : (r.P k).a = a ↔ k = i := by
    constructor
    · intro he
      rcases hn.norm k hk with ⟨b,hb⟩|ho
      · rw [hb] at he
        change b = a at he
        apply hd hk hi
        rw [h.placed k hk,h.placed i hi,hb,hei,he]
      exact False.elim ((hu k (Trial.mem_sliders.mpr ⟨hk,ho⟩)).1 he)
    · intro hki
      rw [hki,hei]
      rfl
  let A : L → Plane := fun c => if c = a then d else 0
  let z : ℕ → Plane := fun b => if b = i then d else 0
  have ht : ∀ b ∈ r.s, ∀ c ∈ r.s, dist (r.x b) (r.x c) = u.d b c →
      0 ≤ ⟪r.x b - r.x c,A b - A c⟫ := by
    intro b hb c hc he
    by_cases hb' : b = a
    · subst b
      by_cases hc' : c = a
      · simp [hc']
      simp only [A,if_true,if_neg hc',sub_zero]
      rw [real_inner_comm,← neg_sub,inner_neg_right]
      exact neg_nonneg.mpr (hw c hc hc' he)
    by_cases hc' : c = a
    · subst c
      simp only [A,if_true,if_neg hb',zero_sub,inner_neg_right]
      rw [real_inner_comm]
      exact neg_nonneg.mpr (hw b hb hb' (by rw [dist_comm,u.symm]; exact he))
    simp [A,hb',hc']
  have hf : Translates r A := by
    intro k hk ho
    obtain ⟨ha',hb'⟩ := hu k (Trial.mem_sliders.mpr ⟨hk,ho⟩)
    simp [A,ha',hb']
  have hv : r.Fit A 0 z := by
    intro k hk
    simp [z,Trial.rate,A,hui k hk]
  obtain ⟨t,ht0,_,⟨vp,hp⟩,_⟩ :=
    positive_small ((expansive_small h.spaced ht).and (shorter_small hpos))
  have hs (k : ℕ) (hk : k ≠ i) : move r.z z t k = r.z k := by simp [move,z,hk]
  have hclose : dist (move r.z z t i) (move r.z z t j) < dist (r.z i) (r.z j) := by
    rw [hs _ hij.symm]
    simpa [move,z] using hp ht0
  exact (not_lt_of_ge (h.no_shrink hn hf hv (vp ht0))) (Trial.shorter_leaf hj hs hclose)

end GP.Even
