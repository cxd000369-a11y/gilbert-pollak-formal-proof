import GPEven.MoveFull

/-! Lemma 31. Dirichlet problem on the finite trial tree with reciprocal
rod lengths as conductances. The original two-leaf tree is included. -/
noncomputable section
namespace GP.Even.RodEnergy
open GP135 Finset

variable {L : Type} (r : Trial L)

structure Frame : Prop where
  tree : GTree r.V r.E
  full : MildFull r
  sub : r.K ⊆ r.V

def conductance (i j : ℕ) : ℝ := (dist (r.z i) (r.z j))⁻¹

theorem conductance_symm (i j : ℕ) : conductance r i j = conductance r j i := by
  rw [conductance,conductance,dist_comm]

def lap (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ neighbors r.E i, conductance r i j * (f j - f i)

def Harmonic (f : ℕ → ℝ) : Prop := ∀ i ∈ r.I, lap r f i = 0

variable {r} {f : ℕ → ℝ} {i j : ℕ}

theorem Frame.marked (h : Frame r) : r.K.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.full.two_le)

theorem Frame.pos (h : Frame r) (hj : j ∈ neighbors r.E i) :
    0 < conductance r i j :=
  inv_pos.mpr (dist_pos.mpr (h.full.pos_adj hj))

/-- At an interior minimum every adjacent vertex attains the same value. -/
theorem Frame.flat (h : Frame r) (hl : lap r f i ≤ 0)
    (hmin : ∀ k ∈ r.V, f i ≤ f k) (hj : j ∈ neighbors r.E i) : f j = f i := by
  have hp : ∀ k ∈ neighbors r.E i, 0 ≤ conductance r i k * (f k - f i) :=
    fun _ hk => mul_nonneg (h.pos hk).le (sub_nonneg.mpr (hmin _ (h.tree.neighbor_mem hk)))
  have he := (sum_eq_zero_iff_of_nonneg hp).mp (le_antisymm hl (sum_nonneg hp)) j hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (h.pos hj).ne')

theorem Frame.step (h : Frame r) (hf : Harmonic r f) (hi : i ∈ r.I)
    (hmin : ∀ k ∈ r.V, f i ≤ f k) (hj : j ∈ neighbors r.E i) : f j = f i :=
  h.flat (hf i hi).le hmin hj

theorem Frame.nonneg (h : Frame r) (hf : Harmonic r f) (hb : ∀ k ∈ r.K, 0 ≤ f k) :
    ∀ k ∈ r.V, 0 ≤ f k := by
  obtain ⟨a,ha⟩ := h.marked
  obtain ⟨i,hi,hm⟩ := r.V.exists_min_image f ⟨a,h.sub ha⟩
  suffices hn : 0 ≤ f i from fun _ hk => hn.trans (hm _ hk)
  by_contra! hn
  have hp {b c : ℕ} (had : MST.Adj r.E b c) (he : f b = f i) : f c = f i := by
    have hbk : b ∉ r.K := fun hbk => (not_lt.mpr (hb b hbk)) (he.trans_lt hn)
    have hbi : b ∈ r.I := mem_sdiff.mpr ⟨(had.ends h.tree.ends).1,hbk⟩
    exact (h.step hf hbi (fun k hk => he.trans_le (hm k hk)) (mem_neighbors.mpr had)).trans he
  have he := h.tree.connected.linked (fun k => f k = f i)
    (fun e he => ⟨hp (.inl he),hp (.inr he)⟩) i hi a (h.sub ha)
  exact (not_lt.mpr (hb a ha)) ((he.mp rfl).trans_lt hn)

theorem Frame.zero (h : Frame r) (hf : Harmonic r f) (hb : ∀ k ∈ r.K, f k = 0) :
    ∀ k ∈ r.V, f k = 0 := by
  have hneg : Harmonic r (fun k => -f k) := by
    intro i hi
    rw [← neg_zero,← hf i hi,lap,lap,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  intro k hk
  have hl := h.nonneg hf (fun _ hi => (hb _ hi).ge) k hk
  have hu := h.nonneg hneg (fun i hi => by rw [hb _ hi,neg_zero]) k hk
  exact le_antisymm (neg_nonneg.mp hu) hl

/-- Extend coordinates off the finite vertex set for the neighbor sums. -/
def extend (r : Trial L) (f : ↥r.V → ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ r.V then f ⟨i,hi⟩ else 0

@[simp] theorem extend_at (f : ↥r.V → ℝ) (i : ↥r.V) : extend r f i = f i :=
  dif_pos i.property

theorem extend_add (f g : ↥r.V → ℝ) (i : ℕ) :
    extend r (f + g) i = extend r f i + extend r g i := by
  unfold extend
  split <;> simp

theorem extend_smul (a : ℝ) (f : ↥r.V → ℝ) (i : ℕ) :
    extend r (a • f) i = a * extend r f i := by
  unfold extend
  split <;> simp

/-- Identity rows on the prescribed leaves, Laplace rows in the interior. -/
def system (r : Trial L) : (↥r.V → ℝ) →ₗ[ℝ] (↥r.V → ℝ) where
  toFun f i := if i.val ∈ r.K then f i else lap r (extend r f) i
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    split
    · rfl
    rw [lap,lap,lap,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [extend_add,extend_add]
    ring
  map_smul' a f := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply]
    split
    · rfl
    rw [lap,lap,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [extend_smul,extend_smul]
    ring

theorem system_apply (f : ↥r.V → ℝ) (i : ↥r.V) :
    system r f i = if i.val ∈ r.K then f i else lap r (extend r f) i := rfl


theorem Frame.surjective (h : Frame r) : Function.Surjective (system r) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hm : Harmonic r (extend r f) := by
    intro i hi
    obtain ⟨hi,hk⟩ := mem_sdiff.mp hi
    have he := congrFun hf ⟨i,hi⟩
    rw [system_apply,if_neg hk] at he
    exact he
  have hb : ∀ i ∈ r.K, extend r f i = 0 := by
    intro i hi
    have he := congrFun hf ⟨i,h.sub hi⟩
    rw [system_apply,if_pos hi] at he
    exact (dif_pos (h.sub hi)).trans he
  funext i
  exact (extend_at f i).symm.trans (h.zero hm hb _ i.property)

theorem Frame.solve (h : Frame r) (g : ℕ → ℝ) :
    ∃ f, Harmonic r f ∧ ∀ k ∈ r.K, f k = g k := by
  obtain ⟨f,hf⟩ := h.surjective (fun i => if i.val ∈ r.K then g i.val else 0)
  refine ⟨extend r f,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hk⟩ := mem_sdiff.mp hi
    have he := congrFun hf ⟨i,hi⟩
    rw [system_apply,if_neg hk,if_neg hk] at he
    exact he
  intro i hi
  have he := congrFun hf ⟨i,h.sub hi⟩
  rw [system_apply,if_pos hi,if_pos hi] at he
  exact (dif_pos (h.sub hi)).trans he

/-- Starting at any zero of a nonnegative harmonic function with nonpositive Laplacian,
propagate through every vertex. At a leaf the only next step is to return
along the same edge, so the argument does not require choosing simple paths. -/
theorem Frame.positive (h : Frame r) (hf : Harmonic r f)
    (hn : ∀ k ∈ r.V, 0 ≤ f k) (hp : ∃ k ∈ r.K, 0 < f k) (hi : i ∈ r.V) (hl : lap r f i ≤ 0) :
    0 < f i := by
  obtain ⟨a,ha,hpa⟩ := hp
  let Z (k : ℕ) := f k = 0 ∧ (k ∈ r.K → ∀ l ∈ neighbors r.E k, f l = 0)
  have hh {b c : ℕ} (had : MST.Adj r.E b c) (hz : Z b) : Z c := by
    have he : f c = 0 := by
      by_cases hb : b ∈ r.K
      · exact hz.2 hb c (mem_neighbors.mpr had)
      have hb' : b ∈ r.I := mem_sdiff.mpr ⟨(had.ends h.tree.ends).1,hb⟩
      exact (h.step hf hb' (fun j hj => hz.1.trans_le (hn j hj)) (mem_neighbors.mpr had)).trans hz.1
    refine ⟨he,?_⟩
    intro hc j hj
    obtain ⟨k,hk⟩ := card_eq_one.mp (h.full.leaf c hc)
    have hb : b ∈ neighbors r.E c := mem_neighbors.mpr had.symm
    rw [hk,mem_singleton] at hb hj
    exact (congrArg f (hj.trans hb.symm)).trans hz.1
  have hz := h.tree.connected.linked Z (fun e he => ⟨hh (.inl he),hh (.inr he)⟩)
    i hi a (h.sub ha)
  apply (hn _ hi).lt_of_ne
  intro he
  have hi' : Z i := ⟨he.symm,fun _ j hj =>
    (h.flat hl (fun k hk => he.symm.trans_le (hn k hk)) hj).trans he.symm⟩
  exact hpa.ne' (hz.mp hi').1

end GP.Even.RodEnergy
