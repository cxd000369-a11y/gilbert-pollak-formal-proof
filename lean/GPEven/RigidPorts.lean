import GPEven.RigidLanding

/-! # Lemma 36. A fixed leaf in either orientation

In the cyclic order determined by the sign, a ray of even parity reaches
the side through the next corner. An odd ray reaches its own vertex or
the side through the preceding corner. The next corner must therefore
be reached at its vertex, since otherwise one side is crossed twice. -/
noncomputable section
namespace GP.Even
open GP135

variable {P Q : B3} {i j k : Fin 3} {σ p E H : ℝ}

theorem TurnBounds.vertex (m : TurnBounds E H) :
    VertexAt (liftB H Q) i ↔ VertexAt Q i := by
  simp only [VertexAt,m.lift_pos]

theorem TurnBounds.edge (m : TurnBounds E H) :
    EdgeAt (liftB H Q) i j ↔ EdgeAt Q i j := by
  constructor
  · intro h
    exact ⟨h.ne,fun k => (m.lift_pos Q k).symm.trans (h.pos k)⟩
  intro h
  exact ⟨h.ne,fun k => (m.lift_pos Q k).trans (h.pos k)⟩

/-- The next and previous corner in the orientation σ. -/
def TurnOrder (σ : ℝ) (i j k : Fin 3) : Prop :=
  (σ = 1 ∧ j = i+1 ∧ k = i+2) ∨ (σ = -1 ∧ j = i+2 ∧ k = i+1)

namespace TurnOrder

theorem exists_pair (h : σ = 1 ∨ σ = -1) (i : Fin 3) : ∃ j k, TurnOrder σ i j k := by
  rcases h with h|h
  · exact ⟨_,_,Or.inl ⟨h,rfl,rfl⟩⟩
  exact ⟨_,_,Or.inr ⟨h,rfl,rfl⟩⟩

theorem rotate (h : TurnOrder σ i j k) : TurnOrder σ j k i := by
  rcases h with ⟨ht,rfl,rfl⟩|⟨ht,rfl,rfl⟩
  · exact Or.inl ⟨ht,by fin_cases i <;> rfl,by fin_cases i <;> rfl⟩
  exact Or.inr ⟨ht,by fin_cases i <;> rfl,by fin_cases i <;> rfl⟩

theorem val (h : TurnOrder σ i j k) (P : B3) : σ * skew P i = P j - P k := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [one_mul]; rfl
  rw [neg_one_mul,skew,neg_sub]

theorem ne (h : TurnOrder σ i j k) : i ≠ j := by
  rcases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> fin_cases i <;> decide

theorem all (h : TurnOrder σ i j k) (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> fin_cases i <;> fin_cases l <;> decide

theorem short (h : TurnOrder σ i j k) (he : (i = 0 → σ = 1) ∧ (i = 1 → σ = -1)) :
    j ≠ 2 := by
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> fin_cases i <;> norm_num at he ⊢ <;> decide

theorem zero_opposite (h : TurnOrder σ i j k) (hi : 0 < Q i) (hj : 0 < Q j)
    (hb : ∃ l, Q l = 0) : Q k = 0 := by
  obtain ⟨l,hl⟩ := hb
  rcases h.all l with rfl|rfl|rfl
  · exact False.elim (hi.ne' hl)
  · exact False.elim (hj.ne' hl)
  exact hl

theorem edge_right (h : TurnOrder σ i j k) (hi : 0 < Q i) (hj : 0 < Q j)
    (hb : ∃ l, Q l = 0) : EdgeAt Q i j := by
  refine ⟨h.ne,?_⟩
  intro l
  constructor
  · intro hl
    rcases h.all l with he|he|he
    · exact Or.inl he
    · exact Or.inr he
    subst l
    exact False.elim (hl.ne' (h.zero_opposite hi hj hb))
  rintro (rfl|rfl)
  · exact hi
  exact hj

end TurnOrder

theorem Sweep.even_port (h : Sweep P Q i σ p) (ht : TurnOrder σ i j k)
    (hp : 0 ≤ P i) (hq : ∀ l, 0 ≤ Q l) (hb : ∃ l, Q l = 0) (he : p = 0) :
    EdgeAt Q i j := by
  have hx := (h.even he).2
  rw [ht.val] at hx
  exact ht.edge_right (hp.trans_lt h.rise) ((hq k).trans_lt (sub_pos.mp hx)) hb

theorem Sweep.odd_port (h : Sweep P Q i σ p) (ht : TurnOrder σ i j k)
    (hp : 0 ≤ P i) (hb : ∃ l, Q l = 0) (he : p = 1) :
    VertexAt Q i ∨ EdgeAt Q i k := by
  have hx := (h.odd he).2
  rw [ht.val] at hx
  have hi := hp.trans_lt h.rise
  by_cases hk : 0 < Q k
  · exact Or.inr (ht.rotate.rotate.edge_right hk hi hb).symm
  left
  intro l
  constructor
  · intro hl
    rcases ht.all l with rfl|rfl|rfl
    · rfl
    · exact False.elim (hk (hl.trans_le (sub_nonpos.mp hx)))
    · exact False.elim (hk hl)
  rintro rfl
  exact hi


/-- Two different ports of the same fork do not use the open part
of the same side. -/
def NoTwice (T : Fin 3 → B3) : Prop :=
  ∀ i j, EdgeAt (T i) i j → EdgeAt (T j) j i → False

structure Fixed (T : Fin 3 → B3) (j : Fin 3) : Prop where
  vertex : VertexAt (T j) j
  landing : ∀ i, i ≠ j → VertexAt (T i) i ∨ EdgeAt (T i) i j

variable {T : Fin 3 → B3} {bits : B3}

theorem TurnBounds.noTwice (m : TurnBounds E H) (h : NoTwice T) :
    NoTwice (fun i => liftB H (T i)) :=
  fun i j hi hj => h i j (m.edge.mp hi) (m.edge.mp hj)

theorem TurnBounds.fixed (m : TurnBounds E H) (h : Fixed (fun i => liftB H (T i)) j) :
    Fixed T j :=
  ⟨m.vertex.mp h.vertex,fun i hi => (h.landing i hi).imp m.vertex.mp m.edge.mp⟩

theorem two_odd (hb : ∀ i, bits i = 0 ∨ bits i = 1)
    (hs : bits 0 + bits 1 + bits 2 = 2) :
    ∃ i, bits i = 0 ∧ ∀ j, j ≠ i → bits j = 1 := by
  rcases hb 0 with h₀|h₀
  · refine ⟨0,h₀,?_⟩
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · change bits 1 = 1; rcases hb 2 with h₂|h₂ <;> rcases hb 1 with h₁|h₁ <;> linarith
    · change bits 2 = 1; rcases hb 1 with h₁|h₁ <;> rcases hb 2 with h₂|h₂ <;> linarith
  rcases hb 1 with h₁|h₁
  · refine ⟨1,h₁,?_⟩
    intro j hj
    fin_cases j
    · exact h₀
    · exact False.elim (hj rfl)
    · change bits 2 = 1
      linarith
  refine ⟨2,by linarith,?_⟩
  intro j hj
  fin_cases j
  · exact h₀
  · exact h₁
  · exact False.elim (hj rfl)

theorem sweep_fork (h : ∀ i, Sweep P (T i) i σ (bits i))
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i k, 0 ≤ T i k)
    (hb : ∀ i, ∃ k, T i k = 0) (ht : NoTwice T)
    (hc : ∀ i, bits i = 0 ∨ bits i = 1)
    (hs : bits 0 + bits 1 + bits 2 = 2) :
    ∃ i j k, TurnOrder σ i j k ∧ bits i = 0 ∧ EdgeAt (T i) i j ∧ Fixed T j := by
  obtain ⟨i,he,ho⟩ := two_odd hc hs
  obtain ⟨j,k,hijk⟩ := TurnOrder.exists_pair (h i).sign i
  have hi := (h i).even_port hijk (hp i) (hq i) (hb i) he
  have hj := (h j).odd_port hijk.rotate (hp j) (hb j) (ho _ hijk.ne.symm)
  have hk := (h k).odd_port hijk.rotate.rotate (hp k) (hb k) (ho _ hijk.rotate.rotate.ne)
  refine ⟨i,j,k,hijk,he,hi,hj.resolve_right (ht _ _ hi),?_⟩
  intro l hl
  rcases hijk.all l with rfl|rfl|rfl
  · exact Or.inr hi
  · exact False.elim (hl rfl)
  exact hk

end GP.Even
