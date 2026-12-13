import GPEven.PathWitness
import GPEven.PassageA
import GPEven.MergeNodes

/-! # Distinct geometric optima. Upper bounds in Lemma 39

A middle transposition is impossible in the two-plus-two case because the
two prescribed distances from the initial vertex must be nondecreasing.
The singleton and uniform exceptions are characterized intrinsically. -/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

variable {L : Type} [Fintype L] {u : Ultra L} {x : L → Plane}
  {N j : ℕ} {r t : ℝ} {p q s : ℕ → L} {D E F : Set Plane}

/-- Convert the bounded enumeration into a genuine equivalence of types. -/
def Ordering.equiv (h : Ordering N p) (hn : Fintype.card L = N+1) :
    Fin (Fintype.card L) ≃ L :=
  Equiv.ofBijective (fun i => p i.val) (by
    constructor
    · intro i k he
      exact Fin.ext (h.inj (by have := i.isLt; omega) (by have := k.isLt; omega) he)
    intro l
    obtain ⟨i,hi,he⟩ := h.onto l
    exact ⟨⟨i,by omega⟩,he⟩)

theorem PathWitness.extremal (h : PathWitness u x u.rho N D p)
    (hn : Fintype.card L = N+1) : extremalData u x := by
  obtain ⟨j,t,hm⟩ := h.model
  refine ⟨h.toOrdering.equiv hn,j,t,by have := hm.cut; omega,hm.step,?_,?_⟩
  · intro i k
    exact hm.placed i.val (by have := i.isLt; omega) k.val (by have := k.isLt; omega)
  intro i k
  exact hm.prescribed i.val (by have := i.isLt; omega) k.val (by have := k.isLt; omega)

omit [Fintype L] in
theorem CutModel.first_le_second (h : CutModel u x r 3 p j t) (hr : 0 < r) :
    u.d (p 0) (p 1) ≤ u.d (p 0) (p 2) := by
  rw [h.prescribed _ (by decide) _ (by decide),h.prescribed _ (by decide) _ (by decide)]
  apply mul_le_mul_of_nonneg_left _ hr.le
  simp only [Zig.sep]
  split_ifs <;> first | exact le_rfl | exact Zig.one_le_gap h.step | omega

omit [Fintype L] in
theorem CutModel.two_two (h : CutModel u x r 3 p 1 t) (hr : 0 < r) (ht : 0 < t) :
    u.d (p 0) (p 1) < u.d (p 0) (p 2) := by
  rw [h.prescribed _ (by decide) _ (by decide),h.prescribed _ (by decide) _ (by decide)]
  apply mul_lt_mul_of_pos_left _ hr
  simpa [Zig.sep] using Zig.one_lt_gap ht

theorem CutModel.exceptional_iff (h : CutModel u x u.rho 3 p j t)
    (hp : Ordering 3 p) (hc : Fintype.card L = 4) (hr : 0 < u.rho) :
    exceptionalFour u ↔ t = 0 ∨ j = 0 ∨ j = 2 := by
  constructor
  · intro hx
    by_contra! hh
    have ht := lt_of_le_of_ne h.step hh.1.symm
    have hj : j = 1 := by have := h.cut; omega
    subst j
    rcases hx.2 with hall|⟨a,ha⟩
    · have hne : p 0 ≠ p 1 := fun e => by have := hp.inj (by decide) (by decide) e; omega
      have hne' : p 0 ≠ p 2 := fun e => by have := hp.inj (by decide) (by decide) e; omega
      exact (h.two_two hr ht).ne ((hall _ _ hne).trans (hall _ _ hne').symm)
    obtain ⟨i,hi,rfl⟩ := hp.onto a
    have close : ∃ k ≤ 3, k ≠ i ∧ Zig.sep 1 t i k = 1 := by
      interval_cases i
      · exact ⟨1,by decide,by decide,by norm_num [Zig.sep]⟩
      · exact ⟨0,by decide,by decide,by norm_num [Zig.sep]⟩
      · exact ⟨3,by decide,by decide,by norm_num [Zig.sep]⟩
      · exact ⟨2,by decide,by decide,by norm_num [Zig.sep]⟩
    obtain ⟨k,hk,hki,he⟩ := close
    have hlt := ha (p k) (fun e => hki (hp.inj hk hi e.symm))
    rw [h.prescribed _ hi _ hk,he,mul_one] at hlt
    exact lt_irrefl _ hlt
  intro he
  refine ⟨hc,?_⟩
  rcases h.step.eq_or_lt with ht|ht
  · left
    intro a b hab
    obtain ⟨i,hi,rfl⟩ := hp.onto a
    obtain ⟨k,hk,rfl⟩ := hp.onto b
    rw [h.prescribed i hi k hk]
    have hne : i ≠ k := mt (congrArg p) hab
    simp [Zig.sep,hne,← ht]
  right
  have hj := he.resolve_left ht.ne'
  obtain ⟨i,hi,hsep⟩ : ∃ i ≤ 3, ∀ k ≤ 3, i ≠ k → Zig.sep j t i k = Zig.gap t := by
    rcases hj with rfl|rfl
    · refine ⟨0,by decide,?_⟩
      intro k _ hn
      rw [Zig.sep,if_neg hn,if_neg (by omega)]
    refine ⟨3,by decide,?_⟩
    intro k hk hn
    rw [Zig.sep,if_neg hn,if_neg (by omega)]
  refine ⟨p i,?_⟩
  intro a hn
  obtain ⟨k,hk,rfl⟩ := hp.onto a
  rw [h.prescribed _ hi _ hk,hsep k hk (mt (congrArg p) hn)]
  exact lt_mul_of_one_lt_right hr (Zig.one_lt_gap ht)


namespace PathWitness

theorem at_most_two (h : PathWitness u x r N D p) (g : PathWitness u x r N E q)
    (k : PathWitness u x r N F s) (hN : 3 ≤ N) (he : _root_.Even (N+1))
    (hr : 0 < r) : D = E ∨ D = F ∨ E = F := by
  obtain ⟨q',g',hq⟩ := h.orient g hN hr
  obtain ⟨s',k',hs⟩ := h.orient k hN hr
  rcases (h.square hr).oriented (g'.square hr) hN hq with eq|⟨_,h1,_⟩
  · exact Or.inl (h.fixed g' hN he hr eq)
  right
  rcases (h.square hr).oriented (k'.square hr) hN hs with eq|⟨_,h2,_⟩
  · exact Or.inl (h.fixed k' hN he hr eq)
  exact Or.inr (g'.fixed k' hN he hr
    ((g'.square hr).forced (k'.square hr) (hs.trans hq.symm) (h2.trans h1.symm)))

theorem unique (h : PathWitness u x u.rho N D p) (g : PathWitness u x u.rho N E q)
    (hN : 3 ≤ N) (he : _root_.Even (N+1)) (hr : 0 < u.rho)
    (hc : Fintype.card L = N+1) (hne : ¬ exceptionalFour u) : D = E := by
  obtain ⟨q',g',hq⟩ := h.orient g hN hr
  rcases (h.square hr).oriented (g'.square hr) hN hq with eq|⟨rfl,h1,h2,_⟩
  · exact h.fixed g' hN he hr eq
  obtain ⟨j,t,hm⟩ := h.model
  obtain ⟨_,_,hw⟩ := g'.model
  have hes := mt (hm.exceptional_iff h.toOrdering hc hr).mpr hne
  push_neg at hes
  have hj : j = 1 := by have := hm.cut; omega
  subst j
  have hle := hw.first_le_second hr
  rw [hq,h1,h2] at hle
  exact False.elim (not_le_of_gt (hm.two_two hr (lt_of_le_of_ne hm.step hes.1.symm)) hle)

end PathWitness

theorem extremal_of_witness (hn : 4 ≤ Fintype.card L)
    (ho : (optima (univ.image x)).Nonempty)
    (hw : ∀ D ∈ optima (univ.image x), ∃ p, PathWitness u x u.rho (Fintype.card L - 1) D p) :
    extremalData u x := by
  obtain ⟨D,hD⟩ := ho
  obtain ⟨p,h⟩ := hw D hD
  exact h.extremal (by omega)

end GP.Even
