import GPEven.SecondRecord

/-! The comparison is compact with parity, group count, all support positions,
the maximum defect and trace containment fixed. When the defect is zero only
lengths at least as large as the reference length are needed for maximization. -/

noncomputable section
namespace GP.Even.Second
open GP135 Finset

variable {L : Type} {n : ℕ} {Z : Set Plane}

theorem closed_trace (d : Scheme L n) (hc : IsClosed Z) :
    IsClosed {y : Params L | trace (d.make y) ⊆ Z} := by
  have he : {y : Params L | trace (d.make y) ⊆ Z} =
      {y | ∀ i ∈ d.nodes.val, y.2.1 i ∈ Z} ∩
      {y | ∀ e ∈ d.rods.val, ∀ t ∈ Set.Icc (0:ℝ) 1,
        AffineMap.lineMap (y.2.1 e.1) (y.2.1 e.2) t ∈ Z} := by
    ext y
    rw [Set.mem_setOf_eq,trace_sub,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_setOf_eq]
    apply and_congr Iff.rfl
    constructor
    · intro h e he t ht
      exact h e he (by rw [segment_eq_image_lineMap]; exact ⟨t,ht,rfl⟩)
    intro h e he p hp
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t,ht,rfl⟩ := hp
    exact h e he t ht
  rw [he]
  refine (Scheme.closedAll fun i => Scheme.closedAll fun _ => hc.preimage (Scheme.cz i)).inter ?_
  refine Scheme.closedAll fun e => Scheme.closedAll fun _ => Scheme.closedAll fun t =>
    Scheme.closedAll fun _ => hc.preimage ?_
  simp only [AffineMap.lineMap_apply_module]
  exact (continuous_const.smul (Scheme.cz _)).add (continuous_const.smul (Scheme.cz _))

variable [Fintype L] [DecidableEq L]

def Eligible (u v : Ultra L) (W : Finset L) (r : Trial L) (Z : Set Plane)
    (B : Finset L) (w : Trial L) : Prop :=
  w.Valid u ∧ (B.card % 2 = 0 ∧ w.k = r.k ∧ w.s = r.s) ∧ w.x = r.x ∧
    trace w ⊆ Z ∧ defect u v B w = defect u v W r ∧ (defect u v W r = 0 → r.T ≤ w.T)

theorem closed_eligible (u v : Ultra L) (W : Finset L) (r : Trial L) (hc : IsClosed Z)
    (B : Finset L) (d : Scheme L n) :
    IsClosed {y | Eligible u v W r Z B (d.make y)} := by
  unfold Eligible
  simp only [Set.setOf_and]
  refine (d.closedValid u).inter ((isClosed_const (p := B.card % 2 = 0 ∧
    d.marks.val.card = r.k ∧ d.supports = r.s)).inter ?_)
  refine (isClosed_eq (continuous_fst (X := L → Plane)) continuous_const).inter ?_
  exact (closed_trace d hc).inter ((isClosed_eq (cont_defect u v B d) continuous_const).inter
    (Scheme.closedAll fun _ => isClosed_le continuous_const d.cT))

/-- Use the usual compact lexicographic choice. Minimizing minus the length
implements the reversed order on length in the zero-defect case. -/
def score (u : Ultra L) (D : ℝ) (w : Trial L) : Score :=
  (D,if D = 0 then -w.T else w.T,w.A u,0)

omit [Fintype L] [DecidableEq L] in
theorem cont_score (u : Ultra L) (D : ℝ) (d : Scheme L n) :
    Continuous (fun y => score u D (d.make y)) := by
  unfold score
  refine continuous_const.prodMk (Continuous.prodMk ?_ ((d.cA u).prodMk continuous_const))
  by_cases hd : D = 0
  · simp only [if_pos hd]; exact d.cT.neg
  simp only [if_neg hd]; exact d.cT

def options (u v : Ultra L) (W : Finset L) (r : Trial L) (Z : Set Plane) : Set Score :=
  ⋃ B : Finset L, ⋃ d : Scheme L (2*r.k),
    (fun y => score u (defect u v W r) (d.make y)) ''
      (Scheme.box L (radius u v r.x) ∩ {y | Eligible u v W r Z B (d.make y)})

theorem compact_options (u v : Ultra L) (W : Finset L) (r : Trial L) (hc : IsClosed Z) :
    IsCompact (options u v W r Z) := by
  exact isCompact_iUnion fun B => isCompact_iUnion fun d =>
    ((Scheme.compact_box L _).inter_right (closed_eligible u v W r hc B d)).image
      (cont_score _ _ d)

theorem of_options {u v : Ultra L} {W : Finset L} {r : Trial L} {a : Score}
    (ha : a ∈ options u v W r Z) :
    ∃ B w, Eligible u v W r Z B w ∧ score u (defect u v W r) w = a := by
  obtain ⟨B,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨d,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨y,⟨_,hy⟩,he⟩ := ha
  exact ⟨B,d.make y,hy,he⟩

end GP.Even.Second
