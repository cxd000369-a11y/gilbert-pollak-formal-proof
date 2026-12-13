import GP.Reduce

/-! Finite topologies for bounded trials. Shape choices use no positions.
Terminal and support labels stay in the fixed type L. -/
noncomputable section
namespace GP
open Finset GP135

structure Scheme (L : Type) (n : ℕ) where
  nodes : ↥(range n).powerset
  rods : ↥((range n) ×ˢ (range n)).powerset
  marks : ↥(range n).powerset
  groups : Fin n → Finset L
  pins : Fin n → L × L
  supports : Finset L
  filler : L

abbrev Params (L : Type) := (L → Plane) × (ℕ → Plane) × (ℕ → ℝ)
abbrev Score := ℝ × ℝ × ℝ × ℕ

variable {L : Type} {n : ℕ}

namespace Scheme

instance [Fintype L] : Finite (Scheme L n) := by
  classical
  apply Finite.of_injective (fun d : Scheme L n =>
    (d.nodes,d.rods,d.marks,d.groups,d.pins,d.supports,d.filler))
  intro a b he
  cases a
  cases b
  simpa only [Prod.mk.injEq, Scheme.mk.injEq] using he

def left (d : Scheme L n) (i : ℕ) := if h : i < n then (d.pins ⟨i,h⟩).1 else d.filler
def right (d : Scheme L n) (i : ℕ) := if h : i < n then (d.pins ⟨i,h⟩).2 else d.filler

def make (d : Scheme L n) (y : Params L) : Trial L where
  V := d.nodes
  E := d.rods
  K := d.marks
  B i := if h : i < n then d.groups ⟨i,h⟩ else ∅
  P i := ⟨d.left i, d.right i, y.2.2 i⟩
  s := d.supports
  x := y.1
  z := y.2.1

def box (L : Type) (R : ℝ) : Set (Params L) :=
  {x | ∀ i, x i ∈ Metric.closedBall (0 : Plane) R} ×ˢ
  {z | ∀ i, z i ∈ Metric.closedBall (0 : Plane) R} ×ˢ
  {t | ∀ i, t i ∈ Set.Icc (0 : ℝ) 1}

theorem compact_box (L : Type) (R : ℝ) : IsCompact (box L R) :=
  (isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)).prod
    ((isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)).prod
      (isCompact_pi_infinite (fun _ => isCompact_Icc)))

variable (d : Scheme L n)
theorem cx (i : L) : Continuous (fun y : Params L => y.1 i) :=
  (continuous_apply i).comp continuous_fst

theorem cz (i : ℕ) : Continuous (fun y : Params L => y.2.1 i) :=
  (continuous_apply i).comp continuous_snd.fst

theorem ct (i : ℕ) : Continuous (fun y : Params L => y.2.2 i) :=
  (continuous_apply i).comp continuous_snd.snd

theorem cpt (i : ℕ) : Continuous (fun y => ((d.make y).P i).pt (d.make y).x) := by
  simp only [make,Pin.pt,AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub (ct i)).smul (cx _)).add ((ct i).smul (cx _))

theorem cT : Continuous (fun y => (d.make y).T) :=
  continuous_finset_sum d.rods.val (fun e _ => (cz e.1).dist (cz e.2))

theorem cA (u : Ultra L) : Continuous (fun y => (d.make y).A u) := by
  unfold Trial.A
  apply continuous_finset_sum
  intro i _
  simp only [make]
  exact (continuous_const.mul (ct i)).mul (continuous_const.sub (ct i))

variable [Fintype L] [DecidableEq L] {u : Ultra L}
theorem cR (f : Fees u) : Continuous (fun y => (d.make y).R f) := by
  unfold Trial.R
  apply continuous_const.add
  apply continuous_finset_sum
  intro i _
  simp only [make,Pin.cost]
  exact ((continuous_const.sub (ct i)).mul continuous_const).add
    ((ct i).mul continuous_const)

theorem cD (f : Fees u) : Continuous (fun y => (d.make y).D f) :=
  (continuous_const.mul (d.cR f)).sub d.cT

theorem closedAll {ι : Sort*} {X : Type*} [TopologicalSpace X]
    {F : ι → X → Prop} (hc : ∀ i, IsClosed {x | F i x}) :
    IsClosed {x | ∀ i, F i x} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter hc

theorem closedValid (u : Ultra L) : IsClosed {y | (d.make y).Valid u} := by
  by_cases hex : ∃ y, (d.make y).Valid u
  · obtain ⟨y₀,h⟩ := hex
    let A := {y : Params L | Spaced u d.supports y.1}
    let B := {y : Params L | ∀ i ∈ d.marks.val,
      dist (y.1 (d.left i)) (y.1 (d.right i)) = u.d (d.left i) (d.right i) ∧
      y.2.2 i ∈ Set.Icc (0 : ℝ) 1}
    let C := {y : Params L | ∀ i ∈ d.marks.val,
      y.2.1 i = ((d.make y).P i).pt (d.make y).x}
    have heq : {y | (d.make y).Valid u} = A ∩ B ∩ C := by
      ext y
      constructor
      · intro hy
        exact ⟨⟨hy.spaced,fun i hi => (hy.pin i hi).2.2⟩,hy.placed⟩
      · rintro ⟨⟨ha,hb⟩,hc⟩
        exact ⟨h.ends,h.link,h.sub,h.marked,h.groups,h.disj,h.cover,ha,
          fun i hi => ⟨(h.pin i hi).1,(h.pin i hi).2.1,hb i hi⟩,hc⟩
    rw [heq]
    have hA : IsClosed A :=
      closedAll fun i => closedAll fun _ => closedAll fun j => closedAll fun _ =>
        isClosed_le continuous_const ((cx i).dist (cx j))
    have hB : IsClosed B :=
      closedAll fun i => closedAll fun _ =>
        (isClosed_eq ((cx _).dist (cx _)) continuous_const).inter
          (isClosed_Icc.preimage (ct i))
    have hC : IsClosed C :=
      closedAll fun i => closedAll fun _ => isClosed_eq (cz i) (d.cpt i)
    exact (hA.inter hB).inter hC
  · have he : {y | (d.make y).Valid u} = ∅ := Set.not_nonempty_iff_eq_empty.mp hex
    rw [he]
    exact isClosed_empty

end Scheme
variable [Fintype L] [DecidableEq L] {u : Ultra L}

def Trial.score (r : Trial L) (f : Fees u) : Score :=
  (r.D f,r.T,r.A u,r.V.card)

def scores (f : Fees u) (k : ℕ) (R : ℝ) : Set Score :=
  ⋃ d : Scheme L (2*k), (fun y => (d.make y).score f) ''
    (Scheme.box L R ∩ {y | (d.make y).Valid u} ∩ {y | (d.make y).k = k})

theorem compact_scores (f : Fees u) (k : ℕ) (R : ℝ) : IsCompact (scores f k R) := by
  refine isCompact_iUnion fun d => IsCompact.image ?_ ?_
  · exact (((Scheme.compact_box L R).inter_right (d.closedValid u)).inter_right
      (isClosed_const (p := d.marks.val.card = k)))
  · exact (d.cD f).prodMk (d.cT.prodMk ((d.cA u).prodMk
      (continuous_const (y := d.nodes.val.card))))

theorem of_mem_scores {f : Fees u} {k : ℕ} {R : ℝ} {v : Score} (hv : v ∈ scores f k R) :
    ∃ r : Trial L, r.Valid u ∧ r.k = k ∧ r.score f = v := by
  obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hv
  obtain ⟨y,⟨⟨_,hy⟩,hk⟩,rfl⟩ := hd
  exact ⟨d.make y, hy, hk, rfl⟩

end GP

