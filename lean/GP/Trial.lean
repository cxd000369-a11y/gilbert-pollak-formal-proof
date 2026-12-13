import GP.Base

noncomputable section
namespace GP
open GP135 Finset

def Linked {ι : Type} (V : Finset ι) (E : Finset (ι × ι)) : Prop :=
  ∀ c : ι → Prop, (∀ e ∈ E, c e.1 ↔ c e.2) →
    ∀ i ∈ V, ∀ j ∈ V, c i ↔ c j

def Ends {ι : Type} (V : Finset ι) (E : Finset (ι × ι)) : Prop :=
  ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V

def neighbors {ι : Type} [DecidableEq ι] (E : Finset (ι × ι)) (i : ι) : Finset ι :=
  ((E.filter (fun e => e.1 = i)).image Prod.snd) ∪
  ((E.filter (fun e => e.2 = i)).image Prod.fst)

def total {ι : Type} (E : Finset (ι × ι)) (z : ι → Plane) : ℝ :=
  ∑ e ∈ E, dist (z e.1) (z e.2)

structure Trial (L : Type) where
  V : Finset ℕ
  E : Finset (ℕ × ℕ)
  K : Finset ℕ
  B : ℕ → Finset L
  P : ℕ → Pin L
  s : Finset L
  x : L → Plane
  z : ℕ → Plane

namespace Trial

variable {L : Type} (r : Trial L)

def T : ℝ := total r.E r.z
def k : ℕ := r.K.card
def I : Finset ℕ := r.V \ r.K

variable [Fintype L] [DecidableEq L] {u : Ultra L}
def R (f : Fees u) : ℝ := f.H + ∑ i ∈ r.K, (r.P i).cost f (r.B i)
def D (f : Fees u) : ℝ := q * r.R f - r.T
def A (u : Ultra L) : ℝ := ∑ i ∈ r.K,
  (u.d (r.P i).a (r.P i).b)^2 * (r.P i).t * (1 - (r.P i).t)

structure Valid (u : Ultra L) : Prop where
  ends : Ends r.V r.E
  link : Linked r.V r.E
  sub : r.K ⊆ r.V
  marked : r.K.Nonempty
  groups : ∀ i ∈ r.K, (r.B i).Nonempty
  disj : ∀ i ∈ r.K, ∀ j ∈ r.K, i ≠ j → Disjoint (r.B i) (r.B j)
  cover : r.K.biUnion r.B = univ
  spaced : Spaced u r.s r.x
  pin : ∀ i ∈ r.K, (r.P i).Valid u r.s r.x
  placed : ∀ i ∈ r.K, r.z i = (r.P i).pt r.x

structure Best (f : Fees u) : Prop extends r.Valid u where
  bad : 0 < r.D f
  least : ∀ w : Trial L, w.Valid u → 0 < w.D f → r.k ≤ w.k
  maxD : ∀ w : Trial L, w.Valid u → w.k = r.k → w.D f ≤ r.D f
  minT : ∀ w : Trial L, w.Valid u → w.k = r.k → w.D f = r.D f → r.T ≤ w.T
  minA : ∀ w : Trial L, w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T → r.A u ≤ w.A u
  minV : ∀ w : Trial L, w.Valid u → w.k = r.k → w.D f = r.D f → w.T = r.T →
    w.A u = r.A u → r.V.card ≤ w.V.card

structure Trim : Prop where
  norm : ∀ i ∈ r.K, (∃ a, r.P i = Pin.vertex a) ∨ (r.P i).Open
  used : ∀ a ∈ r.s, ∃ i ∈ r.K, (r.P i).a = a ∨ (r.P i).b = a

structure Full : Prop where
  many : 3 ≤ r.k
  pos : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2
  edges : r.E.card + 1 = r.V.card
  count : r.I.card + 2 = r.k
  leaf : ∀ i ∈ r.K, (neighbors r.E i).card = 1
  inner : ∀ i ∈ r.I, (neighbors r.E i).card = 3

end Trial

def TightSet {L : Type} (u : Ultra L) (s : Finset L) (x : L → Plane)
    (e : Finset (L × L)) : Prop :=
  Ends s e ∧ (∀ p ∈ e, p.1 ≠ p.2 ∧ p.swap ∉ e) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (dist (x i) (x j) = u.d i j ↔ (i,j) ∈ e ∨ (j,i) ∈ e)

end GP
