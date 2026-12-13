import GP135.Rules

/-!
A finite rooted tree with an arbitrary positive number of children at a fork.
Child indices retain multiplicities even when locations coincide. All edge
lengths are plane distances. There is no stored total length or downstream set.
-/
noncomputable section
namespace GP135
open Finset

inductive Tree (L : Type*) where
  | leaf (x : Plane) (A : Finset L)
  | fork (n : ℕ) (x : Plane) (child : Fin (n+1) → Tree L)

abbrev Pot (L : Type*) := Finset L → Plane → ℝ
variable {L : Type*}

namespace Tree

def point : Tree L → Plane
  | leaf x _ => x
  | fork _ x _ => x

def labels [DecidableEq L] : Tree L → Finset L
  | leaf _ A => A
  | fork _ _ c => univ.biUnion fun i => (c i).labels

/-- Recursively disjoint siblings plus nonempty leaf groups. -/
def Separated [DecidableEq L] : Tree L → Prop
  | leaf _ A => A.Nonempty
  | fork _ _ c => (∀ i, (c i).Separated) ∧
      Pairwise (fun i j => Disjoint (c i).labels (c j).labels)

def Partition [Fintype L] [DecidableEq L] (t : Tree L) : Prop :=
  t.Separated ∧ t.labels = univ

/-- Leaf occurrences of one label, counted with multiplicity. -/
def occurrences [DecidableEq L] (l : L) : Tree L → ℕ
  | leaf _ A => if l ∈ A then 1 else 0
  | fork _ _ c => ∑ i, (c i).occurrences l

theorem occurrences_labels [DecidableEq L] (t : Tree L) (hs : t.Separated) (l : L) :
    t.occurrences l = if l ∈ t.labels then 1 else 0 := by
  induction t with
  | leaf _ _ => rfl
  | fork n x c ih =>
    rw [occurrences, labels]
    by_cases h : l ∈ univ.biUnion (fun i => (c i).labels)
    · rw [if_pos h]
      obtain ⟨i, hi, hl⟩ := mem_biUnion.mp h
      rw [sum_eq_single_of_mem i hi]
      · rw [ih i (hs.1 i), if_pos hl]
      · intro j _ hji
        have hn : l ∉ (c j).labels := disjoint_left.mp (hs.2 hji.symm) hl
        rw [ih j (hs.1 j), if_neg hn]
    · rw [if_neg h]
      apply sum_eq_zero
      intro i hi
      have hn : l ∉ (c i).labels := fun hl => h (mem_biUnion.mpr ⟨i,hi,hl⟩)
      rw [ih i (hs.1 i), if_neg hn]

theorem exactly_once [Fintype L] [DecidableEq L] (t : Tree L) (hp : t.Partition) (l : L) :
    t.occurrences l = 1 := by
  rw [t.occurrences_labels hp.1, hp.2, if_pos (mem_univ l)]

def Placed (b : Tri) : Tree L → Prop
  | leaf x _ => OnSide b x
  | fork _ x c => Inside b x ∧ ∀ i, (c i).Placed b

theorem point_inside {b : Tri} {t : Tree L} (h : t.Placed b) : Inside b t.point := by
  cases t with
  | leaf _ _ => exact side_inside h
  | fork _ _ _ => exact h.1

def length : Tree L → ℝ
  | leaf _ _ => 0
  | fork _ x c => ∑ i, (dist x (c i).point + (c i).length)

def leafSum (p : Pot L) : Tree L → ℝ
  | leaf x A => p A x
  | fork _ _ c => ∑ i, (c i).leafSum p

def R (H : ℝ) (p : Pot L) (t : Tree L) : ℝ := H + t.leafSum p

/-- Each occurrence of a directed edge contributes exactly once. -/
def edgeSum (f : Plane → Tree L → ℝ) : Tree L → ℝ
  | leaf _ _ => 0
  | fork _ x c => ∑ i, (f x (c i) + (c i).edgeSum f)

variable [DecidableEq L]

def gain (p : Pot L) (x : Plane) (u : Tree L) : ℝ :=
  p u.labels u.point - p u.labels x

def delta (p : Pot L) (x : Plane) (u : Tree L) : ℝ :=
  dist x u.point / q - gain p x u

/-- Gap at one fork. The root is treated exactly like the other forks. -/
def Delta (p : Pot L) {n : ℕ} (x : Plane) (c : Fin (n+1) → Tree L) : ℝ :=
  p (univ.biUnion fun i => (c i).labels) x - ∑ i, p (c i).labels x

def nodeSum (p : Pot L) : Tree L → ℝ
  | leaf _ _ => 0
  | fork _ x c => Delta p x c + ∑ i, (c i).nodeSum p

/-- First telescoping identity. No geometric or sign assumption. -/
theorem edge_balance (p : Pot L) (t : Tree L) :
    t.length / q - t.edgeSum (gain p) = t.edgeSum (delta p) := by
  induction t with
  | leaf x A => simp [length, edgeSum]
  | fork n x c ih =>
    have h := sum_congr (s₁ := (univ : Finset (Fin (n+1)))) rfl (fun i _ => ih i)
    simp only [length, edgeSum, delta, sum_add_distrib, sum_sub_distrib,
      add_div, ← Finset.sum_div] at h ⊢
    linarith only [h]

/-- Second telescoping identity, before using the full-set potential. -/
theorem node_balance (p : Pot L) (t : Tree L) :
    t.edgeSum (gain p) - (t.leafSum p - p t.labels t.point) = t.nodeSum p := by
  induction t with
  | leaf x A => simp [edgeSum, leafSum, labels, point, nodeSum]
  | fork n x c ih =>
    have h := sum_congr (s₁ := (univ : Finset (Fin (n+1)))) rfl (fun i _ => ih i)
    simp only [edgeSum, gain, leafSum, labels, point, nodeSum, Delta,
      sum_add_distrib, sum_sub_distrib] at h ⊢
    linarith only [h]

/-- The single-edge estimate uses only the boundary chord hypothesis. -/
theorem delta_nonneg {b : Tri} {a : DataAtVertices L}
    (hc : ∀ A, BoundaryChord b (a A)) (x : Plane) (u : Tree L) :
    0 ≤ delta (potential b a) x u := by
  apply sub_nonneg.mpr
  apply (le_div_iff₀ q_pos).mpr
  rw [mul_comm, dist_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) q_pos.le).trans
    (interior_chord (hc u.labels) u.point x)

theorem edgeSum_nonneg {b : Tri} {a : DataAtVertices L}
    (hc : ∀ A, BoundaryChord b (a A)) (t : Tree L) :
    0 ≤ t.edgeSum (delta (potential b a)) := by
  induction t with
  | leaf x A => exact le_rfl
  | fork n x c ih =>
    rw [edgeSum]
    exact sum_nonneg fun i _ => add_nonneg (delta_nonneg hc _ _) (ih i)

variable [Fintype L]

theorem Delta_nonneg {b : Tri} {a : DataAtVertices L} {H : ℝ}
    (hv : ∀ i, Rules H (fun A => a A i))
    {n : ℕ} {x : Plane} (hx : Inside b x) (c : Fin (n+1) → Tree L)
    (hd : Pairwise (fun i j => Disjoint (c i).labels (c j).labels)) :
    0 ≤ Delta (potential b a) x c :=
  sub_nonneg.mpr (extend_biUnion hv hx (fun i => (c i).labels) hd)

theorem nodeSum_nonneg {b : Tri} {a : DataAtVertices L} {H : ℝ}
    (hv : ∀ i, Rules H (fun A => a A i)) (t : Tree L) (hs : t.Separated)
    (hx : t.Placed b) : 0 ≤ t.nodeSum (potential b a) := by
  induction t with
  | leaf x A => exact le_rfl
  | fork n x c ih =>
    rw [nodeSum]
    exact add_nonneg (Delta_nonneg hv hx.1 c hs.2)
      (sum_nonneg fun i _ => ih i (hs.1 i) (hx.2 i))

/-- Main §5 identity. The hypotheses mention no interior estimate or tree total. -/
theorem section5 {b : Tri} {a : DataAtVertices L} {H : ℝ}
    (hv : ∀ i, Rules H (fun A => a A i)) (hc : ∀ A, BoundaryChord b (a A))
    (t : Tree L) (hp : t.Partition) (hx : t.Placed b) :
    let p := potential b a
    t.length / q - t.R H p = t.edgeSum (delta p) + t.nodeSum p ∧
    0 ≤ t.edgeSum (delta p) ∧ 0 ≤ t.nodeSum p ∧
    0 ≤ t.length / q - t.R H p := by
  let p := potential b a
  have hfull : p t.labels t.point = -H := by
    rw [hp.2]
    exact (extend_rules hv (point_inside hx)).full
  have e := edge_balance p t
  have v := node_balance p t
  have hid : t.length / q - t.R H p = t.edgeSum (delta p) + t.nodeSum p := by
    unfold R
    linarith only [e, v, hfull]
  have he := edgeSum_nonneg hc t
  have hn := nodeSum_nonneg hv t hp.1 hx
  exact ⟨hid, he, hn, by rw [hid]; exact add_nonneg he hn⟩

theorem contact_bound {b : Tri} {a : DataAtVertices L} {H : ℝ}
    (hv : ∀ i, Rules H (fun A => a A i)) (hc : ∀ A, BoundaryChord b (a A))
    (t : Tree L) (hp : t.Partition) (hx : t.Placed b) :
    q * (H + t.leafSum (potential b a)) ≤ t.length := by
  rw [mul_comm]
  exact (le_div_iff₀ q_pos).mp (sub_nonneg.mp (section5 hv hc t hp hx).2.2.2)

omit [DecidableEq L] [Fintype L] in
/-- Equality of the leaf total with *any* public graph potential agreeing on
the three sides. No condition on this potential away from the sides. -/
theorem leaf_interpolation {b : Tri} {a : DataAtVertices L} (g : Pot L)
    (hg : ∀ A i j, i ≠ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g A (edge b i j t) = interp (a A) i j t)
    (t : Tree L) (hx : t.Placed b) : t.leafSum g = t.leafSum (potential b a) := by
  induction t with
  | leaf x A =>
    change OnSide b x at hx
    obtain ⟨i,j,hij,u,hu,rfl⟩ := hx
    rw [leafSum, leafSum, potential, extend_edge, hg A i j hij u hu]
  | fork n x c ih =>
    rw [leafSum, leafSum]
    exact sum_congr rfl (fun i _ => ih i (hx.2 i))

/-- Paper-facing version with original boundary cost g and the signed middle sum. -/
theorem section5_boundary {b : Tri} {a : DataAtVertices L} {H : ℝ}
    (hv : ∀ i, Rules H (fun A => a A i)) (hc : ∀ A, BoundaryChord b (a A))
    (g : Pot L) (hg : ∀ A i j, i ≠ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g A (edge b i j t) = interp (a A) i j t)
    (t : Tree L) (hp : t.Partition) (hx : t.Placed b) :
    let p := potential b a
    t.length / q - t.R H g = t.edgeSum (delta p) + t.nodeSum p ∧
    0 ≤ t.edgeSum (delta p) + t.nodeSum p ∧
    t.R H g ≤ t.edgeSum (gain p) ∧ t.edgeSum (gain p) ≤ t.length / q ∧
    q * t.R H g ≤ t.length := by
  let p := potential b a
  have hr : t.R H g = t.R H p := congrArg (H + ·) (leaf_interpolation g hg t hx)
  have h := section5 hv hc t hp hx
  have he : t.edgeSum (gain p) ≤ t.length / q :=
    sub_nonneg.mp (by rw [edge_balance]; exact h.2.1)
  have hn : t.R H p ≤ t.edgeSum (gain p) := by
    have hn' : 0 ≤ t.edgeSum (gain p) - (t.leafSum p - p t.labels t.point) := by
      rw [node_balance]
      exact h.2.2.1
    have hf : p t.labels t.point = -H := by
      rw [hp.2]
      exact (extend_rules hv (point_inside hx)).full
    unfold R
    linarith only [hn', hf]
  dsimp only
  rw [hr]
  exact ⟨h.1, add_nonneg h.2.1 h.2.2.1, hn, he, contact_bound hv hc t hp hx⟩

end Tree
end GP135
