import GP135.Tree

noncomputable section
namespace GP
open GP135 Finset

structure Ultra (L : Type) where
  d : L → L → ℝ
  self : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  pos : ∀ {i j}, i ≠ j → 0 < d i j
  tri : ∀ i j k, d i j ≤ max (d i k) (d k j)

variable {L : Type}

theorem Ultra.nonneg (u : Ultra L) (i j : L) : 0 ≤ u.d i j := by
  by_cases h : i = j
  · rw [h, u.self]
  exact (u.pos h).le

namespace Ultra
variable [Fintype L] [DecidableEq L]

def cls (u : Ultra L) (h : ℝ) (i : L) : Finset L :=
  univ.filter (fun j => u.d i j ≤ h)

def classes (u : Ultra L) (h : ℝ) : Finset (Finset L) := univ.image (u.cls h)

def levels (u : Ultra L) : Finset ℝ :=
  insert 0 (univ.image fun ij : L × L => u.d ij.1 ij.2)

def layer (u : Ultra L) (t : ℝ) : ℝ :=
  ((u.classes t).card : ℝ) - 1

end Ultra

structure Fees [Fintype L] [DecidableEq L] (u : Ultra L) where
  H : ℝ
  p : L → Finset L → ℝ
  rules : ∀ i, Rules H (p i)
  singleton : ∀ i, p i {i} = 0
  diff : ∀ i j B, |p i B - p j B| ≤ u.d i j
  sharp : ∀ i j k B, u.d i j < u.d j k → p i B ≠ p j B →
    |p i B - p k B| ≤ u.d i j + (u.d j k - u.d i j) / 2

def Spaced (u : Ultra L) (s : Finset L) (x : L → Plane) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, u.d i j ≤ dist (x i) (x j)

structure Pin (L : Type) where
  a : L
  b : L
  t : ℝ

namespace Pin

def Open (P : Pin L) : Prop := P.a ≠ P.b ∧ P.t ∈ Set.Ioo (0 : ℝ) 1

def Valid (P : Pin L) (u : Ultra L) (s : Finset L) (x : L → Plane) : Prop :=
  P.a ∈ s ∧ P.b ∈ s ∧ dist (x P.a) (x P.b) = u.d P.a P.b ∧ P.t ∈ Set.Icc (0 : ℝ) 1

def pt (P : Pin L) (x : L → Plane) : Plane := AffineMap.lineMap (x P.a) (x P.b) P.t

def cost [Fintype L] [DecidableEq L] {u : Ultra L} (P : Pin L) (f : Fees u) (B : Finset L) : ℝ :=
  (1 - P.t) * f.p P.a B + P.t * f.p P.b B

def vertex (i : L) : Pin L := ⟨i,i,0⟩

@[simp] theorem vertex_pt (i : L) (x : L → Plane) : (vertex i).pt x = x i := by
  simp [pt,vertex]
@[simp] theorem vertex_cost [Fintype L] [DecidableEq L] {u : Ultra L} (f : Fees u)
    (i : L) (B : Finset L) : (vertex i).cost f B = f.p i B := by simp [cost,vertex]
theorem vertex_valid {u : Ultra L} {s : Finset L} {x : L → Plane} {i : L}
    (hi : i ∈ s) : (vertex i).Valid u s x := by
  simp [Valid,vertex,hi,u.self]
end Pin

def OnGraph (u : Ultra L) (s : Finset L) (x : L → Plane) (z : Plane) : Prop :=
  ∃ P : Pin L, P.Valid u s x ∧ P.pt x = z

end GP
