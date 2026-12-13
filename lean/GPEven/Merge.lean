import GP.Fees

/-!
# Merge nodes and prices, sections 1.1–1.3

The index of a merge is the cluster itself, not its height.  Variables are
functions on finite sets, extended by zero away from internal nodes.
-/

noncomputable section
namespace GP.Ultra
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] (u : Ultra L)

/-- Positive separation. Set to zero when fewer than two labels exist. -/
def rho : ℝ :=
  let s := u.levels.filter (0 < ·)
  if h : s.Nonempty then s.min' h else 0

/-- Least common cluster of two labels. For coinciding labels this is the leaf. -/
def joinNode (i j : L) : Finset L := u.cls (u.d i j) i

/-- All internal nodes of the merge tree. -/
def nodes : Finset (Finset L) :=
  (univ : Finset L).offDiag.image (fun p => u.joinNode p.1 p.2)

/-- Diameter. Leaves have height zero. -/
def height (C : Finset L) : ℝ :=
  (insert 0 ((C ×ˢ C).image (fun p => u.d p.1 p.2))).max' ⟨0, mem_insert_self _ _⟩

/-- Open equivalence class below a given height. -/
def below (t : ℝ) (i : L) : Finset L := univ.filter (fun j => u.d i j < t)

/-- The direct children, including singleton leaves. -/
def children (C : Finset L) : Finset (Finset L) :=
  C.image (u.below (u.height C))

/-- Total cost at node prices τ, counting one fewer than the number of children. -/
def cost (τ : Finset L → ℝ) : ℝ :=
  ∑ C ∈ u.nodes, (((u.children C).card : ℝ) - 1) * τ C

/-- The closed constraints (1.2). All strictly nested pairs of internal nodes
are tested, whether or not they are adjacent. -/
structure Feasible (τ : Finset L → ℝ) : Prop where
  off : ∀ C, C ∉ u.nodes → τ C = 0
  lower : ∀ C ∈ u.nodes, q * u.height C ≤ τ C
  fixed : ∀ C ∈ u.nodes, 3 ≤ (u.children C).card → τ C = q * u.height C
  pair : ∀ C ∈ u.nodes, ∀ D ∈ u.nodes, C ⊂ D →
    (τ C)^2 / (u.height C)^2 + (τ D)^2 / (4 * (u.height D)^2 - (u.height C)^2) ≤ 1

/-- Two labels have their own convention, independent of the price polytope. -/
def Bstar : ℝ :=
  if Fintype.card L = 2 then q * u.rho else sSup (u.cost '' {τ | u.Feasible τ})

/-- The one binary split criterion concerns children, not the number of labels in C. -/
def HasBinary : Prop := ∃ C ∈ u.nodes, (u.children C).card = 2

/-- Reference pricing. -/
def ordinaryPrice (C : Finset L) : ℝ :=
  if C ∈ u.nodes then q * u.height C else 0

end GP.Ultra
