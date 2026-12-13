import GP.MSTMinimum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cross-check against the standard undirected tree API

The vertex type is the subtype of actual points. The length below uses
mathlib's own finset of unoriented edges. The two directions of the
comparison identify the *entire sets of lengths*, before taking minima.
-/

noncomputable section
namespace GP.Standard
open GP135 Finset
open scoped Classical

variable {X : Finset Plane} {E : Finset (Plane × Plane)}

/-- The metric respects the quotient identifying the two orientations. -/
def weight : Sym2 ↥X → ℝ :=
  Sym2.lift ⟨fun i j : X => dist i.val j.val, fun _ _ => dist_comm _ _⟩

@[simp] theorem weight_mk (i j : X) : weight s(i,j) = dist i.val j.val := rfl

/-- Sum distances on mathlib's undirected edges, with no factor of two. -/
def length (G : SimpleGraph ↥X) : ℝ := ∑ e ∈ G.edgeFinset, weight e

/-- Forget which direction was used to record each edge. -/
def graph (t : MST.Spanning X E) : SimpleGraph ↥X where
  Adj i j := MST.Adj E i.val j.val
  symm _ _ := MST.Adj.symm
  loopless i := by
    rintro (h | h) <;> exact t.simple h h

def forget (t : MST.Spanning X E) (e : E) : Sym2 ↥X :=
  s(⟨e.val.1,(mem_product.mp (t.valid e.property)).1⟩,
    ⟨e.val.2,(mem_product.mp (t.valid e.property)).2⟩)

theorem forget_injective (t : MST.Spanning X E) : Function.Injective (forget t) := by
  intro e d h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  · have he : e.val = d.val.swap :=
      Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
    exact (t.simple d.property (he ▸ e.property)).elim

/-- The map to `Sym2` is also surjective onto the standard edge set. -/
theorem graph_edges (t : MST.Spanning X E) :
    E.attach.image (forget t) = (graph t).edgeFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,mem_image]
    constructor
    · rintro ⟨f,_,h⟩
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have he : f.val = (i.val,j.val) :=
          Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
        exact Or.inl (he ▸ f.property)
      · have he : f.val = (j.val,i.val) :=
          Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
        exact Or.inr (he ▸ f.property)
    · rintro (h | h)
      · exact ⟨⟨_,h⟩,mem_attach _ _,rfl⟩
      · exact ⟨⟨_,h⟩,mem_attach _ _,Sym2.eq_swap⟩

theorem graph_card (t : MST.Spanning X E) : (graph t).edgeFinset.card = E.card := by
  rw [← graph_edges t,card_image_of_injective _ (forget_injective t),card_attach]

theorem graph_length (t : MST.Spanning X E) :
    length (graph t) = ∑ e ∈ E, dist e.1 e.2 := by
  rw [length,← graph_edges t,sum_image (forget_injective t).injOn]
  exact sum_attach E (fun e => dist e.1 e.2)

theorem graph_reachable (t : MST.Spanning X E) {a b : Plane}
    (ha : a ∈ X) (hb : b ∈ X) (p : MST.Reach E a b) :
    (graph t).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | refl => exact SimpleGraph.Reachable.refl _
  | @prepend a c b he _ ih =>
    have hc := (he.ends t.valid).2
    have h : (graph t).Adj ⟨a,ha⟩ ⟨c,hc⟩ := he
    exact h.reachable.trans (ih hc hb)

theorem graph_isTree (hX : X.Nonempty) (t : MST.Spanning X E) : (graph t).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · obtain ⟨x,hx⟩ := hX
    letI : Nonempty ↥X := ⟨⟨x,hx⟩⟩
    exact ⟨fun i j => graph_reachable t i.property j.property (t.conn _ i.property _ j.property)⟩
  · rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,graph_card,
      t.card hX,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- The auxiliary directed set is used only to extract a rooted tree.
Its double orientation is never used for summing lengths. -/
def directions (G : SimpleGraph ↥X) : Finset (Plane × Plane) :=
  (X ×ˢ X).filter fun e => ∃ i j : X, e = (i.val,j.val) ∧ G.Adj i j

theorem directions_adj (G : SimpleGraph ↥X) (i j : X) :
    MST.Adj (directions G) i.val j.val ↔ G.Adj i j := by
  have hs (a b : X) (h : (a.val,b.val) ∈ directions G) : G.Adj a b := by
    obtain ⟨c,d,hcd,h'⟩ := (mem_filter.mp h).2
    have ha : a = c := Subtype.ext (congrArg Prod.fst hcd)
    have hb : b = d := Subtype.ext (congrArg Prod.snd hcd)
    rwa [ha,hb]
  refine ⟨fun h => h.elim (hs i j) (fun h' => (hs j i h').symm),?_⟩
  intro h
  exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨i.property,j.property⟩,i,j,rfl,h⟩)

theorem directions_connected {G : SimpleGraph ↥X} (h : G.Connected) :
    MST.Connected X (directions G) := by
  have aux (i j : X) (p : G.Walk i j) : MST.Reach (directions G) i.val j.val := by
    induction p with
    | nil => exact MST.Reach.refl _
    | cons he _ ih => exact MST.Reach.prepend ((directions_adj G _ _).mpr he) ih
  intro x hx y hy
  exact aux ⟨x,hx⟩ ⟨y,hy⟩ (h _ _).some

/-- Reverse direction. The extracted rooted tree uses only original edges.
It has the same number of undirected edges as the given standard tree,
so the recovered graph is exactly the original one. -/
theorem represent {G : SimpleGraph ↥X} (h : G.IsTree) :
    ∃ E, ∃ t : MST.Spanning X E, graph t = G := by
  obtain ⟨i⟩ := h.isConnected.nonempty
  have hX : X.Nonempty := ⟨i.val,i.property⟩
  obtain ⟨F,t,sub⟩ := MST.extract hX (filter_subset _ _) (directions_connected h.isConnected)
  refine ⟨F,t.spanning,SimpleGraph.edgeFinset_inj.mp ?_⟩
  have hle : graph t.spanning ≤ G := by
    intro a b hab
    apply (directions_adj G a b).mp
    rcases hab with hab | hab
    · exact sub _ hab
    · exact (sub _ hab).symm
  apply eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle)
  have hcard := h.card_edgeFinset
  rw [Fintype.card_coe] at hcard
  rw [graph_card]
  have ht := t.card
  omega

/-- The sets of possible tree lengths agree exactly. -/
theorem lengths_eq (hX : X.Nonempty) :
    {r : ℝ | ∃ G : SimpleGraph ↥X, G.IsTree ∧ length G = r} =
    {r : ℝ | ∃ E : Finset (Plane × Plane), MST.Spanning X E ∧
      (∑ e ∈ E, dist e.1 e.2) = r} := by
  ext r
  constructor
  · rintro ⟨G,h,rfl⟩
    obtain ⟨E,t,rfl⟩ := represent h
    exact ⟨E,t,(graph_length t).symm⟩
  · rintro ⟨E,t,rfl⟩
    exact ⟨graph t,graph_isTree hX t,graph_length t⟩

/-- `GP.M` is the minimum over mathlib's own undirected trees on X. -/
theorem M_isLeast (hX : X.Nonempty) :
    IsLeast {r : ℝ | ∃ G : SimpleGraph ↥X, G.IsTree ∧ length G = r} (GP.M X) := by
  rw [lengths_eq hX]
  exact GP.M_isLeast hX

end GP.Standard
