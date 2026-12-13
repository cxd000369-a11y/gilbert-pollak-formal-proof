import GP.Base

/-!
A tree is listed by rooting at its first vertex and then attaching fresh vertices.
The orientation of each pair records this insertion only. Paths ignore it.
The extraction theorem in `GP.MSTGraph` relates this representation to
arbitrary connected graphs on the same finite set.
-/

namespace GP
open Finset

inductive GTree {L : Type} [DecidableEq L] : Finset L → Finset (L × L) → Prop
  | single (i : L) : GTree {i} ∅
  | grow {v : Finset L} {E : Finset (L × L)} {a b : L}
      (prev : GTree v E) (ha : a ∈ v) (hb : b ∉ v) :
      GTree (insert b v) (insert (a,b) E)

namespace MST
variable {L : Type} {E F : Finset (L × L)} {a b c : L}

/-- Adjacency allows traversal in either direction. -/
def Adj (E : Finset (L × L)) (a b : L) : Prop := (a,b) ∈ E ∨ (b,a) ∈ E

theorem Adj.symm (h : Adj E a b) : Adj E b a := Or.symm h

/-- Reachability by a finite walk of unoriented edges. -/
inductive Reach (E : Finset (L × L)) : L → L → Prop
  | refl (a : L) : Reach E a a
  | prepend {a b c : L} (h : Adj E a b) (r : Reach E b c) : Reach E a c

namespace Reach
theorem step (h : Adj E a b) : Reach E a b := prepend h (refl _)

theorem trans (h₁ : Reach E a b) (h₂ : Reach E b c) : Reach E a c := by
  induction h₁ with
  | refl => exact h₂
  | prepend he _ ih => exact prepend he (ih h₂)

theorem symm (h : Reach E a b) : Reach E b a := by
  induction h with
  | refl => exact refl _
  | prepend he _ ih => exact ih.trans (step he.symm)

theorem map (h : Reach E a b) (inc : ∀ e ∈ E, Reach F e.1 e.2) : Reach F a b := by
  induction h with
  | refl => exact refl _
  | prepend he _ ih =>
    rcases he with he | he
    · exact (inc _ he).trans ih
    · exact (inc _ he).symm.trans ih

theorem mono (h : Reach E a b) (inc : E ⊆ F) : Reach F a b :=
  h.map fun _ he => step (Or.inl (inc he))

theorem closed {P : L → Prop} (h : Reach E a b) (ha : P a)
    (hs : ∀ i j, Adj E i j → P i → P j) : P b := by
  induction h with
  | refl => exact ha
  | prepend he _ ih => exact ih (hs _ _ he ha)

end Reach

def Connected (v : Finset L) (E : Finset (L × L)) : Prop :=
  ∀ i ∈ v, ∀ j ∈ v, Reach E i j

theorem connected_complete (v : Finset L) : Connected v (v ×ˢ v) :=
  fun _ hi _ hj => Reach.step (Or.inl (mem_product.mpr ⟨hi,hj⟩))

end MST

namespace GTree
open MST
variable {L : Type} [DecidableEq L] {v : Finset L} {E : Finset (L × L)} {a b : L}

theorem nonempty (t : GTree v E) : v.Nonempty := by
  cases t with
  | single => exact singleton_nonempty _
  | grow => exact insert_nonempty _ _

theorem ends (t : GTree v E) : E ⊆ v ×ˢ v := by
  induction t with
  | single => exact empty_subset _
  | @grow v E a b _ ha _ ih =>
    intro e he
    apply mem_product.mpr
    rcases mem_insert.mp he with rfl | he
    · exact ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩
    obtain ⟨hu,hv⟩ := mem_product.mp (ih he)
    exact ⟨mem_insert_of_mem hu, mem_insert_of_mem hv⟩

theorem fresh (t : GTree v E) (hb : b ∉ v) : (a,b) ∉ E :=
  fun he => hb (mem_product.mp (t.ends he)).2

theorem simple (t : GTree v E) {e : L × L} (he : e ∈ E) : e.swap ∉ E := by
  induction t with
  | single => simp at he
  | @grow v E a b t ha hb ih =>
    rcases mem_insert.mp he with rfl | he
    · intro h
      rcases mem_insert.mp h with h | h
      · have hab : b = a := congrArg Prod.fst h
        exact hb (hab.symm ▸ ha)
      · exact hb (mem_product.mp (t.ends h)).1
    · intro h
      rcases mem_insert.mp h with h | h
      · have hab : e.1 = b := congrArg Prod.snd h
        exact hb (hab ▸ (mem_product.mp (t.ends he)).1)
      · exact ih he h

theorem no_loops (t : GTree v E) : (a,a) ∉ E :=
  fun he => t.simple he he

theorem card (t : GTree v E) : E.card + 1 = v.card := by
  induction t with
  | single => simp
  | @grow v E a b t _ hb ih =>
    rw [card_insert_of_not_mem (t.fresh hb), card_insert_of_not_mem hb, ih]

theorem connected (t : GTree v E) : Connected v E := by
  induction t with
  | single =>
    intro i hi j hj
    rw [mem_singleton.mp hi, mem_singleton.mp hj]
    exact Reach.refl _
  | @grow v E a b _ ha _ ih =>
    have toVertex (i : L) (hi : i ∈ insert b v) : Reach (insert (a,b) E) a i := by
      rcases mem_insert.mp hi with rfl | hi
      · exact Reach.step (Or.inl (mem_insert_self _ _))
      · exact (ih a ha i hi).mono (subset_insert _ _)
    exact fun i hi j hj => (toVertex i hi).symm.trans (toVertex j hj)

end GTree
end GP
