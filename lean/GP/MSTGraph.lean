import GP.MSTTree

/-!
Finite graph exchange. Even if the edges of a connected graph are recorded in
arbitrary orientations, rooting and keeping a subtree uses each original pair
at most once. Minimal connected graphs and connected n-1 edge graphs agree.
-/

namespace GP.MST
open Finset
variable {L : Type} [DecidableEq L] {v : Finset L} {E F : Finset (L × L)}
    {a b : L} {e : L × L}

/-- An undirected subgraph on the same universe of possible vertices. -/
def Subedges (F E : Finset (L × L)) : Prop := ∀ f ∈ F, Adj E f.1 f.2

omit [DecidableEq L] in
theorem Adj.ends (hab : Adj E a b) (h : E ⊆ v ×ˢ v) : a ∈ v ∧ b ∈ v := by
  rcases hab with hab | hab
  · exact mem_product.mp (h hab)
  · exact (mem_product.mp (h hab)).symm

theorem extract (hv : v.Nonempty) (he : E ⊆ v ×ˢ v) (hc : Connected v E) :
    ∃ F, GTree v F ∧ Subedges F E := by
  classical
  let T := v.powerset.filter (fun s => ∃ F, GTree s F ∧ Subedges F E)
  obtain ⟨a,ha⟩ := hv
  have hm : {a} ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), ∅,
      GTree.single a, ?_⟩
    intro e he
    simp at he
  obtain ⟨s,hs,hmax⟩ := exists_max_image T Finset.card ⟨_,hm⟩
  obtain ⟨hs',F,t,hsF⟩ := mem_filter.mp hs
  have hsV := mem_powerset.mp hs'
  obtain ⟨x,hx⟩ := t.nonempty
  have hvS : v ⊆ s := by
    intro y hy
    apply (hc x (hsV hx) y hy).closed (P := fun i => i ∈ s) hx
    intro i j hij hi
    by_contra hj
    have hn : insert j s ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
        ⟨(hij.ends he).2, hsV⟩), _, GTree.grow t hi hj, ?_⟩
      intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · exact hij
      exact hsF f hf
    have h := hmax _ hn
    rw [card_insert_of_not_mem hj] at h
    omega
  rw [Subset.antisymm hvS hsV]
  exact ⟨_,t,hsF⟩

/-- Choosing the orientation actually used in the larger graph gives an
injection. In particular, an undirected edge is never charged twice. -/
theorem orient (t : GTree v F) (h : Subedges F E) :
    ∃ j : L × L → L × L, Set.InjOn j (↑F : Set (L × L)) ∧ F.image j ⊆ E ∧
      ∀ f, j f = f ∨ j f = f.swap := by
  let j (f : L × L) := if f ∈ E then f else f.swap
  have hj (f : L × L) : j f = f ∨ j f = f.swap := by
    unfold j
    split
    · exact Or.inl rfl
    exact Or.inr rfl
  refine ⟨j,?_,?_,hj⟩
  · intro x hx y hy he
    change x ∈ F at hx
    change y ∈ F at hy
    rcases hj x with he₁ | he₁ <;> rcases hj y with he₂ | he₂ <;> rw [he₁,he₂] at he
    · exact he
    · exact (t.simple hy (he ▸ hx)).elim
    · exact (t.simple hx (he.symm ▸ hy)).elim
    · exact Prod.swap_injective he
  · apply image_subset_iff.mpr
    intro f hf
    unfold j
    split
    · assumption
    next he => exact (h f hf).resolve_left he

theorem connected_size (hv : v.Nonempty) (he : E ⊆ v ×ˢ v) (hc : Connected v E) :
    v.card ≤ E.card + 1 := by
  obtain ⟨F,t,h⟩ := extract hv he hc
  obtain ⟨j,hinj,hj,_⟩ := orient t h
  have hk := card_le_card hj
  rw [card_image_of_injOn hinj] at hk
  rw [← t.card]
  exact Nat.add_le_add_right hk 1

/-- Equivalently, a spanning tree is a connected graph with every edge
essential. This criterion does not specify any root or insertion order. -/
structure Spanning (v : Finset L) (E : Finset (L × L)) : Prop where
  valid : E ⊆ v ×ˢ v
  conn : Connected v E
  essential : ∀ e ∈ E, ¬ Reach (E.erase e) e.1 e.2

theorem spanning_of_card (h : E ⊆ v ×ˢ v) (hc : Connected v E)
    (hn : E.card + 1 = v.card) : Spanning v E := by
  refine ⟨h,hc,?_⟩
  intro e he he'
  have hconn : Connected v (E.erase e) := by
    intro i hi j hj
    apply (hc i hi j hj).map
    intro f hf
    by_cases hfe : f = e
    · exact hfe.symm ▸ he'
    exact Reach.step (Or.inl (mem_erase.mpr ⟨hfe,hf⟩))
  have hv : v.Nonempty := card_pos.mp (by omega)
  have hle := connected_size hv ((erase_subset e E).trans h) hconn
  have h' := card_erase_add_one he
  omega

theorem Spanning.rooted (h : Spanning v E) (hv : v.Nonempty) :
    ∃ F, GTree v F ∧ ∃ j : L × L → L × L, Set.InjOn j (↑F : Set (L × L)) ∧
      F.image j = E ∧ ∀ f, j f = f ∨ j f = f.swap := by
  obtain ⟨F,t,hF⟩ := extract hv h.valid h.conn
  obtain ⟨j,hinj,hj,hor⟩ := orient t hF
  refine ⟨F,t,j,hinj,Subset.antisymm hj ?_,hor⟩
  intro e he
  by_contra hne
  obtain ⟨ha,hb⟩ := mem_product.mp (h.valid he)
  apply h.essential _ he
  apply (t.connected _ ha _ hb).map
  intro f hf
  have hmem := mem_image_of_mem j hf
  have hne' : j f ≠ e := fun h' => hne (h' ▸ hmem)
  have h' := mem_erase.mpr ⟨hne',hj hmem⟩
  rcases hor f with hor | hor
  · exact Reach.step (Or.inl (hor ▸ h'))
  rw [hor] at h'
  exact Reach.step (Or.inr h')

theorem Spanning.card (h : Spanning v E) (hv : v.Nonempty) : E.card + 1 = v.card := by
  obtain ⟨F,t,j,hinj,rfl,_⟩ := h.rooted hv
  rw [card_image_of_injOn hinj,t.card]

theorem Spanning.simple (h : Spanning v E) (he : e ∈ E) : e.swap ∉ E := by
  intro hs
  apply h.essential _ he
  by_cases heq : e.swap = e
  · have h' : e.2 = e.1 := congrArg Prod.fst heq
    rw [h']
    exact Reach.refl _
  exact Reach.step (Or.inr (mem_erase.mpr ⟨heq,hs⟩))

end GP.MST

namespace GP
variable {L : Type} [DecidableEq L] {v : Finset L} {E : Finset (L × L)}

theorem GTree.spanning (t : GTree v E) : MST.Spanning v E :=
  MST.spanning_of_card t.ends t.connected t.card

end GP
