import GP.Trial
import GP.MSTGraph

/-! Finite unoriented rods, connectivity, and length comparison. -/
noncomputable section
namespace GP
open GP135 MST Finset
variable {ι : Type} {V : Finset ι} {E F : Finset (ι × ι)} {i j : ι}

theorem Linked.connected (h : Linked V E) : MST.Connected V E := by
  intro i hi j hj
  exact (h (Reach E i) (fun e he =>
    ⟨fun h₁ => h₁.trans (.step (.inl he)),fun h₁ => h₁.trans (.step (.inr he))⟩)
      i hi j hj).mp (.refl i)

theorem MST.Connected.linked (h : MST.Connected V E) : Linked V E := by
  intro c hc i hi j hj
  have hh (a b) (hab : Adj E a b) : c a → c b := by
    rcases hab with hab|hab
    · exact (hc _ hab).mp
    · exact (hc _ hab).mpr
  exact ⟨fun h' => (h i hi j hj).closed h' hh, fun h' => (h j hj i hi).closed h' hh⟩

theorem total_nonneg (E : Finset (ι × ι)) (z : ι → Plane) : 0 ≤ total E z :=
  sum_nonneg fun _ _ => dist_nonneg

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem Ends.subset (h : Ends V E) : E ⊆ V ×ˢ V :=
  fun _ he => mem_product.mpr (h _ he)

theorem GTree.rodEnds (h : GTree V E) : Ends V E :=
  fun _ he => mem_product.mp (h.ends he)

theorem mem_neighbors : j ∈ neighbors E i ↔ MST.Adj E i j := by
  simp only [neighbors, mem_union, mem_image, mem_filter, MST.Adj]
  constructor
  · rintro (⟨⟨a,b⟩,⟨he,rfl⟩,rfl⟩ | ⟨⟨a,b⟩,⟨he,rfl⟩,rfl⟩)
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h|h)
    · exact Or.inl ⟨_,⟨h,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨h,rfl⟩,rfl⟩

theorem GTree.neighbor_mem (h : GTree V E) (hj : j ∈ neighbors E i) : j ∈ V :=
  ((mem_neighbors.mp hj).ends h.ends).2

theorem GTree.not_mem_neighbors (h : GTree V E) (i : ι) : i ∉ neighbors E i :=
  fun hi => (mem_neighbors.mp hi).elim h.no_loops h.no_loops

theorem GTree.degree_pos (h : GTree V E) (hV : 2 ≤ V.card) (hi : i ∈ V) :
    0 < (neighbors E i).card := by
  obtain ⟨j,hj,hne⟩ := exists_mem_ne (show 1 < V.card from hV) i
  have hn : Reach E i j := h.connected i hi j hj
  suffices ∀ k, Reach E i k → k ≠ i → (neighbors E i).Nonempty from
    card_pos.mpr (this j hn hne)
  intro k hk hki
  cases hk with
  | refl => contradiction
  | prepend h' _ => exact ⟨_, mem_neighbors.mpr h'⟩

theorem GTree.degree_sum (h : GTree V E) :
    ∑ i ∈ V, (neighbors E i).card = 2 * E.card := by
  induction h with
  | single => simp [neighbors]
  | @grow V E a b h ha hb ih =>
    have hba : a ≠ b := ne_of_mem_of_not_mem ha hb
    have hbn (i) : b ∉ neighbors E i := fun hh => hb (h.neighbor_mem hh)
    have hbh : neighbors (insert (a,b) E) b = {a} := by
      ext j
      have hx : ¬ Adj E b j := fun hj => hb (hj.ends h.ends).1
      rw [mem_neighbors]
      simp [Adj, hba, hba.symm] at hx ⊢
      tauto
    have hah : neighbors (insert (a,b) E) a = insert b (neighbors E a) := by
      ext j
      rw [mem_neighbors, mem_insert, mem_neighbors]
      simp [Adj,hba,hba.symm,or_assoc]
    have hout (i) (hi : i ∈ V.erase a) :
        neighbors (insert (a,b) E) i = neighbors E i := by
      obtain ⟨hia,hi⟩ := mem_erase.mp hi
      have hib := ne_of_mem_of_not_mem hi hb
      ext j
      simp [mem_neighbors,Adj,hia, hib]
    rw [sum_insert hb, hbh, card_singleton, ← add_sum_erase _ _ ha, hah,
      card_insert_of_not_mem (hbn a), card_insert_of_not_mem (h.fresh hb)]
    rw [sum_congr (s₂ := V.erase a) (g := fun i => (neighbors E i).card)
      rfl (fun i hi => congrArg Finset.card (hout i hi))]
    rw [← add_sum_erase _ _ ha] at ih
    omega

theorem GTree.dist_le_total (h : GTree V E) (z : ι → Plane) :
    ∀ i ∈ V, ∀ j ∈ V, dist (z i) (z j) ≤ total E z := by
  induction h with
  | single =>
    intro i hi j hj
    simp [mem_singleton.mp hi,mem_singleton.mp hj,total]
  | @grow V E a b h ha hb ih =>
    intro i hi j hj
    rw [total, sum_insert (h.fresh hb)]
    change dist (z i) (z j) ≤ dist (z a) (z b) + total E z
    rcases mem_insert.mp hi with h₁|h₁ <;> rcases mem_insert.mp hj with h₂|h₂
    · rw [h₁,h₂,dist_self]
      exact add_nonneg dist_nonneg (total_nonneg _ _)
    · rw [h₁,dist_comm (z a) (z b)]
      exact (dist_triangle _ _ _).trans (add_le_add le_rfl (ih a ha j h₂))
    · rw [h₂,dist_comm (z a) (z b), dist_comm (z i) (z b)]
      exact (dist_triangle _ _ _).trans (add_le_add le_rfl (ih a ha i h₁))
    · exact (ih i h₁ j h₂).trans (le_add_of_nonneg_left dist_nonneg)


theorem GTree.total_le (h : GTree V F) (hf : Subedges F E) (z : ι → Plane) :
    total F z ≤ total E z := by
  obtain ⟨φ,hφ,hsub,hor⟩ := orient h hf
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dist_nonneg))
  rw [sum_image hφ]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro e _
  rcases hor e with he|he
  · rw [he]
  · rw [he]
    exact dist_comm _ _

theorem Linked.dist_le_total (hc : Linked V E) (he : Ends V E) (z : ι → Plane)
    {i j : ι} (hi : i ∈ V) (hj : j ∈ V) : dist (z i) (z j) ≤ total E z := by
  obtain ⟨F,t,h⟩ := MST.extract ⟨i,hi⟩ he.subset hc.connected
  exact (t.dist_le_total z i hi j hj).trans (t.total_le h z)
end GP

