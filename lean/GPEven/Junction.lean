import GPEven.Fan

/-! Pairwise shortening with the marks kept at their prescribed points.
It yields the actual balance, angles and degrees needed by the motions. -/

noncomputable section
namespace GP.Even
open GP135 Finset MST
open scoped RealInnerProductSpace

variable {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → Plane}

theorem Short.pair_min (h : Short K z (total E z)) (ht : GTree V E)
    (hs : K ⊆ V) (i : ℕ) (hi : i ∈ V) :
    ∀ a ∈ neighbors E i, ∀ b ∈ neighbors E i, a ≠ b → ∀ y : Plane,
      dist (z i) (z a) + dist (z i) (z b) ≤ dist (z i) y + dist y (z a) + dist y (z b) := by
  intro a ha b hb hab y
  obtain ⟨g,hg⟩ := V.exists_not_mem
  have hav := ht.neighbor_mem ha
  have hbv := ht.neighbor_mem hb
  have he := Fork.ends ht.rodEnds hi hav hbv g
  have hl := Fork.link ht.connected.linked hi a b g
  have hm := h _ _ (Function.update z g y) (hs.trans (subset_insert _ _)) he hl
    (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem (hs hj) hg) _ _)
  rw [Fork.original ht ha hb hab, Fork.new_length ht.rodEnds hi hav hbv hab hg] at hm
  exact (add_le_add_iff_right _).mp hm

theorem Short.star (h : Short K z (total E z)) (ht : GTree V E)
    (hs : K ⊆ V) (hz : Set.InjOn z V) (i : ℕ) (hi : i ∈ V)
    (hd : 3 ≤ (neighbors E i).card) :
    (neighbors E i).card = 3 ∧ (∑ j ∈ neighbors E i, arm (z i) (z j)) = 0 ∧
    ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 → ∃ j ∈ neighbors E i, l (z i) < l (z j) :=
  GP.star (fun _ hj he => ht.not_mem_neighbors i
    ((hz hi (ht.neighbor_mem hj) he).symm ▸ hj)) (h.pair_min ht hs i hi) hd

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
  {r w : Trial L} {Z : Set Plane}

theorem Top.mild (h : Top u v W r) (g : Geom u v) (t : GTree r.V r.E)
    (hz : Set.InjOn r.z r.V) (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card) : MildFull r := by
  have hp : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2 :=
    fun _ he heq => Cut.adj_ne t.spanning (.inl he) (hz (h.ends _ he).1 (h.ends _ he).2 heq)
  have hleaf (i) (hi : i ∈ r.K) : (neighbors r.E i).card = 1 := by
    have hsize := h.two_le.trans (card_le_card h.sub)
    have hpos := t.degree_pos hsize (h.sub hi)
    have hn : ¬ 2 ≤ (neighbors r.E i).card := fun hdeg =>
      h.no_branch_contact g t.spanning hd (h.sub hi) hdeg
        ⟨r.P i,h.pin i hi,(h.placed i hi).symm⟩
    omega
  have hd' (i) (hi : i ∈ r.I) : (neighbors r.E i).card = 3 :=
    (h.short.star t h.sub hz i (mem_sdiff.mp hi).1 (hd i hi)).1
  exact ⟨hp,t.card,t.trivalent_count h.sub hd' hleaf,hleaf,hd'⟩

structure Selected (u v : Ultra L) (W : Finset L) (r : Trial L) : Prop extends Top u v W r where
  tree : GTree r.V r.E
  trim : r.Trim
  inj : Set.InjOn r.z r.V
  full : MildFull r

theorem Top.select (h : Top u v W r) (g : Geom u v) :
    ∃ w, Selected u v W w ∧ w.s = r.s ∧ w.x = r.x ∧ w.k = r.k ∧
      defect u v W w = defect u v W r ∧ w.T = r.T ∧ w.A u = r.A u ∧ trace w = trace r := by
  obtain ⟨a,ha,hK,hB,hP,hs,hx,_,hT,hN,ht,hz,hd⟩ := h.clean (h.marks_inj g)
  obtain ⟨hh,htrim,hA,hD⟩ := trimmed_top ha
  have ha' : a.A u = r.A u := by rw [Trial.A,Trial.A,hK,hP]
  have hr : R u v W a = R u v W r := by rw [R,R,hK,hB,hP]
  have he : defect u v W a = defect u v W r := by rw [defect,defect,hT,hr]
  exact ⟨trimmed a,⟨hh,ht,htrim,hz,hh.mild g ht hz hd⟩,hs,hx,congrArg card hK,
    hD.trans he,hT,hA.trans ha',hN⟩

theorem Best.select (h : Best u v W r Z) (g : Geom u v) :
    ∃ w, Best u v W w Z ∧ Selected u v W w ∧ w.s = r.s ∧ w.x = r.x ∧
      defect u v W w = defect u v W r := by
  obtain ⟨w,hw,hs,hx,hk,hD,hT,hA,hN⟩ := h.toTop.select g
  refine ⟨w,⟨hw.toTop,by rw [hN]; exact h.inside,?_,?_⟩,hw,hs,hx,hD⟩
  · rw [hk,hs,hx,hD,hT]
    exact h.optT
  rw [hk,hs,hx,hD,hT,hA]
  exact h.minA

namespace Selected
theorem degree (h : Selected u v W r) (i : ℕ) (hi : i ∈ r.I) :
    3 ≤ (neighbors r.E i).card := (h.full.inner _ hi).ge

theorem proper (h : Selected u v W r) : GP.Even.proper r :=
  fun he => Cut.marks_nonempty h.tree.spanning h.degree he

theorem balance (h : Selected u v W r) : r.Balanced :=
  fun i hi => (h.short.star h.tree h.sub h.inj i (mem_sdiff.mp hi).1 (h.degree _ hi)).2.1

theorem larger (h : Selected u v W r) (i) (hi : i ∈ r.I)
    (l : Plane →ₗ[ℝ] ℝ) (hl : l ≠ 0) : ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j) :=
  (h.short.star h.tree h.sub h.inj i (mem_sdiff.mp hi).1 (h.degree _ hi)).2.2 _ hl

theorem no_inner (h : Selected u v W r) (g : Geom u v) (i) (hi : i ∈ r.I) :
    ¬ OnGraph u r.s r.x (r.z i) :=
  h.no_branch_contact g h.tree.spanning h.degree (mem_sdiff.mp hi).1
    ((by decide : 2 ≤ 3).trans (h.degree i hi))

theorem length_pos (h : Selected u v W r) : 0 < r.T := by
  have hv := h.two_le.trans (card_le_card h.sub)
  have hcnt := h.tree.card
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < r.E.card by omega)
  exact sum_pos' (fun _ _ => dist_nonneg) ⟨e,he,dist_pos.mpr (h.full.pos _ he)⟩

end Selected
end GP.Even
