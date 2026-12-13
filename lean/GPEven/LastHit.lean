import GPEven.LastHitLeaf
import GP.InteriorBody

/-!
# Lemma 24 with at least three marks

The representative is constructed by a finite induction over the marked
vertices. At each stage the original label universe, support coordinates
and defect are retained. The only changed tree position is the chosen
leaf. No optimality of a secondary extremum is required.
-/
noncomputable section
namespace GP.Even.Selected
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
    {r : Trial L}

theorem clear_marks (h : Selected u v W r) (hk : 3 ≤ r.k) (g : Geom u v)
    (S : Finset ℕ) (hs : S ⊆ r.K) :
    ∃ w : Trial L, Selected u v W w ∧ w.s = r.s ∧ w.x = r.x ∧ w.K = r.K ∧
      defect u v W w = defect u v W r ∧ ∀ i ∈ S, clear u w i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨r,h,rfl,rfl,rfl,rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨him,hS⟩ := insert_subset_iff.mp hs
    obtain ⟨w,hw,hs',hx,hm,hd,hc⟩ := ih hS
    have hk' : 3 ≤ w.k := by rw [Trial.k,hm]; exact hk
    obtain ⟨z,hz,hs'',hx',hm',hd',hi',hrest⟩ := hw.clear_leaf hk' g (hm.symm ▸ him)
    refine ⟨z,hz,hs''.trans hs',hx'.trans hx,hm'.trans hm,hd'.trans hd,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hi'
    exact hrest a (hm.symm ▸ hS ha) (ne_of_mem_of_not_mem ha hi) (hc _ ha)

theorem avoid_of_clear (h : Selected u v W r) (g : Geom u v)
    (hc : ∀ i ∈ r.K, clear u r i) : ∀ p ∈ r.body, ¬OnGraph u r.s r.x p := by
  apply Trial.body_avoid (h.no_inner g)
  intro e he t ht
  have ha : Adj r.E e.1 e.2 := Or.inl he
  by_cases hi : e.1 ∈ r.K
  · exact hc _ hi _ ha _ ht
  by_cases hj : e.2 ∈ r.K
  · have h' := hc _ hj _ ha.symm (1-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    rwa [AffineMap.lineMap_apply_one_sub] at h'
  apply h.inner_rod g h.tree.spanning h.degree ha (mem_sdiff.mpr ⟨(h.ends _ he).1,hi⟩)
    (mem_sdiff.mpr ⟨(h.ends _ he).2,hj⟩)
  rw [segment_eq_image_lineMap]
  exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩

theorem last_hits (h : Selected u v W r) (hk : 3 ≤ r.k) (g : Geom u v) :
    ∃ w : Trial L, Selected u v W w ∧ w.s = r.s ∧ w.x = r.x ∧ w.k = r.k ∧
      defect u v W w = defect u v W r ∧
      ∀ p ∈ w.body, ¬OnGraph u w.s w.x p := by
  obtain ⟨w,hw,hs,hx,hm,hd,hc⟩ := h.clear_marks hk g r.K (Subset.refl _)
  exact ⟨w,hw,hs,hx,congrArg card hm,hd,hw.avoid_of_clear g (by rwa [hm])⟩

end GP.Even.Selected
