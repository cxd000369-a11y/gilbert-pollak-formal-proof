import GPEven.SingleRodSplit
import GP.InteriorBody

/-! # Lemma 24 for a single rod -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {r : Trial L} {W : Finset L}

theorem Selected.single_rod (h : Selected u v W r) (hk : r.k = 2) (g : Geom u v)
    (hs : EdgeStrict u v) :
    (∃ a b c, Drawn u r.s r.x a b c ∧ r.s = {a,b,c}) ∨
      ∀ p ∈ r.body, ¬OnGraph u r.s r.x p := by
  by_cases htri : ∃ a b c, Drawn u r.s r.x a b c ∧ r.s = {a,b,c}
  · exact Or.inl htri
  right
  apply Trial.body_avoid (h.no_inner g)
  intro e he t ht
  rintro ⟨P,hp,hq⟩
  have hd := dist_pos.mpr (h.full.pos e he)
  have hz : P.pt r.x ∈ segment ℝ (r.z e.1) (r.z e.2) := by
    rw [segment_eq_image_lineMap]
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,hq.symm⟩
  have hi : r.z e.1 ≠ P.pt r.x := by
    apply Ne.symm
    apply dist_pos.mp
    rw [hq,dist_lineMap_left,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_pos ht.1 hd
  have hj : r.z e.2 ≠ P.pt r.x := by
    apply Ne.symm
    apply dist_pos.mp
    rw [hq,dist_lineMap_right,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht.2)]
    exact mul_pos (sub_pos.mpr ht.2) hd
  have ha : Adj r.E e.1 e.2 := Or.inl he
  apply good_iff.mp _ h.bad
  refine good_join_parts h.toValid g h.parity h.tree.spanning ha hp hz ?_ ?_
  · exact good_iff.mpr (fun hb => htri (Single.bad_triangle h hk g hs ha hp hz hi hj hb))
  rw [segment_symm] at hz
  exact good_iff.mpr (fun hb => htri (Single.bad_triangle h hk g hs ha.symm hp hz hj hi hb))

end GP.Even
