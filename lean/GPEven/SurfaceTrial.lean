import GPEven.Surface
import GPEven.SurfaceTree
import GP.Reduce

/-!
# A trial contained in one drawn face

The connected case is reduced to an actual spanning tree on the same
vertices. In the equality case every such reduction has the same length.
-/

noncomputable section
namespace GP.Even.Drawn
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
variable {W : Finset L} {A B C : L} {r : Trial L}

abbrev table (h : Drawn u r.s r.x A B C) (hr : r.Valid u) (v : Ultra L) (W : Finset L)
    (i : ℕ) : Finset L → ℝ := h.value hr.spaced v W (r.z i)

variable (h : Drawn u r.s r.x A B C) (g : Geom u v) (hw : W.card % 2 = 0)
variable (hf : FaceLocalAll u v W A B C) (hr : r.Valid u)
variable (hi : ∀ i ∈ r.V, r.z i ∈ triangle (r.x A) (r.x B) (r.x C))

include g hi in
theorem trial_R (W : Finset L) :
    R u v W r = bound v + ∑ i ∈ r.K, h.table hr v W i (r.B i) := by
  unfold R
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i hk
  exact (h.value_pin hr.spaced g W (hi i (hr.sub hk)) (hr.pin i hk)
    (hr.placed i hk).symm (r.B i)).symm

include h g hw hf hr hi

theorem tree_bound (ht : GTree r.V r.E) :
    R u v W r ≤ r.T ∧ (R u v W r = r.T → FaceSum.Tight r (h.table hr v W) (bound v)) := by
  rw [h.trial_R g hr hi W]
  exact FaceSum.total_bound hr ht (fun i hv => h.value_rules hr.spaced g hw (hi i hv))
    (fun i hv j hv' => h.value_le hr.spaced hf (hi i hv) (hi j hv'))

theorem trial_eq (ht : GTree r.V r.E) (he : R u v W r = r.T) :
    FaceSum.Tight r (h.table hr v W) (bound v) :=
  (h.tree_bound g hw hf hr hi ht).2 he

theorem trial_le : R u v W r ≤ r.T := by
  obtain ⟨E,ht,hs⟩ := extract (hr.marked.mono hr.sub) hr.ends.subset hr.link.connected
  let w := {r with E := E}
  have hw' : w.Valid u := hr.regraph hr.sub ht.rodEnds ht.connected.linked
  exact (h.tree_bound (r:=w) g hw hf hw' hi ht).1.trans (ht.total_le hs r.z)

theorem trial_chord (ht : GTree r.V r.E) (he : R u v W r = r.T)
    {i j : ℕ} (ha : Adj r.E i j) (hp : 0 < dist (r.z i) (r.z j)) :
    SatChord u v W A B C (weights (h.frame hr.spaced) (r.z i))
      (weights (h.frame hr.spaced) (r.z j)) (remote r i j) := by
  have he' := h.trial_eq g hw hf hr hi ht he
  have hm := h.size hr.spaced (r.z i) (r.z j)
  exact ⟨h.bary hr.spaced (hi _ (ha.ends ht.ends).1),h.bary hr.spaced (hi _ (ha.ends ht.ends).2),
    hp.trans_eq hm.symm,(he'.rod ha).trans hm.symm⟩

theorem exists_tight_tree (he : R u v W r = r.T) :
    ∃ E, GTree r.V E ∧ Subedges E r.E ∧ total E r.z = r.T ∧
      FaceSum.Tight {r with E := E} (h.table hr v W) (bound v) := by
  obtain ⟨E,ht,hs⟩ := extract (hr.marked.mono hr.sub) hr.ends.subset hr.link.connected
  let w := {r with E := E}
  have hw' : w.Valid u := hr.regraph hr.sub ht.rodEnds ht.connected.linked
  have ht' := h.tree_bound (r:=w) g hw hf hw' hi ht
  have hle : R u v W r ≤ total E r.z := ht'.1
  have heq : total E r.z = r.T := le_antisymm (ht.total_le hs r.z) (he.ge.trans hle)
  exact ⟨E,ht,hs,heq,ht'.2 (he.trans heq.symm)⟩

theorem trial_critical (he : R u v W r = r.T) (hp : 0 < r.T) :
    Critical u v A B C := by
  obtain ⟨E,ht,_,heq,ht'⟩ := h.exists_tight_tree g hw hf hr hi he
  by_contra hn
  have hz : total E r.z = 0 := by
    unfold total
    apply sum_eq_zero
    intro e hm
    have ha : Adj E e.1 e.2 := Or.inl hm
    refine le_antisymm (le_of_not_gt ?_) dist_nonneg
    intro hd
    exact (h.value_strict hr.spaced hf (hi _ (ha.ends ht.ends).1) (hi _ (ha.ends ht.ends).2)
      hn hd (remote {r with E := E} e.1 e.2)).ne (ht'.rod ha)
  exact hp.ne (hz.symm.trans heq)

theorem trial_strict (hnc : ¬ Critical u v A B C) (hp : 0 < r.T) :
    R u v W r < r.T :=
  lt_of_le_of_ne (h.trial_le g hw hf hr hi) (fun he => hnc (h.trial_critical g hw hf hr hi he hp))

end GP.Even.Drawn

namespace GP.Even
open GP135 Finset MST

/-- A spanning subgraph of the same length cannot have discarded an original
positive rod, even if there were zero-length cycles in the input. -/
theorem retained_adj {V : Finset ℕ} {F E : Finset (ℕ × ℕ)} {z : ℕ → Plane}
    (ht : GTree V F) (hs : Subedges F E) (he : total F z = total E z)
    {i j : ℕ} (ha : Adj E i j) (hp : 0 < dist (z i) (z j)) : Adj F i j := by
  have keep {a b : ℕ} (hm : (a,b) ∈ E) (hd : 0 < dist (z a) (z b)) : Adj F a b := by
    by_contra hn
    have hsub : Subedges F (E.erase (a,b)) := by
      rintro ⟨k,l⟩ hk
      rcases hs _ hk with h|h
      · exact Or.inl (mem_erase.mpr ⟨fun hu => hn (Or.inl (hu ▸ hk)),h⟩)
      · exact Or.inr (mem_erase.mpr ⟨fun hu => hn (Or.inr ((Prod.mk.inj hu).1 ▸
          (Prod.mk.inj hu).2 ▸ hk)),h⟩)
    have hl := ht.total_le hsub z
    have hm' : total (E.erase (a,b)) z + dist (z a) (z b) = total E z :=
      sum_erase_add E (fun e => dist (z e.1) (z e.2)) hm
    linarith only [he,hm',hd,hl]
  rcases ha with ha|ha
  · exact keep ha hp
  · exact (keep ha (by rwa [dist_comm])).symm

namespace Drawn

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
variable {W : Finset L} {A B C : L} {r : Trial L}

theorem all_rods (h : Drawn u r.s r.x A B C) (g : Geom u v) (hw : W.card % 2 = 0)
    (hf : FaceLocalAll u v W A B C) (hr : r.Valid u)
    (hi : ∀ i ∈ r.V, r.z i ∈ triangle (r.x A) (r.x B) (r.x C)) (he : R u v W r = r.T) :
    ∃ E, GTree r.V E ∧ Subedges E r.E ∧ total E r.z = r.T ∧
      FaceSum.Tight {r with E := E} (h.table hr v W) (bound v) ∧
      ∀ {i j}, Adj r.E i j → 0 < dist (r.z i) (r.z j) →
        Adj E i j ∧ SatChord u v W A B C (weights (h.frame hr.spaced) (r.z i))
          (weights (h.frame hr.spaced) (r.z j)) (remote {r with E := E} i j) := by
  obtain ⟨E,ht,hs,heq,ht'⟩ := h.exists_tight_tree g hw hf hr hi he
  refine ⟨E,ht,hs,heq,ht',?_⟩
  intro i j ha hp
  have hm := retained_adj ht hs heq ha hp
  have hd := h.size hr.spaced (r.z i) (r.z j)
  exact ⟨hm,h.bary hr.spaced (hi _ (hm.ends ht.ends).1),h.bary hr.spaced (hi _ (hm.ends ht.ends).2),
    hp.trans_eq hd.symm,(ht'.rod hm).trans hd.symm⟩

end Drawn
end GP.Even
