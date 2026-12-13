import GP.MST
import GP.Standard

/-!
## Tight edges in the original placement (§1 of 135)

At the full terminal set in its original position, each tight edge
belongs to some minimizing tree. The optimization over all placements
never makes this assumption about an arbitrary moved support.
-/
namespace GP
open Finset GP135 MST

variable {X : Finset Plane}

/-- Exchange a largest edge separating these two endpoints. -/
theorem tight_iff_mst (i j : X) (hne : i ≠ j) :
    dist i.val j.val = (geoUltra X).d i j ↔
      ∃ E, Spanning X E ∧ length E = M X ∧ Adj E i.val j.val := by
  classical
  have hi := i.property
  have hj := j.property
  have hX : X.Nonempty := ⟨_,hi⟩
  constructor
  · intro heq
    obtain ⟨E,t,hm⟩ := M_attained hX
    have ht := t.spanning
    obtain ⟨V,w,p⟩ := (ht.conn _ hi _ hj).simple
    change length E = M X at hm
    have hw : w = dist i.val j.val := (geoUltra_tree_path ht hm i j p).trans heq.symm
    let F := E.filter fun e => ¬ Reach (E.erase e) i.val j.val
    have hF : F.Nonempty := by
      by_contra h
      apply not_lt_of_ge _ (p.pos (mt Subtype.ext hne))
      apply p.bounded_of_erasures ht le_rfl
      intro e he _
      exact Classical.byContradiction fun hc => h ⟨e,mem_filter.mpr ⟨he,hc⟩⟩
    obtain ⟨e,he,hmax⟩ := exists_max_image F weight hF
    obtain ⟨he',hcut⟩ := mem_filter.mp he
    have hwle : w ≤ weight e := by
      apply p.bounded_of_erasures ht dist_nonneg
      intro g hg hlt
      exact Classical.byContradiction fun hc => (not_le_of_gt hlt) (hmax g (mem_filter.mpr ⟨hg,hc⟩))
    have hlen : weight e = dist i.val j.val :=
      le_antisymm (ht.cut hm he' hi hj hcut) (hw ▸ hwle)
    have hf : (i.val,j.val) ∉ E.erase e := fun h => hcut (Reach.step (Or.inl h))
    refine ⟨insert (i.val,j.val) (E.erase e),?_,?_,Or.inl (mem_insert_self _ _)⟩
    · apply spanning_of_card (insert_subset (mem_product.mpr ⟨hi,hj⟩)
        ((erase_subset _ _).trans ht.valid)) (exchange_connected ht.conn he' hi hj hcut)
      rw [card_insert_of_not_mem hf,card_erase_add_one he',ht.card hX]
    · rw [← hm,length,length,sum_insert hf,← sum_erase_add _ weight he',add_comm,hlen]
      rfl
  · rintro ⟨E,t,hm,h|h⟩
    · exact t.edge_eq (e := (i.val,j.val)) hm h
    rw [dist_comm, (geoUltra X).symm]
    exact t.edge_eq (e := (j.val,i.val)) hm h

/-- Identical characterization directly with mathlib's IsTree. -/
theorem tight_iff_standard (i j : X) (hne : i ≠ j) :
    dist i.val j.val = (geoUltra X).d i j ↔
      ∃ G : SimpleGraph ↥X, G.IsTree ∧ Standard.length G = M X ∧ G.Adj i j := by
  rw [tight_iff_mst i j hne]
  constructor
  · rintro ⟨E,t,hm,h⟩
    exact ⟨Standard.graph t,Standard.graph_isTree ⟨_,i.property⟩ t,
      (Standard.graph_length t).trans hm,h⟩
  rintro ⟨G,t,hm,h⟩
  obtain ⟨E,t',rfl⟩ := Standard.represent t
  exact ⟨E,t',(Standard.graph_length t').symm.trans hm,h⟩

end GP