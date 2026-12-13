import GPEven.Junction
import GPEven.Original
import GP.MSTExchange

/-!
# Strict exchange at an unrecorded interior intersection, GP-199 §5.1

For a minimal connected graph with prescribed vertices the weighted cut
inequality holds with the actual placement. In particular an open rod of
a positive tree cannot contain any other graph vertex. This argument does
not require the original segments of the optimum to be noncrossing.
-/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → Plane} {i j k : ℕ}

theorem Short.cut_le (h : Short K z (total E z)) (ht : GTree V E) (hs : K ⊆ V)
    {e : ℕ × ℕ} (he : e ∈ E) (hi : i ∈ V) (hj : j ∈ V)
    (hc : ¬Reach (E.erase e) i j) : dist (z e.1) (z e.2) ≤ dist (z i) (z j) := by
  have hconn := exchange_connected ht.connected he hi hj hc
  have hnew : (i,j) ∉ E.erase e := fun h' => hc (Reach.step (.inl h'))
  have ends : Ends V (insert (i,j) (E.erase e)) := by
    intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨hi,hj⟩
    exact ht.rodEnds d (mem_of_mem_erase hd)
  have hl := h _ _ z hs ends hconn.linked (fun _ _ => rfl)
  rw [total,total,← add_sum_erase _ _ he,sum_insert hnew] at hl
  exact (add_le_add_iff_right _).mp hl

theorem Short.no_between (h : Short K z (total E z)) (ht : GTree V E) (hs : K ⊆ V)
    (hz : Set.InjOn z V) (ha : Adj E i j) (hk : k ∈ V) :
    z k ∉ openSegment ℝ (z i) (z j) := by
  intro hp
  have hne : z i ≠ z j := fun e => Cut.adj_ne ht.spanning ha
    (hz (ha.ends ht.ends).1 (ha.ends ht.ends).2 e)
  have hpos := dist_pos.mpr hne
  have hi : dist (z i) (z k) < dist (z i) (z j) ∧
      dist (z k) (z j) < dist (z i) (z j) := by
    rw [openSegment_eq_image_lineMap] at hp
    obtain ⟨t,hmt,he⟩ := hp
    rw [← he,dist_comm,dist_lineMap_left,dist_lineMap_right,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hmt.1,abs_of_pos (sub_pos.mpr hmt.2)]
    exact ⟨mul_lt_of_lt_one_left hpos hmt.2,mul_lt_of_lt_one_left hpos (sub_lt_self _ hmt.1)⟩
  have he := Cut.rod_mem ha
  have heq : dist (z (Cut.rod E i j).1) (z (Cut.rod E i j).2) = dist (z i) (z j) := by
    rcases Cut.rod_cases E i j with h'|h'
    · rw [h']
    rw [h']
    exact dist_comm _ _
  by_cases hi' : Reach (E.erase (Cut.rod E i j)) i k
  · have hj' : ¬ Reach (E.erase (Cut.rod E i j)) k j :=
      fun h' => Cut.sep ht.spanning ha (hi'.trans h')
    exact (not_lt_of_ge (heq ▸ h.cut_le ht hs he hk (ha.ends ht.ends).2 hj')) hi.2
  exact (not_lt_of_ge (heq ▸ h.cut_le ht hs he (ha.ends ht.ends).1 hk hi')) hi.1

theorem short_of_covered {X : Finset Plane} (hn : X.Nonempty) (hx : X ⊆ K.image z) :
    Short K z (S X) := by
  intro W F y hK he hl hy
  have hsub : X ⊆ W.image y := by
    intro p hp
    obtain ⟨i,hi,hi'⟩ := mem_image.mp (hx hp)
    exact mem_image.mpr ⟨i,hK hi,(hy _ hi).trans hi'⟩
  exact graph_S_le (image_nonempty.mp (hn.mono hsub)) he hl hsub

end GP.Even
