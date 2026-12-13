import GPEven.LastHitStep
import GPEven.Persistence

/-!
# The last graph contact along one pendant edge

The closed set of contacts contains the current leaf and excludes the
interior end of the rod. Its closest point to the interior end gives
a new terminal position and leaves an open segment free of contacts.
-/
noncomputable section
namespace GP.Even
open GP135 Finset Cut MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
    {r : Trial L} {P : Pin L} {i j : ℕ}

omit [Fintype L] [DecidableEq L] in
def clear (u : Ultra L) (r : Trial L) (i : ℕ) : Prop :=
  ∀ j, Adj r.E i j → ∀ t ∈ Set.Ioo (0:ℝ) 1,
    ¬OnGraph u r.s r.x (AffineMap.lineMap (r.z i) (r.z j) t)

namespace Selected

omit [DecidableEq L] in
theorem last_contact {x : L → Plane} {s : Finset L} {a b : Plane}
    (ha : OnGraph u s x a) (hb : ¬OnGraph u s x b) :
    ∃ P : Pin L, P.Valid u s x ∧ P.pt x ∈ segment ℝ a b ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, ¬OnGraph u s x (AffineMap.lineMap (P.pt x) b t) := by
  let S := segment ℝ a b ∩ {p | OnGraph u s x p}
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    have h : Continuous (fun t : ℝ => AffineMap.lineMap a b t) := by
      simp only [AffineMap.lineMap_apply_module']
      exact (continuous_id.smul continuous_const).add continuous_const
    exact isCompact_Icc.image h
  have hs : IsCompact S :=
    hc.inter_right (closed_graph u s (x:=fun _ => x) (z:=id) continuous_const continuous_id)
  have hn : S.Nonempty := ⟨a,left_mem_segment _ _ _,ha⟩
  have hd : ContinuousOn (fun p => dist p b) S :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨p,⟨hseg,P,hp,rfl⟩,hmin⟩ := hs.exists_isMinOn hn hd
  have hne : P.pt x ≠ b := by
    intro h
    exact hb ⟨P,hp,h⟩
  refine ⟨P,hp,hseg,?_⟩
  intro t ht hon
  have hpt : AffineMap.lineMap (P.pt x) b t ∈ S :=
    ⟨(convex_segment a b).lineMap_mem hseg (right_mem_segment _ _ _) ⟨ht.1.le,ht.2.le⟩,hon⟩
  have hle : dist (P.pt x) b ≤ dist (AffineMap.lineMap (P.pt x) b t) b := hmin hpt
  rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht.2)] at hle
  linarith only [hle,mul_pos ht.1 (dist_pos.mpr hne)]

theorem moved_inj (h : Selected u v W r) (g : Geom u v) (hi : i ∈ r.K)
    (hp : P.Valid u r.s r.x) (hw : Top u v W (r.retarget i P)) :
    Set.InjOn (r.retarget i P).z r.V := by
  have one (k) (hk : k ∈ r.V) (he : (r.retarget i P).z i = (r.retarget i P).z k) :
      i = k := by
    by_cases hm : k ∈ r.K
    · exact hw.marks_inj g hi hm he
    have hne : k ≠ i := ne_of_mem_of_not_mem hi hm |>.symm
    change Function.update r.z i (P.pt r.x) i = Function.update r.z i (P.pt r.x) k at he
    rw [Function.update_self,Function.update_of_ne hne] at he
    exact (h.no_inner g k (mem_sdiff.mpr ⟨hk,hm⟩) ⟨P,hp,he⟩).elim
  intro k hk m hm he
  by_cases h₁ : k = i
  · subst k
    exact one m hm he
  by_cases h₂ : m = i
  · subst m
    exact (one k hk he.symm).symm
  change Function.update r.z i (P.pt r.x) k = Function.update r.z i (P.pt r.x) m at he
  rw [Function.update_of_ne h₁,Function.update_of_ne h₂] at he
  exact h.inj hk hm he

theorem clear_leaf (h : Selected u v W r) (hk : 3 ≤ r.k) (g : Geom u v) (hi : i ∈ r.K) :
    ∃ w : Trial L, Selected u v W w ∧ w.s = r.s ∧ w.x = r.x ∧ w.K = r.K ∧
      defect u v W w = defect u v W r ∧ clear u w i ∧
      ∀ a ∈ r.K, a ≠ i → clear u r a → clear u w a := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (h.full.leaf i hi)
  have ha : Adj r.E i j := mem_neighbors.mp (by simp [hj])
  have hj' := h.next_inner hk hi ha
  have hp : OnGraph u r.s r.x (r.z i) := ⟨r.P i,h.pin _ hi,(h.placed _ hi).symm⟩
  obtain ⟨P,hP,hz,hl⟩ := last_contact hp (h.no_inner g _ hj')
  obtain ⟨hw,he,_⟩ := h.hit g hi hj' ha hP hz
  have hi' := h.moved_inj g hi hP hw
  obtain ⟨htrim,hn,_,hd⟩ := trimmed_top hw
  let w := trimmed (r.retarget i P)
  have hsel : Selected u v W w := ⟨htrim,h.tree,hn,hi',htrim.mild g h.tree hi' h.degree⟩
  have hself : w.z i = P.pt r.x := Function.update_self _ _ _
  have hsame (a) (hna : a ≠ i) : w.z a = r.z a := Function.update_of_ne hna _ _
  have hinterior (a) (ha : a ∈ r.I) : w.z a = r.z a :=
    hsame _ (ne_of_mem_of_not_mem hi (mem_sdiff.mp ha).2).symm
  refine ⟨w,hsel,rfl,rfl,rfl,hd.trans he,?_,?_⟩
  · intro b hb
    have hb' : b ∈ neighbors r.E i := mem_neighbors.mpr hb
    rw [hj,mem_singleton] at hb'
    rw [hb',hself,hinterior _ hj']
    exact hl
  intro a ha hne hclear b hb
  rw [hsame a hne,hinterior _ (h.next_inner hk ha hb)]
  exact hclear b hb

end Selected
end GP.Even
