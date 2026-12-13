import GPEven.SplitRod

/-! §4.2. Cutting all branches at a node, including one initially carrying
a mark. In the zero case the union identity is as important as the sum. -/

noncomputable section
namespace GP.Even
open GP135 Finset MST Cut
variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
  {r : Trial L} {P : Pin L} {i j : ℕ}

theorem part_at {P : Pin L} (i j : ℕ) (he : P.pt r.x = r.z i) :
    (part r i j P).z = r.z := by
  change Function.update r.z i (P.pt r.x) = _
  rw [he,Function.update_eq_self]

theorem trace_fan (t : Spanning r.V r.E) (hi : i ∈ r.V)
    (hn : (neighbors r.E i).Nonempty) (he : P.pt r.x = r.z i) :
    trace r = ⋃ j ∈ neighbors r.E i, trace (part r i j P) := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · intro h
    rcases mem_trace.mp h with ⟨a,ha,rfl⟩ | ⟨e,hh,hp⟩
    · obtain ⟨j,hj,haj⟩ : ∃ j ∈ neighbors r.E i, a ∈ insert i (side r.V r.E i j) := by
        by_cases h : a = i
        · obtain ⟨j,hj⟩ := hn
          exact ⟨j,hj,mem_insert.mpr (Or.inl h)⟩
        obtain ⟨j,hj,haj⟩ := side_exists t hi ha h
        exact ⟨j,mem_neighbors.mpr hj,mem_insert_of_mem haj⟩
      exact ⟨j,hj,mem_trace.mpr (Or.inl ⟨a,haj,by rw [part_at i j he]⟩)⟩
    obtain ⟨j,hj,hhj⟩ := limb_exists t hi hh
    exact ⟨j,mem_neighbors.mpr hj,mem_trace.mpr (Or.inr ⟨e,hhj,by rwa [part_at i j he]⟩)⟩
  rintro ⟨j,_,hp⟩
  rw [mem_trace,part_at i j he] at hp
  rcases hp with ⟨a,ha,rfl⟩|⟨e,hh,hp⟩
  · exact plot_point ((insert_subset_iff.mpr ⟨hi,side_subset r.V r.E i j⟩) ha)
  exact plot_segment (limb_subset r.V r.E i j hh) hp

theorem lengths_fan (t : Spanning r.V r.E) (hi : i ∈ r.V) (he : P.pt r.x = r.z i) :
    ∑ j ∈ neighbors r.E i, (part r i j P).T = r.T := by
  unfold Trial.T
  simp_rw [part_at _ _ he]
  exact fan_total t hi r.z

theorem costs_fan (hr : r.Valid u) (g : Geom u v) (hw : W.card % 2 = 0)
    (t : Spanning r.V r.E) (hi : i ∈ r.V) (hp : P.Valid u r.s r.x)
    (he : P.pt r.x = r.z i) :
    R u v W r ≤ ∑ j ∈ neighbors r.E i, R u v W (part r i j P) := by
  have hm : R u v W r ≤ due u v W r P (r.K.erase i) := by
    refine merge_le hr g hw hp (erase_subset _ _) ?_
    intro a ha
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    rw [eq_of_mem_of_not_mem_erase ha hna,he]
  have hb := due_biUnion hr g hw hp (fun j _ => marks_sub r.K r.V r.E i j)
    (disjoint_marks t i r.K Subset.rfl)
  rw [fan_marks t hi hr.sub] at hb
  exact (hm.trans hb).trans_eq (sum_congr rfl fun j hj =>
    (part_R g hw t (mem_neighbors.mp hj) hp).symm)

theorem equality_fan (hr : r.Valid u) (g : Geom u v) (hw : W.card % 2 = 0)
    (t : Spanning r.V r.E) (hi : i ∈ r.V) (hp : P.Valid u r.s r.x)
    (he : P.pt r.x = r.z i) (hd : r.T ≤ R u v W r)
    (hle : ∀ j ∈ neighbors r.E i, R u v W (part r i j P) ≤ (part r i j P).T) :
    R u v W r = ∑ j ∈ neighbors r.E i, R u v W (part r i j P) ∧
    ∀ j ∈ neighbors r.E i, R u v W (part r i j P) = (part r i j P).T := by
  have hb := costs_fan hr g hw t hi hp he
  have ht := lengths_fan t hi he
  exact ⟨le_antisymm hb ((sum_le_sum hle).trans (ht.trans_le hd)),
    (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) (ht.trans_le (hd.trans hb)))⟩

theorem Top.no_branch_contact (hr : Top u v W r) (g : Geom u v)
    (t : Spanning r.V r.E) (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card) (hi : i ∈ r.V)
    (hdeg : 2 ≤ (neighbors r.E i).card) : ¬ OnGraph u r.s r.x (r.z i) := by
  rintro ⟨P,hp,he⟩
  have hgood (j) (hj : j ∈ neighbors r.E i) : Good u v W (part r i j P) :=
    hr.smaller (part_valid hr.toValid t (fun h => marks_nonempty t hd h)
      (mem_neighbors.mp hj) hp) (part_lt hr.toValid t hd hdeg (mem_neighbors.mp hj) P)
  have hle (j) (hj : j ∈ neighbors r.E i) := (hgood j hj).bound
  obtain ⟨ha,hb⟩ := equality_fan hr.toValid g hr.parity t hi hp he
    (sub_nonneg.mp hr.bad.nonneg) hle
  apply good_iff.mp _ hr.bad
  refine ⟨ha.trans_le ((sum_le_sum hle).trans_eq (lengths_fan t hi he)),fun _ => ?_⟩
  rw [trace_fan t hi (card_pos.mp (by omega)) he]
  exact Set.iUnion₂_subset fun j hj => (hgood j hj).eq (hb j hj)

theorem Top.inner_rod (hr : Top u v W r) (g : Geom u v)
    (t : Spanning r.V r.E) (hd : ∀ i ∈ r.I, 3 ≤ (neighbors r.E i).card)
    (h : Adj r.E i j) (hi : i ∈ r.I) (hj : j ∈ r.I) {p : Plane}
    (hp : p ∈ segment ℝ (r.z i) (r.z j)) : ¬ OnGraph u r.s r.x p := by
  rintro ⟨P,hh,rfl⟩
  have hpr : proper r := fun e => marks_nonempty t hd e
  exact good_iff.mp (good_join_parts hr.toValid g hr.parity t h hh hp
    (hr.smaller (part_valid hr.toValid t hpr h hh) (part_lt hr.toValid t hd
      (le_trans (by decide : 2 ≤ 3) (hd _ hi)) h _))
    (hr.smaller (part_valid hr.toValid t hpr h.symm hh) (part_lt hr.toValid t hd
      (le_trans (by decide : 2 ≤ 3) (hd _ hj)) h.symm _))) hr.bad

end GP.Even
