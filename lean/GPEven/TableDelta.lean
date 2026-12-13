import GPEven.TableGeom

/-! Parity and first split levels. -/

noncomputable section
namespace GP.Even
open Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
    {U W : Finset L} {i j k : L} {h r : ℝ}

omit [Fintype L] in
theorem bit_cases (U : Finset L) (i : L) : bit U i = 0 ∨ bit U i = 1 := by
  unfold bit
  split <;> simp

omit [Fintype L] in
theorem bit_nonneg (U : Finset L) (i : L) : 0 ≤ bit U i := by
  rcases bit_cases U i with h|h <;> norm_num [h]

omit [Fintype L] in
theorem bit_le_one (U : Finset L) (i : L) : bit U i ≤ 1 := by
  rcases bit_cases U i with h|h <;> norm_num [h]

theorem bit_compl (U : Finset L) (i : L) : bit (univ \ U) i = 1 - bit U i := by
  by_cases h : i ∈ U <;> simp [bit,h]

omit [Fintype L] in
theorem chi_cases (W U : Finset L) : chi W U = 0 ∨ chi W U = 1 := by
  have h : (U ∩ W).card % 2 = 0 ∨ (U ∩ W).card % 2 = 1 := by omega
  rcases h with h|h <;> simp [chi,h]

theorem chi_compl (hw : W.card % 2 = 0) (U : Finset L) :
    chi W (univ \ U) = chi W U := by
  have e : (univ \ U) ∩ W = W \ (U ∩ W) := by
    ext i
    simp
    tauto
  have he := card_sdiff_add_card_eq_card (show U ∩ W ⊆ W from inter_subset_right)
  unfold chi
  rw [e]
  congr 1
  omega

theorem chi_partition (hw : W.card % 2 = 0) {X Y Z : Finset L}
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (hall : X ∪ Y ∪ Z = univ) :
    chi W X + chi W Y + chi W Z = 0 ∨ chi W X + chi W Y + chi W Z = 2 := by
  have hc : (X ∩ W).card + (Y ∩ W).card + (Z ∩ W).card = W.card := by
    rw [← card_union_of_disjoint (hxy.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right,
      ← card_union_of_disjoint ((disjoint_union_left.mpr ⟨hxz,hyz⟩).mono
        inter_subset_left inter_subset_left), ← union_inter_distrib_right, hall, univ_inter]
  have hn : (X ∩ W).card % 2 + (Y ∩ W).card % 2 + (Z ∩ W).card % 2 = 0 ∨
      (X ∩ W).card % 2 + (Y ∩ W).card % 2 + (Z ∩ W).card % 2 = 2 := by omega
  unfold chi
  exact_mod_cast hn

theorem delta_eq_or (u : Ultra L) (U : Finset L) (i : L) (h : ℝ) :
    delta u U i h = h ∨ ∃ j, bit U i ≠ bit U j ∧ delta u U i h = u.d i j := by
  rcases mem_insert.mp (min'_mem _ (insert_nonempty h
    ((univ.filter (fun j => bit U i ≠ bit U j)).image (u.d i)))) with he|he
  · exact .inl he
  · obtain ⟨j,hj,hj'⟩ := mem_image.mp he
    exact .inr ⟨j,(mem_filter.mp hj).2,hj'.symm⟩

theorem delta_le (u : Ultra L) (U : Finset L) (i : L) (h : ℝ) : delta u U i h ≤ h :=
  min'_le _ _ (mem_insert_self _ _)

theorem delta_le_d (u : Ultra L) (hij : bit U i ≠ bit U j) (h : ℝ) :
    delta u U i h ≤ u.d i j :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩))

theorem le_delta (hh : r ≤ h) (hj : ∀ j, bit U i ≠ bit U j → r ≤ u.d i j) :
    r ≤ delta u U i h := by
  rcases delta_eq_or u U i h with e|⟨j,x,e⟩
  · exact hh.trans_eq e.symm
  · rw [e]; exact hj j x

theorem delta_pos (u : Ultra L) (U : Finset L) (i : L) (hh : 0 < h) :
    0 < delta u U i h := by
  rcases delta_eq_or u U i h with e|⟨j,x,e⟩
  · exact hh.trans_eq e.symm
  · rw [e]; exact u.pos (fun h => x (congrArg (bit U) h))

theorem Geom.delta_one (g : Geom u v) (U : Finset L) (i : L) (hh : 1 ≤ h) :
    1 ≤ delta u U i h :=
  le_delta hh (fun _ h => g.gap (fun e => h (congrArg (bit U) e)))

theorem delta_mono (u : Ultra L) (U : Finset L) (i : L) (hr : r ≤ h) :
    delta u U i r ≤ delta u U i h :=
  le_delta ((delta_le _ _ _ _).trans hr) (fun _ x => delta_le_d u x _)

theorem delta_min (u : Ultra L) (U : Finset L) (i : L) (hr : r ≤ h) :
    min (delta u U i h) r = delta u U i r :=
  le_antisymm (le_delta (min_le_right _ _) (fun _ x =>
    (min_le_left _ _).trans (delta_le_d u x _)))
    (le_min (delta_mono u U i hr) (delta_le _ _ _ _))

theorem delta_compl (u : Ultra L) (U : Finset L) (i : L) (h : ℝ) :
    delta u (univ \ U) i h = delta u U i h := by
  simp only [delta,bit_compl,ne_eq,sub_right_inj]

theorem max_delta_eq (u : Ultra L) (U : Finset L) (i j : L) (h : ℝ) :
    max (u.d i j) (delta u U i h) = max (u.d i j) (delta u U j h) := by
  have aux (i j : L) : delta u U i h ≤ max (u.d i j) (delta u U j h) := by
    rcases delta_eq_or u U j h with he|⟨k,x,he⟩
    · rw [he]
      exact (delta_le _ _ _ _).trans (le_max_right _ _)
    · by_cases hi : bit U i = bit U j
      · rw [he]
        exact (delta_le_d u (show bit U i ≠ bit U k by rwa [hi]) _).trans (u.tri i k j)
      · exact (delta_le_d u hi _).trans (le_max_left _ _)
  have hj := aux j i
  rw [u.symm j i] at hj
  exact le_antisymm (max_le (le_max_left _ _) (aux i j)) (max_le (le_max_left _ _) hj)

theorem Geom.eq_iff (g : Geom u v) (i j k : L) :
    v.d i j = v.d i k ↔ u.d i j = u.d i k := by
  rw [le_antisymm_iff, le_antisymm_iff, g.order, g.order]

theorem Geom.lt_iff (g : Geom u v) (i j k : L) :
    v.d i j < v.d i k ↔ u.d i j < u.d i k := by
  rw [← not_le, ← not_le, g.order]

theorem Geom.delta_pair (g : Geom u v) (U : Finset L) (i j : L) :
    ∃ k, delta u U i (u.d i j) = u.d i k ∧ delta v U i (v.d i j) = v.d i k := by
  rcases delta_eq_or u U i (u.d i j) with he|⟨k,hk,he⟩
  · refine ⟨j,he,le_antisymm (delta_le _ _ _ _) (le_delta le_rfl ?_)⟩
    intro k hk
    exact (g.order _ _ _).mpr (he.symm ▸ delta_le_d u hk (u.d i j))
  · refine ⟨k,he,le_antisymm (delta_le_d v hk _) (le_delta ?_ ?_)⟩
    · apply (g.order _ _ _).mpr
      rw [← he]
      exact delta_le u U i _
    · intro r hr
      apply (g.order _ _ _).mpr
      rw [← he]
      exact delta_le_d u hr _

theorem Geom.delta_eq_iff (g : Geom u v) (U : Finset L) (i j k : L) :
    delta v U i (v.d i j) = v.d i k ↔ delta u U i (u.d i j) = u.d i k := by
  obtain ⟨z,hu,hv⟩ := g.delta_pair U i j
  rw [hu,hv,g.eq_iff]

theorem Geom.delta_le_iff (g : Geom u v) (U : Finset L) (i j k : L) :
    delta v U i (v.d i j) ≤ v.d i k ↔ delta u U i (u.d i j) ≤ u.d i k := by
  obtain ⟨z,hu,hv⟩ := g.delta_pair U i j
  rw [hu,hv,g.order]

omit [Fintype L] [DecidableEq L] in
theorem Face.pos (f : Face u i j k) : 0 < u.d i j := u.pos f.ne

omit [Fintype L] [DecidableEq L] in
theorem Face.leg_pos (f : Face u i j k) : 0 < u.d i k := f.pos.trans_le f.short

omit [Fintype L] [DecidableEq L] in
theorem Face.neAC (f : Face u i j k) : i ≠ k := by
  intro e
  apply f.leg_pos.ne'
  rw [e,u.self]

omit [Fintype L] [DecidableEq L] in
theorem Face.neBC (f : Face u i j k) : j ≠ k := by
  intro e
  apply (f.leg_pos.trans_eq f.legs).ne'
  rw [e,u.self]

omit [Fintype L] [DecidableEq L] in
theorem Face.swap (f : Face u i j k) : Face u j i k :=
  ⟨f.ne.symm, by rw [u.symm j i, ← f.legs]; exact f.short, f.legs.symm⟩

theorem Face.priced (f : Face u i j k) (g : Geom u v) : Face v i j k := by
  refine ⟨f.ne,(g.order i j k).mpr f.short,?_⟩
  rw [v.symm i k,v.symm j k,g.eq_iff,u.symm k i,u.symm k j,f.legs]

theorem Bary.swap {x y z : ℝ} (b : Bary x y z) : Bary y x z :=
  ⟨b.y0,b.x0,b.z0,by rw [add_comm y x,b.add]⟩

end GP.Even
