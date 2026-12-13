import GP.Rod

/-!
# From a geometric union of rods to a finite tree

The index set, rather than the set of distinct segments, counts length.
Rods can meet in their interiors, coincide or degenerate to a single point.
To witness geometric connectivity one point of each nonempty pairwise
intersection suffices, in addition to the prescribed points and endpoints.
-/
noncomputable section
namespace GP
open GP135 Finset

def rodUnion {ι : Type} (F : Finset ι) (a b : ι → Plane) : Set Plane :=
  ⋃ j ∈ F, segment ℝ (a j) (b j)

theorem mem_rodUnion {ι : Type} {F : Finset ι} {a b : ι → Plane} {p : Plane} :
    p ∈ rodUnion F a b ↔ ∃ i ∈ F, p ∈ segment ℝ (a i) (b i) :=
  by simp [rodUnion]

theorem closed_rodUnion {ι : Type} (F : Finset ι) (a b : ι → Plane) :
    IsClosed (rodUnion F a b) := by
  apply isClosed_biUnion_finset
  intro i _
  rw [segment_eq_image_lineMap]
  have hl : Continuous (fun t : ℝ => AffineMap.lineMap (a i) (b i) t) := by
    simp only [AffineMap.lineMap_apply_module']
    exact (continuous_id.smul continuous_const).add continuous_const
  exact (isCompact_Icc.image hl).isClosed

namespace Geometric

variable {a b p q : Plane}

/-- Distance along a single segment, including the zero-length case. -/
theorem along (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) :
    dist p q = |dist p a - dist q a| := by
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨s,hs,rfl⟩ := hp
  obtain ⟨t,ht,rfl⟩ := hq
  rw [dist_lineMap_lineMap,Real.dist_eq,dist_lineMap_left,dist_lineMap_left,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg ht.1,
    ← sub_mul,abs_mul,abs_of_nonneg dist_nonneg]

/-- In distance order from a, successive rods telescope.  The induction
removes a farthest point and joins it to a farthest remaining point. -/
theorem chain {V : Finset Plane} (ha : a ∈ V) (hs : ∀ p ∈ V, p ∈ segment ℝ a b)
    {R : ℝ} (hr : ∀ p ∈ V, dist p a ≤ R) :
    ∃ E, GTree V E ∧ total E id ≤ R := by
  induction V using Finset.strongInductionOn generalizing R with
  | _ V ih =>
    obtain ⟨p,hp,hmax⟩ := exists_max_image V (fun q => dist q a) ⟨a,ha⟩
    by_cases he : a = p
    · have hv : V = {a} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨ha,?_⟩
        intro q hq
        apply dist_eq_zero.mp
        have h := hmax q hq
        rw [← he,dist_self] at h
        exact le_antisymm h dist_nonneg
      rw [hv]
      refine ⟨∅,GTree.single a,?_⟩
      rw [total,sum_empty]
      exact dist_nonneg.trans (hr a ha)
    have ha' := mem_erase.mpr ⟨he,ha⟩
    obtain ⟨q,hq,hqmax⟩ := exists_max_image (V.erase p) (fun q => dist q a) ⟨a,ha'⟩
    obtain ⟨E,ht,hE⟩ := ih _ (erase_ssubset hp) ha' (fun x hx => hs x (mem_of_mem_erase hx))
      hqmax
    have hnew := GTree.grow ht hq (not_mem_erase p _)
    rw [insert_erase hp] at hnew
    refine ⟨_,hnew,?_⟩
    rw [total,sum_insert (ht.fresh (not_mem_erase p _))]
    change dist q p + total E id ≤ R
    have hq' := mem_of_mem_erase hq
    rw [dist_comm,along (hs p hp) (hs q hq'),abs_of_nonneg (sub_nonneg.mpr (hmax q hq'))]
    linarith only [hE,hr p hp]

theorem segment_tree {V : Finset Plane} (ha : a ∈ V)
    (hs : ∀ p ∈ V, p ∈ segment ℝ a b) :
    ∃ E, GTree V E ∧ total E id ≤ dist a b := by
  apply chain ha hs
  intro p hp
  have h := hs p hp
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t,ht,rfl⟩ := h
  rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left dist_nonneg ht.2

variable {ι : Type} {F : Finset ι} {A B : ι → Plane}

/-- A two-coloring that agrees at every intersection is constant on all
rods.  The two color classes are closed finite unions, so a change of
color would separate the given connected set. -/
theorem constant_color (hc : IsConnected (rodUnion F A B))
    (c : ι → Prop)
    (h : ∀ i ∈ F, ∀ j ∈ F, (segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j)).Nonempty →
      (c i ↔ c j)) : ∀ i ∈ F, ∀ j ∈ F, c i ↔ c j := by
  classical
  let U := F.filter c
  let W := F.filter (fun j => ¬ c j)
  have hcover : rodUnion F A B ⊆ rodUnion U A B ∪ rodUnion W A B := by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_rodUnion.mp hp
    by_cases h' : c j
    · exact Or.inl (mem_rodUnion.mpr ⟨j,mem_filter.mpr ⟨hj,h'⟩,hp⟩)
    exact Or.inr (mem_rodUnion.mpr ⟨j,mem_filter.mpr ⟨hj,h'⟩,hp⟩)
  have go (i) (hi : i ∈ F) (j) (hj : j ∈ F) (hci : c i) : c j := by
    by_contra hcj
    have hx : (rodUnion F A B ∩ rodUnion U A B).Nonempty :=
      ⟨A i,mem_rodUnion.mpr ⟨i,hi,left_mem_segment _ _ _⟩,
        mem_rodUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hci⟩,left_mem_segment _ _ _⟩⟩
    have hy : (rodUnion F A B ∩ rodUnion W A B).Nonempty :=
      ⟨A j,mem_rodUnion.mpr ⟨j,hj,left_mem_segment _ _ _⟩,
        mem_rodUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hcj⟩,left_mem_segment _ _ _⟩⟩
    obtain ⟨p,_,hp,hp'⟩ := isPreconnected_closed_iff.mp hc.isPreconnected _ _
      (closed_rodUnion U A B) (closed_rodUnion W A B) hcover hx hy
    obtain ⟨k,hk,hpk⟩ := mem_rodUnion.mp hp
    obtain ⟨l,hl,hpl⟩ := mem_rodUnion.mp hp'
    obtain ⟨hk,hck⟩ := mem_filter.mp hk
    obtain ⟨hl,hcl⟩ := mem_filter.mp hl
    exact hcl ((h k hk l hl ⟨p,hpk,hpl⟩).mp hck)
  exact fun i hi j hj => ⟨go i hi j hj,go j hj i hi⟩

/-- Overlap can only reduce the sum when the finite edge lists are merged. -/
theorem union_total (F : Finset ι) (E : ι → Finset (Plane × Plane)) :
    total (F.biUnion E) id ≤ ∑ j ∈ F, total (E j) id := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [total]
  | @insert j F hj ih =>
    rw [biUnion_insert,sum_insert hj]
    have hsum : total (E j ∪ F.biUnion E) id + total (E j ∩ F.biUnion E) id =
        total (E j) id + total (F.biUnion E) id := sum_union_inter
    linarith only [hsum,ih,total_nonneg (E j ∩ F.biUnion E) id]


/-- Finitely many points suffice, including one witness on each overlapping
pair of rods. The witnesses need not be unique, even on a whole interval. -/
theorem samples (F : Finset ι) (A B : ι → Plane) (K : Finset Plane)
    (hk : ∀ p ∈ K, p ∈ rodUnion F A B) :
    ∃ V : ι → Finset Plane,
      (∀ i ∈ F, A i ∈ V i ∧ B i ∈ V i ∧ ∀ p ∈ V i, p ∈ segment ℝ (A i) (B i)) ∧
      K ⊆ F.biUnion V ∧
      ∀ i ∈ F, ∀ j ∈ F,
        (segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j)).Nonempty →
        ∃ p, p ∈ V i ∧ p ∈ V j := by
  classical
  let C (e : ι × ι) := segment ℝ (A e.1) (B e.1) ∩ segment ℝ (A e.2) (B e.2)
  let w (e : ι × ι) := if h : (C e).Nonempty then h.choose else A e.1
  let S := K ∪ (F ×ˢ F).image w
  let V (i : ι) := insert (A i) (insert (B i) (S.filter (fun p => p ∈ segment ℝ (A i) (B i))))
  refine ⟨V,?_,?_,?_⟩
  · intro i _
    refine ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact left_mem_segment _ _ _
    rcases mem_insert.mp hp with rfl|hp
    · exact right_mem_segment _ _ _
    exact (mem_filter.mp hp).2
  · intro p hp
    obtain ⟨i,hi,hpi⟩ := mem_rodUnion.mp (hk p hp)
    have hm : p ∈ S := mem_union_left _ hp
    exact mem_biUnion.mpr ⟨i,hi,mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hm,hpi⟩))⟩
  intro i hi j hj h
  have hp : w (i,j) ∈ C (i,j) := by
    change (C (i,j)).Nonempty at h
    unfold w
    rw [dif_pos h]
    exact h.choose_spec
  have hm : w (i,j) ∈ S := mem_union_right _ (mem_image_of_mem w (mem_product.mpr ⟨hi,hj⟩))
  exact ⟨w (i,j),mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hm,hp.1⟩)),
    mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hm,hp.2⟩))⟩

theorem merge (hc : IsConnected (rodUnion F A B)) {V : ι → Finset Plane}
    {E : ι → Finset (Plane × Plane)}
    (ha : ∀ i ∈ F, A i ∈ V i)
    (hi : ∀ i ∈ F, ∀ j ∈ F, (segment ℝ (A i) (B i) ∩ segment ℝ (A j) (B j)).Nonempty →
        ∃ p, p ∈ V i ∧ p ∈ V j)
    (ht : ∀ i ∈ F, GTree (V i) (E i)) :
    Linked (F.biUnion V) (F.biUnion E) := by
  intro c he
  have hs (i) (h : i ∈ F) (p) (hp : p ∈ V i) : c (A i) ↔ c p := by
    apply (ht i h).connected.linked c _ _ (ha i h) p hp
    exact fun e he' => he e (subset_biUnion_of_mem E h he')
  have heq : ∀ i ∈ F, ∀ j ∈ F, c (A i) ↔ c (A j) := by
    apply constant_color hc (fun i => c (A i))
    intro i h j h' hcap
    obtain ⟨p,hp,hp'⟩ := hi i h j h' hcap
    exact (hs i h p hp).trans (hs j h' p hp').symm
  intro p hp q hq
  obtain ⟨i,h,hp⟩ := mem_biUnion.mp hp
  obtain ⟨j,h',hq⟩ := mem_biUnion.mp hq
  exact (hs i h p hp).symm.trans ((heq i h j h').trans (hs j h' q hq))

end Geometric

/-- Any connected finite union of geometric rods gives a finite spanning tree
through all prescribed points, of length at most the total counted by rod.
The prescribed points need not be endpoints or pairwise intersections. -/
theorem geometric_tree {ι : Type} (F : Finset ι) (a b : ι → Plane)
    (hc : IsConnected (rodUnion F a b)) (K : Finset Plane)
    (hk : ∀ p ∈ K, p ∈ rodUnion F a b) :
    ∃ V E, K ⊆ V ∧ GTree V E ∧ total E id ≤ ∑ j ∈ F, dist (a j) (b j) := by
  classical
  obtain ⟨V,hV,hKV,hmeet⟩ := Geometric.samples F a b K hk
  have ha (i) (hi : i ∈ F) := (hV i hi).1
  have hall (i) : ∃ E, i ∈ F → GTree (V i) E ∧ total E id ≤ dist (a i) (b i) := by
    by_cases hi : i ∈ F
    · obtain ⟨E,hE⟩ := Geometric.segment_tree (ha i hi) (hV i hi).2.2
      exact ⟨E,fun _ => hE⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  choose E hE using hall
  have ht (i) (hi : i ∈ F) := (hE i hi).1
  have hl := Geometric.merge hc ha hmeet ht
  have hn : (F.biUnion V).Nonempty := by
    obtain ⟨p,hp⟩ := hc.nonempty
    obtain ⟨i,hi,_⟩ := mem_rodUnion.mp hp
    exact ⟨a i,subset_biUnion_of_mem V hi (ha i hi)⟩
  have hend : Ends (F.biUnion V) (F.biUnion E) := by
    intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    obtain ⟨hp,hq⟩ := (ht i hi).rodEnds e he
    exact ⟨subset_biUnion_of_mem V hi hp,subset_biUnion_of_mem V hi hq⟩
  obtain ⟨T,hT,hsub⟩ := MST.extract hn hend.subset hl.connected
  refine ⟨_,T,hKV,hT,(hT.total_le hsub id).trans ((Geometric.union_total F E).trans ?_)⟩
  exact sum_le_sum (fun i hi => (hE i hi).2)

end GP
