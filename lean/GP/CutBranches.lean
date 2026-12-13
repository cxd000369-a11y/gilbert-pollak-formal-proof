import GP.CutGraph
import GP.Rod

/-! Finite partitions by branches and the number of marks behind a rod. -/

noncomputable section
namespace GP.Cut
open GP135 Finset MST

variable {V K : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k l : ℕ}

def marks (K V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) : Finset ℕ :=
  K ∩ side V E i j

theorem marks_sub (K V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) :
    marks K V E i j ⊆ K := inter_subset_left

theorem marks_disjoint (t : Spanning V E) (h : Adj E i j) (K : Finset ℕ) :
    Disjoint (marks K V E i j) (marks K V E j i) :=
  (side_disjoint t h).mono inter_subset_right inter_subset_right

theorem marks_cover (t : Spanning V E) (h : Adj E i j) (hk : K ⊆ V) :
    marks K V E i j ∪ marks K V E j i = K := by
  rw [marks,marks,← inter_union_distrib_left,side_cover t h,inter_eq_left.mpr hk]

theorem marks_card (t : Spanning V E) (h : Adj E i j) (hk : K ⊆ V) :
    (marks K V E i j).card + (marks K V E j i).card = K.card := by
  rw [← card_union_of_disjoint (marks_disjoint t h K), marks_cover t h hk]

theorem fan_sides (t : Spanning V E) (hi : i ∈ V) :
    (neighbors E i).biUnion (side V E i) = V.erase i := by
  ext k
  constructor
  · intro hk
    obtain ⟨j,hj,hk⟩ := mem_biUnion.mp hk
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hk (side_excl t (mem_neighbors.mp hj)),
      side_subset _ _ _ _ hk⟩
  intro hk
  obtain ⟨hne,hk⟩ := mem_erase.mp hk
  obtain ⟨j,hj,h⟩ := side_exists t hi hk hne
  exact mem_biUnion.mpr ⟨j,mem_neighbors.mpr hj,h⟩

theorem fan_limbs (t : Spanning V E) (hi : i ∈ V) :
    (neighbors E i).biUnion (limb V E i) = E := by
  ext e
  constructor
  · intro he
    obtain ⟨j,_,he⟩ := mem_biUnion.mp he
    exact limb_subset _ _ _ _ he
  intro he
  obtain ⟨j,hj,h⟩ := limb_exists t hi he
  exact mem_biUnion.mpr ⟨j,mem_neighbors.mpr hj,h⟩

theorem fan_marks (t : Spanning V E) (hi : i ∈ V) (hk : K ⊆ V) :
    (neighbors E i).biUnion (marks K V E i) = K.erase i := by
  unfold marks
  rw [← inter_biUnion,fan_sides t hi,inter_erase,inter_eq_left.mpr hk]

theorem disjoint_limbs (t : Spanning V E) (i : ℕ) {S : Finset ℕ} (hs : S ⊆ neighbors E i) :
    (S : Set ℕ).PairwiseDisjoint (limb V E i) :=
  fun _ hj _ hk hne =>
    limb_disjoint t (mem_neighbors.mp (hs hj)) (mem_neighbors.mp (hs hk)) hne

theorem disjoint_marks (t : Spanning V E) (i : ℕ) (K : Finset ℕ) {S : Finset ℕ}
    (hs : S ⊆ neighbors E i) : (S : Set ℕ).PairwiseDisjoint (marks K V E i) :=
  fun _ hj _ hk hne => (sibling_disjoint t (mem_neighbors.mp (hs hj))
    (mem_neighbors.mp (hs hk)) hne).mono inter_subset_right inter_subset_right

theorem fan_total (t : Spanning V E) (hi : i ∈ V) (z : ℕ → Plane) :
    ∑ j ∈ neighbors E i, total (limb V E i j) z = total E z := by
  unfold total
  rw [← sum_biUnion (disjoint_limbs t i Subset.rfl), fan_limbs t hi]

theorem fan_sum (t : Spanning V E) (hi : i ∈ V) (hk : K ⊆ V) (g : ℕ → ℝ) :
    ∑ j ∈ neighbors E i, ∑ k ∈ marks K V E i j, g k = ∑ k ∈ K.erase i, g k := by
  rw [← sum_biUnion (disjoint_marks t i K Subset.rfl), fan_marks t hi hk]

/-- Deleting the incoming neighbor lists the children of a non-root node. -/
theorem child_marks (t : Spanning V E) (h : Adj E i j) (hk : K ⊆ V) :
    ((neighbors E j).erase i).biUnion (marks K V E j) = (marks K V E i j).erase j := by
  ext k
  constructor
  · intro hm
    obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hm
    obtain ⟨hne,hl⟩ := mem_erase.mp hl
    obtain ⟨hkm,hks⟩ := mem_inter.mp hm
    have ha := mem_neighbors.mp hl
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hks (side_excl t ha),
      mem_inter.mpr ⟨hkm, (side_strict t h ha hne).1 hks⟩⟩
  intro hm
  obtain ⟨hne,hm⟩ := mem_erase.mp hm
  have hkm : k ∈ K.erase j := mem_erase.mpr ⟨hne,marks_sub _ _ _ _ _ hm⟩
  rw [← fan_marks t (h.ends t.valid).2 hk] at hkm
  obtain ⟨l,hl,hk'⟩ := mem_biUnion.mp hkm
  have hli : l ≠ i := by
    rintro rfl
    exact disjoint_left.mp (marks_disjoint t h K) hm hk'
  exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨hli,hl⟩,hk'⟩

theorem child_limbs (t : Spanning V E) (h : Adj E i j) :
    ((neighbors E j).erase i).biUnion (limb V E j) = (limb V E i j).erase (rod E i j) := by
  ext e
  constructor
  · intro he
    obtain ⟨l,hl,he⟩ := mem_biUnion.mp he
    obtain ⟨hne,hl⟩ := mem_erase.mp hl
    have hx : e ∈ E := limb_subset _ _ _ _ he
    rw [← limb_union_strip t h.symm] at hx
    exact (mem_union.mp hx).resolve_left
      (disjoint_left.mp (limb_disjoint t (mem_neighbors.mp hl) h.symm hne) he)
  intro he
  have he' : e ∈ E := limb_subset _ _ _ _ (mem_of_mem_erase he)
  obtain ⟨l,hl,hlimb⟩ := limb_exists t (h.ends t.valid).2 he'
  have hne : l ≠ i := by
    rintro rfl
    exact disjoint_left.mp (limb_disjoint_strip t h.symm) hlimb he
  exact mem_biUnion.mpr ⟨l, mem_erase.mpr ⟨hne,mem_neighbors.mpr hl⟩, hlimb⟩

theorem marks_nonempty (t : Spanning V E)
    (hd : ∀ a ∈ V \ K, 3 ≤ (neighbors E a).card) (h : Adj E i j) :
    (marks K V E i j).Nonempty := by
  suffices ∀ S : Finset ℕ, ∀ a b, Adj E a b → side V E a b = S →
      (marks K V E a b).Nonempty from this _ _ _ h rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a b hab eq
    by_cases hm : b ∈ K
    · exact ⟨b,mem_inter.mpr ⟨hm,side_self t hab⟩⟩
    have hb := hd b (mem_sdiff.mpr ⟨(hab.ends t.valid).2, hm⟩)
    obtain ⟨c,hc,hca⟩ := exists_mem_ne (show 1 < (neighbors E b).card from by omega) a
    have hbc := mem_neighbors.mp hc
    have hs := side_strict t hab hbc hca
    obtain ⟨x,hx⟩ := ih _ (eq ▸ hs) b c hbc rfl
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hs.1 (mem_inter.mp hx).2⟩⟩

/-- There are two marks past a branching endpoint.  If the endpoint is
itself marked, one more incident rod besides the incoming rod suffices. -/
theorem marks_two (t : Spanning V E)
    (hd : ∀ a ∈ V \ K, 3 ≤ (neighbors E a).card) (h : Adj E i j)
    (hj : 2 ≤ (neighbors E j).card) :
    2 ≤ (marks K V E i j).card := by
  have hi := mem_neighbors.mpr h.symm
  have hc := card_erase_add_one hi
  have hx (k) (hk : k ∈ (neighbors E j).erase i) :
      ∃ a ∈ marks K V E j k, a ∈ marks K V E i j := by
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    have hjk := mem_neighbors.mp hk
    obtain ⟨a,ha⟩ := marks_nonempty t hd hjk
    exact ⟨a,ha,mem_inter.mpr ⟨(mem_inter.mp ha).1,
      (side_strict t h hjk hne).1 (mem_inter.mp ha).2⟩⟩
  apply one_lt_card.mpr
  by_cases hm : j ∈ K
  · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((neighbors E j).erase i).card from by omega)
    obtain ⟨a,ha,hma⟩ := hx k hk
    refine ⟨a,hma,j,mem_inter.mpr ⟨hm,side_self t h⟩,?_⟩
    exact ne_of_mem_of_not_mem (mem_inter.mp ha).2
      (side_excl t (mem_neighbors.mp (mem_of_mem_erase hk)))
  · have hj' := hd j (mem_sdiff.mpr ⟨(h.ends t.valid).2,hm⟩)
    obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp
      (show 1 < ((neighbors E j).erase i).card from by omega)
    obtain ⟨a,ha,hma⟩ := hx k hk
    obtain ⟨b,hb,hmb⟩ := hx l hl
    refine ⟨a,hma,b,hmb,?_⟩
    exact ne_of_mem_of_not_mem ha
      (disjoint_right.mp (disjoint_marks t j K (erase_subset _ _) hk hl hkl) hb)

end GP.Cut
