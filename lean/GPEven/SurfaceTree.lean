import GP.CutFees
import GP.MotionBalance

/-!
# Summing the prescribed group increments on an arbitrary finite tree

We charge both ends of every rod. At vertex i the groups beyond all
neighbors are disjoint, and together with the group at i (if marked)
cover the universe. The two end charges of a rod are complementary.
This convention handles a marked internal vertex, a single edge and even
a single vertex without introducing leaf copies.
-/

noncomputable section
namespace GP.Even
open GP135 Finset Cut MST

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {r : Trial L}
variable {i j : ℕ}

/-- All labels on the side beyond j as seen from i. -/
def remote (r : Trial L) (i j : ℕ) : Finset L :=
  (marks r.K r.V r.E i j).biUnion r.B

theorem remote_compl (hr : r.Valid u) (ht : GTree r.V r.E) (he : Adj r.E i j) :
    remote r j i = univ \ remote r i j := by
  have hm : marks r.K r.V r.E j i = r.K \ marks r.K r.V r.E i j := by
    have h := marks_cover ht.spanning he hr.sub
    have d := marks_disjoint ht.spanning he r.K
    ext k
    rw [mem_sdiff]
    exact ⟨fun hk => ⟨marks_sub _ _ _ _ _ hk,disjoint_right.mp d hk⟩,fun hk =>
      (mem_union.mp (h.symm ▸ hk.1)).resolve_left hk.2⟩
  rw [remote,hm,hr.complement (marks_sub ..)]
  rfl

theorem remote_disjoint (hr : r.Valid u) (ht : GTree r.V r.E)
    (i : ℕ) {j k : ℕ} (hj : j ∈ neighbors r.E i) (hk : k ∈ neighbors r.E i) (hne : j ≠ k) :
    Disjoint (remote r i j) (remote r i k) :=
  hr.group_disjoint (marks_sub ..) (marks_sub ..)
    (disjoint_marks ht.spanning i r.K Subset.rfl hj hk hne)

theorem remote_biUnion (hr : r.Valid u) (ht : GTree r.V r.E) (hi : i ∈ r.V) :
    (neighbors r.E i).biUnion (remote r i) = (r.K.erase i).biUnion r.B := by
  unfold remote
  rw [← biUnion_biUnion,fan_marks ht.spanning hi hr.sub]

namespace FaceSum
variable {p : ℕ → Finset L → ℝ} {H : ℝ}

def own (r : Trial L) (p : ℕ → Finset L → ℝ) (i : ℕ) : ℝ :=
  if i ∈ r.K then p i (r.B i) else 0

def nodeLoss (r : Trial L) (p : ℕ → Finset L → ℝ) (H : ℝ) (i : ℕ) : ℝ :=
  -H - (own r p i + ∑ j ∈ neighbors r.E i, p i (remote r i j))

def rodLoss (r : Trial L) (p : ℕ → Finset L → ℝ) (H : ℝ) (i j : ℕ) : ℝ :=
  dist (r.z i) (r.z j) + H + (p i (remote r i j) + p j (remote r j i))

theorem own_sum (hr : r.Valid u) (p : ℕ → Finset L → ℝ) :
    ∑ i ∈ r.V, own r p i = ∑ i ∈ r.K, p i (r.B i) := by
  unfold own
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hr.sub]

theorem node_nonneg (hr : r.Valid u) (ht : GTree r.V r.E)
    (hp : ∀ i ∈ r.V, Rules H (p i)) (hi : i ∈ r.V) : 0 ≤ nodeLoss r p H i := by
  have hm := (hp i hi).biUnion (neighbors r.E i) (remote r i)
    (fun _ hj _ hk hne => remote_disjoint hr ht i hj hk hne)
  rw [remote_biUnion hr ht hi] at hm
  unfold nodeLoss own
  by_cases hk : i ∈ r.K
  · have hc := hr.complement (singleton_subset_iff.mpr hk)
    rw [sdiff_singleton_eq_erase,singleton_biUnion] at hc
    rw [if_pos hk]
    rw [hc] at hm
    linarith only [hm,(hp i hi).compl (r.B i)]
  · rw [if_neg hk,zero_add]
    rw [erase_eq_of_not_mem hk,hr.cover,(hp i hi).full] at hm
    exact sub_nonneg.mpr hm

theorem rod_eq (hr : r.Valid u) (ht : GTree r.V r.E)
    (hp : ∀ i ∈ r.V, Rules H (p i)) (he : Adj r.E i j) :
    rodLoss r p H i j = dist (r.z i) (r.z j) - (p j (remote r i j) - p i (remote r i j)) := by
  rw [rodLoss,remote_compl hr ht he]
  linarith only [(hp j (he.ends ht.ends).2).compl (remote r i j)]

omit [Fintype L] in
theorem rod_symm (r : Trial L) (p : ℕ → Finset L → ℝ) (H : ℝ) (i j : ℕ) :
    rodLoss r p H i j = rodLoss r p H j i := by
  unfold rodLoss
  rw [dist_comm,add_comm (p i _)]

theorem balance (hr : r.Valid u) (ht : GTree r.V r.E) (p : ℕ → Finset L → ℝ) (H : ℝ) :
    (∑ i ∈ r.V, nodeLoss r p H i) + (∑ e ∈ r.E, rodLoss r p H e.1 e.2) =
      r.T - (H + ∑ i ∈ r.K, p i (r.B i)) := by
  unfold nodeLoss rodLoss Trial.T total
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,own_sum hr]
  have he := ht.incident_sum (fun i j => p i (remote r i j))
  rw [sum_add_distrib] at he
  have hc : (r.E.card : ℝ) + 1 = r.V.card := by exact_mod_cast ht.card
  rw [he,← hc]
  ring

/-- Saturation in both directions of every rod and at every vertex. -/
structure Tight (r : Trial L) (p : ℕ → Finset L → ℝ) (H : ℝ) : Prop where
  rod : ∀ {i j}, Adj r.E i j →
    p j (remote r i j) - p i (remote r i j) = dist (r.z i) (r.z j)
  node : ∀ i ∈ r.V,
    own r p i + ∑ j ∈ neighbors r.E i, p i (remote r i j) = -H

theorem total_bound_adj (hr : r.Valid u) (ht : GTree r.V r.E)
    (hp : ∀ i ∈ r.V, Rules H (p i))
    (hl : ∀ {i j}, Adj r.E i j → ∀ U, p j U - p i U ≤ dist (r.z i) (r.z j)) :
    H + ∑ i ∈ r.K, p i (r.B i) ≤ r.T ∧
      (H + ∑ i ∈ r.K, p i (r.B i) = r.T → Tight r p H) := by
  have hn (i) (hi : i ∈ r.V) := node_nonneg hr ht hp hi
  have he (e) (he : e ∈ r.E) : 0 ≤ rodLoss r p H e.1 e.2 := by
    have ha : Adj r.E e.1 e.2 := Or.inl he
    rw [rod_eq hr ht hp ha]
    exact sub_nonneg.mpr (hl ha _)
  have hs := balance hr ht p H
  have h₁ := sum_nonneg hn
  have h₂ := sum_nonneg he
  refine ⟨sub_nonneg.mp (hs ▸ add_nonneg h₁ h₂),?_⟩
  intro heq
  have zn : ∑ i ∈ r.V, nodeLoss r p H i = 0 := by linarith only [h₁,h₂,hs,heq]
  have ze : ∑ e ∈ r.E, rodLoss r p H e.1 e.2 = 0 := by linarith only [h₁,h₂,hs,heq]
  have hze := (sum_eq_zero_iff_of_nonneg he).mp ze
  constructor
  · intro i j ha
    have hz : rodLoss r p H i j = 0 := by
      rcases ha with hm|hm
      · exact hze (i,j) hm
      · rw [rod_symm]
        exact hze (j,i) hm
    rw [rod_eq hr ht hp ha] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro i hi
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp zn i hi)).symm

theorem total_bound (hr : r.Valid u) (ht : GTree r.V r.E)
    (hp : ∀ i ∈ r.V, Rules H (p i))
    (hl : ∀ i ∈ r.V, ∀ j ∈ r.V, ∀ U, p j U - p i U ≤ dist (r.z i) (r.z j)) :
    H + ∑ i ∈ r.K, p i (r.B i) ≤ r.T ∧
      (H + ∑ i ∈ r.K, p i (r.B i) = r.T → Tight r p H) :=
  total_bound_adj hr ht hp (fun h => hl _ (h.ends ht.ends).1 _ (h.ends ht.ends).2)

omit [Fintype L] in
theorem Tight.node_unmarked (ht : Tight r p H) (hi : i ∈ r.I) :
    ∑ j ∈ neighbors r.E i, p i (remote r i j) = -H := by
  simpa only [own,if_neg (mem_sdiff.mp hi).2,zero_add] using ht.node i (mem_sdiff.mp hi).1

theorem Tight.child (ht : Tight r p H) (hr : r.Valid u) (t : GTree r.V r.E)
    (hp : ∀ i ∈ r.V, Rules H (p i)) (he : Adj r.E i j) :
    own r p j + ∑ k ∈ (neighbors r.E j).erase i, p j (remote r j k) = p j (remote r i j) := by
  have hj := (he.ends t.ends).2
  have hn := ht.node j hj
  rw [← sum_erase_add _ _ (mem_neighbors.mpr he.symm),remote_compl hr t he] at hn
  linarith only [hn,(hp j hj).compl (remote r i j)]

end FaceSum
end GP.Even
