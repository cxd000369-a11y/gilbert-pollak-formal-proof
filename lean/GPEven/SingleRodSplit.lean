import GPEven.Junction
import GPEven.SingleRodMarks

/-!
# A two-mark trial at an interior contact

On cutting the single rod both new trials keep the number of marks and
all original support coordinates. The defect is additive and each part
is bounded above by the original defect. This gives nonnegative defect
on both parts, even if only one part violates the equality conclusion.
-/
noncomputable section
namespace GP.Even.Single
open GP135 Finset MST Cut

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {r : Trial L}
    {W : Finset L} {i j : ℕ} {P : Pin L}

theorem all_marked (h : Selected u v W r) (hk : r.k = 2) : r.V ⊆ r.K := by
  have h₀ := h.full.count
  have hi : r.I = ∅ := card_eq_zero.mp (by omega)
  exact sdiff_eq_empty_iff_subset.mp hi

theorem two_marks (h : Selected u v W r) (hk : r.k = 2) (ha : Adj r.E i j) :
    r.K = {i,j} := by
  have hs := all_marked h hk
  obtain ⟨hi,hj⟩ := ha.ends h.tree.spanning.valid
  have he := adj_ne h.tree.spanning ha
  exact (eq_of_subset_of_card_le (insert_subset (hs hi) (singleton_subset_iff.mpr (hs hj)))
    (by rw [card_pair he]; exact hk.le)).symm

theorem far_single (h : Selected u v W r) (hk : r.k = 2) (ha : Adj r.E i j) :
    far r i j = {j} := by
  have he := two_marks h hk ha
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_inter.mpr ⟨by simp [he],side_self h.tree.spanning ha⟩,?_⟩
  intro l hl
  have hm : l ∈ r.K := (mem_inter.mp hl).1
  rw [he,mem_insert,mem_singleton] at hm
  exact hm.resolve_left (ne_of_mem_of_not_mem hl (not_far h.tree.spanning ha))

theorem part_size (h : Selected u v W r) (hk : r.k = 2) (ha : Adj r.E i j) (P : Pin L) :
    (part r i j P).k = r.k := by
  rw [part_k h.tree.spanning ha,far_single h hk ha,card_singleton,hk]

theorem cut_cost (h : Selected u v W r) (hk : r.k = 2) (g : Geom u v)
    (ha : Adj r.E i j) (hp : P.Valid u r.s r.x)
    (hz : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) :
    dist ((r.P j).pt r.x) (P.pt r.x) ≤
      edgeF u v W (r.P j) (r.B j) - edgeF u v W P (r.B j) := by
  have ht := h.tree.spanning
  have hv := part_valid h.toValid ht h.proper ha.symm hp
  have hmax := h.maxD _ hv (part_size h hk ha.symm _) rfl W h.parity
  have hh : (part r i j P).T ≤ R u v W (part r i j P) := by
    unfold defect at hmax
    linarith only [hmax,total_parts ht ha hz,required_parts h.toValid g h.parity ht ha hp]
  rw [part_T ht ha,part_R g h.parity ht ha hp,far_single h hk ha] at hh
  have hj : j ∈ r.K := by simp [two_marks h hk ha]
  rw [← h.placed j hj,dist_comm]
  simp only [due,fee,sum_singleton,singleton_biUnion] at hh
  exact (le_add_of_nonneg_right (total_nonneg _ _)).trans hh

theorem bad_used (h : Selected u v W r) (hk : r.k = 2) (ha : Adj r.E i j)
    (hp : P.Valid u r.s r.x) (hb : Bad u v W (part r i j P)) :
    ends P ∪ ends (r.P j) = r.s := by
  have hv := part_valid h.toValid h.tree.spanning h.proper ha hp
  have he := used_full h.toTop hv (part_size h hk ha _) rfl hb
  have hm : (part r i j P).K = {i,j} := by
    change insert i (far r i j) = _
    rw [far_single h hk ha]
  rw [used_pair hm] at he
  change ends (Function.update r.P i P i) ∪ ends (Function.update r.P i P j) = _ at he
  rwa [Function.update_self,Function.update_of_ne (adj_ne h.tree.spanning ha).symm] at he

theorem bad_triangle (h : Selected u v W r) (hk : r.k = 2) (g : Geom u v)
    (hs : EdgeStrict u v) (ha : Adj r.E i j) (hp : P.Valid u r.s r.x)
    (hz : P.pt r.x ∈ segment ℝ (r.z i) (r.z j))
    (hi : r.z i ≠ P.pt r.x) (hj : r.z j ≠ P.pt r.x)
    (hb : Bad u v W (part r i j P)) : ∃ a b c, Drawn u r.s r.x a b c ∧ r.s = {a,b,c} := by
  have he := two_marks h hk ha
  have hmi : i ∈ r.K := by simp [he]
  have hmj : j ∈ r.K := by simp [he]
  rw [h.placed _ hmi] at hi
  rw [h.placed _ hmj] at hj
  have hj' := incomparable hs h.parity h.spaced (h.pin _ hmj) hp hj (cut_cost h hk g ha hp hz)
  rw [segment_symm] at hz
  have hi' := incomparable hs h.parity h.spaced (h.pin _ hmi) hp hi (cut_cost h hk g ha.symm hp hz)
  exact force_triangle (h.pin _ hmi) (h.pin _ hmj) hp ((used_pair he).symm.trans h.used)
    (bad_used h hk ha hp hb) hj'.2 hi'.1 hi'.2

end GP.Even.Single
