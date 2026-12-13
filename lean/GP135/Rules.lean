import GP135.Geometry

/-! GP 135, §1 vertex hypotheses and §5 barycentric preservation. -/
noncomputable section
namespace GP135
open Finset

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Exactly the pointwise §1 rules, with the two-set version of superadditivity. -/
structure Rules (H : ℝ) (p : Finset L → ℝ) : Prop where
  empty : p ∅ = 0
  nonpos : ∀ A, p A ≤ 0
  full : p univ = -H
  compl : ∀ A, p A + p (univ \ A) = -H
  union : ∀ A B, Disjoint A B → p A + p B ≤ p (A ∪ B)

/-- In particular this covers the empty family and arbitrarily many children. -/
theorem Rules.biUnion {H : ℝ} {p : Finset L → ℝ} (hp : Rules H p)
    {ι : Type*} (s : Finset ι) (A : ι → Finset L)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    ∑ i ∈ s, p (A i) ≤ p (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.empty]
  | @insert a s ha ih =>
    rw [sum_insert ha, Finset.biUnion_insert]
    have hsub := ih (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    refine le_trans (add_le_add le_rfl hsub) (hp.union _ _ ?_)
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx'
    have hne : a ≠ j := by rintro rfl; exact ha hj
    exact Finset.disjoint_left.mp
      (hd a (mem_insert_self _ _) j (mem_insert_of_mem hj) hne) hx hxj

abbrev DataAtVertices (L : Type*) := Finset L → Fin 3 → ℝ

def potential (b : Tri) (a : DataAtVertices L) (A : Finset L) (x : Plane) : ℝ :=
  extend b (a A) x

/-- The coefficients depend only on the point. They are shared by all groups. -/
theorem extend_rules {b : Tri} {a : DataAtVertices L} {H : ℝ}
    (hv : ∀ i, Rules H (fun A => a A i)) {x : Plane} (hx : Inside b x) :
    Rules H (fun A => potential b a A x) := by
  have hconst (c : ℝ) : ∑ i, b.coord i x * c = c := by
    rw [← sum_mul, b.sum_coord_apply_eq_one, one_mul]
  constructor
  · simp only [potential, extend_apply]
    exact (sum_congr rfl fun i _ => congrArg (b.coord i x * ·) (hv i).empty).trans
      (hconst 0)
  · intro A
    simp only [potential, extend_apply]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hx i) ((hv i).nonpos A)
  · simp only [potential, extend_apply]
    exact (sum_congr rfl fun i _ => congrArg (b.coord i x * ·) (hv i).full).trans
      (hconst (-H))
  · intro A
    simp only [potential, extend_apply, ← sum_add_distrib, ← mul_add]
    exact (sum_congr rfl fun i _ => congrArg (b.coord i x * ·) ((hv i).compl A)).trans
      (hconst (-H))
  · intro A B hab
    simp only [potential, extend_apply, ← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hv i).union A B hab) (hx i)

theorem extend_biUnion {b : Tri} {a : DataAtVertices L} {H : ℝ}
    (hv : ∀ i, Rules H (fun A => a A i)) {x : Plane} (hx : Inside b x)
    {ι : Type*} [Fintype ι] (A : ι → Finset L)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∑ i, potential b a (A i) x ≤ potential b a (univ.biUnion A) x :=
  (extend_rules hv hx).biUnion univ A (fun _ _ _ _ h => hd h)

end GP135
