import GPEven.ZigMetric
import GP.MST

/-!
# Recovering the actual bottleneck, including a strict gap

For any positive separated ultrametric, all terminal paths dominate its
prescribed distances. With the single-cut data the path in index order
attains the matching upper bound on every interval.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset MST

variable {L : Type} {X : Finset Plane} {x y : Plane} {V : Finset Plane} {w : ℝ}
    {j n a b c d : ℕ} {r t : ℝ}

/-- A prescribed ultrametric is a lower bound on every actual path. -/
theorem route_bound (u : Ultra L) (f : ↥X → L)
    (hl : ∀ i k : X, u.d (f i) (f k) ≤ dist i.val k.val)
    (e : Route (X ×ˢ X) x y V w) (hx : x ∈ X) (hy : y ∈ X) :
    u.d (f ⟨x,hx⟩) (f ⟨y,hy⟩) ≤ w := by
  induction e with
  | stay z => rw [u.self]
  | @edge z v p _ _ ha _ _ ih =>
    have hv := (ha.ends (Subset.refl _)).2
    exact (u.tri _ _ (f ⟨v,hv⟩)).trans
      (max_le_max (hl ⟨z,hx⟩ ⟨v,hv⟩) (ih hv hy))

theorem geoUltra_bound (u : Ultra L) (f : ↥X → L)
    (hl : ∀ i k : X, u.d (f i) (f k) ≤ dist i.val k.val) (i k : X) :
    u.d (f i) (f k) ≤ (geoUltra X).d i k := by
  obtain ⟨_,_,e⟩ := (geoUltra_isLeast i k).1
  exact route_bound u f hl e i.property k.property

/-- The prescribed distances of (1.5) at any positive scale. -/
def scaled (n j : ℕ) (hr : 0 < r) (ht : 0 ≤ t) : Ultra (Fin n) where
  d i k := r * sep j t i k
  self i := by rw [sep_self,mul_zero]
  symm i k := by rw [sep_symm]
  pos := by
    intro i k h
    exact mul_pos hr (zero_lt_one.trans_le (one_le_sep j ht (mt Fin.ext h)))
  tri i k l := by
    rw [←mul_max_of_nonneg _ _ hr.le]
    exact mul_le_mul_of_nonneg_left (sep_tri j ht i k l) hr.le

theorem sep_mono (j : ℕ) (ht : 0 ≤ t) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    sep j t b c ≤ sep j t a d := by
  by_cases h : b = c
  · rw [h,sep_self]
    exact sep_nonneg _ _ _ _
  rw [sep, if_neg h, sep, if_neg (show a ≠ d by omega)]
  split_ifs <;> first | omega | exact le_rfl | exact one_le_gap ht

theorem via_neighbors (u : Ultra (Fin n)) (j : ℕ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (step : ∀ i (h : i+1 < n), u.d ⟨i,by omega⟩ ⟨i+1,h⟩ ≤ r * sep j t i (i+1))
    (a b : Fin n) :
    u.d a b ≤ r * sep j t a b := by
  wlog h : a.val ≤ b.val generalizing a b
  · rw [u.symm,sep_symm]
    exact this b a (by omega)
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  change a ≤ b at h
  change u.d ⟨a,ha⟩ ⟨b,hb⟩ ≤ r * sep j t a b
  induction b, h using Nat.le_induction with
  | base => rw [u.self,sep_self,mul_zero]
  | succ b hab ih =>
    refine (u.tri _ _ ⟨b,by omega⟩).trans (max_le ?_ (step b hb |>.trans ?_))
    · exact (ih (by omega)).trans
        (mul_le_mul_of_nonneg_left (sep_mono j ht le_rfl hab (Nat.le_succ b)) hr)
    · exact mul_le_mul_of_nonneg_left (sep_mono j ht hab (Nat.le_succ b) le_rfl) hr

/-- Every pair has the claimed actual bottleneck, after arbitrary relabelling
and similarity. The scale is free and the cut can be at either end. -/
theorem real_bottleneck (p : Fin n ≃ ↥X) (j : ℕ) (hr : 0 < r) (ht : 0 ≤ t)
    (hp : ∀ a b, dist (p a).val (p b).val = r * dist (point j t a.val) (point j t b.val))
    (a b : Fin n) :
    (geoUltra X).d (p a) (p b) = r * sep j t a b := by
  let u : Ultra (Fin n) :=
    { d := fun a b => (geoUltra X).d (p a) (p b)
      self := fun _ => (geoUltra X).self _
      symm := fun _ _ => (geoUltra X).symm _ _
      pos := fun h => (geoUltra X).pos (fun e => h (p.injective e))
      tri := fun _ _ _ => (geoUltra X).tri _ _ _ }
  apply le_antisymm
  · refine via_neighbors u j hr.le ht ?_ a b
    intro i hi
    have he := hp ⟨i,by omega⟩ ⟨i+1,hi⟩
    simp only [chord_step] at he
    exact (geoUltra_le _ _).trans_eq he
  have lower : ∀ a b : X, (scaled n j hr ht).d (p.symm a) (p.symm b) ≤ dist a.val b.val := by
    intro i k
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨k,rfl⟩ := p.surjective k
    rw [p.symm_apply_apply,p.symm_apply_apply,hp]
    exact mul_le_mul_of_nonneg_left (point_dist j ht _ _) hr.le
  have h := geoUltra_bound _ _ lower (p a) (p b)
  rwa [p.symm_apply_apply,p.symm_apply_apply] at h

end GP.Zig
