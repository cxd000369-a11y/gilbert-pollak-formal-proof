import GPEven.HullCount

/-!
# Elementary orientation tests on the full wall

The wall records every support on a supporting line. If exactly two wall
points maximize a linear form and elementary sides are saturated, their
segment is drawn. A supporting functional on the wall is automatically
bounded above by the same maximum at every remaining support.
-/
noncomputable section
namespace GP.Even.Rim
open GP135 Motion Hull Finset MST
open scoped RealInnerProductSpace

def area (a b c : Plane) : ℝ := cross (b-a) (c-a)

theorem cycle (a b c : Plane) : area a b c = area b c a := by
  simp only [area,cross,PiLp.sub_apply]
  ring

theorem swap (a b c : Plane) : area a b c = -area a c b := by
  simp only [area,cross]
  ring

@[simp] theorem area_left (a b : Plane) : area a b a = 0 := by simp [area,cross]
@[simp] theorem area_right (a b : Plane) : area a b b = 0 := by simp [area,cross,mul_comm]

def normal (a b : Plane) := innerₗ Plane (spin (b-a))

theorem area_form (a b c : Plane) : area a b c = normal a b c - normal a b a := by
  rw [area,cross_inner,inner_sub_right]
  rfl

theorem normal_ne {a b : Plane} (hn : a ≠ b) : normal a b ≠ 0 := by
  have hv : spin (b-a) ≠ 0 := by
    intro he
    have h0 : spin (0 : Plane) = 0 := by ext i; fin_cases i <;> simp [spin]
    exact hn (sub_eq_zero.mp (spin_inj (he.trans h0.symm))).symm
  intro he
  have h : normal a b (spin (b-a)) = ‖spin (b-a)‖^2 := real_inner_self_eq_norm_sq (spin (b-a))
  rw [he,LinearMap.zero_apply] at h
  exact (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne h

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {a b c d : L} {z : Plane} {f : Form} {u : Ultra L}

theorem wall_not_const (hz : InsideAll s x z) (hf : f ≠ 0) {m : ℝ}
    (hh : ∀ i ∈ wall s x, f (x i) = m) : False := by
  obtain ⟨a,ha,ha'⟩ := hz.wall f hf
  obtain ⟨b,hb,hb'⟩ := hz.wall (-f) (neg_ne_zero.mpr hf)
  rw [LinearMap.neg_apply,LinearMap.neg_apply,hh _ hb] at hb'
  rw [hh _ ha] at ha'
  exact (not_lt_of_ge ha'.le) (neg_lt_neg_iff.mp hb')

theorem wall_bounds (hf : f ≠ 0) {m : ℝ} (hh : ∀ i ∈ wall s x, f (x i) ≤ m) :
    ∀ i ∈ s, f (x i) ≤ m := by
  intro i hi
  obtain ⟨j,hj,hm⟩ := exists_wall_max (x := x) ⟨i,hi⟩ hf
  exact (hm _ hi).trans (hh _ hj)

theorem no_outside (hw : (wall s x).Nonempty) (hi : a ∈ s) (h : x a ∈ StrictOutside (wall s x) x) : False := by
  obtain ⟨f,hf⟩ := h
  by_cases hn : f = 0
  · obtain ⟨j,hj⟩ := hw
    simpa [hn] using hf _ hj
  obtain ⟨j,hj,hmax⟩ := exists_wall_max (x := x) ⟨a,hi⟩ hn
  exact (not_lt_of_ge (hmax a hi)) (hf j hj)

theorem edge_of_support (hx : Spaced u s x) (ht : TightSet u s x E) (hs : Saturated s E x)
    (ha : a ∈ wall s x) (hb : b ∈ wall s x) (hn : a ≠ b)
    (hf : f ≠ 0) (he : f (x b) = f (x a))
    (hl : ∀ i ∈ wall s x, i ≠ a → i ≠ b → f (x i) < f (x a)) :
    dist (x a) (x b) = u.d a b := by
  have ma := wall_subset s x ha
  have mb := wall_subset s x hb
  have hmax : ∀ i ∈ s, f (x i) ≤ f (x a) := by
    apply wall_bounds hf
    intro i hi
    by_cases h1 : i = a
    · rw [h1]
    by_cases h2 : i = b
    · rw [h2,he]
    exact (hl i hi h1 h2).le
  apply (ht.2.2 _ ma _ mb hn).mpr
  apply hs.two ma mb (fun h => hn (hx.injOn ma mb h)) hf hmax he
  intro k hk hk'
  by_contra! h
  have hkw := mem_wall.mpr ⟨hk,f,hf,fun j hj => (hmax _ hj).trans_eq hk'.symm⟩
  exact (hl k hkw h.1 h.2).ne hk'

theorem line_not_flat (hz : InsideAll s x z) (hab : x a ≠ x b)
    (hh : ∀ k ∈ wall s x, area (x a) (x b) (x k) = 0) : False := by
  apply wall_not_const hz (normal_ne hab) (m := normal (x a) (x b) (x a))
  intro i hi
  exact sub_eq_zero.mp ((area_form _ _ _).symm.trans (hh i hi))

variable [DecidableEq L]

theorem tight_pair (hx : Spaced u s x) (ht : TightSet u s x E) (hs : Saturated s E x)
    (hw : wall s x = {a,b,c,d}) (hab : a ≠ b)
    (hp : 0 < area (x a) (x b) (x c) * area (x a) (x b) (x d)) :
    dist (x a) (x b) = u.d a b := by
  let A := area (x a) (x b) (x c)
  let f : Form := (-A) • normal (x a) (x b)
  have hd (k : L) : f (x k) - f (x a) = -A * area (x a) (x b) (x k) := by
    rw [area_form]
    simp only [f,LinearMap.smul_apply,smul_eq_mul,mul_sub]
  have he : f (x b) = f (x a) := sub_eq_zero.mp (by rw [hd,area_right,mul_zero])
  have hl : f (x d) < f (x a) := by
    rw [← sub_neg,hd,neg_mul]
    exact neg_neg_of_pos hp
  have hn : f ≠ 0 := by intro h; simp [h] at hl
  apply edge_of_support hx ht hs (by simp [hw]) (by simp [hw]) hab hn he
  intro k hk ha hb
  simp only [hw,mem_insert,mem_singleton,ha,hb,false_or] at hk
  rcases hk with rfl|rfl
  · rw [← sub_neg,hd,neg_mul]
    exact neg_neg_of_pos (mul_self_pos.mpr (left_ne_zero_of_mul hp.ne'))
  exact hl

theorem triple_ne (hx : Spaced u s x) (hz : InsideAll s x z) (hw : wall s x = {a,b,c})
    (hab : a ≠ b) : area (x a) (x b) (x c) ≠ 0 := by
  intro he
  have hne : x a ≠ x b := fun h => hab (hx.injOn (wall_subset s x (by simp [hw]))
    (wall_subset s x (by simp [hw])) h)
  apply line_not_flat hz hne
  intro i hi
  simp only [hw,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> simp [he]

end GP.Even.Rim
