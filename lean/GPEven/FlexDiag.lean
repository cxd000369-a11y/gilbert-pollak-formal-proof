import GPEven.FlexJoint
import GPEven.ZigFrame

/-!
# Varying the squared length of a diagonal

Take the first diagonal as the horizontal axis and change its squared
length by `w`. An off-axis vertex can be moved continuously so that both
of its distances to the ends of the diagonal are unchanged.
-/
noncomputable section
namespace GP.Even.Flex
open GP135 Motion Filter Topology

variable {a b c d x y : Plane} {l w : ℝ}

def axis (l : ℝ) : Plane := !₂[l,0]

@[simp] theorem axis_x (l : ℝ) : axis l 0 = l := rfl
@[simp] theorem axis_y (l : ℝ) : axis l 1 = 0 := rfl

theorem axis_dist_sq (l : ℝ) : dist 0 (axis l) ^ 2 = l ^ 2 := by
  rw [Zig.dist_sq]
  simp

def align (a c x : Plane) : Plane :=
  Zig.rot ((c 0 - a 0)/dist a c) ((c 1 - a 1)/dist a c) (x-a)

theorem align_dist (h : 0 < dist a c) (x y : Plane) :
    dist (align a c x) (align a c y) = dist x y := by
  have he : ((c 0-a 0)/dist a c)^2 + ((c 1-a 1)/dist a c)^2 = 1 := by
    rw [div_pow,div_pow,←add_div,←Zig.dist_sq,div_self (pow_ne_zero _ h.ne')]
  rw [align,align,Zig.rot_dist he,dist_sub_right]

theorem align_a (a c : Plane) : align a c a = 0 := by
  ext k
  fin_cases k <;> simp [align,Zig.rot]

theorem align_c (h : 0 < dist a c) : align a c c = axis (dist a c) := by
  ext k
  fin_cases k
  · change align a c c 0 = dist a c
    rw [align,Zig.rot_x,PiLp.sub_apply,PiLp.sub_apply,div_mul_eq_mul_div,
      div_mul_eq_mul_div,←add_div,div_eq_iff h.ne']
    linarith only [Zig.dist_sq a c]
  · change align a c c 1 = 0
    rw [align,Zig.rot_y,PiLp.sub_apply,PiLp.sub_apply,div_mul_eq_mul_div,
      div_mul_eq_mul_div,mul_comm (c 1-a 1),sub_self]

theorem align_off (h : 0 < dist a c) (hx : cross (c-a) (x-a) ≠ 0) :
    align a c x 1 ≠ 0 := by
  rw [align,Zig.rot_y,div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div]
  exact div_ne_zero hx h.ne'

def alongDiag (l : ℝ) (x : Plane) (w : ℝ) := (l*x 0 + w/2) / Real.sqrt (l^2 + w)
def heightSq (l : ℝ) (x : Plane) (w : ℝ) := x 0 ^ 2 + x 1 ^ 2 - alongDiag l x w ^ 2
def aboveDiag (l : ℝ) (x : Plane) (w : ℝ) :=
  if 0 ≤ x 1 then Real.sqrt (heightSq l x w) else -Real.sqrt (heightSq l x w)
def rebuild (l : ℝ) (x : Plane) (w : ℝ) : Plane := !₂[alongDiag l x w,aboveDiag l x w]

@[simp] theorem rebuild_x (l : ℝ) (x : Plane) (w : ℝ) :
    rebuild l x w 0 = alongDiag l x w := rfl
@[simp] theorem rebuild_y (l : ℝ) (x : Plane) (w : ℝ) :
    rebuild l x w 1 = aboveDiag l x w := rfl

theorem along_zero (hl : 0 < l) (x : Plane) : alongDiag l x 0 = x 0 := by
  simp only [alongDiag,add_zero,zero_div,Real.sqrt_sq hl.le]
  rw [mul_comm,mul_div_cancel_right₀ _ hl.ne']

theorem height_zero (hl : 0 < l) (x : Plane) : heightSq l x 0 = x 1 ^ 2 := by
  rw [heightSq,along_zero hl,add_sub_cancel_left]

theorem above_zero (hl : 0 < l) (x : Plane) : aboveDiag l x 0 = x 1 := by
  rw [aboveDiag,height_zero hl,Real.sqrt_sq_eq_abs]
  split
  · exact abs_of_nonneg ‹_›
  rw [abs_of_neg (lt_of_not_ge ‹_›),neg_neg]

theorem along_cont (hl : 0 < l) (x : Plane) : ContinuousAt (alongDiag l x) 0 := by
  unfold alongDiag
  exact (continuousAt_const.add (continuousAt_id.div_const _)).div
    (continuousAt_const.add continuousAt_id).sqrt (by simpa [Real.sqrt_sq hl.le] using hl.ne')

theorem height_cont (hl : 0 < l) (x : Plane) : ContinuousAt (heightSq l x) 0 :=
  continuousAt_const.sub ((along_cont hl x).pow 2)

theorem above_cont (hl : 0 < l) (x : Plane) : ContinuousAt (aboveDiag l x) 0 := by
  unfold aboveDiag
  by_cases hx : 0 ≤ x 1
  · simp only [if_pos hx]
    exact (height_cont hl x).sqrt
  simp only [if_neg hx]
  exact (height_cont hl x).sqrt.neg

theorem along_eq (hw : 0 < l^2 + w) (x : Plane) :
    alongDiag l x w * Real.sqrt (l^2 + w) = l*x 0 + w/2 :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr hw).ne'

theorem above_sq (hh : 0 ≤ heightSq l x w) :
    aboveDiag l x w ^ 2 = x 0 ^ 2 + x 1 ^ 2 - alongDiag l x w ^ 2 := by
  unfold aboveDiag
  split <;> simp only [neg_sq,Real.sq_sqrt hh] <;> rfl

theorem rebuild_sides (hw : 0 < l^2 + w) (hh : 0 ≤ heightSq l x w) :
    dist 0 (rebuild l x w) = dist 0 x ∧
    dist (rebuild l x w) (axis (Real.sqrt (l^2 + w))) = dist x (axis l) := by
  constructor
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [Zig.dist_sq,Zig.dist_sq]
    simp only [PiLp.zero_apply,sub_zero,rebuild_x,rebuild_y,above_sq hh]
    ring
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Zig.dist_sq,Zig.dist_sq]
  simp only [axis_x,axis_y,rebuild_x,rebuild_y,zero_sub,neg_sq,above_sq hh]
  linarith only [along_eq hw x,Real.sq_sqrt hw.le]

theorem height_small (hl : 0 < l) (hx : x 1 ≠ 0) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 < heightSq l x w :=
  continuousAt_const.eventually_lt (height_cont hl x)
    (by rw [height_zero hl]; exact sq_pos_of_ne_zero hx)

theorem dist_small (hl : 0 < l) {u : ℝ} (hu : 0 ≤ u) (hd : u < dist x y) :
    ∀ᶠ w in 𝓝 (0:ℝ), u < dist (rebuild l x w) (rebuild l y w) := by
  have hc : ContinuousAt (fun w => dist (rebuild l x w) (rebuild l y w) ^ 2) 0 := by
    simp only [Zig.dist_sq,rebuild_x,rebuild_y]
    exact (((along_cont hl y).sub (along_cont hl x)).pow 2).add
      (((above_cont hl y).sub (above_cont hl x)).pow 2)
  have h : u ^ 2 < dist (rebuild l x 0) (rebuild l y 0) ^ 2 := by
    rw [Zig.dist_sq]
    simp only [rebuild_x,rebuild_y,along_zero hl,above_zero hl]
    rw [←Zig.dist_sq]
    exact (sq_lt_sq₀ hu dist_nonneg).mpr hd
  filter_upwards [continuousAt_const.eventually_lt hc h] with w hw
  exact (sq_lt_sq₀ hu dist_nonneg).mp hw

theorem sides_small (h : 0 < dist a c) (hx : cross (c-a) (x-a) ≠ 0) :
    ∀ᶠ w in 𝓝 (0:ℝ),
      dist 0 (rebuild (dist a c) (align a c x) w) = dist a x ∧
      dist (rebuild (dist a c) (align a c x) w) (axis (Real.sqrt ((dist a c)^2 + w))) =
        dist x c := by
  have hw : ∀ᶠ w in 𝓝 (0:ℝ), 0 < (dist a c)^2 + w :=
    continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id)
      (by simpa using sq_pos_of_pos h)
  filter_upwards [hw,height_small h (align_off h hx)] with w hw hh
  obtain ⟨hp,hq⟩ := rebuild_sides hw hh.le
  rw [←align_a a c,align_dist h,align_a] at hp
  rw [←align_c h,align_dist h] at hq
  exact ⟨hp,hq⟩

theorem stretch {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hac : u < dist a c) (hbd : v < dist b d)
    (hop : cross (c-a) (b-a) * cross (c-a) (d-a) < 0) :
    ∀ᶠ w in 𝓝 (0:ℝ), ∃ A B C D : Plane, Sides a b c d A B C D ∧
      dist A C ^ 2 = dist a c ^ 2 + w ∧ u < dist A C ∧ v < dist B D := by
  have h := hu.trans_lt hac
  have hb : cross (c-a) (b-a) ≠ 0 := left_ne_zero_of_mul hop.ne
  have hd : cross (c-a) (d-a) ≠ 0 := right_ne_zero_of_mul hop.ne
  have hx : v < dist (align a c b) (align a c d) := by rwa [align_dist h]
  have hw : ∀ᶠ w in 𝓝 (0:ℝ), u^2 < dist a c ^ 2 + w :=
    continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id)
      (by simpa using (sq_lt_sq₀ hu h.le).mpr hac)
  filter_upwards [hw,sides_small h hb,sides_small h hd,dist_small h hv hx] with w hw hb hd hh
  have he : dist 0 (axis (Real.sqrt (dist a c ^ 2 + w))) ^ 2 = dist a c ^ 2 + w := by
    rw [axis_dist_sq,Real.sq_sqrt ((sq_nonneg u).trans hw.le)]
  refine ⟨0,rebuild _ _ w,axis _,rebuild _ _ w,⟨hb.1,hb.2,?_,?_⟩,he,
    (sq_lt_sq₀ hu dist_nonneg).mp (hw.trans_eq he.symm),hh⟩
  · exact (dist_comm _ _).trans (hd.2.trans (dist_comm _ _))
  exact (dist_comm _ _).trans (hd.1.trans (dist_comm _ _))

end GP.Even.Flex
