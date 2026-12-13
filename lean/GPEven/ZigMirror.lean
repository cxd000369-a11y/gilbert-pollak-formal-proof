import GPEven.ZigRealize

/-!
# The reflection in the exceptional four-point cases

In the unrotated coordinates the mirror axis is the line spanned by
`(q,1/2)`. It fixes the outer terminals and interchanges the two middle
terminals. The same reflection, conjugated by `tilt`, acts in the frame
where we constructed the optimizer.
-/
noncomputable section
namespace GP.Zig
open GP135

variable {N j i : ℕ} {t : ℝ}

def reflect (x : Plane) : Plane := !₂[x 0/2 + q*x 1, q*x 0 - x 1/2]

@[simp] theorem reflect_x (x : Plane) : reflect x 0 = x 0/2 + q*x 1 := rfl
@[simp] theorem reflect_y (x : Plane) : reflect x 1 = q*x 0 - x 1/2 := rfl

theorem reflect_involution (x : Plane) : reflect (reflect x) = x := by
  ext k
  fin_cases k
  · change reflect (reflect x) 0 = x 0
    simp only [reflect_x,reflect_y]
    linear_combination x 0 * q_sq
  · change reflect (reflect x) 1 = x 1
    simp only [reflect_x,reflect_y]
    linear_combination x 1 * q_sq

def mirror : Plane ≃ Plane :=
  ⟨reflect,reflect,reflect_involution,reflect_involution⟩

theorem mirror_scales : Scales 1 mirror := by
  intro x y
  rw [one_mul]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change dist (reflect x) (reflect y) ^ 2 = dist x y ^ 2
  rw [dist_sq,dist_sq]
  simp only [reflect_x,reflect_y]
  linear_combination ((y 0 - x 0)^2 + (y 1 - x 1)^2) * q_sq

def flip (i : ℕ) : ℕ := if i = 1 then 2 else if i = 2 then 1 else i

theorem flip_le (hi : i ≤ 3) : flip i ≤ 3 := by
  unfold flip
  split_ifs <;> omega

theorem flip_flip (i : ℕ) : flip (flip i) = i := by
  unfold flip
  split_ifs <;> omega

theorem mirror_point (hex : t = 0 ∨ j = 0 ∨ j = 2) (hi : i ≤ 3) :
    mirror (point j t i) = point j t (flip i) := by
  change reflect (point j t i) = point j t (flip i)
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  ext k
  fin_cases k
  · change reflect (point j t i) 0 = point j t (flip i) 0
    rcases hex with rfl | rfl | rfl <;> rcases hi' with rfl | rfl | rfl | rfl <;>
      norm_num [flip,moved,eps,phase] <;> nlinarith only [q_sq]
  · change reflect (point j t i) 1 = point j t (flip i) 1
    rcases hex with rfl | rfl | rfl
    · rcases hi' with rfl | rfl | rfl | rfl <;> norm_num [flip,moved,eps,phase] <;> ring
    all_goals
      rcases hi' with rfl | rfl | rfl | rfl <;>
        norm_num [flip,moved,eps,phase] <;>
        linarith only [congrArg (fun z : ℝ => z*t) q_sq]

def tiltedMirror (N : ℕ) (t : ℝ) : Plane ≃ Plane :=
  ((tilt N t).symm.trans mirror).trans (tilt N t)

theorem tiltedMirror_scales (N : ℕ) (t : ℝ) : Scales 1 (tiltedMirror N t) := by
  intro x y
  simp only [tiltedMirror,Equiv.trans_apply,tilt_scales N t _ _,mirror_scales _ _,
    untilt_scales N t _ _,one_mul]

theorem mirror_tip (N : ℕ) (hex : t = 0 ∨ j = 0 ∨ j = 2) (hi : i ≤ 3) :
    tiltedMirror N t (tip N j t i) = tip N j t (flip i) := by
  simp only [tip,tiltedMirror,Equiv.trans_apply,Function.comp_apply,
    Equiv.symm_apply_apply,mirror_point hex hi]

theorem tip_zero (N j : ℕ) (t : ℝ) : tip N j t 0 = 0 := by
  ext k
  fin_cases k
  · change tip N j t 0 0 = 0
    simp [tip_x,moved]
  · change tip N j t 0 1 = 0
    simp [tip_y,moved]

theorem tiltedMirror_zero (N : ℕ) (t : ℝ) : tiltedMirror N t 0 = 0 := by
  simpa only [tip_zero,show flip 0 = 0 from rfl] using
    mirror_tip (j:=0) (t:=t) N (.inr (.inl rfl)) (Nat.zero_le _)

/-- Parallel and perpendicular coordinates relative to the first rod. -/
def along (x : Plane) : ℝ := q*x 0 + x 1/2
def across (x : Plane) : ℝ := q*x 1 - x 0/2

theorem along_rot (c s : ℝ) (x : Plane) :
    along (rot c s x) = c * along x + s * across x := by
  simp only [along,across,rot_x,rot_y]
  ring

theorem across_rot (c s : ℝ) (x : Plane) :
    across (rot c s x) = c * across x - s * along x := by
  simp only [along,across,rot_x,rot_y]
  ring

theorem along_reflect (x : Plane) : along (reflect x) = along x := by
  simp only [along,reflect_x,reflect_y]
  linear_combination x 1 * q_sq

theorem across_reflect (x : Plane) : across (reflect x) = -across x := by
  simp only [across,reflect_x,reflect_y]
  linear_combination x 0 * q_sq

theorem across_mirror (N : ℕ) (t : ℝ) {x : Plane} (h : across x = 0) :
    across (tiltedMirror N t x) = -2 * co N t * sn N t * along x := by
  change across (rot (co N t) (sn N t) (reflect (rot (co N t) (-sn N t) x))) = _
  rw [across_rot,along_reflect,across_reflect,along_rot,across_rot,h]
  ring

end GP.Zig
