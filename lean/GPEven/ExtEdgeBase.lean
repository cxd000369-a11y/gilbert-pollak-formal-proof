import GPEven.ExtBlocks

/-! # Restriction of the basic columns (2.3) to each edge -/

noncomputable section
namespace GP.Even.Shape
variable {d l e x y z : ℝ}
variable (a : Shape d l e)
include a

theorem fa_base (b : Bary x y 0) : FA d l x y 0 = x := by
  apply le_antisymm _ (a.fa b)
  exact (min_le_left _ _).trans (by linarith only [b.add])
theorem fc_base (b : Bary x y 0) : FC l e x y 0 = 0 := by
  apply le_antisymm _ (a.fc b)
  exact (min_le_right _ _).trans (by rw [mul_zero])

theorem fa_leg (b : Bary x 0 z) : FA d l x 0 z = x := by
  apply le_antisymm _ (a.fa b)
  exact (min_le_of_right_le (min_le_left _ _)).trans (by rw [zero_div]; linarith only [b.add])
theorem fb_leg (b : Bary x 0 z) : FA d l 0 x z = 0 := by
  apply le_antisymm _ (a.fa b.swap)
  exact (min_le_of_right_le (min_le_right _ _)).trans (by rw [mul_zero])
theorem fc_leg (b : Bary x 0 z) : FC l e x 0 z = z := by
  apply le_antisymm _ (a.fc b)
  apply (min_le_left _ _).trans
  rw [sub_zero,abs_of_nonneg b.x0,min_eq_right b.x0,mul_zero]
  linarith only [b.add]

theorem ga_base (b : Bary x y 0) : GA d l e x y 0 = y := by
  have hd : (1-1/d)*min x y ≤ y := by
    have hp := le_min b.x0 b.y0
    exact (mul_le_of_le_one_left hp (sub_le_self _ (div_nonneg zero_le_one a.dp.le))).trans
      (min_le_right _ _)
  have hm := mul_nonneg (add_nonneg zero_le_one a.ep) b.y0
  unfold GA
  rw [mul_zero]
  exact le_antisymm (max_le b.y0 (max_le (sub_le_self _ le_rfl)
    (max_le ((min_le_left _ _).trans (by linarith only [b.y0,hm]))
      (by linarith only [hd,b.y0]))))
    ((le_of_eq (sub_zero y).symm).trans ((le_max_left _ _).trans (le_max_right _ _)))

omit a in
theorem gc_base (b : Bary x y 0) : GC d e x y 0 = |x-y| := by
  rw [GC,mul_zero,min_eq_left (le_min b.x0 b.y0),mul_zero,add_zero]

theorem gc_leg (b : Bary x 0 z) : GC d e x 0 z = x := by
  rw [GC,sub_zero,abs_of_nonneg b.x0,min_eq_right b.x0,
    min_eq_right (mul_nonneg a.dp.le b.z0),mul_zero,add_zero]

theorem ga_leg (b : Bary x 0 z) :
    GA d l e x 0 z = max (min (l*z) x) z := by
  have hz := mul_nonneg a.lp.le b.z0
  unfold GA
  rw [min_eq_right b.x0,mul_zero,mul_zero,sub_zero,sub_zero,add_zero,
    max_eq_right (show 0-l*z ≤ max (min (l*z) x) z from
      (sub_le_self _ hz).trans (b.z0.trans (le_max_right _ _))),
    max_eq_right (b.z0.trans (le_max_right _ _))]

omit a in
theorem gb_leg (b : Bary x 0 z) :
    GA d l e 0 x z = max (max 0 (x-l*z)) (z-x) := by
  unfold GA
  rw [min_eq_left b.x0,mul_zero,add_zero]
  have h : min (l*z-(1+e)*x) 0 ≤ max (max 0 (x-l*z)) (z-x) :=
    (min_le_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact le_antisymm
    (max_le ((le_max_left _ _).trans (le_max_left _ _))
      (max_le ((le_max_right _ _).trans (le_max_left _ _))
        (max_le h (le_max_right _ _))))
    (max_le (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

end GP.Even.Shape
