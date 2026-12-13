import GPEven.Ext
import GPEven.TableParams

/-! # The basic reserves in (2.4), including strictness in the open face -/

noncomputable section
namespace GP.Even

/-- Scalar restrictions needed for the six elementary columns. -/
structure Shape (d l e : ℝ) : Prop where
  d1 : 1 ≤ d
  dl : d ≤ l
  ep : 0 ≤ e
  eh : e ≤ 1/2
  ratio : l ≤ (1+e)*d

theorem Slope.Params.shape (p : Slope.Params) : Shape p.d p.D p.e := by
  refine ⟨p.d_ge,p.dD,p.ep,p.eh.le,?_⟩
  apply le_of_mul_le_mul_left _ p.up
  have he := congrArg (fun z : ℝ => z*p.c) p.d_eq
  dsimp only at he
  have hf := p.D_eq
  unfold Slope.Params.R at hf
  unfold Slope.Params.e
  linarith only [hf, he, p.d_eq, mul_le_mul_of_nonneg_right p.u_root p.cp,
    mul_nonneg GP135.q_pos.le p.cp]

variable {d l e x y z : ℝ}
theorem fc_swap : FC l e x y z = FC l e y x z := by
  unfold FC
  rw [abs_sub_comm x y,min_comm x y]
theorem gc_swap : GC d e x y z = GC d e y x z := by
  unfold GC
  rw [abs_sub_comm x y,min_comm x y]
theorem jc_swap {h b t : ℝ} : JC h b t x y z = JC h b t y x z := by
  unfold JC
  rw [add_comm x y]

namespace Shape
variable (a : Shape d l e) (b : Bary x y z)
include a

theorem dp : 0 < d := lt_of_lt_of_le zero_lt_one a.d1
theorem l1 : 1 ≤ l := le_trans a.d1 a.dl
theorem lp : 0 < l := lt_of_lt_of_le zero_lt_one a.l1

include b

theorem fa : x ≤ FA d l x y z := by
  unfold FA
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [b.add,b.z0,mul_nonneg a.dp.le b.z0]
  · linarith only [b.add,b.y0,div_nonneg b.y0 a.lp.le]
  · linarith only [b.x0]

theorem fa_strict (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x < FA d l x y z := by
  unfold FA
  refine lt_min ?_ (lt_min ?_ ?_)
  · linarith only [b.add,hz,mul_nonneg a.dp.le hz.le]
  · linarith only [b.add,hy,div_nonneg hy.le a.lp.le]
  · linarith only [hx]

theorem fc : z ≤ FC l e x y z := by
  unfold FC
  refine le_min ?_ ?_
  · have hp : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith only [b.x0],by linarith only [b.y0]⟩
    linarith only [b.add,hp,mul_nonneg a.ep (le_min b.x0 b.y0)]
  · linarith only [mul_nonneg a.lp.le b.z0]

theorem fc_strict (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : z < FC l e x y z := by
  unfold FC
  refine lt_min ?_ ?_
  · have hp : |x-y| < x+y := abs_lt.mpr ⟨by linarith only [hx],by linarith only [hy]⟩
    linarith only [b.add,hp,mul_nonneg a.ep (le_min b.x0 b.y0)]
  · linarith only [mul_pos a.lp hz]

theorem sum_F : 1 ≤ FA d l x y z + FA d l y x z + FC l e x y z := by
  linarith only [a.fa b,a.fa b.swap,a.fc b,b.add]

theorem sum_F_strict (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 < FA d l x y z + FA d l y x z + FC l e x y z := by
  linarith only [a.fa_strict b hx hy hz,a.fa b.swap,a.fc b,b.add]

theorem ga_z : z - y ≤ GA d l e x y z := by
  have h : 1/d ≤ 1 := (div_le_iff₀ a.dp).mpr (by simpa using a.d1)
  have hp := mul_nonneg (sub_nonneg.mpr h) (le_min b.x0 b.y0)
  exact le_trans (le_add_of_nonneg_right hp)
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem gc_r : |x-y| ≤ GC d e x y z :=
  le_add_of_nonneg_right (mul_nonneg a.ep (le_min (mul_nonneg a.dp.le b.z0) (le_min b.x0 b.y0)))

end Shape
theorem ga_0 : 0 ≤ GA d l e x y z := le_max_left _ _
theorem ga_y : y-l*z ≤ GA d l e x y z :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem ga_min : min (l*z-(1+e)*y) x ≤ GA d l e x y z :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem ga_last : z-y+(1-1/d)*min x y ≤ GA d l e x y z :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem gg_left (h : y ≤ x) (he : 0 ≤ e) (hy : 0 ≤ y) :
    |x-y| - e * min x y ≤ GA d l e x y z + GA d l e y x z := by
  rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
  have ha : min (l*z-(1+e)*y) x ≤ GA d l e x y z := ga_min
  rcases le_total (l*z-(1+e)*y) x with hl | hl
  · rw [min_eq_left hl] at ha
    linarith only [ha,show x - l*z ≤ GA d l e y x z from ga_y]
  · rw [min_eq_right hl] at ha
    linarith only [ha,hy,mul_nonneg he hy,show 0 ≤ GA d l e y x z from ga_0]

namespace Shape
variable (a : Shape d l e) (b : Bary x y z)
include a b

theorem reserve_C :
    1 + 2 * max 0 (z-(x+y)) ≤ FC l e x y z + GA d l e x y z + GA d l e y x z := by
  rcases le_total z (x+y) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hg : |x-y| - e * min x y ≤ GA d l e x y z + GA d l e y x z := by
      rcases le_total y x with h'|h'
      · exact gg_left h' a.ep b.y0
      · rw [abs_sub_comm, min_comm x y, add_comm (GA ..)]
        exact gg_left h' a.ep b.x0
    unfold FC
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    exact le_min (by linarith only [hg])
      (by linarith only [b.add,show y - l*z ≤ GA d l e x y z from ga_y,
                              show x - l*z ≤ GA d l e y x z from ga_y])
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have hr : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith only [b.x0],by linarith only [b.y0]⟩
    have hf : 1 - |x-y| ≤ FC l e x y z := by
      refine le_min (le_add_of_nonneg_right (mul_nonneg a.ep (le_min b.x0 b.y0))) ?_
      linarith only [b.add,h,abs_nonneg (x-y),b.z0,le_mul_of_one_le_left b.z0 a.l1]
    linarith only [hf,hr,a.ga_z b,a.ga_z b.swap]

theorem reserve_y :
    y - d*z ≤ GA d l e y x z + GC d e x y z := by
  have hg : 0 ≤ GA d l e y x z := ga_0
  have hr : y-x ≤ |x-y| := by rw [abs_sub_comm]; exact le_abs_self _
  rcases le_total y (d*z) with hy|hy
  · linarith only [hy,hg,abs_nonneg (x-y),a.gc_r b]
  rcases le_total x (d*z) with hx|hx
  · linarith only [hx,hg,hr,a.gc_r b]
  unfold GC
  rw [min_eq_left (le_min hx hy)]
  linarith only [hr,mul_le_mul_of_nonneg_right a.ratio b.z0,
    show x - l*z ≤ GA d l e y x z from ga_y]

theorem reserve_z :
    z - y/l ≤ GA d l e y x z + GC d e x y z := by
  have hm := le_min b.x0 b.y0
  have hl : min x y ≤ y := min_le_right _ _
  rcases le_total (l*z) y with hy|hy
  · have hz : z ≤ y/l := (le_div_iff₀ a.lp).mpr ((mul_comm z l).le.trans hy)
    linarith only [hz,a.gc_r b,abs_nonneg (x-y),show 0 ≤ GA d l e y x z from ga_0]
  have hmin : min x y/l ≤ min (d*z) (min x y) := by
    refine le_min ?_ (div_le_self hm a.l1)
    have hz : min x y/l ≤ z := (div_le_iff₀ a.lp).mpr (by linarith only [hl,hy])
    exact hz.trans (le_mul_of_one_le_left b.z0 a.d1)
  have he : min x y/d ≤ (1+e)*(min x y/l) := by
    rw [← mul_div_assoc,div_le_div_iff₀ a.dp a.lp]
    linarith only [mul_le_mul_of_nonneg_left a.ratio hm]
  have hr : x-min x y ≤ |x-y| := by
    rcases le_total x y with h|h
    · rw [min_eq_left h]; linarith only [abs_nonneg (x-y)]
    · rw [min_eq_right h]; exact le_abs_self _
  have hg : z-x+(1-1/d)*min y x ≤ GA d l e y x z := ga_last
  rw [min_comm y x,sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at hg
  unfold GC
  linarith only [hg,he,hr,mul_le_mul_of_nonneg_left hmin a.ep,
    div_le_div_of_nonneg_right hl a.lp.le]

theorem reserve_A :
    1 + 2 * max 0 (x-y-l*z) ≤ FA d l x y z + GA d l e y x z + GC d e x y z := by
  have hr : y-x ≤ |x-y| := by rw [abs_sub_comm]; exact le_abs_self _
  rcases le_total (x-y-l*z) 0 with h|h
  · rw [max_eq_left h,← sub_le_iff_le_add,← sub_le_iff_le_add]
    unfold FA
    exact le_min (by linarith only [a.reserve_y b]) (le_min
      (by linarith only [a.reserve_z b])
      (by linarith only [a.ga_z b.swap,a.gc_r b,hr,b.add]))
  · rw [max_eq_right h]
    linarith only [a.fa b,show x - l*z ≤ GA d l e y x z from ga_y,
      a.gc_r b,le_abs_self (x-y),b.add,le_mul_of_one_le_left b.z0 a.l1]

end Shape
end GP.Even
