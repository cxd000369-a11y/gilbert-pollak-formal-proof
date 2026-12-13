import GPEven.ExtPay

/-! # Bounds on the free, single and complementary corner masks -/

noncomputable section
namespace GP.Even
open Finset GP135

variable {d l e x y z : ℝ}

theorem Bary.x1 (w : Bary x y z) : x ≤ 1 := by linarith only [w.add,w.y0,w.z0]
theorem Bary.y1 (w : Bary x y z) : y ≤ 1 := w.swap.x1
theorem Bary.z1 (w : Bary x y z) : z ≤ 1 := by linarith only [w.add,w.x0,w.y0]

namespace Shape
variable (a : Shape d l e) (w : Bary x y z)
include a w

theorem fa_le : FA d l x y z ≤ 2 := by
  exact (min_le_of_right_le (min_le_left _ _)).trans
    (by linarith only [w.z0,w.y1,div_le_self w.y0 a.l1])

theorem fc_le : FC l e x y z ≤ 2 := by
  have he := mul_le_mul_of_nonneg_left ((min_le_left x y).trans w.x1) a.ep
  exact (min_le_left _ _).trans (by linarith only [he,a.eh,abs_nonneg (x-y)])

theorem ga_le : GA d l e x y z ≤ 1 := by
  have hm := le_min w.x0 w.y0
  have hh := mul_le_of_le_one_left hm (sub_le_self (1:ℝ) (div_nonneg zero_le_one a.dp.le))
  unfold GA
  refine max_le zero_le_one (max_le ?_ (max_le ?_ ?_))
  · exact (sub_le_self _ (mul_nonneg a.lp.le w.z0)).trans w.y1
  · exact (min_le_right _ _).trans w.x1
  · linarith only [hh,w.z1,min_le_right x y]

theorem gc_le : GC d e x y z ≤ 1 := by
  have he := (mul_le_mul_of_nonneg_left (min_le_right (d*z) (min x y)) a.ep).trans
    (mul_le_of_le_one_left (le_min w.x0 w.y0) (by linarith only [a.eh] : e ≤ 1))
  unfold GC
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [he,min_le_left x y,w.y1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [he,min_le_right x y,w.x1]

theorem ga_neg :
    max 0 (y-x-l*z) + max 0 (z-(x+y)) ≤ GA d l e x y z := by
  rcases le_total z y with h|h
  · rw [max_eq_left (show z-(x+y) ≤ 0 by linarith only [h,w.x0]),add_zero]
    exact max_le ga_0 ((by linarith only [w.x0] : y-x-l*z ≤ y-l*z).trans ga_y)
  · rw [max_eq_left (show y-x-l*z ≤ 0 by
      linarith only [h,w.x0,le_mul_of_one_le_left w.z0 a.l1]),zero_add]
    exact max_le ga_0 ((by linarith only [w.x0] : z-(x+y) ≤ z-y).trans (a.ga_z w))

theorem gc_neg :
    max 0 (x-y-z) + max 0 (y-x-z) ≤ GC d e x y z := by
  have ha := a.gc_r w
  rcases le_total y x with h|h
  · rw [max_eq_left (show y-x-z ≤ 0 by linarith only [h,w.z0]),add_zero]
    exact max_le ((abs_nonneg _).trans ha) ((sub_le_self _ w.z0).trans ((le_abs_self _).trans ha))
  · rw [max_eq_left (show x-y-z ≤ 0 by linarith only [h,w.z0]),zero_add]
    rw [abs_sub_comm] at ha
    exact max_le ((abs_nonneg _).trans ha) ((sub_le_self _ w.z0).trans ((le_abs_self _).trans ha))

end Shape

structure Col.Good (c : Col) (j : Split) : Prop where
  F0 : 0 ≤ c.F
  F2 : c.F ≤ 2
  G0 : 0 ≤ c.G
  G1 : c.G ≤ 1
  pos : c.pos ≤ 1
  neg : c.neg ≤ 1
  lo : 0 ≤ j.pos
  hi : j.pos ≤ c.pos
  nn : 0 ≤ j.neg
  ng : j.neg ≤ c.G

namespace Col.Good
variable {c : Col} {j : Split} (h : c.Good j)
include h

theorem value (p : ℝ) : c.value j p ∈ Set.Icc (0:ℝ) 2 := by
  unfold Col.value
  split
  · exact ⟨h.F0,h.F2⟩
  · exact ⟨by linarith only [h.lo,h.ng],by linarith only [h.nn,h.hi,h.G1,h.pos]⟩

theorem M : c.M j ≤ 3 := by
  unfold Col.M
  exact max_le (by linarith only [h.F2,h.G0,h.neg,h.lo,h.nn])
    (by linarith only [h.F0,h.G1,h.pos,h.lo,h.nn])

end Col.Good

namespace PairData
variable {s h a b k i j r : ℝ}
variable (p : PairData s h a b k)
include p

theorem cornerJA (w : Bary x y z) : JA s h a b 1 x y z ≤ x :=
  (JA_le ..).trans (max_le w.x0 (by linarith only [w.y0,mul_nonneg p.baseShape.lp.le w.z0]))

theorem cornerJP (w : Bary x y z) : JA s h a b 1 x y z + JP s h b 1 x y z ≤ x :=
  (JA_add_JP_le p.short_pos p.aq ..).trans (max_le w.x0 (by linarith only [w.y0,w.z0]))

omit p in
theorem cornerJC (w : Bary x y z) : JC h b 1 x y z ≤ z :=
  (JC_le ..).trans (max_le w.z0 (sub_le_self _ (add_nonneg w.x0 w.y0)))

theorem goodA (w : Bary x y z)
    (hi : i ∈ Set.Icc (1:ℝ) h) (hj : j ∈ Set.Icc (1:ℝ) h) (hr : r ∈ Set.Icc (1:ℝ) h) :
    (colA s h a b x y z).Good (splitA s h a b i j r x y z) := by
  have t := p.baseShape
  have hp := p.JA_bound hi x w.y0 w.z0
  have hn : JA s h a b 1 y x z + JC h b 1 x y z ≤ 1 := by
    linarith only [p.cornerJA w.swap,cornerJC (h:=h) (b:=b) w,w.x0,w.add]
  exact ⟨w.x0.trans (t.fa w),t.fa_le w,ga_0,t.ga_le w,(p.cornerJA w).trans w.x1,hn,
    hp.1,hp.2,add_nonneg (p.JA_bound hj y w.x0 w.z0).1 (JC_bound hr z w.x0 w.y0).1,
    (add_le_add (JA_le ..) (JC_le ..)).trans (t.ga_neg w)⟩

theorem goodC (w : Bary x y z)
    (hi : i ∈ Set.Icc (1:ℝ) h) (hj : j ∈ Set.Icc (1:ℝ) h) (hr : r ∈ Set.Icc (1:ℝ) h) :
    (colC s h a b x y z).Good (splitC s h a b i j r x y z) := by
  have t := p.baseShape
  have hp := JC_bound (b:=b) hr z w.x0 w.y0
  refine ⟨w.z0.trans (t.fc w),t.fc_le w,(abs_nonneg _).trans (t.gc_r w),t.gc_le w,
    (cornerJC w).trans w.z1,?_,hp.1,hp.2,?_,?_⟩
  · simp only [colC]
    linarith only [p.cornerJP w,p.cornerJP w.swap,w.z0,w.add]
  · exact add_nonneg (add_nonneg (add_nonneg (p.JA_bound hi x w.y0 w.z0).1
      (p.JA_bound hj y w.x0 w.z0).1) (p.JP_bound hi x y w.z0).1) (p.JP_bound hj y x w.z0).1
  · simp only [colC,splitC]
    linarith only [t.gc_neg w,JA_add_JP_le p.short_pos p.aq h b i x y z,
      JA_add_JP_le p.short_pos p.aq h b j y x z]

end PairData

variable {L : Type} [DecidableEq L] {u v : Ultra L} {A B C : L} {U : Finset L}

theorem byCorners_lower (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (U : Finset L)
    {a b c m : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 2) (hb : b ∈ Set.Icc (0:ℝ) 2)
    (hc : c ∈ Set.Icc (0:ℝ) 2) (hm : m ∈ Set.Icc (0:ℝ) 3) :
    0 ≤ byCorners A B C U a b c m ∨
      (-2 ≤ byCorners A B C U a b c m ∧ ∃ i ∈ U, ∃ j ∈ U, i ≠ j) := by
  unfold byCorners
  split
  next hx =>
    split
    next hy =>
      refine Or.inr ⟨?_,A,hx,B,hy,hAB⟩
      split <;> linarith only [hm.2,hc.2]
    next =>
      split
      next hz => exact Or.inr ⟨by linarith only [hb.2],A,hx,C,hz,hAC⟩
      next => exact Or.inl ha.1
  next =>
    split
    next hy =>
      split
      next hz => exact Or.inr ⟨by linarith only [ha.2],B,hy,C,hz,hBC⟩
      next => exact Or.inl hb.1
    next =>
      split
      next => exact Or.inl hc.1
      next => exact Or.inl hm.1

theorem noAngle_bound {a b c : Col} {i j k : Split}
    (ha : a.Good i) (hb : b.Good j) (hc : c.Good k) (p : ℝ) :
    noAngle a b c i j k p ∈ Set.Icc (0:ℝ) 3 := by
  unfold noAngle
  split
  · exact ⟨le_rfl,by norm_num⟩
  · exact ⟨le_max_left _ _,max_le (by norm_num) (max_le ha.M (max_le hb.M hc.M))⟩

variable [Fintype L]

theorem faceK_lower (g : Geom u v) (f : Face u A B C) (w : Bary x y z)
    (W U : Finset L) :
    0 ≤ faceK u v W A B C x y z U ∨
      (-2 ≤ faceK u v W A B C x y z U ∧ ∃ i ∈ U, ∃ j ∈ U, i ≠ j) := by
  have p := g.pairData f
  have hm (i : L) := g.delta_mem U i p.long_one
  have ha := p.goodA w (hm A) (hm B) (hm C)
  have hb := p.goodA w.swap (hm B) (hm A) (hm C)
  have hc := p.goodC w (hm A) (hm B) (hm C)
  exact byCorners_lower f.ne f.neAC f.neBC U (ha.value (chi W U)) (hb.value (chi W U))
    (hc.value (chi W U)) (noAngle_bound ha hb hc (chi W U))

theorem Geom.two_price (g : Geom u v)
    (hu : ∃ i ∈ U, ∃ j ∈ U, i ≠ j) (k : L) : v.p k U ≤ -q/2 := by
  obtain ⟨i,hi,j,hj,he⟩ := hu
  have hh {r : L} (hr : r ∈ U) (hn : k ≠ r) : v.p k U ≤ -q/2 := by
    have hq := le_mul_of_one_le_right q_pos.le (g.gap hn)
    linarith only [hq,g.lower k r,p_le_half v k hr]
  by_cases h : k = i
  · exact hh hj (h.symm ▸ he)
  · exact hh hi h

theorem faceF_nonpos (g : Geom u v) (f : Face u A B C) (w : Bary x y z)
    (W U : Finset L) : faceF u v W A B C x y z U ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (denom_pos v).le
  rcases faceK_lower g f w W U with hk|⟨hk,hu⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (ell_nonneg v A)
      ((faceP_rules v A B C w).nonpos U)).trans hk
  have hp : faceP v A B C x y z U ≤ -q/2 := by
    unfold faceP
    have hs := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (g.two_price hu A) w.x0)
      (mul_le_mul_of_nonneg_left (g.two_price hu B) w.y0))
        (mul_le_mul_of_nonneg_left (g.two_price hu C) w.z0)
    rwa [← add_mul,← add_mul,w.add,one_mul] at hs
  have he : 4 < ell v * q := (g.params f).ell4
  linarith only [hk,he,mul_le_mul_of_nonneg_left hp (ell_nonneg v A)]

end GP.Even
