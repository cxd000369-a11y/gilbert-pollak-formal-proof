import GPEven.TableD
import GPEven.SlopeParams

/-!
# From a triple of labels to the dimensionless parameters
The same calculation applies at two distinct nodes on one chain.  There
the endpoints need not themselves be vertices of the selected face.
-/
noncomputable section
namespace GP.Even
open GP135

variable {s h a b k : ℝ}

structure PairData (s h a b k : ℝ) : Prop where
  s1 : 1 ≤ s
  sh : s ≤ h
  fee : 4 * q * (1+s+h) ≤ k
  aq : q * s ≤ a
  bq : q * h ≤ b
  pair : a^2 / s^2 + b^2 / (4 * h^2 - s^2) ≤ 1

namespace PairData

def params (d : PairData s h a b k) : Slope.Params := by
  have hs := zero_lt_one.trans_le d.s1
  have hh := hs.trans_le d.sh
  have ha := (mul_pos q_pos hs).trans_le d.aq
  have hb := (mul_pos q_pos hh).trans_le d.bq
  have hp := alt_pos hs d.sh
  have h2 : 0 < 2 * alt s h := by positivity
  have he := alt_sq hs d.sh
  have hfix : (2 * alt s h)^2 = 4 * h^2 - s^2 := by linarith only [he]
  have hpair : (a/s)^2 + (b/(2*alt s h))^2 ≤ 1 := by
    rw [div_pow,div_pow,hfix]
    exact d.pair
  refine {
    s := s
    L := h
    ell := k
    u := s / (2 * alt s h)
    α := a/s
    β := b / (2 * alt s h)
    s1 := d.s1
    sl := d.sh
    up := div_pos hs h2
    axis := ?_
    fee := d.fee
    aq := (le_div_iff₀ hs).mpr d.aq
    bq := ?_
    bp := (div_pos hb h2).le
    bh := ?_
    ab := hpair }
  · rw [div_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 h2.ne')
    rw [mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 h2.ne')]
    rw [mul_right_comm _ (h^2),mul_assoc 4,div_mul_cancel₀ _ (pow_ne_zero 2 h2.ne'),hfix]
    ring
  · have hq := (sq_le_sq₀ (mul_pos q_pos hh).le hb.le).mpr d.bq
    rw [mul_pow,q_sq] at hq
    rw [div_pow,div_pow]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos h2)
    rw [mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 h2.ne'),
      mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 h2.ne')]
    linarith only [he,hq]
  · apply le_of_sq_le_sq _ (by norm_num)
    have hq := (sq_le_sq₀ q_pos.le (div_pos ha hs).le).mpr ((le_div_iff₀ hs).mpr d.aq)
    rw [q_sq] at hq
    linarith only [hq,hpair]

theorem params_H (d : PairData s h a b k) : d.params.H = alt s h := by
  have hs := zero_lt_one.trans_le d.s1
  have hp := alt_pos hs d.sh
  change s / (2 * (s / (2 * alt s h))) = alt s h
  field_simp
  ring

theorem params_c (d : PairData s h a b k) : d.params.c = clipC s h b := by
  have he : d.params.c = 1 - b^2 / (alt s h)^2 := by
    change 1 - 4*(b/(2*alt s h))^2 = _
    rw [div_pow,mul_pow]
    ring
  rw [clipC,← he,max_eq_right d.params.cp]

theorem params_e (d : PairData s h a b k) : d.params.e = 2 * clipC s h b := by
  rw [Slope.Params.e,d.params_c]

theorem params_d (d : PairData s h a b k) :
    d.params.d = Real.sqrt 3 * (alt s h / s) - 1/2 := by
  change q / (s / (2*alt s h)) - 1/2 = _
  rw [div_div_eq_mul_div,Slope.root_three]
  ring

theorem params_D (d : PairData s h a b k) : d.params.D = D s h b := by
  rw [Slope.Params.D,Slope.Params.R,d.params_c,D,Slope.root_three]
  change _ / (2 * (s / (2*alt s h))) - 1/2 = _
  have hp := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  have hs := zero_lt_one.trans_le d.s1
  field_simp
  ring

end PairData

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {A B C : L}

theorem Geom.pairData (g : Geom u v) (f : Face u A B C) :
    PairData (u.d A B) (u.d A C) (v.d A B) (v.d A C) (ell v) := by
  refine ⟨g.gap f.ne,f.short,?_,g.lower _ _,g.lower _ _,?_⟩
  · unfold ell
    linarith only [g.triple f.ne f.short f.legs]
  rcases f.short.eq_or_lt with e|hh
  · have hs := f.pos
    have ht := g.equi f.ne e (e.trans f.legs)
    rw [← (g.eq_iff _ _ _).mpr e,ht,← e,mul_pow,q_sq]
    rw [show 4 * (u.d A B)^2 - (u.d A B)^2 = 3 * (u.d A B)^2 by ring]
    apply le_of_eq
    field_simp
    ring
  · exact g.pair f.ne hh

def Geom.params (g : Geom u v) (f : Face u A B C) : Slope.Params := (g.pairData f).params

theorem Geom.params_H (g : Geom u v) (f : Face u A B C) :
    (g.params f).H = alt (u.d A B) (u.d A C) := (g.pairData f).params_H

theorem Geom.params_c (g : Geom u v) (f : Face u A B C) :
    (g.params f).c = clipC (u.d A B) (u.d A C) (v.d A C) := (g.pairData f).params_c

theorem Geom.params_e (g : Geom u v) (f : Face u A B C) :
    (g.params f).e = 2 * clipC (u.d A B) (u.d A C) (v.d A C) := (g.pairData f).params_e

theorem Geom.params_d (g : Geom u v) (f : Face u A B C) :
    (g.params f).d = Real.sqrt 3 * (alt (u.d A B) (u.d A C) / u.d A B) - 1/2 :=
  (g.pairData f).params_d

theorem Geom.params_D (g : Geom u v) (f : Face u A B C) :
    (g.params f).D = D (u.d A B) (u.d A C) (v.d A C) := (g.pairData f).params_D

end GP.Even
