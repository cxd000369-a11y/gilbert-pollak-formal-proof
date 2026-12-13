import GPEven.SlopeDiff
import GPEven.SlopeTriple

/-! # Three first splits and their four dimensionless costs (lemma 11) -/
noncomputable section
namespace GP.Even.Slope
open GP135

/-- Height and price at the first split, capped at a prescribed ancestor.
The terminal case t=h does not assume a new strict ancestor constraint. -/
structure Cut (h b k : ℝ) where
  t : ℝ
  c : ℝ
  t1 : 1 ≤ t
  th : t ≤ h
  cq : q*t ≤ c
  cb : c ≤ b
  at_top : c = b ↔ t = h
  pair : t < h → PairData t h c b k

/-- A first split at a base corner knows the order of the short-base
level and the corresponding constraint for a strict descendant. -/
structure Low (s h a b k : ℝ) extends Cut h b k where
  le : c ≤ a ↔ t ≤ s
  eq : c = a ↔ t = s
  below : t < s → PairData t s c a k

structure Cuts (s h a b k : ℝ) where
  A : Low s h a b k
  B : Low s h a b k
  C : Cut h b k
  merge : max a A.c = max a B.c

variable {s h a b k H : ℝ}

namespace Cut
variable (x : Cut h b k)

def cost (H : ℝ) := (b-x.c)/(2*H)

theorem positive : 0 < x.t := zero_lt_one.trans_le x.t1
theorem min_fee : q ≤ x.c := le_trans (le_mul_of_one_le_right q_pos.le x.t1) x.cq
theorem cost0 (hp : 0 < H) : 0 ≤ x.cost H :=
  div_nonneg (sub_nonneg.mpr x.cb) (by positivity)

theorem free (h0 : x.cost H = 0) (hp : 0 < H) : x.t = h := by
  unfold cost at h0
  rw [div_eq_zero_iff] at h0
  exact x.at_top.mp ((sub_eq_zero.mp (h0.resolve_right (by positivity))).symm)

theorem deduct (hp : 0 < H) (hb : q*h ≤ b) :
    (D x.t h b-1)/(k*H) ≤ 5*x.cost H/6 := by
  rcases x.th.eq_or_lt with e|e
  · rw [e,D_diag (x.positive.trans_eq e) hb,sub_self,zero_div]
    linarith only [x.cost0 hp]
  · exact (x.pair e).D_five hp

end Cut

namespace Low
variable (x : Low s h a b k)

def costA := (a-min a x.c)/(2*s)
def costP := (b-max a x.c)/(2*alt s h)

theorem ge : a ≤ x.c ↔ s ≤ x.t := by
  rw [le_iff_eq_or_lt,le_iff_eq_or_lt,show a = x.c ↔ x.c = a from eq_comm,
    show s = x.t ↔ x.t = s from eq_comm,← not_le,← not_le,x.eq,x.le]

theorem a0 (d : PairData s h a b k) : 0 ≤ x.costA :=
  div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by have := d.params.sp; change 0 < s at this; positivity)

theorem a_le (d : PairData s h a b k) : x.costA ≤ d.params.A := by
  have hs := zero_lt_one.trans_le d.s1
  have ha : q ≤ min a x.c := le_min
    ((le_mul_of_one_le_right q_pos.le d.s1).trans d.aq) x.min_fee
  change (a-min a x.c)/(2*s) ≤ (a/s-q/s)/2
  rw [← sub_div,div_div,mul_comm s]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl ha) (by positivity)


theorem vanish (hx : s ≤ x.t) : x.costA = 0 := by
  rw [costA,min_eq_left (x.ge.mpr hx),sub_self,zero_div]

theorem p0 (d : PairData s h a b k) : 0 ≤ x.costP := by
  have hp := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  exact div_nonneg (sub_nonneg.mpr (max_le (sub_nonneg.mp d.price_nonneg) x.cb)) (by positivity)

theorem p_le (d : PairData s h a b k) : x.costP ≤ d.params.β-d.params.u*d.params.α := by
  rw [d.price_piece]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (le_max_left _ _))
    (mul_nonneg (by norm_num) (alt_nonneg _ _))

theorem p_eq (d : PairData s h a b k) (hx : x.t ≤ s) :
    x.costP = d.params.β-d.params.u*d.params.α := by
  rw [costP,max_eq_left (x.le.mpr hx),d.price_piece]

theorem at_root (d : PairData s h a b k) (hp : x.costP = 0) : max s x.t = h := by
  have hh := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  have he : b = max a x.c := by
    rw [costP,div_eq_zero_iff] at hp
    exact sub_eq_zero.mp (hp.resolve_right (by positivity))
  rcases le_total s x.t with h₁|h₁
  · rw [max_eq_right (x.ge.mpr h₁)] at he
    rw [max_eq_right h₁]
    exact x.at_top.mp he.symm
  · rw [max_eq_left (x.le.mpr h₁)] at he
    rw [max_eq_left h₁]
    exact d.sh.eq_of_not_lt (fun hh => (d.price_strict hh).ne he.symm)

end Low

namespace Cuts
variable (w : Cuts s h a b k) (d : PairData s h a b k)

theorem p_eq : w.A.costP = w.B.costP := by rw [Low.costP,Low.costP,w.merge]

theorem split (hp : 0 < w.A.costA+w.B.costA) :
    w.A.costP = d.params.β-d.params.u*d.params.α := by
  rcases le_total w.A.t s with e|e
  · exact w.A.p_eq d e
  rcases le_total w.B.t s with f|f
  · exact w.p_eq.trans (w.B.p_eq d f)
  · rw [w.A.vanish e,w.B.vanish f,add_zero] at hp
    exact False.elim (lt_irrefl _ hp)

theorem v_le : w.C.cost (alt s h) ≤ d.params.β-d.params.u*q/d.params.s := by
  have hs := zero_lt_one.trans_le d.s1
  have hx := alt_pos hs d.sh
  change (b-w.C.c)/(2*alt s h) ≤ b/(2*alt s h)-s/(2*alt s h)*q/s
  rw [show s/(2*alt s h)*q/s = q/(2*alt s h) by field_simp; ring,← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl w.C.min_fee) (by positivity)

def group : Group d.params where
  a := w.A.costA
  b := w.B.costA
  P := w.A.costP
  V := w.C.cost (alt s h)
  a0 := w.A.a0 d
  b0 := w.B.a0 d
  P0 := w.A.p0 d
  V0 := w.C.cost0 (alt_pos (zero_lt_one.trans_le d.s1) d.sh)
  au := w.A.a_le d
  bu := w.B.a_le d
  Pu := w.A.p_le d
  Vu := w.v_le d
  split := w.split d

end Cuts
end GP.Even.Slope
