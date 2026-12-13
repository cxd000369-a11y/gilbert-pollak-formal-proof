import GP.ChordVertex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Parameters for the face estimates in §§2–3

The coordinate system is scaled by the short base. The parameters below
use ℓ before scaling, u = s/(2H), α = τₛ/s, β = τₗ/(2H). Every bound in
this structure is a direct scalar hypothesis on a single triangle.
-/
noncomputable section
namespace GP.Even.Slope
open GP135

theorem q_lower : (0.866 : ℝ) < q := by
  apply (sq_lt_sq₀ (by norm_num) q_pos.le).mp
  rw [q_sq]
  norm_num

theorem q_upper : q < (0.8661 : ℝ) := by
  apply (sq_lt_sq₀ q_pos.le (by norm_num)).mp
  rw [q_sq]
  norm_num

theorem root_three : Real.sqrt 3 = 2 * q := by unfold q; ring

theorem q_twice_pos : 0 < 2 * q := by linarith only [q_pos]

structure Params where
  s : ℝ
  L : ℝ
  ell : ℝ
  u : ℝ
  α : ℝ
  β : ℝ
  s1 : 1 ≤ s
  sl : s ≤ L
  up : 0 < u
  axis : s^2 * (1+u^2) = 4 * u^2 * L^2
  fee : 4 * q * (1+s+L) ≤ ell
  aq : q ≤ α
  bq : 3 * (1 + u^2) ≤ 16 * β^2
  bp : 0 ≤ β
  bh : β ≤ 1 / 2
  ab : α^2 + β^2 ≤ 1

namespace Params
variable (p : Params)

def T := p.ell * p.s
def H := p.s / (2*p.u)
def c := 1 - 4 * p.β^2
def R := 2 * q * (1 + 7*p.c/6)
def e := 2 * p.c
def d := q/p.u - 1/2
def D := p.R/(2*p.u) - 1/2
def A := (p.α-q/p.s)/2
def η := 8/(3*(1+2*p.s))
def γ := Real.sqrt (1-p.β^2)

theorem sp : 0 < p.s := by linarith only [p.s1]
theorem lp : 0 < p.L := lt_of_lt_of_le p.sp p.sl
theorem ap : 0 < p.α := lt_of_lt_of_le q_pos p.aq
theorem Hp : 0 < p.H := div_pos p.sp (by linarith only [p.up])
theorem axis_u : 2*p.u*p.H = p.s := by
  unfold H
  exact mul_div_cancel₀ _ (by linarith only [p.up])
theorem axis_sq : p.H^2 + p.s^2 / 4 = p.L^2 := by
  have hx := p.axis
  rw [← p.axis_u] at hx ⊢
  apply mul_left_cancel₀ (show 4*p.u^2 ≠ 0 by have := p.up; positivity)
  linarith only [hx]
theorem HL : p.H ≤ p.L :=
  le_of_sq_le_sq (by linarith only [p.axis_sq, sq_nonneg p.s]) p.lp.le
theorem Hlow : q*p.L ≤ p.H := by
  apply le_of_sq_le_sq _ p.Hp.le
  rw [mul_pow,q_sq]
  linarith only [p.axis_sq,(sq_le_sq₀ p.sp.le p.lp.le).mpr p.sl]

theorem alow : q/2 ≤ p.β := by
  apply le_of_sq_le_sq _ p.bp
  rw [div_pow,q_sq]
  linarith only [p.bq,sq_nonneg p.u]
theorem bpos : 0 < p.β := lt_of_lt_of_le (half_pos q_pos) p.alow
theorem b2 : p.β^2 ≤ 1/4 := by
  linarith only [(sq_le_sq₀ p.bp (by norm_num)).mpr p.bh]
theorem a2 : p.α^2 ≤ 13/16 := by
  linarith only [p.ab,p.bq,sq_nonneg p.u]
theorem au : p.α < 0.902 := by
  apply (sq_lt_sq₀ p.ap.le (by norm_num)).mp
  linarith only [p.a2]
theorem au_one : p.α < 1 := by linarith only [p.au]
theorem gp : 0 ≤ p.γ := Real.sqrt_nonneg _
theorem gs : p.γ^2 = 1-p.β^2 := Real.sq_sqrt (by linarith only [p.b2])
theorem ag : p.α ≤ p.γ := le_of_sq_le_sq (by linarith only [p.gs,p.ab]) p.gp
theorem gq : q ≤ p.γ := le_trans p.aq p.ag
theorem gu : p.γ < 0.902 := by
  apply (sq_lt_sq₀ p.gp (by norm_num)).mp
  linarith only [p.gs,p.bq,sq_nonneg p.u]

theorem cp : 0 ≤ p.c := by unfold c; linarith only [p.b2]
theorem cu : 4*p.c + 3*p.u^2 ≤ 1 := by unfold c; linarith only [p.bq]
theorem cq : p.c < 1 / 4 := by
  linarith only [p.cu, sq_pos_of_pos p.up]
theorem cs : p.γ^2 - 3*p.β^2 = p.c := by unfold c; linarith only [p.gs]
theorem ep : 0 ≤ p.e := by unfold e; linarith only [p.cp]
theorem eh : p.e < 1 / 2 := by unfold e; linarith only [p.cq]
theorem u2 : 3 * p.u^2 ≤ 1 := by linarith only [p.cu,p.cp]
theorem uu : p.u < 0.578 := by
  apply (sq_lt_sq₀ p.up.le (by norm_num)).mp
  linarith only [p.u2]
theorem uq : 2*q*p.u ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,mul_pow,q_sq]
  linarith only [p.u2]
theorem uq_c : 2*q*p.u ≤ 1-2*p.c := by
  apply le_of_sq_le_sq _ (by linarith only [p.cq])
  rw [mul_pow,mul_pow,q_sq]
  linarith only [p.cu,sq_nonneg p.c]
theorem u_root : p.u ≤ 2*q/3 := by
  apply le_of_sq_le_sq _ (by linarith only [q_pos])
  rw [div_pow,mul_pow,q_sq]
  linarith only [p.u2]

theorem ep_min : 12*q ≤ p.ell := by
  have h := mul_le_mul_of_nonneg_left
    (show (3:ℝ) ≤ 1+p.s+p.L by linarith only [p.sl,p.s1]) q_pos.le
  linarith only [p.fee,h]
theorem ell_sq : 4*q*(1+2*p.s) ≤ p.ell := by
  linarith only [p.fee,mul_le_mul_of_nonneg_left p.sl q_pos.le]
theorem elp : 0 < p.ell := by linarith only [p.ep_min,q_pos]
theorem Tp : 0 < p.T := mul_pos p.elp p.sp
theorem ell_q : 3*(1+p.s+p.L) ≤ p.ell*q := by
  have h := mul_le_mul_of_nonneg_right p.fee q_pos.le
  linarith only [h,congrArg (fun x : ℝ => x*(1+p.s+p.L)) q_sq]
theorem ell4 : 4 < p.ell*q := by linarith only [p.ell_q,p.sl,p.s1]
theorem ell_T : p.ell ≤ p.T := by unfold T; exact le_mul_of_one_le_right p.elp.le p.s1
theorem T_min : 12*q ≤ p.T := p.ep_min.trans p.ell_T
theorem T_num : 10.392 < p.T := by linarith only [p.T_min,q_lower]
theorem T_q : 9 ≤ p.T*q := by
  linarith only [mul_le_mul_of_nonneg_right p.T_min q_pos.le, q_sq]
theorem T_longs (hs : 2 ≤ p.s) : 20*q*p.s ≤ p.T := by
  have h : 20*q ≤ p.ell := by
    linarith only [p.ell_sq,mul_le_mul_of_nonneg_right hs q_pos.le]
  exact mul_le_mul_of_nonneg_right h p.sp.le
theorem T_long (hs : 2 ≤ p.s) : 34.64 < p.T := by
  linarith only [p.T_longs hs, mul_le_mul_of_nonneg_left hs q_pos.le, q_lower]

theorem Rq : 2*q ≤ p.R := by unfold R; linarith only [mul_nonneg q_pos.le p.cp]
theorem Rp : 0 < p.R := lt_of_lt_of_le q_twice_pos p.Rq
theorem Ru : p.R < 9/4 := by
  unfold R
  linarith only [mul_lt_mul_of_pos_left p.cq q_pos,q_upper]
theorem Reu : p.R+p.e*p.u ≤ 2*q*(1+11*p.c/6) := by
  unfold R e
  linarith only [mul_le_mul_of_nonneg_left p.u_root p.cp]
theorem Ru' : p.R+p.e*p.u < 2.53 := by
  linarith only [p.Reu, mul_lt_mul_of_pos_left p.cq q_pos,q_upper]

theorem d_eq : 2*p.u*p.d = 2*q-p.u := by
  unfold d
  have := p.up
  field_simp
  ring
theorem D_eq : 2*p.u*p.D = p.R-p.u := by
  unfold D
  have := p.up
  field_simp
  ring
theorem d_ge : 1 ≤ p.d := by
  apply le_of_mul_le_mul_left _ p.up
  linarith only [p.d_eq,p.u_root]
theorem dD : p.d ≤ p.D := by
  apply le_of_mul_le_mul_left _ p.up
  linarith only [p.d_eq,p.D_eq,p.Rq]
theorem D_ge : 1 ≤ p.D := le_trans p.d_ge p.dD
theorem Dp : 0 < p.D := lt_of_lt_of_le zero_lt_one p.D_ge
theorem dp : 0 < p.d := lt_of_lt_of_le zero_lt_one p.d_ge
theorem RsD : p.R ≤ 2*q*p.D := by
  have h : 3*p.u ≤ 2*q := by linarith only [p.u_root]
  linarith only [p.D_eq, mul_le_mul_of_nonneg_right h (show 0 ≤ p.D-1 by linarith only [p.D_ge]), p.d_eq, mul_le_mul_of_nonneg_left p.dD p.up.le, p.u_root]
theorem Ap : 0 ≤ p.A := by
  have h : q/p.s ≤ q := div_le_self q_pos.le p.s1
  unfold A
  linarith only [p.aq,h]
theorem Au : p.A < 0.451 := by
  unfold A
  linarith only [p.au,div_pos q_pos p.sp]
theorem eta_pos : 0 < p.η := by
  unfold η
  have := p.sp
  positivity
theorem eta_sub : p.A ≤ 1 - p.η := by
  have hs : 0 ≤ (p.s-1)^2 := sq_nonneg _
  have h : 0 ≤ 6*p.s^2+(6*q-13)*p.s+3*q := by
    linarith only [hs, p.s1, q_lower, mul_nonneg (show 0 ≤ q-0.866 by linarith only [q_lower])
      (sub_nonneg.mpr p.s1)]
  have he : (1-q/p.s)/2 ≤ 1-p.η := by
    unfold η
    have := p.sp
    field_simp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [h]
  unfold A
  linarith only [p.au_one,he]

end Params

/-- Restrictions on the four costs (3.2) of a single group. -/
structure Group (p : Params) where
  a : ℝ
  b : ℝ
  P : ℝ
  V : ℝ
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  P0 : 0 ≤ P
  V0 : 0 ≤ V
  au : a ≤ p.A
  bu : b ≤ p.A
  Pu : P ≤ p.β-p.u*p.α
  Vu : V ≤ p.β-p.u*q/p.s
  split : 0 < a+b → P = p.β-p.u*p.α

namespace Group
variable {p : Params} (g : Group p)

theorem sum_bound : g.P + p.u*(g.a+g.b) ≤ p.β - p.u*q/p.s := by
  have ha := mul_le_mul_of_nonneg_left (add_le_add g.au g.bu) p.up.le
  unfold Params.A at ha
  rw [mul_div_assoc]
  linarith only [g.Pu,ha]
theorem vβ : g.V ≤ p.β := by
  linarith only [g.Vu,div_pos (mul_pos p.up q_pos) p.sp]

end Group
end GP.Even.Slope
