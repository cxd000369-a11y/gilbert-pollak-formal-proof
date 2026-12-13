import GPEven.SlopeParams

/-! The enlarged, downward pointing gradient in Lemma 17.
The quintic is handled by subtracting its tangent at 3/5 and factoring
the remainder. All comparisons use rational constants in ℝ. -/

noncomputable section
namespace GP.Even.Slope
open GP135

def upperCost (c : ℝ) := 7 + 49*c/12
def lowerGain (c : ℝ) := 3 - 35*c/12 - 49*c^2/12

private theorem quintic (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    0 < 29025-77809*v+17850*v^2+59598*v^3-3675*v^4-8477*v^5 := by
  have hh : v^2 ≤ 1 := by linarith only [(sq_le_sq₀ h0 zero_le_one).mpr h1]
  have hv : v^3 ≤ 1 := by
    rw [pow_succ]
    exact le_trans (mul_le_of_le_one_right (sq_nonneg _) h1) hh
  have hq : 0 ≤ 9759309/125 + 1150821*v/25 - 69237*v^2/5 - 8477*v^3 := by
    linarith only [hh,hv,h0]
  linarith only [mul_nonneg hq (sq_nonneg (v-3/5)),h1]

private theorem growth {c v T : ℝ} (hc : c = (1-v^2)/4) (h0 : 0 < v)
    (h1 : v ≤ 1) (hT : 173*v/50 + 3/2 ≤ T*v/2) :
    (47/25)*upperCost c < (T/2)*lowerGain c := by
  subst c
  have hp : 0 < lowerGain ((1-v^2)/4) := by
    unfold lowerGain
    have h : (1-v^2)^2 ≤ 1 := by
      have hh : v^2 ≤ 1 := by linarith only [(sq_le_sq₀ h0.le zero_le_one).mpr h1]
      have hle : 1-v^2 ≤ 1 := by linarith only [sq_nonneg v]
      linarith only [(sq_le_sq₀ (sub_nonneg.mpr hh) zero_le_one).mpr hle]
    linarith only [h,sq_nonneg v]
  apply lt_of_mul_lt_mul_left _ h0.le
  have h := mul_le_mul_of_nonneg_right hT hp.le
  unfold upperCost lowerGain at *
  linarith only [h,quintic v h0.le h1]

namespace Params
variable (p : Params)

theorem gain_pos : 0 < lowerGain p.c := by
  unfold lowerGain
  linarith only [p.cq,(sq_le_sq₀ p.cp (by norm_num)).mpr p.cq.le]

theorem gain_over_cost : (47/25)*upperCost p.c < (p.T/2)*lowerGain p.c := by
  let v := Real.sqrt (1-4*p.c)
  have h0 : 0 < v := Real.sqrt_pos.mpr (by linarith only [p.cq])
  have hv : v^2 = 1-4*p.c := Real.sq_sqrt (by linarith only [p.cq])
  have h1 : v ≤ 1 := le_of_sq_le_sq (by linarith only [p.cp,hv]) zero_le_one
  have hlarge : 2*q*p.u ≤ v := by
    apply le_of_sq_le_sq _ h0.le
    rw [mul_pow,mul_pow,q_sq]
    linarith only [p.cu,hv]
  have hL : q ≤ v*p.L := by
    have hH : 1 ≤ 2*p.u*p.L := by
      linarith only [p.s1,p.axis_u,mul_le_mul_of_nonneg_left p.HL p.up.le]
    linarith only [mul_le_mul_of_nonneg_right hlarge p.lp.le,
      mul_le_mul_of_nonneg_left hH q_pos.le]
  apply growth (v := v) (by linarith only [hv]) h0 h1
  have hT : 4*q*(2+p.L) ≤ p.T := by
    linarith only [p.fee, p.ell_T,mul_le_mul_of_nonneg_left p.s1 q_pos.le]
  linarith only [mul_le_mul_of_nonneg_right hT h0.le, mul_le_mul_of_nonneg_left hL q_pos.le,
    q_sq, mul_lt_mul_of_pos_right q_lower h0, h0]

theorem R_sq : p.R^2 - 3 = p.c*upperCost p.c := by
  unfold R upperCost
  rw [mul_pow,mul_pow,q_sq]
  ring

theorem βR_sq : (p.β*p.R)^2 = (3/4)*(1-p.c)*(1+7*p.c/6)^2 := by
  have h : p.β^2 = (1-p.c)/4 := by unfold c; ring
  unfold R
  rw [mul_pow,h,mul_pow,mul_pow,q_sq]
  ring

theorem βR_bound : p.β*p.R ≤ 31/32 := by
  have hh : 0 ≤ 193/256 - 63*p.c/64 - 49*p.c^2/48 := by
    linarith only [p.cq,(sq_le_sq₀ p.cp (by norm_num)).mpr p.cq.le]
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [p.βR_sq,mul_nonneg (sub_nonneg.mpr p.cq.le) hh]

theorem βR_gap : (p.β*p.R)^2-p.γ^2 = p.c*lowerGain p.c/4 := by
  unfold lowerGain
  linarith only [p.βR_sq,p.gs,p.cs]

theorem right_defect :
    p.R^2-3 ≤ 2*p.T*(p.β*p.R-p.α) ∧
    (0 < p.c → p.R^2-3 < 2*p.T*(p.β*p.R-p.α)) := by
  have hz : 0 < p.β*p.R+p.γ := add_pos_of_pos_of_nonneg (mul_pos p.bpos p.Rp) p.gp
  have hc : 0 ≤ upperCost p.c := by unfold upperCost; linarith only [p.cp]
  have hf := mul_le_mul_of_nonneg_right
    (show p.β*p.R+p.γ ≤ 47/25 by linarith only [p.βR_bound,p.gu]) (mul_nonneg p.cp hc)
  have hgap : 2*p.T*(p.β*p.R-p.γ)*(p.β*p.R+p.γ) = p.c*(p.T/2)*lowerGain p.c := by
    linarith only [congrArg (fun x : ℝ => p.T*x) p.βR_gap]
  have ha : 2*p.T*(p.β*p.R-p.γ) ≤ 2*p.T*(p.β*p.R-p.α) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left p.ag _) (by linarith only [p.Tp])
  rw [p.R_sq]
  constructor
  · refine le_trans ?_ ha
    apply le_of_mul_le_mul_right _ hz
    linarith only [hf,hgap,mul_le_mul_of_nonneg_left p.gain_over_cost.le p.cp]
  · intro he
    refine lt_of_lt_of_le ?_ ha
    apply lt_of_mul_lt_mul_right _ hz.le
    linarith only [hf,hgap,mul_lt_mul_of_pos_left p.gain_over_cost he]

end Params
end GP.Even.Slope
