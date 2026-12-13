import GPEven.SlopeParams

/-! The enlarged, upward pointing gradient in Lemma 17. -/
noncomputable section
namespace GP.Even.Slope.Params
open GP135
variable (p : Params)

theorem sum_γβ : p.γ + 2*q*p.β ≤ 2*q := by
  have h : p.γ ≤ 2*q*(1-p.β) := by
    apply le_of_sq_le_sq _ (mul_nonneg q_twice_pos.le (by linarith only [p.bh]))
    rw [mul_pow,mul_pow,q_sq]
    linarith only [p.gs, mul_nonneg (show 0 ≤ 1-p.β by linarith only [p.bh])
      (show 0 ≤ 1-2*p.β by linarith only [p.bh])]
  linarith only [h]

theorem diff_γβ : 2*q*p.c/3 ≤ p.γ-2*q*p.β := by
  have h₀ : 0 ≤ p.γ-2*q*p.β := by
    linarith only [p.gq, mul_le_mul_of_nonneg_left p.bh q_pos.le]
  have h : (p.γ+2*q*p.β)*(p.γ-2*q*p.β) = p.c := by
    rw [← sq_sub_sq,mul_pow,mul_pow,q_sq]
    linarith only [p.cs]
  apply le_of_mul_le_mul_left _ q_pos
  linarith only [h,mul_le_mul_of_nonneg_right p.sum_γβ h₀,
    congrArg (fun x : ℝ => x*p.c) q_sq]

theorem diff_γu : 2*q*(1+p.c)/3 ≤ p.γ-p.u*p.β := by
  have h : 3*p.u ≤ 2*q*(1-2*p.c) := by
    linarith only [mul_le_mul_of_nonneg_left p.uq_c q_pos.le,
      congrArg (fun x : ℝ => x*p.u) q_sq]
  linarith only [h,mul_le_mul_of_nonneg_left p.bh p.up.le,p.gq]

theorem left_gain : 15*p.c+24*p.c^2 ≤ 2*p.T*(p.γ*(1+p.e)-p.β*(p.R+p.e*p.u)) := by
  have h : (5/6*p.c+4/3*p.c^2)*q ≤ p.γ*(1+p.e)-p.β*(p.R+p.e*p.u) := by
    unfold R e
    linarith only [p.diff_γβ, mul_le_mul_of_nonneg_left p.diff_γu p.cp,
      mul_le_mul_of_nonneg_left p.bh (mul_nonneg q_pos.le p.cp)]
  have h' := mul_le_mul p.T_min h
    (mul_nonneg (by have := p.cp; positivity) q_pos.le) p.Tp.le
  linarith only [h',congrArg (fun x : ℝ => x*(5/6*p.c+4/3*p.c^2)) q_sq]

theorem left_cost :
    (-1-p.e)^2+(p.R+p.e*p.u)^2-4 ≤ 15*p.c+169*p.c^2/12 := by
  have h : (p.R+p.e*p.u)^2 ≤ 3*(1+11*p.c/6)^2 := by
    have h := (sq_le_sq₀ (add_nonneg p.Rp.le (mul_nonneg p.ep p.up.le))
      (mul_nonneg q_twice_pos.le (by linarith only [p.cp]))).mpr p.Reu
    rw [mul_pow,mul_pow,q_sq] at h
    linarith only [h]
  rw [show p.e = 2*p.c by rfl]
  rw [show p.e = 2*p.c by rfl] at h
  linarith only [h]

theorem left_defect :
    (-p.T*p.α-(-1-p.e))^2 + (-p.T*p.β-(p.R+p.e*p.u))^2 + (119/12)*p.c^2 ≤
      p.T^2+4 := by
  have hm : (-p.T*p.α-(-1-p.e))^2 ≤ (-p.T*p.γ-(-1-p.e))^2 := by
    rw [← neg_sq (-p.T*p.α-(-1-p.e)),← neg_sq (-p.T*p.γ-(-1-p.e))]
    have hu : 1+p.e ≤ p.T*p.α := by
      linarith only [p.T_q,p.eh,mul_le_mul_of_nonneg_left p.aq p.Tp.le]
    have h := mul_le_mul_of_nonneg_left p.ag p.Tp.le
    exact (sq_le_sq₀ (by linarith only [hu]) (by linarith only [hu,h])).mpr
      (by linarith only [h])
  linarith only [hm,p.left_cost,p.left_gain,congrArg (fun x : ℝ => p.T^2*x) p.gs]

end GP.Even.Slope.Params
