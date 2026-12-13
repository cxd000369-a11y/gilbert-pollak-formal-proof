import GPEven.ZigMirror

/-!
# Two distinct geometric networks

The midpoint of the first main rod leaves the original union of segments
under reflection. This proves the distinction of the networks as plane
subsets, independently of the labels of their rods or branch vertices.
-/
noncomputable section
namespace GP.Zig
open GP135

variable {N j : ℕ} {r t : ℝ} {x y p : Plane}

theorem across_first (N j : ℕ) (t : ℝ) : across (branch N j t 1) = 0 := by
  have h := branch_step N j t 0
  rw [branch_zero,tip_zero,eps_zero] at h
  simp only [PiLp.zero_apply,sub_zero] at h
  unfold across
  linarith only [h]

theorem across_segment (hp : p ∈ segment ℝ x y) (hx : across x = 0)
    (hy : across y = 0) : across p = 0 := by
  obtain ⟨a,b,_,_,_,rfl⟩ := hp
  unfold across at *
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination a * hx + b * hy

/-- To the left of the first branch vertex the drawing lies entirely
on the line through the first main rod. -/
theorem first_only (hN : 3 ≤ N) (ht : 0 ≤ t)
    (hp : p ∈ chain N (tip N j t) (branch N j t)) (hl : p 0 < branch N j t 1 0) :
    across p = 0 := by
  have hm := branch_strict hN ht j
  have h0 : across (tip N j t 0) = 0 := by simp [tip_zero,across]
  rcases hp with ⟨i,_,hi⟩ | ⟨i,_,hi⟩
  · have hle := (segment_projection hi (hm (Nat.lt_succ_self i)).le).1
    have hi' : i < 1 := hm.lt_iff_lt.mp (hle.trans_lt hl)
    rw [show i = 0 by omega,branch_zero] at hi
    exact across_segment hi h0 (across_first N j t)
  have hle := segment_projection_eq hi (branch_x N j t i)
  have hi' : i < 1 := hm.lt_iff_lt.mp (hle.ge.trans_lt hl)
  rw [show i = 0 by omega,branch_zero] at hi
  exact across_segment hi h0 h0

theorem first_midpoint (j : ℕ) (hN : 3 ≤ N) (ht : 0 ≤ t) :
    ∃ p ∈ chain N (tip N j t) (branch N j t),
      tiltedMirror N t p ∉ chain N (tip N j t) (branch N j t) := by
  let x := branch N j t 1
  let p := (1/2:ℝ) • x
  have hx : 0 < x 0 := by
    have h := branch_strict hN ht j (show (0:ℕ) < 1 by decide)
    change branch N j t 0 0 < x 0 at h
    rwa [branch_zero,tip_zero,PiLp.zero_apply] at h
  have hxy : q * x 1 = x 0 / 2 := sub_eq_zero.mp (across_first N j t)
  have hy : 0 < x 1 := pos_of_mul_pos_right (hxy.symm ▸ half_pos hx) q_pos.le
  have hs : (x 1)^2 = (x 0)^2 / 3 := by
    have e := congrArg (fun z : ℝ => z ^ 2) hxy
    dsimp only at e
    rw [mul_pow,q_sq] at e
    linarith only [e]
  refine ⟨p,.inl ⟨0,by omega,?_⟩,?_⟩
  · rw [branch_zero,tip_zero]
    exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by simp [x,p]⟩
  have hp : across p = 0 := by
    simp only [across,p,PiLp.smul_apply,smul_eq_mul]
    linear_combination hxy / 2
  have hp' : 0 < along p := by
    simp only [along,p,PiLp.smul_apply,smul_eq_mul]
    have := q_pos
    positivity
  have hc : 0 < co N t := by
    linarith only [co_gt hN ht,mul_pos (sn_pos N t) q_pos]
  let z := tiltedMirror N t p
  have hz : z 0 < x 0 := by
    have e : dist 0 z = dist 0 p := by
      simpa only [tiltedMirror_zero,one_mul] using tiltedMirror_scales N t 0 p
    have e' := congrArg (fun a : ℝ => a ^ 2) e
    dsimp only at e'
    rw [dist_sq,dist_sq] at e'
    simp only [p,PiLp.zero_apply,sub_zero,PiLp.smul_apply,smul_eq_mul] at e'
    apply lt_of_not_ge
    intro h
    linarith only [hs,e',sq_pos_of_pos hx,sq_nonneg (z 1),pow_le_pow_left₀ hx.le h 2]
  intro hm
  have hzero := first_only hN ht hm hz
  rw [across_mirror N t hp] at hzero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc.ne')
    (sn_pos N t).ne') hp'.ne') hzero

theorem mirror_distinct (j : ℕ) (hN : 3 ≤ N) (ht : 0 ≤ t) :
    chain N (tip N j t) (branch N j t) ≠
      chain N (tiltedMirror N t ∘ tip N j t) (tiltedMirror N t ∘ branch N j t) := by
  rw [(tiltedMirror_scales N t).chain_map]
  obtain ⟨p,hp,hq⟩ := first_midpoint j hN ht
  intro e
  apply hq
  rw [e]
  exact ⟨p,hp,rfl⟩

theorem two_optima {X : Finset Plane} {P : ℕ → Plane}
    (hj : j < 3) (ht : 0 ≤ t) (hex : t = 0 ∨ j = 0 ∨ j = 2) (hr : 0 < r)
    (hp : ∀ a ≤ 3, ∀ b ≤ 3, dist (P a) (P b) = r * dist (point j t a) (point j t b))
    (hx : ∀ p ∈ X, ∃ i ≤ 3, P i = p) (hmin : r * target 3 t ≤ S X) :
    ∃ A B, GP.Even.OptNetwork X A ∧ GP.Even.OptNetwork X B ∧ A ≠ B := by
  obtain ⟨e,he,h⟩ := fit (by decide) ht hr hp
  let U := tip 3 j t
  let V := branch 3 j t
  let f := tiltedMirror 3 t
  have hf := tiltedMirror_scales 3 t
  have hl : chainLength 3 U V = target 3 t :=
    branch_length le_rfl ⟨2,by decide⟩ hj ht
  have hs := le_antisymm hmin (S_le_target le_rfl ⟨2,by decide⟩ hj ht hr hp hx)
  refine ⟨chain 3 (e ∘ U) (e ∘ V),chain 3 (e ∘ (f ∘ U)) (e ∘ (f ∘ V)),?_,?_,?_⟩
  · apply chain_optimal
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := hx p hp
      exact ⟨i,hi,h i hi⟩
    rw [he.chainLength_map,hl,hs]
  · apply chain_optimal
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := hx p hp
      refine ⟨flip i,flip_le hi,?_⟩
      change e (tiltedMirror 3 t (tip 3 j t (flip i))) = P i
      rw [mirror_tip 3 hex (flip_le hi),flip_flip,h i hi]
    rw [he.chainLength_map,show f = tiltedMirror 3 t from rfl,
      hf.chainLength_map,one_mul,hl,hs]
  exact fun eq => mirror_distinct j le_rfl ht (he.chain_eq_iff.mp eq)

end GP.Zig
