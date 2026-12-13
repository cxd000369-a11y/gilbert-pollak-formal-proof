import GPEven.FlexBase

/-!
# Affine coordinates on the two diagonals

For the estimate on the second diagonal we use the squared distance
between two interpolated points. Their affine parameters are fixed by
the original quadrilateral. In particular, we can work entirely in the
Euclidean plane, with no dimension-changing construction.
-/
noncomputable section
namespace GP.Even.Flex
open GP135 Motion
open AffineMap (lineMap)

variable {a b c d : Plane} {s t : ℝ}

theorem ratio {u v : ℝ} (h : u*v < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*u + t*v = 0 := by
  have hn : u - v ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e] at h
    exact not_lt.mpr (mul_self_nonneg v) h
  refine ⟨u / (u-v),?_,?_,?_⟩
  · rcases mul_neg_iff.mp h with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact div_pos hu (sub_pos.mpr (hv.trans hu))
    exact div_pos_of_neg_of_neg hu (sub_neg.mpr (hu.trans hv))
  · rw [←sub_pos,one_sub_div hn]
    rcases mul_neg_iff.mp h with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact div_pos (by linarith) (sub_pos.mpr (hv.trans hu))
    exact div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr (hu.trans hv))
  rw [one_sub_div hn]
  field_simp
  ring

theorem intersection (h : cross (c-a) (b-a) * cross (c-a) (d-a) < 0) :
    ∃ s t : ℝ, 0 < t ∧ t < 1 ∧ lineMap a c s = lineMap b d t := by
  obtain ⟨t,ht,ht',he⟩ := ratio h
  have hca : c-a ≠ 0 := by
    intro e
    rw [e] at h
    simp [cross] at h
  have h₁ : lineMap b d t - a = (1-t) • (b-a) + t • (d-a) := by
    rw [AffineMap.lineMap_apply_module]
    module
  have h₂ : cross (c-a) (lineMap b d t - a) = 0 := by
    rw [h₁,cross_add,cross_smul,cross_smul,he]
  obtain ⟨s,hs⟩ := of_cross_zero hca h₂
  refine ⟨s,t,ht,ht',?_⟩
  rw [AffineMap.lineMap_apply_module',←hs,sub_add_cancel]

theorem end_weight (x b d : Plane) (t : ℝ) :
    (1-t) * dist x b ^ 2 + t * dist x d ^ 2 =
      dist x (lineMap b d t) ^ 2 + t*(1-t)*dist b d ^ 2 := by
  rw [dist_line_sq,sub_add_cancel]

theorem joint_sq (a b c d : Plane) (s t : ℝ) :
    dist (lineMap a c s) (lineMap b d t) ^ 2 =
    (1-s) * ((1-t) * dist a b ^ 2 + t * dist a d ^ 2) +
       s * ((1-t) * dist c b ^ 2 + t * dist c d ^ 2) -
       s*(1-s)*dist a c ^ 2 - t*(1-t)*dist b d ^ 2 := by
  rw [dist_comm,dist_line_sq,dist_comm _ a,dist_comm _ c,dist_line_sq,dist_line_sq]
  ring

theorem joint_bias (h : lineMap a c s = lineMap b d t) :
    ((1-t)*dist a b ^ 2 + t*dist a d ^ 2) -
      ((1-t)*dist c b ^ 2 + t*dist c d ^ 2) = (2*s-1)*dist a c ^ 2 := by
  rw [end_weight,end_weight,←h,dist_line_sq,dist_line_sq,
    dist_self,dist_self,dist_comm c a]
  ring

structure Sides (a b c d A B C D : Plane) : Prop where
  ab : dist A B = dist a b
  bc : dist B C = dist b c
  cd : dist C D = dist c d
  da : dist D A = dist d a

variable {A B C D : Plane}

theorem Sides.turn (h : Sides a b c d A B C D) : Sides b a d c B A D C :=
  ⟨by rw [dist_comm,h.ab,dist_comm],by rw [dist_comm,h.da,dist_comm],
    by rw [dist_comm,h.cd,dist_comm],by rw [dist_comm,h.bc,dist_comm]⟩

/-- At fixed side lengths, the weighted sum of the two changes is
exactly the negative squared distance between the two new joints. -/
theorem Sides.balance (h : Sides a b c d A B C D) (he : lineMap a c s = lineMap b d t) :
    s*(1-s)*(dist A C ^ 2 - dist a c ^ 2) + t*(1-t)*(dist B D ^ 2 - dist b d ^ 2) =
      -dist (lineMap A C s) (lineMap B D t) ^ 2 := by
  have hh := joint_sq a b c d s t
  rw [he,dist_self,zero_pow (by decide),dist_comm a d,dist_comm c b] at hh
  rw [joint_sq,dist_comm A D,dist_comm C B,h.ab,h.bc,h.cd,h.da]
  linarith only [hh]

theorem Sides.half (h : Sides a b c d A B C D) (he : lineMap a c s = lineMap b d t)
    (he' : lineMap A C s = lineMap B D t) (hd : dist A C ^ 2 ≠ dist a c ^ 2) : s = 1/2 := by
  have e := joint_bias he'
  rw [dist_comm A D,dist_comm C B,h.ab,h.bc,h.cd,h.da,dist_comm d a,dist_comm b c,
      joint_bias he] at e
  have h₀ := (mul_eq_zero.mp (show (2*s-1) * (dist A C ^ 2 - dist a c ^ 2) = 0 by
    rw [mul_sub]; exact sub_eq_zero.mpr e.symm)).resolve_right (sub_ne_zero.mpr hd)
  linarith only [h₀]


variable {A' B' C' D' : Plane}

theorem Sides.average (hp : Sides a b c d A B C D) (hm : Sides a b c d A' B' C' D')
    (he : lineMap a c s = lineMap b d t) (ht : 0 < t) (ht' : t < 1)
    (hd : dist A C ^ 2 + dist A' C' ^ 2 = 2 * dist a c ^ 2) :
    dist B D ^ 2 + dist B' D' ^ 2 ≤ 2 * dist b d ^ 2 := by
  apply le_of_mul_le_mul_left _ (mul_pos ht (sub_pos.mpr ht'))
  linarith only [hp.balance he,hm.balance he,congrArg (fun z : ℝ => s*(1-s)*z) hd,
    sq_nonneg (dist (lineMap A C s) (lineMap B D t)),
    sq_nonneg (dist (lineMap A' C' s) (lineMap B' D' t))]

theorem Sides.equality (hp : Sides a b c d A B C D) (hm : Sides a b c d A' B' C' D')
    (he : lineMap a c s = lineMap b d t)
    (hd : dist A C ^ 2 + dist A' C' ^ 2 = 2 * dist a c ^ 2)
    (hb : dist B D ^ 2 + dist B' D' ^ 2 = 2 * dist b d ^ 2)
    (hc : dist A C ^ 2 ≠ dist a c ^ 2) : a + c = b + d := by
  have hj : lineMap A C s = lineMap B D t := by
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [hp.balance he,hm.balance he,congrArg (fun z : ℝ => s*(1-s)*z) hd,
      congrArg (fun z : ℝ => t*(1-t)*z) hb, sq_nonneg (dist (lineMap A C s) (lineMap B D t)),
      sq_nonneg (dist (lineMap A' C' s) (lineMap B' D' t))]
  have hs := hp.half he hj hc
  have hh : dist B D ^ 2 ≠ dist b d ^ 2 := by
    intro hh
    have hu := hp.balance he
    rw [hj,dist_self,hh,hs] at hu
    exact hc (by linarith only [hu])
  have ht := hp.turn.half he.symm hj.symm hh
  rw [ht,hs,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module] at he
  linear_combination (norm := module) (2:ℝ) • he

end GP.Even.Flex
