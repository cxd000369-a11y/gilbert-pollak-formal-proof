import GPEven.ZigMetric
import GPEven.ZigChain
import Mathlib.Tactic.LinearCombination

/-!
# Similarities of the model plane

Distances alone determine a finite configuration in the plane up to a
single common similarity. We give a coordinate construction to allow both
orientations and also collinear data. All subsequent lengths and covered
sets can be transported with the resulting equivalence.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

variable {c s r : ℝ} {N : ℕ} {P Z : ℕ → Plane}

def Scales (r : ℝ) (e : Plane ≃ Plane) : Prop :=
  ∀ x y, dist (e x) (e y) = r * dist x y

def rot (c s : ℝ) (x : Plane) : Plane := !₂[c*x 0+s*x 1,c*x 1-s*x 0]

@[simp] theorem rot_x (c s : ℝ) (x : Plane) : rot c s x 0 = c*x 0+s*x 1 := rfl
@[simp] theorem rot_y (c s : ℝ) (x : Plane) : rot c s x 1 = c*x 1-s*x 0 := rfl

theorem rot_cancel (h : c^2+s^2=1) (x : Plane) : rot c (-s) (rot c s x) = x := by
  ext k
  fin_cases k
  · change rot c (-s) (rot c s x) 0 = x 0
    simp only [rot_x,rot_y]
    linear_combination x 0 * h
  · change rot c (-s) (rot c s x) 1 = x 1
    simp only [rot_x,rot_y]
    linear_combination x 1 * h

def turn (c s : ℝ) (h : c^2+s^2=1) : Plane ≃ Plane where
  toFun := rot c s
  invFun := rot c (-s)
  left_inv := rot_cancel h
  right_inv x := by
    simpa only [neg_neg] using rot_cancel (c:=c) (s:=-s) (by rw [neg_sq,h]) x

theorem rot_dist (h : c^2+s^2=1) (x y : Plane) :
    dist (rot c s x) (rot c s y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq,dist_sq]
  simp only [rot_x,rot_y]
  linear_combination ((y 0 - x 0)^2 + (y 1 - x 1)^2) * h

theorem frame_exists (x y : Plane) (h : 0 < dist x y) :
    ∃ e : Plane ≃ Plane, (∀ a b, dist (e a) (e b) = dist a b) ∧
      e x = 0 ∧ e y 0 = dist x y ∧ e y 1 = 0 := by
  let c := (y 0 - x 0) / dist x y
  let s := (y 1 - x 1) / dist x y
  have hc : c^2 + s^2 = 1 := by
    unfold c s
    rw [div_pow,div_pow,← add_div,← dist_sq,div_self (pow_ne_zero _ h.ne')]
  let sub : Plane ≃ Plane :=
    { toFun := fun a => a-x
      invFun := fun a => a+x
      left_inv := fun a => sub_add_cancel a x
      right_inv := fun a => add_sub_cancel_right a x }
  refine ⟨sub.trans (turn c s hc),?_,?_,?_,?_⟩
  · intro a b
    change dist (rot c s (a-x)) (rot c s (b-x)) = _
    rw [rot_dist hc,dist_sub_right]
  · change rot c s (x-x) = 0
    rw [sub_self]
    ext k
    fin_cases k <;> simp
  · change rot c s (y-x) 0 = _
    rw [rot_x,PiLp.sub_apply,PiLp.sub_apply]
    unfold c s
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff h.ne']
    linarith only [dist_sq x y]
  · change rot c s (y-x) 1 = _
    rw [rot_y,PiLp.sub_apply,PiLp.sub_apply]
    unfold c s
    ring

theorem diag_exists (hr : 0 < r) (s : ℝ) (hs : s^2 = r^2) :
    ∃ e : Plane ≃ Plane, Scales r e ∧ (∀ x, e x 0 = r*x 0) ∧ (∀ x, e x 1 = s*x 1) := by
  let diag (u v : ℝ) (x : Plane) : Plane := !₂[u*x 0,v*x 1]
  have hs' : s ≠ 0 := fun h => (pow_ne_zero 2 hr.ne') (by rw [← hs,h,zero_pow (by decide)])
  let e : Plane ≃ Plane :=
    { toFun := diag r s
      invFun := diag r⁻¹ s⁻¹
      left_inv := by
        intro x
        ext k
        fin_cases k
        · exact inv_mul_cancel_left₀ hr.ne' (x 0)
        · exact inv_mul_cancel_left₀ hs' (x 1)
      right_inv := by
        intro x
        ext k
        fin_cases k
        · exact mul_inv_cancel_left₀ hr.ne' (x 0)
        · exact mul_inv_cancel_left₀ hs' (x 1) }
  refine ⟨e,?_,fun _ => rfl,fun _ => rfl⟩
  intro x y
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hr.le dist_nonneg)).mp
  rw [dist_sq,mul_pow,dist_sq]
  change (r*y 0-r*x 0)^2 + (s*y 1-s*x 1)^2 = _
  rw [← mul_sub,← mul_sub,mul_pow,mul_pow s,hs,mul_add]


/-- If horizontal coordinates agree and all pairwise distances agree, then
one common vertical sign works, including when some heights vanish. -/
private theorem ordinate_sign (a b : ℕ → ℝ)
    (h : ∀ i ≤ N, b i ^ 2 = a i ^ 2)
    (k : ∀ i ≤ N, ∀ l ≤ N, (b i - b l)^2 = (a i - a l)^2) :
    (∀ i ≤ N, b i = a i) ∨ (∀ i ≤ N, b i = -a i) := by
  by_cases e : ∀ i ≤ N, b i = a i
  · exact Or.inl e
  push_neg at e
  obtain ⟨i,hi,hn⟩ := e
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp (h i hi)).resolve_left hn
  right
  intro l hl
  have hu : b i * b l = a i * a l := by linarith only [h i hi,h l hl,k i hi l hl]
  have hz : a i ≠ 0 := by
    intro hzero
    exact hn (by rw [hneg,hzero,neg_zero])
  apply mul_left_cancel₀ hz
  rw [hneg] at hu
  linarith only [hu]

/-- Place two distance arrays into normalized frames and compare them. -/
theorem similarity_of_dist {Q : ℕ → Plane} (hN : 1 ≤ N) (hp : 0 < dist (P 0) (P 1))
    (hr : 0 < r)
    (h : ∀ i ≤ N, ∀ l ≤ N, dist (Q i) (Q l) = r * dist (P i) (P l)) :
    ∃ e : Plane ≃ Plane, Scales r e ∧ ∀ i ≤ N, e (P i) = Q i := by
  have h₁ := h 0 (Nat.zero_le _) 1 hN
  have hq : 0 < dist (Q 0) (Q 1) := h₁.symm ▸ mul_pos hr hp
  obtain ⟨f,hf,f₀,fx,fy⟩ := frame_exists _ _ hp
  obtain ⟨g,hg,g₀,gx,gy⟩ := frame_exists _ _ hq
  let a (i : ℕ) := f (P i)
  let b (i : ℕ) := g (Q i)
  have all (i) (hi : i ≤ N) (l) (hl : l ≤ N) :
      (b i 0-b l 0)^2 + (b i 1-b l 1)^2 =
      r^2 * ((a i 0-a l 0)^2 + (a i 1-a l 1)^2) := by
    rw [←dist_sq,←dist_sq,←mul_pow,hg,hf,h l hl i hi]
  have h₀ (i) (hi : i ≤ N) :
      b i 0^2 + b i 1^2 = r^2 * (a i 0^2 + a i 1^2) := by
    have e := all i hi 0 (Nat.zero_le _)
    rw [show b 0 = 0 from g₀,show a 0 = 0 from f₀] at e
    simpa only [PiLp.zero_apply,sub_zero] using e
  have eqx (i) (hi : i ≤ N) : b i 0 = r * a i 0 := by
    have e := all i hi 1 hN
    rw [show a 1 0 = _ from fx,show a 1 1 = 0 from fy,show b 1 0 = _ from gx,
      show b 1 1 = 0 from gy,h₁] at e
    apply mul_left_cancel₀ (mul_pos hr hp).ne'
    linarith only [h₀ i hi,e]
  have eqy (i) (hi : i ≤ N) : (b i 1)^2 = (r * a i 1)^2 := by
    have e := h₀ i hi
    rw [eqx i hi] at e
    linarith only [e]
  have eqdy (i) (hi : i ≤ N) (l) (hl : l ≤ N) :
      (b i 1 - b l 1)^2 = (r * a i 1 - r * a l 1)^2 := by
    have e := all i hi l hl
    rw [eqx i hi,eqx l hl] at e
    linarith only [e]
  have ez : ∃ s : ℝ, s^2 = r^2 ∧ ∀ i ≤ N, b i 1 = s * a i 1 := by
    rcases ordinate_sign (fun i => r * a i 1) (fun i => b i 1) eqy eqdy with e|e
    · exact ⟨r,rfl,e⟩
    exact ⟨-r,neg_sq _,fun i hi => by rw [neg_mul]; exact e i hi⟩
  obtain ⟨s,hs,ey⟩ := ez
  obtain ⟨d,hd,dx,dy⟩ := diag_exists hr s hs
  refine ⟨(f.trans d).trans g.symm,?_,?_⟩
  · intro x y
    rw [←hg]
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,hd _ _,hf]
  intro i hi
  apply g.injective
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  ext k
  fin_cases k
  · exact (dx _).trans (eqx i hi).symm
  · exact (dy _).trans (ey i hi).symm

variable {e : Plane ≃ Plane}

theorem Scales.symm (he : Scales r e) (hr : 0 < r) : Scales r⁻¹ e.symm := by
  intro x y
  have h := he (e.symm x) (e.symm y)
  rw [e.apply_symm_apply,e.apply_symm_apply] at h
  rw [h,inv_mul_cancel_left₀ hr.ne']

theorem Scales.lineMap (he : Scales r e) (x y : Plane) (t : ℝ) :
    e (AffineMap.lineMap x y t) = AffineMap.lineMap (e x) (e y) t := by
  let z := AffineMap.lineMap x y t
  have h : dist (e z) (AffineMap.lineMap (e x) (e y) t) ^ 2 = 0 := by
    have h₀ := dist_line_sq z x y t
    rw [show AffineMap.lineMap x y t = z from rfl,dist_self,zero_pow (by decide)] at h₀
    rw [dist_line_sq,he _ _,he _ _,he _ _]
    linear_combination -r^2 * h₀
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem Scales.segment_iff (he : Scales r e) (x y z : Plane) :
    e z ∈ segment ℝ (e x) (e y) ↔ z ∈ segment ℝ x y := by
  rw [segment_eq_image_lineMap,segment_eq_image_lineMap]
  simp only [Set.mem_image,←he.lineMap,e.injective.eq_iff]

theorem Scales.chainLength_map (he : Scales r e) (N : ℕ) (P Z : ℕ → Plane) :
    chainLength N (e ∘ P) (e ∘ Z) = r * chainLength N P Z := by
  simp only [chainLength,Function.comp_apply,he _ _,mul_add,mul_sum]

theorem Scales.chain_map (he : Scales r e) (N : ℕ) (P Z : ℕ → Plane) :
    chain N (e ∘ P) (e ∘ Z) = e '' chain N P Z := by
  ext p
  obtain ⟨p,rfl⟩ := e.surjective p
  simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right]
  simp only [chain,Function.comp_apply,Set.mem_setOf_eq,he.segment_iff]

theorem Scales.chain_eq_iff (he : Scales r e)
    {P' Z' : ℕ → Plane} :
    chain N (e ∘ P) (e ∘ Z) = chain N (e ∘ P') (e ∘ Z') ↔ chain N P Z = chain N P' Z' := by
  rw [he.chain_map,he.chain_map]
  exact (Set.image_injective.mpr e.injective).eq_iff

theorem similarity {j : ℕ} {t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) (hr : 0 < r)
    (hp : ∀ i ≤ N, ∀ l ≤ N, dist (P i) (P l) = r * dist (point j t i) (point j t l)) :
    ∃ e : Plane ≃ Plane, Scales r e ∧ ∀ i ≤ N, e (point j t i) = P i :=
  similarity_of_dist hN (dist_pos.mpr (mt (point_inj j ht).eq_iff.mp (by decide))) hr hp

end GP.Zig
