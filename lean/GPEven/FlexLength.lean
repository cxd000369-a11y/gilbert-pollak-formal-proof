import GPEven.FlexBox
import GPEven.Contest

/-!
# Two opposite changes of the inner product

Every tight base is fixed. Strict concavity of the square root makes
the sum of the two trial lengths strictly smaller than twice the original
length as soon as a single rod uses both directions.
-/
noncomputable section
namespace GP.Even.Flex
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace

variable {L : Type} {u : Ultra L} {r : Trial L} {f : Axes}
    {x y : Plane} {t : ℝ}

def redraw (r : Trial L) (f : Axes) (t : ℝ) : Trial L :=
  {r with x := f.deform t ∘ r.x, z := f.deform t ∘ r.z}

theorem Axes.fixed (ht : 0 < f.slack t) (hx : f.p (x-y) * f.q (x-y) = 0) :
    dist (f.deform t x) (f.deform t y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [f.dist_deform ht,hx,mul_zero,add_zero]

theorem Box.spaced (h : Box u r f) (hs : Spaced u r.s r.x) :
    ∀ᶠ t in 𝓝 (0:ℝ), Spaced u r.s (f.deform t ∘ r.x) := by
  unfold Spaced
  apply (eventually_all_finset _).mpr
  intro i hi
  apply (eventually_all_finset _).mpr
  intro k hk
  rcases (hs i hi k hk).eq_or_lt with he | hl
  · filter_upwards [f.small] with t ht
    exact (Axes.fixed ht (h.tight i hi k hk he.symm)).trans he.symm |>.ge
  let a := f.p (r.x i-r.x k) * f.q (r.x i-r.x k)
  have hc : ContinuousAt (fun t : ℝ => dist (r.x i) (r.x k)^2 + 2*t*a) 0 :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), u.d i k ^ 2 < dist (r.x i) (r.x k)^2 + 2*t*a :=
    continuousAt_const.eventually_lt hc (by
      simpa using (sq_lt_sq₀ (u.nonneg _ _) dist_nonneg).mpr hl)
  filter_upwards [f.small,hh] with t ht hh
  apply (sq_le_sq₀ (u.nonneg _ _) dist_nonneg).mp
  rw [Function.comp_apply,Function.comp_apply,f.dist_deform ht]
  exact hh.le

theorem Box.valid [Fintype L] [DecidableEq L] (h : Box u r f) (hr : r.Valid u) (ht : 0 < f.slack t)
    (hs : Spaced u r.s (f.deform t ∘ r.x)) : (redraw r f t).Valid u := by
  refine ⟨hr.ends,hr.link,hr.sub,hr.marked,hr.groups,hr.disj,hr.cover,hs,?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb,he,hi'⟩ := hr.pin i hi
    exact ⟨ha,hb,(Axes.fixed ht (h.tight _ ha _ hb he)).trans he,hi'⟩
  intro i hi
  change f.deform t (r.z i) = (r.P i).pt (f.deform t ∘ r.x)
  rw [hr.placed i hi]
  simp only [Pin.pt,AffineMap.lineMap_apply_module,map_add,map_smul,Function.comp_apply]

theorem pair_le {a b c : ℝ} (hc : 0 ≤ c) (hab : 0 ≤ a+b) (h : a^2+b^2 = 2*c^2) :
    a+b ≤ 2*c := by
  apply (sq_le_sq₀ hab (by positivity : 0 ≤ 2*c)).mp
  linarith only [h,sq_nonneg (a-b)]

theorem axis_pair (hp : 0 < f.slack t) (hm : 0 < f.slack (-t)) (x y : Plane) :
    dist (f.deform t x) (f.deform t y)^2 + dist (f.deform (-t) x) (f.deform (-t) y)^2 =
      2 * dist x y ^ 2 := by
  rw [f.dist_deform hp,f.dist_deform hm]
  ring

theorem axis_eq (hp : 0 < f.slack t) (hm : 0 < f.slack (-t)) (ht : 0 < t)
    (he : dist (f.deform t x) (f.deform t y) + dist (f.deform (-t) x) (f.deform (-t) y) =
      2 * dist x y) : f.p (x-y) * f.q (x-y) = 0 := by
  have hab : dist (f.deform t x) (f.deform t y) = dist (f.deform (-t) x) (f.deform (-t) y) := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [axis_pair hp hm x y,congrArg (fun z : ℝ => z^2) he]
  apply (mul_eq_zero.mp (show 2*t*(f.p (x-y)*f.q (x-y)) = 0 from ?_)).resolve_left
    (by positivity)
  linarith only [f.dist_deform hp x y,f.dist_deform hm x y,congrArg (fun z : ℝ => z^2) hab]

def Rods (r : Trial L) (f : Axes) : Prop :=
  ∀ e ∈ r.E, f.p (r.z e.1-r.z e.2) * f.q (r.z e.1-r.z e.2) = 0

theorem Rods.neighbor (h : Rods r f) {i j : ℕ} (hj : j ∈ neighbors r.E i) :
    f.p (r.z i-r.z j) * f.q (r.z i-r.z j) = 0 := by
  rcases mem_neighbors.mp hj with hj|hj
  · exact h _ hj
  rw [←neg_sub,map_neg,map_neg,neg_mul_neg]
  exact h _ hj

theorem Rods.preserve (h : Rods r f) (ht : 0 < f.slack t) :
    (redraw r f t).T = r.T := by
  change total r.E (f.deform t ∘ r.z) = total r.E r.z
  exact sum_congr rfl (fun e he => Axes.fixed ht (h e he))

theorem rods_of_pair (hp : 0 < f.slack t) (hm : 0 < f.slack (-t)) (ht : 0 < t)
    (h₁ : r.T ≤ (redraw r f t).T) (h₂ : r.T ≤ (redraw r f (-t)).T) : Rods r f := by
  let side (t : ℝ) (e : ℕ × ℕ) := dist (f.deform t (r.z e.1)) (f.deform t (r.z e.2))
  let original (e : ℕ × ℕ) := dist (r.z e.1) (r.z e.2)
  have upper (e : ℕ × ℕ) : side t e + side (-t) e ≤ 2 * original e :=
    pair_le dist_nonneg (add_nonneg dist_nonneg dist_nonneg) (axis_pair hp hm _ _)
  have lower : (∑ e ∈ r.E, 2 * original e) ≤ ∑ e ∈ r.E, (side t e + side (-t) e) := by
    rw [←mul_sum,sum_add_distrib,two_mul]
    exact add_le_add h₁ h₂
  intro e he
  apply axis_eq hp hm ht
  apply le_antisymm (upper e)
  by_contra! hlt
  exact not_lt.mpr lower (sum_lt_sum (fun i _ => upper i) ⟨e,he,hlt⟩)

variable [Fintype L] [DecidableEq L] {v : Ultra L} {W : Finset L}

theorem top_bound (h : Top u v W r) (hy : (redraw r f t).Valid u) :
    r.T ≤ (redraw r f t).T := by
  have hd := h.maxD _ hy rfl rfl W h.parity
  change R u v W r - (redraw r f t).T ≤ R u v W r - r.T at hd
  exact (sub_le_sub_iff_left _).mp hd

theorem Box.axis_optimum (h : Box u r f) (ho : Top u v W r) :
    ∃ t : ℝ, 0 < t ∧ 0 < f.slack t ∧ (redraw r f t).Valid u ∧
      (redraw r f t).T = r.T ∧ Rods r f := by
  obtain ⟨t,ht,_,⟨hp,hs⟩,⟨hm,hx⟩⟩ := positive_small (f.small.and (h.spaced ho.spaced))
  have vp := h.valid ho.toValid hp hs
  have vm := h.valid ho.toValid hm hx
  have hrod := rods_of_pair hp hm ht (top_bound ho vp) (top_bound ho vm)
  exact ⟨t,ht,hp,vp,hrod.preserve hp,hrod⟩

end GP.Even.Flex
