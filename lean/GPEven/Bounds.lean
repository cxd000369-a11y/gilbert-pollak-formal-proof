import GPEven.ApplyBase
import GPEven.ZigNormalize
import GPEven.PassageEA

/-! # The two inequalities without equality classification

These roots have a shorter dependency chain. No recovery of a path
from a split optimal tree is needed here.
-/

noncomputable section
namespace GP.Even
open GP135 Finset

theorem unrestricted_lower {I : Type} [Fintype I] [DecidableEq I]
    (u : Ultra I) (x : I → Plane) (hn : 4 ≤ Fintype.card I)
    (he : _root_.Even (Fintype.card I)) (hd : ∀ i j, u.d i j ≤ dist (x i) (x j)) :
    Real.sqrt (u.Bstar^2 + u.rho^2/4) ≤ S (univ.image x) := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have h₂ : 2 ≤ Fintype.card I := by omega
  have hr := u.rho_pos h₂
  have hs := inv_pos.mpr hr
  have hg := Zig.dilate_scales hs
  have hunit : (u.rescale _ hs).rho = 1 := by
    rw [u.rescale_rho _ hs h₂,inv_mul_cancel₀ hr.ne']
  have hX : (univ.image x).Nonempty := univ_nonempty.image _
  have h := norm_lower I (u.rescale _ hs) (Zig.dilate _ hs ∘ x) hn he hunit (by
    intro i j
    rw [Function.comp_apply,Function.comp_apply,hg _ _,Ultra.rescale_d]
    exact mul_le_mul_of_nonneg_left (hd i j) hs.le)
  apply le_of_mul_le_mul_left _ hs
  rw [← rescale_lower hs h₂,← hg.S_image hs hX,image_image,hunit,one_pow]
  exact h

end GP.Even

namespace GP199
open GP.Even Finset

theorem lowerA {I : Type} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (x : I → Plane) (hn : 4 ≤ Fintype.card I)
    (he : _root_.Even (Fintype.card I)) (hd : PositiveUltra d)
    (hx : ∀ i j, d i j ≤ dist (x i) (x j)) :
    let X := univ.image x
    let lower := Real.sqrt (Bstar d ^ 2 + rho d ^ 2 / 4)
    (∀ N r, lengthOn X N r → lower ≤ r) ∧ lower ≤ S X := by
  let u := ofPositive d hd
  have hn' : 2 ≤ Fintype.card I := by omega
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hX : (univ.image x).Nonempty := univ_nonempty.image _
  have h := unrestricted_lower u x hn he hx
  rw [show d = u.d from rfl]
  dsimp only
  rw [library_Bstar u hn',library_rho u hn',library_S hX]
  exact ⟨fun _ _ h' => h.trans (S_le_lengthOn h'),h⟩

theorem lowerE (X : Finset Plane) (hn : 2 ≤ X.card) (he : _root_.Even X.card) :
    4 * (S X)^2 ≥ 4 * (Bstar (bottleneck X))^2 + (spacing X)^2 ∧
    4 * (Bstar (bottleneck X))^2 + (spacing X)^2 ≥ 3 * (M X)^2 + (spacing X)^2 := by
  have hx : X.Nonempty := card_pos.mp (by omega)
  have hn' : 2 ≤ Fintype.card ↥X := by simpa
  rw [library_bottleneck,library_Bstar _ hn',library_spacing hn,library_M hx,library_S hx]
  refine ⟨?_,(second_bound hn).1⟩
  by_cases htwo : X.card = 2
  · obtain ⟨a,ha,b,hb,_,hd⟩ := GP.spacing_attained hn
    have hs := GP.dist_le_S ha hb
    rw [hd] at hs
    have hp := dist_nonneg (x := a) (y := b)
    rw [hd] at hp
    rw [(GP.geoUltra X).Bstar_two (by simpa),GP.geoUltra_rho,mul_pow,GP.q_sq]
    linarith only [(sq_le_sq₀ hp (hp.trans hs)).mpr hs]
  have hn4 : 4 ≤ Fintype.card ↥X := by
    rw [Fintype.card_coe]
    obtain ⟨k,hk⟩ := he
    omega
  have h := unrestricted_lower (GP.geoUltra X) Subtype.val hn4 (by simpa) GP.geoUltra_le
  have hi : univ.image (Subtype.val : ↥X → Plane) = X := by ext; simp
  rw [hi,GP.geoUltra_rho] at h
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h)).mpr h
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith only [hsq]

end GP199
