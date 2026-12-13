import GPEven.GradFlat
import GPEven.SlopeBoxes

/-! # Basic pieces at A, including the signs for (5.1) -/
noncomputable section
namespace GP.Even.Slope
open GP135

namespace Params
variable (p : Params)

theorem critical_R (h : p.c = 0) : p.R = 2*q := by rw [R,h]; ring
theorem critical_e (h : p.c = 0) : p.e = 0 := by rw [e,h,mul_zero]
theorem critical_D (h : p.c = 0) : p.D = p.d := by
  rw [D,p.critical_R h,d]
  have := p.up
  field_simp
  ring
theorem critical_β (h : p.c = 0) : p.β = 1/2 := by
  unfold c at h
  apply le_antisymm p.bh
  exact le_of_sq_le_sq (by linarith only [h]) p.bp
theorem critical_α (h : p.c = 0) : p.α = q := by
  have hx := p.ab
  rw [p.critical_β h] at hx
  exact le_antisymm (le_of_sq_le_sq (by linarith only [hx,q_sq]) q_pos.le) p.aq

theorem d_strict (h : p.s < p.L) : 1 < p.d := by
  by_contra! hle
  have he := le_antisymm hle p.d_ge
  have hf := p.d_eq
  rw [he] at hf
  have hg : p.u = 2*q/3 := by linarith only [hf]
  have hi := p.axis
  rw [hg,div_pow,mul_pow,q_sq] at hi
  linarith only [hi,(sq_lt_sq₀ p.sp.le p.lp.le).mpr h]

end Params

/-- For the first alternative the sign is +1. For the second it is −1.
On a long leg the second alternative cannot occur at an even A corner. -/
structure Orient (p : Params) (i r a b : ℝ) : Prop where
  plus : p.c = 0 → a = -1 → b = 2*q → (i = 0 → 0 ≤ r) ∧ (i = 1 → r ≤ 0)
  minus : p.c = 0 → a = 1 → b = -2*q → (i = 0 → r ≤ 0 ∧ p.d = 1) ∧ (i = 1 → 0 ≤ r)

namespace Walk
variable {p : Params} (w : Walk p)

def rA := w.y 0-p.d*w.z 0

def EvenA (a x y : ℝ) : Prop :=
  FAbox p x y ∧ ((p.c = 0 → a ≤ 1) → Orient p 0 w.rA x y)

def OddA (a x y : ℝ) : Prop :=
  Base p x y ∧ (0 ≤ a → Orient p 1 w.rA x y)

theorem FA_le (x y z : ℝ) (hc : p.c = 0) : FA p.d p.D x y z ≤ 1 := by
  rw [FA,p.critical_D hc]
  rcases le_total y (p.d*z) with e|e
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (by linarith only [(div_le_iff₀ p.dp).mpr (show y ≤ z*p.d by rwa [mul_comm])]))
  · exact (min_le_left _ _).trans (by linarith only [e])


private theorem FA_left : Piece w.v w.EvenA (fun t => 1-w.y t+p.d*w.z t) := by
  have hf := ((Flat.const w.v 1).sub w.dy).add (w.dz.scale p.d)
  refine Piece.of_flat (hf.cast (a := -1) (b := 2*q)
    (by ring) (by linarith only [p.d_eq])) ⟨.rise,fun hv => ?_⟩
  refine ⟨fun hc _ _ => ⟨fun _ => ?_,fun e => by norm_num at e⟩,
    fun _ e => by norm_num at e⟩
  unfold rA
  linarith only [hv hc]

private theorem FA_right : Piece w.v w.EvenA (fun t => 1-w.z t+w.y t/p.D) := by
  have hf := ((Flat.const w.v 1).sub w.dz).add (w.dy.div p.D)
  have he : 0-2*p.u+-p.u/p.D = -p.R/p.D := by
    have := p.Dp
    field_simp
    linarith only [p.D_eq]
  refine Piece.of_flat (hf.cast (a := 1/p.D) (by ring) he)
    ⟨.small,fun hv => ?_⟩
  constructor
  · intro _ e
    linarith only [one_div_pos.mpr p.Dp,e]
  · intro hc e _
    have h1 := (div_eq_iff p.Dp.ne').mp e
    rw [p.critical_D hc] at h1
    refine ⟨fun _ => ⟨?_,by linarith only [h1]⟩,fun i => by norm_num at i⟩
    have hz : w.y 0/p.D ≤ w.z 0 := by linarith only [hv hc]
    rw [div_le_iff₀ p.Dp,p.critical_D hc] at hz
    unfold rA
    linarith only [hz]

private theorem FA_steep : Piece w.v w.EvenA (fun t => 3*w.x t) := by
  refine Piece.of_flat ((w.dx.scale 3).cast (a := -3) (b := -3*p.u)
    (by norm_num) (by ring)) ⟨.steep,fun _ => ?_⟩
  constructor <;> intro _ e <;> norm_num at e

theorem FA_piece :
    ∃ a b, Flat w.v (fun t => FA p.d p.D (w.x t) (w.y t) (w.z t)) a b ∧
      FAbox p a b ∧ Orient p 0 w.rA a b := by
  obtain ⟨a,b,hf,h,h₀⟩ := w.FA_left.min (w.FA_right.min w.FA_steep)
  exact ⟨a,b,hf,h,h₀ (FA_le _ _ _)⟩


private theorem GA_zero : Piece w.v w.OddA (fun _ => 0) := by
  refine Piece.of_flat (Flat.const _ _) ⟨.zero,fun _ => ?_⟩
  constructor <;> intro _ e <;> norm_num at e

private theorem GA_fall : Piece w.v w.OddA (fun t => w.y t-p.D*w.z t) := by
  refine Piece.of_flat ((w.dy.sub (w.dz.scale p.D)).cast (a := 1) (b := -p.R)
    (by ring) (by linarith only [p.D_eq])) ⟨.fall,fun hv => ?_⟩
  constructor
  · intro _ e; norm_num at e
  · intro hc _ _
    rw [p.critical_D hc] at hv
    exact ⟨fun i => by norm_num at i,fun _ => hv⟩

private theorem GA_large : Piece w.v w.OddA (fun t => p.D*w.z t-(1+p.e)*w.y t) := by
  have h₀ := (w.dz.scale p.D).sub (w.dy.scale (1+p.e))
  refine Piece.of_flat (h₀.cast (a := -1-p.e) (b := p.R+p.e*p.u)
    (by ring) (by linarith only [p.D_eq])) ⟨.large,fun hv => ?_⟩
  constructor
  · intro hc _ _
    rw [p.critical_e hc,p.critical_D hc] at hv
    refine ⟨fun i => by norm_num at i,fun _ => ?_⟩
    unfold rA
    linarith only [hv]
  · intro _ e
    linarith only [e,p.ep]

theorem GA_x : Piece w.v w.OddA w.x := by
  refine Piece.of_flat w.dx ⟨.first,fun _ => ?_⟩
  constructor
  · intro _ _ h
    linarith only [p.up,h,q_pos]
  · intro _ e; norm_num at e

private theorem GA_tail_orientation (f : ℝ → ℝ) (a : ℝ) (ha : a ≤ 0) (hf : 0 ≤
    w.z 0-w.y 0+(1-1/p.d)*f 0) :
    Orient p 1 w.rA a (2*q/p.d) := by
  constructor
  · intro _ _ e
    have hd : p.d = 1 := by
      apply mul_left_cancel₀ q_twice_pos.ne'
      linarith only [(div_eq_iff p.dp.ne').mp e]
    rw [hd] at hf
    refine ⟨fun i => by norm_num at i,fun _ => ?_⟩
    rw [rA,hd]
    linarith only [hf]
  · intro _ e; linarith only [e,ha]


private theorem GA_tail : Piece w.v w.OddA
    (fun t => w.z t-w.y t+(1-1/p.d)*min (w.x t) (w.y t)) := by
  have he : 2*p.u-(-p.u)+(1-1/p.d)*(-p.u) = 2*q/p.d := by
    have := p.dp
    field_simp
    linarith only [p.d_eq]
  rcases w.dx.compare w.dy with h|h
  · have hf := (w.dz.sub w.dy).add (w.dx.scale (1-1/p.d))
    have hx : 0-1+(1-1/p.d)*(-1) = -2+1/p.d := by ring
    have h₁ : -2+1/p.d ≤ 0 := by linarith only [div_le_self zero_le_one p.d_ge]
    exact (Piece.of_flat (P := w.OddA) (hf.cast hx he)
      ⟨.wide,w.GA_tail_orientation w.x _ h₁⟩).congr
        (h.imp fun _ hi => by rw [min_eq_left hi])
  · have hf := (w.dz.sub w.dy).add (w.dy.scale (1-1/p.d))
    have hx : 0-1+(1-1/p.d)*1 = -1/p.d := by ring
    have h₁ : -1/p.d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) p.dp.le
    exact (Piece.of_flat (P := w.OddA) (hf.cast hx he)
      ⟨.low,w.GA_tail_orientation w.y _ h₁⟩).congr
        (h.imp fun _ hi => by rw [min_eq_right hi])

theorem GA_piece :
    ∃ a b, Flat w.v (fun t => GA p.d p.D p.e (w.x t) (w.y t) (w.z t)) a b ∧
      Base p a b ∧ Orient p 1 w.rA a b := by
  obtain ⟨a,b,hf,h,h₀⟩ := w.GA_zero.max (w.GA_fall.max ((w.GA_large.min w.GA_x).max w.GA_tail))
  exact ⟨a,b,hf,h,h₀ (le_max_left _ _)⟩

theorem GA_forced {x y z : ℝ} (hb : Bary x y z) (he : x ≤ y-p.D*z) :
    GA p.d p.D p.e x y z = y-p.D*z := by
  have hz := le_mul_of_one_le_left hb.z0 p.D_ge
  have hm : (1-1/p.d)*min x y ≤ x := by
    have hn : 0 ≤ 1-1/p.d := sub_nonneg.mpr (div_le_self zero_le_one p.d_ge)
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hn).trans
      (mul_le_of_le_one_left hb.x0 (by linarith only [one_div_pos.mpr p.dp]))
  rw [GA,max_eq_left (max_le ((min_le_right _ _).trans he) (by linarith only [he,hz,hm,hb.x0])),
    max_eq_right (hb.x0.trans he)]

end Walk
end GP.Even.Slope
