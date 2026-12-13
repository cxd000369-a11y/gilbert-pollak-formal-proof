import GPEven.SlopeTop

/-!
# Translating the offsets at the top corner into the hypotheses of Lemma 16

We distinguish reductions of a split cost from a further loss of at most
4u/T on exterior pieces. For the P reduction, a split strictly below the
base invokes the finer bound with η, even when the other end splits at s.
-/

noncomputable section
namespace GP.Even.Slope
open GP135

structure TopShift {p : Params} (g : Group p) where
  a : ℝ
  b : ℝ
  P : ℝ
  V : ℝ
  loss : ℝ
  ac : 0 ≤ a ∧ a ≤ g.a
  bc : 0 ≤ b ∧ b ≤ g.b
  pc : 0 ≤ P ∧ P ≤ g.P
  vc : 0 ≤ V ∧ V ≤ g.V
  lc : 0 ≤ loss ∧ loss ≤ 4*p.u/p.T
  pz : P = 0 → g.P = 0
  vz : V = 0 → g.V = 0
  fine : 0 < g.a+g.b → (1-p.η)*g.P ≤ P

namespace TopShift
variable {p : Params} {g : Group p} (h : TopShift g)

def X := h.b-h.a
def Y := 2*p.β-h.P-p.u*(h.a+h.b)-h.V-h.loss

theorem xabs : |h.X| ≤ p.A := by
  unfold X
  rw [abs_le]
  constructor <;> linarith only [h.ac.1,h.bc.1,h.ac.2,h.bc.2,g.au,g.bu]

theorem xsum : |h.X| ≤ h.a+h.b := by
  unfold X
  rw [abs_le]
  constructor <;> linarith only [h.ac.1,h.bc.1]

theorem xP : |h.X| * (p.β-p.u*p.α) ≤ h.P := by
  rcases lt_or_ge 0 (g.a+g.b) with hs|hs
  · rw [← g.split hs]
    exact le_trans (mul_le_mul_of_nonneg_right (h.xabs.trans p.eta_sub) g.P0) (h.fine hs)
  · have h₀ : |h.X| = 0 := by
      linarith only [h.xsum,h.ac.2,h.bc.2,hs,abs_nonneg h.X]
    rw [h₀,zero_mul]
    exact h.pc.1

theorem ymax : h.Y ≤ p.β*(2-|h.X|) := by
  have hu := mul_le_mul_of_nonneg_left h.xsum p.up.le
  have hh := mul_le_mul_of_nonneg_left p.au_one.le (mul_nonneg (abs_nonneg h.X) p.up.le)
  unfold Y
  linarith only [h.xP,hu,hh,h.vc.1,h.lc.1]

theorem ymin : 3 < p.T*h.Y := by
  have h₀ : 2*(p.u*q/p.s)-4*p.u/p.T ≤ h.Y := by
    have hu := mul_le_mul_of_nonneg_left (add_le_add h.ac.2 h.bc.2) p.up.le
    unfold Y
    linarith only [hu,g.sum_bound,g.Vu,h.pc.2,h.vc.2,h.lc.2]
  have h₁ := mul_le_mul_of_nonneg_left h₀ p.Tp.le
  rw [mul_sub,mul_div_cancel₀ _ p.Tp.ne',mul_left_comm p.T] at h₁
  have hx : p.T*(p.u*q/p.s) = p.ell*(p.u*q) := by
    rw [Params.T,mul_assoc,mul_div_cancel₀ _ p.sp.ne']
  linarith only [h₁,hx,mul_le_mul_of_nonneg_left p.ell_q p.up.le,
    p.uL,p.up,mul_pos p.up p.sp]

theorem clean (hy : h.Y = 1) : g.P = 0 ∧ g.V = 0 ∧ h.loss = 0 := by
  have hn := mul_nonneg p.up.le (add_nonneg h.ac.1 h.bc.1)
  unfold Y at hy
  refine ⟨h.pz ?_,h.vz ?_,?_⟩ <;>
    linarith only [hn, hy, p.bh, h.pc.1, h.vc.1, h.lc.1]

theorem sq {x y : ℝ} (hx : |x| ≤ 2+p.e) (hl : -p.u*p.e ≤ y) (hu : y ≤ 2*p.R) :
    (p.T*h.X-x)^2 + (p.T*h.Y-y)^2 ≤ p.T^2+4 ∧
    ((p.T*h.X-x)^2 + (p.T*h.Y-y)^2 = p.T^2+4 →
      p.c = 0 ∧ g.P = 0 ∧ g.V = 0 ∧ h.loss = 0 ∧ h.X = 0 ∧ h.Y = 1 ∧ y = 0 ∧ |x| = 2) := by
  have hs := p.top_sq h.xabs h.ymin h.ymax hx hl hu
  refine ⟨hs.1,fun he => ?_⟩
  obtain ⟨hc,hX,hY,hy,hx'⟩ := hs.2 he
  obtain ⟨hP,hV,hL⟩ := h.clean hY
  exact ⟨hc,hP,hV,hL,hX,hY,hy,hx'⟩


def simple (g : Group p) (t d : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 4*p.u/p.T)
    (hd : 0 ≤ d) (hd' : d ≤ 5*g.V/6) : TopShift g where
  a := g.a
  b := g.b
  P := g.P
  V := g.V-d
  loss := t
  ac := ⟨g.a0,le_rfl⟩
  bc := ⟨g.b0,le_rfl⟩
  pc := ⟨g.P0,le_rfl⟩
  vc := ⟨by linarith only [g.V0,hd'],by linarith only [hd]⟩
  lc := ⟨ht,ht'⟩
  pz := id
  vz := by intro he; linarith only [he,g.V0,hd']
  fine := by intro; linarith only [mul_nonneg p.eta_pos.le g.P0]

def ordinary (g : Group p) : TopShift g :=
  simple g 0 0 le_rfl (div_nonneg (by linarith only [p.up]) p.Tp.le) le_rfl
    (by linarith only [g.V0])

def bottom (g : Group p) (k₁ k₂ i : ℝ)
    (k₁0 : 0 ≤ k₁) (k₁u : k₁ ≤ 5*g.a/6)
    (k₂0 : 0 ≤ k₂) (k₂u : k₂ ≤ 5*g.b/6)
    (i0 : 0 ≤ i) (iu : i ≤ 5*g.P/6 ∨ i ≤ p.η*g.P)
    (ifine : 0 < g.a+g.b → i ≤ p.η*g.P) : TopShift g := by
  have he : p.η < 1 := by
    unfold Params.η
    rw [div_lt_iff₀ (by linarith only [p.s1])]
    linarith only [p.s1]
  have hi : i ≤ g.P := by
    rcases iu with h|h
    · linarith only [g.P0,h]
    · linarith only [h,mul_le_mul_of_nonneg_right he.le g.P0]
  refine ⟨g.a-k₁,g.b-k₂,g.P-i,g.V,0,
    ⟨by linarith only [g.a0,k₁u],by linarith only [k₁0]⟩,
    ⟨by linarith only [g.b0,k₂u],by linarith only [k₂0]⟩,
    ⟨sub_nonneg.mpr hi,by linarith only [i0]⟩,⟨g.V0,le_rfl⟩,
    ⟨le_rfl,div_nonneg (by linarith only [p.up]) p.Tp.le⟩,?_,id,?_⟩
  · intro hz
    by_contra hn
    have hp := lt_of_le_of_ne g.P0 (Ne.symm hn)
    rcases iu with h|h
    · linarith only [hz,h,hp]
    · linarith only [hz,h,mul_lt_mul_of_pos_right he hp]
  · intro h
    linarith only [ifine h]

end TopShift
end GP.Even.Slope
