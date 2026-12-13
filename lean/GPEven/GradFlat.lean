import GPEven.GradDef
import GPEven.TableDelta
import GPEven.SlopeParams

/-! # One-sided affine pieces

On a segment we only need agreement for sufficiently small nonnegative
times.  The weak comparisons include time zero, so this works on all
interfaces of the piecewise formulas as well as on the boundary.
-/

noncomputable section
namespace GP.Even.Slope

def Soon (P : ℝ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0:ℝ) ε, P t

namespace Soon
variable {P Q R : ℝ → Prop}

theorem zero (h : Soon P) : P 0 := by
  obtain ⟨ε,hε,he⟩ := h
  exact he 0 ⟨le_rfl,hε.le⟩

theorem all (f : ∀ t, P t) : Soon P := ⟨1,zero_lt_one,fun t _ => f t⟩

theorem imp (h : Soon P) (f : ∀ t, P t → Q t) : Soon Q := by
  obtain ⟨ε,hε,he⟩ := h
  exact ⟨ε,hε,fun t ht => f t (he t ht)⟩

theorem and (h : Soon P) (k : Soon Q) : Soon fun t => P t ∧ Q t := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨b,hb,h₂⟩ := k
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t ht
  exact ⟨h₁ t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩,h₂ t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩⟩

theorem both (h : Soon P) (k : Soon Q) (f : ∀ t, P t → Q t → R t) : Soon R :=
  (h.and k).imp fun t ht => f t ht.1 ht.2

theorem nonneg : Soon fun t => 0 ≤ t := ⟨1,zero_lt_one,fun _ ht => ht.1⟩

end Soon

structure Speed where
  X : ℝ
  Y : ℝ

def Speed.flip (v : Speed) : Speed := ⟨-v.X,v.Y⟩

def Flat (v : Speed) (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  Soon fun t => f t-f 0 = t*(x*v.X+y*v.Y)

namespace Flat
variable {v : Speed} {f g : ℝ → ℝ} {x y a b : ℝ}

theorem const (v : Speed) (r : ℝ) : Flat v (fun _ => r) 0 0 :=
  Soon.all fun _ => by ring

theorem reindex (hf : Flat v f x y) (h : x*v.X+y*v.Y = a*v.X+b*v.Y) : Flat v f a b :=
  Soon.imp hf fun _ he => by rw [he,h]

theorem cast (hf : Flat v f x y) (ha : x = a) (hb : y = b) : Flat v f a b :=
  ha ▸ hb ▸ hf

theorem congr (hf : Flat v f x y) (h : Soon fun t => f t = g t) : Flat v g x y :=
  Soon.both hf h fun _ he hg => by rw [← hg,← h.zero,he]


theorem reflect (hf : Flat v f x y) : Flat v.flip f (-x) y := by
  unfold Flat Speed.flip
  exact Soon.imp hf fun _ he => by dsimp; rw [he]; ring

theorem flip (hf : Flat v.flip f x y) : Flat v f (-x) y := by
  unfold Flat Speed.flip at hf
  exact Soon.imp hf fun _ he => by dsimp at he; rw [he]; ring

theorem add (hf : Flat v f x y) (hg : Flat v g a b) :
    Flat v (fun t => f t+g t) (x+a) (y+b) :=
  Soon.both hf hg fun _ he hi => by linear_combination he + hi

theorem sub (hf : Flat v f x y) (hg : Flat v g a b) :
    Flat v (fun t => f t-g t) (x-a) (y-b) :=
  Soon.both hf hg fun _ he hi => by linear_combination he - hi

theorem neg (hf : Flat v f x y) : Flat v (fun t => -f t) (-x) (-y) :=
  Soon.imp hf fun _ he => by linear_combination - he

theorem scale (hf : Flat v f x y) (r : ℝ) : Flat v (fun t => r*f t) (r*x) (r*y) :=
  Soon.imp hf fun _ he => by linear_combination r * he

theorem div (hf : Flat v f x y) (r : ℝ) : Flat v (fun t => f t/r) (x/r) (y/r) :=
  Soon.imp hf fun _ he => by linear_combination he / r

theorem nonpos (hf : Flat v f x y) (h : f 0 < 0 ∨ (f 0 = 0 ∧ x*v.X+y*v.Y ≤ 0)) :
    Soon fun t => f t ≤ 0 := by
  rcases h with h|⟨h,k⟩
  · have hs : Soon fun t => t*(x*v.X+y*v.Y) ≤ -f 0 := by
      have hp : 0 < |x*v.X+y*v.Y|+1 := by positivity
      refine ⟨-f 0/(|x*v.X+y*v.Y|+1),div_pos (neg_pos.mpr h) hp,?_⟩
      intro t ht
      exact (mul_le_mul_of_nonneg_left (show x*v.X+y*v.Y ≤ |x*v.X+y*v.Y|+1 by
        linarith only [le_abs_self (x*v.X+y*v.Y)]) ht.1).trans ((le_div_iff₀ hp).mp ht.2)
    exact Soon.both hf hs fun _ he hi => by linarith only [he,hi]
  · exact Soon.both hf Soon.nonneg fun _ he ht => by
      linarith only [he,h,mul_nonpos_of_nonneg_of_nonpos ht k]

theorem compare (hf : Flat v f x y) (hg : Flat v g a b) :
    (Soon fun t => f t ≤ g t) ∨ (Soon fun t => g t ≤ f t) := by
  rcases lt_trichotomy (f 0) (g 0) with e|e|e
  · exact Or.inl (((hf.sub hg).nonpos (.inl (sub_neg.mpr e))).imp fun _ h => sub_nonpos.mp h)
  · rcases le_total (x*v.X+y*v.Y) (a*v.X+b*v.Y) with he|he
    · exact Or.inl (((hf.sub hg).nonpos (.inr ⟨sub_eq_zero.mpr e,by linarith only [he]⟩)).imp
        fun _ h => sub_nonpos.mp h)
    · exact Or.inr (((hg.sub hf).nonpos (.inr ⟨sub_eq_zero.mpr e.symm,by linarith only [he]⟩)).imp
        fun _ h => sub_nonpos.mp h)
  · exact Or.inr (((hg.sub hf).nonpos (.inl (sub_neg.mpr e))).imp fun _ h => sub_nonpos.mp h)


end Flat

/-- A one-sided affine piece with additional data on its value at zero
and its two components. Closed under either extremum. -/
def Piece (v : Speed) (P : ℝ → ℝ → ℝ → Prop) (f : ℝ → ℝ) : Prop :=
  ∃ x y, Flat v f x y ∧ P (f 0) x y

namespace Piece
variable {v : Speed} {P Q : ℝ → ℝ → ℝ → Prop} {f g : ℝ → ℝ} {x y : ℝ}

theorem of_flat (h : Flat v f x y) (hp : P (f 0) x y) : Piece v P f := ⟨x,y,h,hp⟩

theorem congr (hf : Piece v P f) (h : Soon fun t => f t = g t) : Piece v P g := by
  obtain ⟨x,y,hx,hp⟩ := hf
  exact ⟨x,y,hx.congr h,h.zero ▸ hp⟩

theorem imp (hf : Piece v P f) (h : ∀ x y, P (f 0) x y → Q (f 0) x y) : Piece v Q f := by
  obtain ⟨x,y,hx,hp⟩ := hf
  exact ⟨x,y,hx,h x y hp⟩

theorem max (hf : Piece v P f) (hg : Piece v P g) : Piece v P (fun t => Max.max (f t) (g t)) := by
  obtain ⟨x,y,hx,hp⟩ := hf
  obtain ⟨a,b,ha,hq⟩ := hg
  rcases hx.compare ha with h|h
  · exact (of_flat ha hq).congr (h.imp fun _ hi => (max_eq_right hi).symm)
  · exact (of_flat hx hp).congr (h.imp fun _ hi => (max_eq_left hi).symm)

theorem min (hf : Piece v P f) (hg : Piece v P g) : Piece v P (fun t => Min.min (f t) (g t)) := by
  obtain ⟨x,y,hx,hp⟩ := hf
  obtain ⟨a,b,ha,hq⟩ := hg
  rcases hx.compare ha with h|h
  · exact (of_flat hx hp).congr (h.imp fun _ hi => (min_eq_left hi).symm)
  · exact (of_flat ha hq).congr (h.imp fun _ hi => (min_eq_right hi).symm)

end Piece

/-- Coordinates and velocity scaled by the short side. -/
structure Walk (p : Params) where
  v : Speed
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  bary : Soon fun t => Bary (x t) (y t) (z t)
  dx : Flat v x (-1) (-p.u)
  dy : Flat v y 1 (-p.u)
  dz : Flat v z 0 (2*p.u)

namespace Walk
variable {p : Params} (w : Walk p)

def flip : Walk p where
  v := w.v.flip
  x := w.y
  y := w.x
  z := w.z
  bary := w.bary.imp fun _ h => h.swap
  dx := w.dy.reflect
  dy := by simpa using w.dx.reflect
  dz := by simpa using w.dz.reflect

end Walk
end GP.Even.Slope
