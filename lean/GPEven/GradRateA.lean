import GPEven.GradFit

/-!
# Combining actual corrections at a bottom corner, (3.11)

For the exterior B piece the base function is forced, so its difference
with the correction has the first coordinate function's gradient.
-/
noncomputable section
namespace GP.Even.Slope.Walk
open GP135

section Basic
variable {p : Params} (w : Walk p) (g : Group p)

def baseF (t : ℝ) := FA p.d p.D (w.x t) (w.y t) (w.z t)
def baseG (t : ℝ) := GA p.d p.D p.e (w.x t) (w.y t) (w.z t)

theorem rateF : Rated w.v p g.xA g.yA (AtA g 0 w.rA) w.baseF := by
  obtain ⟨a,b,hf,h,ho⟩ := w.FA_piece
  refine ⟨a,b,hf,?_⟩
  cases h with
  | rise => exact Offset.ordinary_fit g .rise ho
  | small => exact Offset.ordinary_fit g .small ho
  | steep => exact ⟨g.steep.le,fun e => False.elim (g.steep.ne e)⟩

theorem rateMove {f : ℝ → ℝ} {x y r t : ℝ}
    (hf : Flat w.v f x y) (o : Offset g r t)
    (hr : p.T*r = p.T*(g.a+g.b)-x)
    (ht : p.T*t = p.T*(p.u*(g.a-g.b)+g.V)-y) :
    Rated w.v p g.xA g.yA (AtA g 1 w.rA) (fun z => w.baseG z+f z) := by
  obtain ⟨a,b,hg,h,ho⟩ := w.GA_piece
  refine ⟨a+x,b+y,hg.add hf,(o.fit h ho).cast ?_ ?_⟩
  · unfold Group.xA
    linear_combination hr
  · unfold Group.yA
    linear_combination ht

theorem rateMoveZero {f : ℝ → ℝ} (hf : Flat w.v f 0 0) :
    Rated w.v p g.xA g.yA (AtA g 1 w.rA) (fun z => w.baseG z+f z) :=
  w.rateMove g hf .ordinary (by ring) (by ring)

theorem rateMoveRight {f : ℝ → ℝ} (hf : Flat w.v f (-2) (p.R-p.u))
    (he : Soon fun t => w.x t ≤ w.y t-p.D*w.z t) :
    Rated w.v p g.xA g.yA (AtA g 1 w.rA) (fun z => w.baseG z+f z) := by
  have hg : Flat w.v w.baseG 1 (-p.R) :=
    ((w.dy.sub (w.dz.scale p.D)).cast (a := 1) (b := -p.R)
      (by ring) (by linarith only [p.D_eq])).congr
        (w.bary.both he fun _ hb e => (GA_forced hb e).symm)
  refine ⟨-1,-p.u,(hg.add hf).cast (by norm_num) (by ring),Offset.ordinary_fit g .first ?_⟩
  constructor
  · intro _ _ h; linarith only [p.up,h,q_pos]
  · intro _ e; norm_num at e

end Basic


variable {s h a b k : ℝ} {d : PairData s h a b k}
  (w : Walk d.params) (c : Cuts s h a b k)

def oddA (t : ℝ) := w.baseG t+w.offA c t

private theorem rateLeft (e : w.flip.deadA) (f : w.deadC) :
    Rated w.v d.params (c.group d).xA (c.group d).yA
      (AtA (c.group d) 1 w.rA) (w.oddA c) := by
  have hi := (w.offA_left c e f).imp fun _ hx => hx.symm
  rcases w.partA c.A with ho|⟨_,ho⟩|⟨ht,ho⟩
  · exact w.rateMoveZero _ (ho.congr hi)
  · apply w.rateMove _ (ho.congr hi) .outer
    · rw [mul_add,mul_div_cancel₀ _ d.params.Tp.ne']
      ring
    · rw [mul_add,mul_div_cancel₀ _ d.params.Tp.ne']
      ring
  · apply w.rateMove _ (ho.congr hi) (.ainner _ _ (c.A.diff d ht))
    · ring
    · ring

private theorem rateRight (e : w.deadA) (f : w.deadC) :
    Rated w.v d.params (c.group d).xA (c.group d).yA
      (AtA (c.group d) 1 w.rA) (w.oddA c) := by
  have hi := (w.offA_right c e f).imp fun _ hx => hx.symm
  rcases w.flip.partA c.B with ho|⟨hs,ho⟩|⟨ht,ho⟩
  · have h₀ := Flat.flip (v := w.v) ho
    exact w.rateMoveZero _ ((h₀.neg.congr hi).cast (by ring) (by ring))
  · have h₀ := Flat.flip (v := w.v) ho
    exact w.rateMoveRight _ ((h₀.neg.congr hi).cast (by ring) (by ring)) hs
  · have h₀ := Flat.flip (v := w.v) ho
    apply w.rateMove _ (h₀.neg.congr hi) (.binner _ _ (c.B.diff d ht))
    · ring
    · ring


private theorem rateUp (e : w.deadA) (f : w.flip.deadA) :
    Rated w.v d.params (c.group d).xA (c.group d).yA
      (AtA (c.group d) 1 w.rA) (w.oddA c) := by
  have hi := (w.offA_up c e f).imp fun _ hx => hx.symm
  have hu : 0 ≤ 4*d.params.u/d.params.T :=
    div_nonneg (by linarith only [d.params.up]) d.params.Tp.le
  rcases w.partC c.C with ho|ho|ho
  · exact w.rateMoveZero _ ((ho.neg.congr hi).cast (by ring) (by ring))
  · have hv := (c.group d).V0
    apply w.rateMove _ (ho.neg.congr hi)
      (.top ((c.group d).V+4*d.params.u/d.params.T) (by linarith only [hv,hu]) le_rfl)
    · ring
    · rw [← add_assoc,mul_add,mul_div_cancel₀ _ d.params.Tp.ne']
      ring
  · have hd : 0 ≤ c.C.vDrop s ∧ c.C.vDrop s ≤ 5*(c.group d).V/6 := c.C.v_bounds d
    apply w.rateMove _ (ho.neg.congr hi)
      (.top ((c.group d).V-c.C.vDrop s) (by linarith only [hd.2]) (by linarith only [hd.1,hu]))
    · ring
    · ring

theorem rateOddA :
    Rated w.v d.params (c.group d).xA (c.group d).yA
      (AtA (c.group d) 1 w.rA) (w.oddA c) := by
  rcases w.corners with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact w.rateLeft c e f
  · exact w.rateRight c e f
  · exact w.rateUp c e f

end GP.Even.Slope.Walk
