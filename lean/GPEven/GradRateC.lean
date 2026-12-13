import GPEven.GradFit

/-! # Combining actual corrections at the top corner, §§3.6–3.7 -/
noncomputable section
namespace GP.Even.Slope.Walk

section Basic
variable {p : Params} (w : Walk p) (g : Group p)

def topF (t : ℝ) := FC p.D p.e (w.x t) (w.y t) (w.z t)
def topG (t : ℝ) := GC p.d p.e (w.x t) (w.y t) (w.z t)

theorem rateTopF : Rated w.v p g.xC g.yC (AtC g 0 w.rC) w.topF := by
  obtain ⟨a,b,hf,h,ho⟩ := w.FC_piece
  exact ⟨a,b,hf,TopShift.ordinary_fit g h.top.1 h.top.2.1 h.top.2.2 ho⟩

variable {f : ℝ → ℝ} {x y : ℝ}

theorem rateTopMove (hf : Flat w.v f x y) (o : TopShift g)
    (hr : p.T*o.X = p.T*g.xC-x)
    (ht : p.T*o.Y = p.T*g.yC-y) :
    Rated w.v p g.xC g.yC (AtC g 1 w.rC) (fun z => w.topG z+f z) := by
  obtain ⟨a,b,hg,h,ho⟩ := w.GC_piece
  refine ⟨a+x,b+y,hg.add hf,(o.fit h.top.1 h.top.2.1 h.top.2.2 ho).cast ?_ ?_⟩
  · linarith only [hr]
  · linarith only [ht]

theorem rateTopZero (hf : Flat w.v f 0 0) :
    Rated w.v p g.xC g.yC (AtC g 1 w.rC) (fun z => w.topG z+f z) := by
  apply w.rateTopMove g hf (TopShift.ordinary g)
  · change p.T*g.xC = p.T*g.xC-0
    ring
  · change p.T*(2*p.β-g.P-p.u*(g.a+g.b)-(g.V-0)-0) = p.T*g.yC-0
    unfold Group.yC
    ring

theorem rateTopSimple (hf : Flat w.v f 0 y) (t d : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 4*p.u/p.T) (hd : 0 ≤ d) (hd' : d ≤ 5*g.V/6)
    (hy : y = p.T*(t-d)) :
    Rated w.v p g.xC g.yC (AtC g 1 w.rC) (fun z => w.topG z+f z) := by
  apply w.rateTopMove g hf (TopShift.simple g t d ht ht' hd hd')
  · change p.T*g.xC = p.T*g.xC-0
    ring
  · change p.T*(2*p.β-g.P-p.u*(g.a+g.b)-(g.V-d)-t) = p.T*g.yC-y
    unfold Group.yC
    rw [hy]
    ring


theorem rateTopInner (hf : Flat w.v f x y) (k₁ k₂ i : ℝ)
    (k₁0 : 0 ≤ k₁) (k₁u : k₁ ≤ 5*g.a/6) (k₂0 : 0 ≤ k₂) (k₂u : k₂ ≤ 5*g.b/6)
    (i0 : 0 ≤ i) (iu : i ≤ p.η*g.P)
    (hx : x = p.T*(k₂-k₁)) (hy : y = -(p.T*(i+p.u*(k₁+k₂)))) :
    Rated w.v p g.xC g.yC (AtC g 1 w.rC) (fun z => w.topG z+f z) := by
  apply w.rateTopMove g hf
    (TopShift.bottom g k₁ k₂ i k₁0 k₁u k₂0 k₂u i0 (.inr iu) (fun _ => iu))
  · change p.T*(g.b-k₂-(g.a-k₁)) = p.T*g.xC-x
    unfold Group.xC
    rw [hx]
    ring
  · change p.T*(2*p.β-(g.P-i)-p.u*(g.a-k₁+(g.b-k₂))-g.V-0) = p.T*g.yC-y
    unfold Group.yC
    rw [hy]
    ring

theorem rateTopOuter {a b : ℝ} (hf : Flat w.v f x (2*p.u))
    (hg : Flat w.v w.topG a b) (h : GCbox p a b) (hx : |a+x| ≤ 2) :
    Rated w.v p g.xC g.yC (AtC g 1 w.rC) (fun z => w.topG z+f z) := by
  have h₀ : 0 < 2*p.u/p.T := div_pos (by linarith only [p.up]) p.Tp
  have h₁ : 2*p.u/p.T ≤ 4*p.u/p.T :=
    div_le_div_of_nonneg_right (by linarith only [p.up]) p.Tp.le
  let o := TopShift.simple g (2*p.u/p.T) 0 h₀.le h₁ le_rfl (by linarith only [g.V0])
  have he := o.sq (hx.trans (by linarith only [p.ep])) h.top.2.1 h.top.2.2
  have hv : p.T*o.Y-b = p.T*g.yC-(b+2*p.u) := by
    change p.T*(2*p.β-g.P-p.u*(g.a+g.b)-(g.V-0)-2*p.u/p.T)-b = _
    rw [mul_sub,mul_div_cancel₀ _ p.Tp.ne',sub_zero]
    unfold Group.yC
    ring
  rw [hv] at he
  exact ⟨a+x,b+2*p.u,hg.add hf,he.1,fun eq =>
    False.elim (h₀.ne' (he.2 eq).2.2.2.1)⟩

end Basic


variable {s h a b k : ℝ} {d : PairData s h a b k}
  (w : Walk d.params) (c : Cuts s h a b k)

def oddC (t : ℝ) := w.topG t+w.offC c t

private theorem rateTopLeft (e : w.flip.deadA) (f : w.deadC) :
    Rated w.v d.params (c.group d).xC (c.group d).yC
      (AtC (c.group d) 1 w.rC) (w.oddC c) := by
  have hi := (w.offC_left c e f).imp fun _ hx => hx.symm
  have ha : 0 ≤ 5*(c.group d).a/6 := by linarith only [(c.group d).a0]
  have hb : 0 ≤ 5*(c.group d).b/6 := by linarith only [(c.group d).b0]
  rcases w.partAP c.A with ho|⟨hs,ho⟩|⟨ht,ho⟩|⟨ht,ho⟩
  · exact w.rateTopZero _ ((ho.neg.congr hi).cast (by ring) (by ring))
  · obtain ⟨x,y,hf,hg,hx,_⟩ := w.GC_pos hs
    apply w.rateTopOuter _ ((ho.neg.congr hi).cast rfl (by ring)) hf hg
    have := abs_le.mp hg.xa
    rw [abs_le]
    constructor <;> linarith only [hx,this]
  · obtain ⟨h₀,h₁⟩ := c.A.p_bounds d ht
    exact w.rateTopInner _ (ho.neg.congr hi) 0 0 c.A.pDrop le_rfl ha le_rfl hb h₀ h₁
      (by ring) (by ring)
  · obtain ⟨h₀,h₁⟩ := c.A.i_bounds d ht
    have hd := c.A.diff d ht
    exact w.rateTopInner _ (ho.neg.congr hi) c.A.kDrop 0 c.A.iDrop hd.k0 hd.ku
      le_rfl hb h₀ h₁ (by ring) (by ring)


private theorem rateTopRight (e : w.deadA) (f : w.deadC) :
    Rated w.v d.params (c.group d).xC (c.group d).yC
      (AtC (c.group d) 1 w.rC) (w.oddC c) := by
  have hi := (w.offC_right c e f).imp fun _ hx => hx.symm
  have ha : 0 ≤ 5*(c.group d).a/6 := by linarith only [(c.group d).a0]
  have hb : 0 ≤ 5*(c.group d).b/6 := by linarith only [(c.group d).b0]
  rcases w.flip.partAP c.B with ho|⟨hs,ho⟩|⟨ht,ho⟩|⟨ht,ho⟩
  · have h₀ := Flat.flip (v := w.v) ho
    exact w.rateTopZero _ ((h₀.neg.congr hi).cast (by ring) (by ring))
  · have h₀ := Flat.flip (v := w.v) ho
    obtain ⟨x,y,hf,hg,hx,_⟩ := w.GC_neg hs
    apply w.rateTopOuter _ ((h₀.neg.congr hi).cast rfl (by ring)) hf hg
    have := abs_le.mp hg.xa
    rw [abs_le]
    constructor <;> linarith only [hx,this]
  · have hf := Flat.flip (v := w.v) ho
    obtain ⟨h₀,h₁⟩ := c.B.p_bounds d ht
    rw [← c.p_eq] at h₁
    exact w.rateTopInner _ (hf.neg.congr hi) 0 0 c.B.pDrop le_rfl ha le_rfl hb h₀ h₁
      (by ring) (by ring)
  · have hf := Flat.flip (v := w.v) ho
    obtain ⟨h₀,h₁⟩ := c.B.i_bounds d ht
    rw [← c.p_eq] at h₁
    have hd := c.B.diff d ht
    exact w.rateTopInner _ (hf.neg.congr hi) 0 c.B.kDrop c.B.iDrop le_rfl ha
      hd.k0 hd.ku h₀ h₁ (by ring) (by ring)

private theorem rateTopUp (e : w.deadA) (f : w.flip.deadA) :
    Rated w.v d.params (c.group d).xC (c.group d).yC
      (AtC (c.group d) 1 w.rC) (w.oddC c) := by
  have hi := (w.offC_up c e f).imp fun _ hx => hx.symm
  have hu : 0 ≤ 4*d.params.u/d.params.T :=
    div_nonneg (by linarith only [d.params.up]) d.params.Tp.le
  rcases w.partC c.C with ho|ho|ho
  · exact w.rateTopZero _ (ho.congr hi)
  · apply w.rateTopSimple _ (ho.congr hi) _ 0 hu le_rfl le_rfl
    · linarith only [(c.group d).V0]
    · rw [sub_zero,mul_div_cancel₀ _ d.params.Tp.ne']
  · obtain ⟨hd,hd'⟩ := c.C.v_bounds d
    exact w.rateTopSimple _ (ho.congr hi) 0 _ le_rfl hu hd hd' (by ring)

theorem rateOddC :
    Rated w.v d.params (c.group d).xC (c.group d).yC
      (AtC (c.group d) 1 w.rC) (w.oddC c) := by
  rcases w.corners with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact w.rateTopLeft c e f
  · exact w.rateTopRight c e f
  · exact w.rateTopUp c e f

end GP.Even.Slope.Walk
