import GPEven.GradPieces

/-! # Equality data accompanying the two single-corner estimates -/
noncomputable section
namespace GP.Even.Slope
open GP135

def Spin (T i ex ey r x y σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ x = T*ex-2*σ*ey ∧ y = T*ey+2*σ*ex ∧
    (i = 0 → 0 ≤ σ*r) ∧ (i = 1 → σ*r ≤ 0)

def AtA {p : Params} (g : Group p) (i r x y : ℝ) : Prop :=
  p.c = 0 ∧ g.V = 0 ∧ ∃ σ, Spin p.T i (-q) (-1/2) r x y σ ∧
    (p.s < p.L → i = 0 → σ = 1)

def AtC {p : Params} (g : Group p) (i r x y : ℝ) : Prop :=
  p.c = 0 ∧ g.P = 0 ∧ g.V = 0 ∧ ∃ σ, Spin p.T i 0 1 r x y σ

def Fits (p : Params) (P : ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  x^2+y^2 ≤ p.T^2+4 ∧ (x^2+y^2 = p.T^2+4 → P x y)

def Rated (v : Speed) (p : Params) (m n : ℝ) (P : ℝ → ℝ → Prop) (f : ℝ → ℝ) : Prop :=
  ∃ a b, Flat v f a b ∧ Fits p P (p.T*m-a) (p.T*n-b)

variable {p : Params} {g : Group p} {i r s t x y a b m n : ℝ}

theorem Rated.congr {v : Speed} {P : ℝ → ℝ → Prop} {f k : ℝ → ℝ}
    (h : Rated v p m n P f) (he : Soon fun t => f t = k t) : Rated v p m n P k := by
  obtain ⟨a,b,hf,hs⟩ := h
  exact ⟨a,b,hf.congr he,hs⟩

theorem Fits.cast {P : ℝ → ℝ → Prop} (h : Fits p P a b) (hx : a = x) (hy : b = y) :
    Fits p P x y := hx ▸ hy ▸ h

theorem Offset.fit (o : Offset g s t) (h : Base p a b) (ho : Orient p i r a b) :
    Fits p (AtA g i r) (p.T*(-p.α+s)-a) (p.T*(-p.β+t)-b) := by
  have e : p.T*(-p.α+s)-a = p.T*(-p.U a+s) := by
    unfold Params.U
    have := p.Tp
    field_simp
    ring
  have f : p.T*(-p.β+t)-b = p.T*(-p.W b+t) := by
    unfold Params.W
    have := p.Tp
    field_simp
    ring
  have he := o.sq h
  rw [← e,← f] at he
  refine ⟨he.1,fun hm => ?_⟩
  obtain ⟨hs,ht,_,_,hv,hc,hx⟩ := he.2 hm
  refine ⟨hc,hv,?_⟩
  rw [hs,ht,p.critical_α hc,p.critical_β hc]

  rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨hz,hu⟩ := ho.plus hc ha hb
    rw [ha,hb]
    exact ⟨1,⟨Or.inl rfl,by ring,by ring,
      fun i => by simpa using hz i,fun i => by simpa using hu i⟩,fun _ _ => rfl⟩
  · obtain ⟨hz,hu⟩ := ho.minus hc ha hb
    rw [ha,hb]
    exact ⟨-1,⟨Or.inr rfl,by ring,by ring,
      fun i => by simpa using (hz i).1,fun i => by simpa using hu i⟩,
      fun hl hi => False.elim ((p.d_strict hl).ne (hz hi).2.symm)⟩

theorem Offset.ordinary_fit (g : Group p) (h : Base p a b) (ho : Orient p i r a b) :
    Fits p (AtA g i r) (p.T*g.xA-a) (p.T*g.yA-b) := by
  have he := (Offset.ordinary (g := g)).fit h ho
  unfold Group.xA Group.yA
  exact he.cast (by ring) (by ring)

theorem TopShift.fit (h : TopShift g)
    (hx : |a| ≤ 2+p.e) (hl : -p.u*p.e ≤ b) (hu : b ≤ 2*p.R)
    (ho : TopOrient i r a) :
    Fits p (AtC g i r) (p.T*h.X-a) (p.T*h.Y-b) := by
  have he := h.sq hx hl hu
  refine ⟨he.1,fun hm => ?_⟩
  obtain ⟨hc,hP,hV,_,hX,hY,hb,ha⟩ := he.2 hm
  refine ⟨hc,hP,hV,?_⟩
  rw [hX,hY,hb]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp ha with e|e
  · obtain ⟨hz,hu⟩ := ho.plus e
    rw [e]
    exact ⟨1,Or.inl rfl,by ring,by ring,
      fun i => by simpa using hz i,fun i => by simpa using hu i⟩
  · obtain ⟨hz,hu⟩ := ho.minus e
    rw [e]
    exact ⟨-1,Or.inr rfl,by ring,by ring,
      fun i => by simpa using hz i,fun i => by simpa using hu i⟩

theorem TopShift.ordinary_fit (g : Group p)
    (hx : |a| ≤ 2+p.e) (hl : -p.u*p.e ≤ b) (hu : b ≤ 2*p.R)
    (ho : TopOrient i r a) :
    Fits p (AtC g i r) (p.T*g.xC-a) (p.T*g.yC-b) := by
  have he := (TopShift.ordinary g).fit hx hl hu ho
  simpa only [TopShift.ordinary,TopShift.simple,TopShift.X,TopShift.Y,Group.xC,Group.yC,sub_zero]
    using he

end GP.Even.Slope
