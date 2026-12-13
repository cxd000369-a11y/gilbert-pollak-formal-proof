import GPEven.GradScale

/-! # Single-corner and empty-corner estimates applied to the actual table -/

noncomputable section
namespace GP.Even.Geom
open GP135 Slope

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {A B C : L}
  {x y z X Y Z : ℝ} {W U : Finset L}
  (g : Geom u v) (f : Face u A B C) (h₀ : Bary x y z) (h₁ : Bary X Y Z)

private theorem faceCore {m n : ℝ} {P : ℝ → ℝ → Prop}
    (hp : ChargeSlope (u.d A B) (u.d A C) (v.p A U) (v.p B U) (v.p C U) m n)
    (hk : Rated (line (g.pairData f) h₀ h₁).v (g.params f) m n P (fun t =>
      faceK u v W A B C (mixR x X t) (mixR y Y t) (mixR z Z t) U))
    (ht : ∀ a b, (g.params f).s = 1 → P a b →
      Critical u v A B C ∧ SingleTurn u v W A B C x y z U
        ((g.params f).unit a) ((g.params f).unit b)) :
    FaceLocal u v W A B C x y z X Y Z U := by
  obtain ⟨a,b,hf,he⟩ := hk
  have hP : Flat (line (g.pairData f) h₀ h₁).v
      (fun t => faceP v A B C (mixR x X t) (mixR y Y t) (mixR z Z t) U)
      (u.d A B*m) (u.d A B*n) := hp.flat (g.pairData f) _
  have hF := ((hP.scale (ell v)).sub hf).div (Real.sqrt ((ell v)^2+4))
  rw [← mul_assoc (ell v) (u.d A B) m,← mul_assoc (ell v) (u.d A B) n] at hF
  obtain ⟨ε,hε,hpF⟩ := line_delta (g.pairData f) h₀ h₁ hF
  refine ⟨(g.params f).unit ((g.params f).T*m-a),(g.params f).unit ((g.params f).T*n-b),
    ε,hε,?_,he.normalize.1,?_⟩
  · intro t h
    have e := hpF t h
    simp only [show mixR x X 0 = x by simp [mixR],show mixR y Y 0 = y by simp [mixR],
      show mixR z Z 0 = z by simp [mixR]] at e
    exact e
  · intro e
    obtain ⟨hs,hi⟩ := he.normalize.2 e
    have hl := ht _ _ hs hi
    exact ⟨hl.1,Or.inl hl.2⟩


include g f h₀ h₁

theorem localA (ha : A ∈ U) (hb : B ∉ U) (hc : C ∉ U) :
    FaceLocal u v W A B C x y z X Y Z U := by
  let w := line (g.pairData f) h₀ h₁
  have hr := w.rateA (g.cuts U f) (chi_cases W U)
  refine g.faceCore f h₀ h₁ (g.priceA f ha hb hc) (hr.congr (Soon.all ?_)) ?_
  · intro t
    simp only [faceK,tabulate,byCorners,if_pos ha,if_neg hb,if_neg hc]
    rfl
  · intro a b hs e
    obtain ⟨hz,hv,σ,ht,hj⟩ := e
    refine ⟨g.critical_of_slope f hs hz,g.delta_of_vanish f hv,σ,Or.inl ⟨ha,hb,hc,?_,hj⟩⟩
    have hri : w.rA = y-(Real.sqrt 3*alt (u.d A B) (u.d A C)/(u.d A B)-1/2)*z := by
      change mixR y Y 0 - (g.params f).d*mixR z Z 0 = _
      rw [g.params_d]
      simp only [mixR,zero_mul,add_zero,mul_div_assoc]
    rw [← hri]
    exact Spin.turn (p := g.params f) (x := a) (y := b) (i := chi W U)
      (ex := -q) (ey := -1/2) (r := w.rA) (σ := σ) hs ht

theorem localC (ha : A ∉ U) (hb : B ∉ U) (hc : C ∈ U) :
    FaceLocal u v W A B C x y z X Y Z U := by
  let w := line (g.pairData f) h₀ h₁
  have hr := w.rateC (g.cuts U f) (chi_cases W U)
  refine g.faceCore f h₀ h₁ (g.priceC f ha hb hc) (hr.congr (Soon.all ?_)) ?_
  · intro t
    simp only [faceK,tabulate,byCorners,if_neg ha,if_neg hb,if_pos hc]
    rfl
  · intro a b hs e
    obtain ⟨hz,hp,hv,σ,ht⟩ := e
    refine ⟨g.critical_of_slope f hs hz,g.delta_of_vanish f hv,σ,
      Or.inr (Or.inr ⟨hc,ha,hb,?_,g.delta_of_zero_P f hp⟩)⟩
    have hri : w.rC = x-y := by
      change mixR x X 0-mixR y Y 0 = _
      simp [mixR]
    rw [← hri]
    exact Spin.turn (p := g.params f) (x := a) (y := b) (i := chi W U)
      (ex := 0) (ey := 1) (r := w.rC) (σ := σ) hs ht

theorem localNone (ha : A ∉ U) (hb : B ∉ U) (hc : C ∉ U) :
    FaceLocal u v W A B C x y z X Y Z U := by
  let w := line (g.pairData f) h₀ h₁
  have hr := w.rateNone (g.cuts U f) (chi W U)
  refine g.faceCore f h₀ h₁ (g.priceN f ha hb hc) (hr.congr (Soon.all ?_))
    (fun _ _ _ h => False.elim h)
  intro t
  simp only [faceK,tabulate,byCorners,if_neg ha,if_neg hb,if_neg hc]
  rfl

end GP.Even.Geom
