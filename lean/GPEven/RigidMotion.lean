import GPEven.RigidStep

/-! # A saturated direction is transverse to every side -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {A B C : L}
  {W U : Finset L} {x y z X Y Z gx gy : ℝ}

theorem SpinStep.transverse {E H ex ey σ w : ℝ} (a : SpinStep E H ex ey σ x y z X Y Z w)
    (h : TurnBounds E H) (hw : w ≠ 0)
    (hc : (ex = -q ∧ ey = -1/2) ∨ (ex = q ∧ ey = -1/2) ∨ (ex = 0 ∧ ey = 1)) :
    X ≠ x ∧ Y ≠ y ∧ Z ≠ z := by
  wlog hp : 0 < w generalizing x y z X Y Z w
  · have hh := this a.reverse (neg_ne_zero.mpr hw) (neg_pos.mpr (lt_of_le_of_ne
      (not_lt.mp hp) hw))
    exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨ha,hb,hc,_⟩ := a.toA h hp
    exact ⟨ha.ne',hb.ne,hc.ne⟩
  · obtain ⟨ha,hb,hc,_⟩ := a.toB h hp
    exact ⟨ha.ne,hb.ne',hc.ne⟩
  obtain ⟨ha,hb,hc,_⟩ := a.toC h hp
  exact ⟨ha.ne,hb.ne,hc.ne'⟩

theorem SingleTurn.transverse (h : SingleTurn u v W A B C x y z U gx gy)
    (g : Geom u v) (f : Face u A B C) (hc : Critical u v A B C)
    (h0 : Bary x y z) (h1 : Bary X Y Z) {t : ℝ} (ht : t ≠ 0)
    (hx : faceDX (u.d A B) x y X Y = t*gx)
    (hy : faceDY (u.d A B) (u.d A C) z Z = t*gy) :
    X ≠ x ∧ Y ≠ y ∧ Z ≠ z := by
  have hw : t / Real.sqrt ((ell v)^2 + 4) ≠ 0 := div_ne_zero ht (by positivity)
  have hb := g.turnBounds f hc
  obtain ⟨_,σ,⟨_,_,_,a,_⟩|⟨_,_,_,a,_⟩|⟨_,_,_,a,_⟩⟩ := h
  · exact (a.step hc.1 h0 h1 hx hy).transverse hb hw (.inl ⟨rfl,rfl⟩)
  · exact (a.step hc.1 h0 h1 hx hy).transverse hb hw (.inr (.inl ⟨rfl,rfl⟩))
  · exact (a.step hc.1 h0 h1 hx hy).transverse hb hw (.inr (.inr ⟨rfl,rfl⟩))

end GP.Even
