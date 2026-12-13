import GPEven.RigidLocal
import GPEven.RigidSweep
import GPEven.RigidPower

/-! # Lemma 34. Orienting a saturated rod

The full label set is kept in the split conditions at A and C. The two local
applications give one corner and the same signed turn at both ends. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} {u v : Ultra L} {A B C : L} {i j : Fin 3}
  {U W : Finset L} {P Q : B3} {σ τ gx gy : ℝ}

def OneAt (A B C : L) (U : Finset L) (i : Fin 3) : Prop :=
  ∀ k, corner A B C k ∈ U ↔ k = i

theorem OneAt.unique (h : OneAt A B C U i) (k : OneAt A B C U j) : i = j :=
  (k _).mp ((h i).mpr rfl)

theorem third_exists (i j : Fin 3) : ∃ k, k ≠ i ∧ k ≠ j := by
  exact (by decide : ∀ a b : Fin 3, ∃ k, k ≠ a ∧ k ≠ b) i j

variable [Fintype L] [DecidableEq L]

theorem OneAt.incompatible (h : OneAt A B C U i) (k : OneAt A B C Uᶜ j) : False := by
  obtain ⟨l,hl,hl'⟩ := third_exists i j
  exact hl' ((k _).mp (mem_compl.mpr (mt (h _).mp hl)))

abbrev faceH (u : Ultra L) (A B C : L) := alt (u.d A B) (u.d A C)

abbrev chordSize (u : Ultra L) (A B C : L) (P Q : B3) :=
  faceDist (u.d A B) (u.d A C) (P 0) (P 1) (P 2) (Q 0) (Q 1) (Q 2)

abbrev atB (u v : Ultra L) (W : Finset L) (A B C : L) (P : B3) (U : Finset L) :=
  faceF u v W A B C (P 0) (P 1) (P 2) U

structure RayData (u : Ultra L) (W : Finset L) (A B C : L)
    (U : Finset L) (i : Fin 3) (σ : ℝ) : Prop where
  owns : OneAt A B C U i
  apex : delta u U C (u.d A C) = u.d A C
  base : i = 2 → max (u.d A B) (delta u U A (u.d A C)) = u.d A C
  long : u.d A B < u.d A C → chi W U = 0 → (i = 0 → σ = 1) ∧ (i = 1 → σ = -1)

theorem SingleTurn.decode (h : SingleTurn u v W A B C (P 0) (P 1) (P 2) U gx gy)
    (hc : Critical u v A B C) :
    ∃ i σ, RayData u W A B C U i σ ∧
      Turn (ell v) (chi W U) (turnX i) (turnY i) (skew (liftB (faceH u A B C) P) i) gx gy σ := by
  have hd : Real.sqrt 3 * alt (u.d A B) (u.d A C) / u.d A B - 1/2 =
      turnD (faceH u A B C) := by
    change Real.sqrt 3 * faceH u A B C / u.d A B - 1/2 = _
    rw [Slope.root_three,hc.1,div_one]
    rfl
  dsimp only [SingleTurn] at h
  rw [hd] at h
  obtain ⟨ha,σ,⟨h0,h1,h2,ht,hl⟩|⟨h1,h0,h2,ht,hl⟩|⟨h2,h0,h1,ht,hl⟩⟩ := h
  · refine ⟨0,σ,⟨?_,ha,by simp,fun h' he => ⟨fun _ => hl h' he,by simp⟩⟩,ht⟩
    intro k
    fin_cases k <;> simp [corner,h0,h1,h2]
  · refine ⟨1,σ,⟨?_,ha,by simp,fun h' he => ⟨by simp,fun _ => hl h' he⟩⟩,ht⟩
    intro k
    fin_cases k <;> simp [corner,h0,h1,h2]
  refine ⟨2,σ,⟨?_,ha,fun _ => hl,fun _ _ => by simp⟩,ht⟩
  intro k
  fin_cases k <;> simp [corner,h0,h1,h2]


/-- A directed, positively oriented progression toward one owned corner. -/
structure Ray (u v : Ultra L) (W : Finset L) (A B C : L)
    (P Q : B3) (U : Finset L) (i : Fin 3) (σ : ℝ) : Prop
    extends RayData u W A B C U i σ where
  critical : Critical u v A B C
  start : Bary (P 0) (P 1) (P 2)
  finish : Bary (Q 0) (Q 1) (Q 2)
  length : 0 < chordSize u A B C P Q
  move : SpinStep (ell v) (faceH u A B C) (turnX i) (turnY i) σ
    (P 0) (P 1) (P 2) (Q 0) (Q 1) (Q 2)
    (chordSize u A B C P Q / Real.sqrt ((ell v)^2+4))
  sweep : Sweep (liftB (faceH u A B C) P) (liftB (faceH u A B C) Q) i σ (chi W U)

theorem SingleTurn.ray (h : SingleTurn u v W A B C (P 0) (P 1) (P 2) U gx gy)
    (k : SingleTurn u v W A B C (Q 0) (Q 1) (Q 2) U gx gy)
    (g : Geom u v) (f : Face u A B C) (hc : Critical u v A B C)
    (h0 : Bary (P 0) (P 1) (P 2)) (h1 : Bary (Q 0) (Q 1) (Q 2))
    (hd : 0 < chordSize u A B C P Q)
    (hx : faceDX (u.d A B) (P 0) (P 1) (Q 0) (Q 1) = chordSize u A B C P Q*gx)
    (hy : faceDY (u.d A B) (u.d A C) (P 2) (Q 2) = chordSize u A B C P Q*gy) :
    ∃ i σ, Ray u v W A B C P Q U i σ := by
  obtain ⟨i,σ,hp,ht⟩ := h.decode (P:=P) hc
  obtain ⟨j,τ,hq,ht'⟩ := k.decode (P:=Q) hc
  have hij := hp.owns.unique hq.owns
  subst j
  have hστ := ht.unique ht' (turnY_ne i)
  subst τ
  have hs := ht.step hc.1 h0 h1 hx hy
  exact ⟨i,σ,hp,hc,h0,h1,hd,hs,hs.sweep (P:=P) (Q:=Q) (g.turnBounds f hc)
    (div_pos hd (by positivity)) ht.2.2.2.1 ht'.2.2.2.2⟩


/-- The only network input to Lemma 34 is an oriented positive chord of
the closed face on which the full-label increment equals the distance. -/
structure SatChord (u v : Ultra L) (W : Finset L) (A B C : L)
    (P Q : B3) (U : Finset L) : Prop where
  start : Bary (P 0) (P 1) (P 2)
  finish : Bary (Q 0) (Q 1) (Q 2)
  pos : 0 < chordSize u A B C P Q
  gain : atB u v W A B C Q U - atB u v W A B C P U = chordSize u A B C P Q

theorem SatChord.orient (h : SatChord u v W A B C P Q U)
    (g : Geom u v) (f : Face u A B C)
    (l : FaceLocalAll u v W A B C) (hl : FaceLip u v W A B C) :
    (∃ i σ, Ray u v W A B C P Q U i σ) ∨
    (∃ i σ, Ray u v W A B C Q P Uᶜ i σ) := by
  obtain ⟨gx,gy,hx,hy,hc,hp,hq⟩ := l.saturated (U:=U) hl h.start h.finish h.pos h.gain
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact Or.inl (hp.ray (P:=P) (Q:=Q) hq g f hc h.start h.finish h.pos hx hy)
  · obtain ⟨_,_,a,_⟩ := hp.decode (P:=P) hc
    obtain ⟨_,_,b,_⟩ := hq.decode (P:=Q) hc
    exact (a.owns.incompatible b.owns).elim
  · obtain ⟨_,_,a,_⟩ := hp.decode (P:=P) hc
    obtain ⟨_,_,b,_⟩ := hq.decode (P:=Q) hc
    exact (b.owns.incompatible a.owns).elim
  have he : chordSize u A B C Q P = chordSize u A B C P Q := faceDist_symm _ _ _ _ _ _ _ _
  refine Or.inr (hq.ray (P:=Q) (Q:=P) hp g f hc h.finish h.start
    (by rw [he]; exact h.pos) ?_ ?_)
  · rw [he,mul_neg,faceDX_symm,hx]
  · rw [he,mul_neg,faceDY_symm,hy]

theorem SatChord.forward (h : SatChord u v W A B C P Q U)
    (g : Geom u v) (f : Face u A B C)
    (l : FaceLocalAll u v W A B C) (hl : FaceLip u v W A B C)
    (hi : OneAt A B C U i) : ∃ σ, Ray u v W A B C P Q U i σ := by
  rcases h.orient g f l hl with ⟨j,σ,a⟩|⟨_,_,b⟩
  · have := hi.unique a.owns
    subst j
    exact ⟨σ,a⟩
  exact (hi.incompatible b.owns).elim

end GP.Even
