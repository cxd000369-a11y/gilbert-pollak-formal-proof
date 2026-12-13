import GPEven.RigidPorts
import GPEven.RigidClasses
import GPEven.ExtRules

/-! # Balanced trivalent junctions

Only the projection of vector balance onto the base is needed. It says that
the signed turn of the apex ray is the average of the two other turns.
Since each sign is ±1 they coincide. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} {u v : Ultra L} {A B C : L} {P Q : B3} {T : Fin 3 → B3}
  {i : Fin 3} {σ : ℝ} {U W : Finset L} {R : Fin 3 → Finset L}

def rayX (u : Ultra L) (A B C : L) (P Q : B3) : ℝ :=
  faceDX (u.d A B) (P 0) (P 1) (Q 0) (Q 1) / chordSize u A B C P Q

def BalanceX (u : Ultra L) (A B C : L) (P : B3) (T : Fin 3 → B3) : Prop :=
  ∑ i, rayX u A B C P (T i) = 0

variable [Fintype L] [DecidableEq L]

theorem Ray.horizontal (h : Ray u v W A B C P Q U i σ) :
    rayX u A B C P Q * Real.sqrt ((ell v)^2+4) =
      ell v*turnX i - 2*σ*turnY i := by
  have hn := h.length.ne'
  have hd : Real.sqrt ((ell v)^2+4) ≠ 0 := by positivity
  rw [rayX,faceDX]
  have ha : u.d A B * ((Q 1 - Q 0) - (P 1 - P 0)) / 2 =
      ((Q 1 - Q 0) - (P 1 - P 0)) / 2 := by rw [h.critical.1,one_mul]
  rw [ha,h.move.horizontal]
  field_simp
  ring

theorem Ray.common_sign {s : B3} (h : ∀ i, Ray u v W A B C P (T i) (R i) i (s i))
    (hb : BalanceX u A B C P T) : ∃ σ, ∀ i, Ray u v W A B C P (T i) (R i) i σ := by
  have he := congrArg (· * Real.sqrt ((ell v)^2+4)) hb
  dsimp only at he
  rw [sum_mul,zero_mul] at he
  simp only [Fin.sum_univ_three,(h 0).horizontal,(h 1).horizontal,(h 2).horizontal] at he
  change ell v*(-q)-2*s 0*(-1/2) + (ell v*q-2*s 1*(-1/2)) +
    (ell v*0-2*s 2*1) = 0 at he
  have hs : s 0 = s 2 ∧ s 1 = s 2 := by
    rcases (h 0).sweep.sign with e₀|e₀ <;> rcases (h 1).sweep.sign with e₁|e₁ <;>
      rcases (h 2).sweep.sign with e₂|e₂ <;>
      constructor <;> linarith only [he,e₀,e₁,e₂]
  refine ⟨s 2,?_⟩
  intro i
  have hi : s i = s 2 := by
    fin_cases i
    · exact hs.1
    · exact hs.2
    rfl
  exact hi ▸ h i

theorem Ray.fork_parity (h : ∀ i, Ray u v W A B C P (T i) (R i) i σ)
    (g : Geom u v) (f : Face u A B C) (hw : W.card % 2 = 0)
    (hp : Part3 (R 0) (R 1) (R 2))
    (he : atB u v W A B C P (R 0) + atB u v W A B C P (R 1) +
      atB u v W A B C P (R 2) = -bound v) :
    chi W (R 0) + chi W (R 1) + chi W (R 2) = 2 := by
  have h0 : 0 < P 0 := (h 1).others g f (by decide)
  have h1 : 0 < P 1 := (h 0).others g f (by decide)
  have h2 : 0 < P 2 := (h 0).others g f (by decide)
  have ha : A ∈ R 0 := ((h 0).owns 0).mpr rfl
  have hb : B ∈ R 1 := ((h 1).owns 1).mpr rfl
  have hc : C ∈ R 2 := ((h 2).owns 2).mpr rfl
  rcases hp.parity hw with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact False.elim ((faceF_strict_even g f (h 0).start h0 h1 h2 hp ha hb hc a b c).ne he)
  all_goals norm_num [a,b,c]


omit [Fintype L] [DecidableEq L] in
theorem Face.corner_bound (f : Face u A B C) (i j : Fin 3) :
    u.d (corner A B C i) (corner A B C j) ≤ u.d A C := by
  have h (k : Fin 3) : u.d A (corner A B C k) ≤ u.d A C := by
    fin_cases k
    · exact (u.self A).trans_le (u.nonneg _ _)
    · exact f.short
    exact le_rfl
  exact (u.tri _ _ A).trans (max_le ((u.symm _ _).trans_le (h i)) (h j))

/-- The local fork conclusion, with the long-leg information already
phrased as a cut of the labels. -/
structure FixedFork (u : Ultra L) (A B C : L) (T : Fin 3 → B3)
    (R : Fin 3 → Finset L) (j : Fin 3) : Prop extends Fixed T j where
  short : u.d A B < u.d A C → j ≠ 2
  cuts : ∀ k, 1 < u.d (corner A B C k) (corner A B C j) →
    Separates u (R k) (corner A B C k) (corner A B C j)

theorem Ray.fixed_fork (h : ∀ i, Ray u v W A B C P (T i) (R i) i σ)
    (g : Geom u v) (f : Face u A B C) (hw : W.card % 2 = 0)
    (hc : TwoCover u) (hp : Part3 (R 0) (R 1) (R 2))
    (he : atB u v W A B C P (R 0) + atB u v W A B C P (R 1) +
      atB u v W A B C P (R 2) = -bound v)
    (hb : ∀ i, ∃ k, T i k = 0) (ht : NoTwice T) :
    ∃ j, FixedFork u A B C T R j := by
  have m := g.turnBounds f (h 0).critical
  have hd (i : Fin 3) : ∃ k, liftB (faceH u A B C) (T i) k = 0 := by
    obtain ⟨k,hk⟩ := hb i
    exact ⟨k,(m.lift_zero (T i) k).mpr hk⟩
  obtain ⟨i,j,k,ho,h₀,_,hf⟩ := sweep_fork
    (P:=liftB (faceH u A B C) P) (T:=fun i => liftB (faceH u A B C) (T i))
    (bits:=fun i => chi W (R i)) (fun i => (h i).sweep)
    (m.lift_nonneg (P:=P) (h 0).start) (fun i => m.lift_nonneg (P:=T i) (h i).finish)
    hd (m.noTwice ht) (fun _ => chi_cases _ _) (Ray.fork_parity h g f hw hp he)
  have hs (hl : u.d A B < u.d A C) : j ≠ 2 := ho.short ((h i).long hl h₀)
  refine ⟨j,m.fixed (T:=T) hf,hs,?_⟩
  intro l hl
  have ha := hl.trans_le (f.corner_bound l j)
  exact (h l).full_class hc (hs ((h 0).critical.1.trans_lt ha)) hl

theorem fixed_fork_of_chords (g : Geom u v) (f : Face u A B C) (hw : W.card % 2 = 0)
    (l : FaceLocalAll u v W A B C) (hl : FaceLip u v W A B C)
    (hc : TwoCover u) (hp : Part3 (R 0) (R 1) (R 2))
    (h : ∀ i, SatChord u v W A B C P (T i) (R i))
    (ho : ∀ i, OneAt A B C (R i) i)
    (he : atB u v W A B C P (R 0) + atB u v W A B C P (R 1) +
      atB u v W A B C P (R 2) = -bound v)
    (hv : BalanceX u A B C P T)
    (hb : ∀ i, ∃ k, T i k = 0) (ht : NoTwice T) :
    ∃ j, FixedFork u A B C T R j := by
  choose s hs using fun i => (h i).forward g f l hl (ho i)
  obtain ⟨σ,ha⟩ := Ray.common_sign hs hv
  exact Ray.fixed_fork ha g f hw hc hp he hb ht

end GP.Even
