import GPEven.PassageA
import GPEven.PassageOptimization

/-! From the working statement to the independent, unbundled theorem A. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {I : Type} [Fintype I] (u : Ultra I)

theorem library_ordered (x : I → Plane) (e : Fin (Fintype.card I) ≃ I) (r : ℝ)
    (j : ℕ) (t : ℝ) : GP199.ordered x e r j t ↔ ordered x e r j t := by
  unfold GP199.ordered
  rw [library_point]
  rfl

theorem library_extremalData (hn : 2 ≤ Fintype.card I) (x : I → Plane) :
    GP199.extremalData u.d x ↔ extremalData u x := by
  simp only [GP199.extremalData,extremalData,library_rho u hn,library_ordered,library_prescribed]

theorem library_exceptionalFour (hn : 2 ≤ Fintype.card I) :
    GP199.exceptionalFour u.d ↔ exceptionalFour u := by
  simp only [GP199.exceptionalFour,exceptionalFour,library_rho u hn]

theorem library_countOK (hn : 2 ≤ Fintype.card I) {X : Finset Plane} (hx : X.Nonempty) :
    GP199.countOK u.d X ↔ countOK u X := by
  unfold GP199.countOK countOK
  rw [library_optima hx]
  by_cases h : exceptionalFour u
  · rw [if_pos h,if_pos ((library_exceptionalFour u hn).mpr h)]
  · rw [if_neg h,if_neg (mt (library_exceptionalFour u hn).mp h)]

theorem S_le_lengthOn {X : Finset Plane} {N : Set Plane} {r : ℝ}
    (h : GP199.lengthOn X N r) : S X ≤ r := by
  obtain ⟨ι,F,a,b,rfl,hc,hx,rfl⟩ := h
  exact S_le_geometric (F := F) (a := a) (b := b) hc (fun _ hp => hx hp)

theorem theoremA_of (ha : StatementA) : GP199.A := by
  intro L _ _ d x hn he hd hx
  let v := ofPositive d hd
  have hn' : 2 ≤ Fintype.card L := by omega
  haveI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hX : (univ.image x).Nonempty := univ_nonempty.image _
  obtain ⟨hS,hN,hD,hC⟩ := ha L v x hn he hx
  have de : d = v.d := rfl
  rw [de]
  dsimp only
  rw [library_Bstar v hn',library_rho v hn',library_S hX,library_optima hX,
    library_extremalData v hn',library_countOK v hn' hX]
  exact ⟨fun _ _ h => hS.trans (S_le_lengthOn h),hS,hN,hD,hC⟩

end GP.Even
