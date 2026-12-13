import GPEven.ApplyBase
import GPEven.Cover
import GPEven.EqualityBase

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {τ : Finset L → ℝ} {x : L → Plane} {N : Set Plane}

/-- The equality decomposition holds for *each* optimal geometric image. -/
theorem split_optimum (hτ : u.Feasible τ) (hn : 4 ≤ Fintype.card L)
    (he : _root_.Even (Fintype.card L)) (hu : u.rho = 1)
    (hx : Spaced u univ x) (hs : S (univ.image x) = bound hτ.priced)
    (hN : OptNetwork (univ.image x) N) :
    TwoCover u ∧ ∃ r, SplitTree u hτ.priced x r ∧ trace r = N := by
  have g := hτ.geom hn hu.ge
  have hw : (univ : Finset L).card % 2 = 0 := by rw [card_univ,Nat.even_iff.mp he]
  obtain ⟨hk,hf⟩ := (optimum_estimate hτ hn he hu hx hN).2 hs
  refine ⟨root_cover hτ hn hu hx hN.connected
    (fun i => hN.covers (mem_image_of_mem _ (mem_univ i))) hk hf,?_⟩
  obtain ⟨r,h,hT,htr,ht,hz,_,hd,ho⟩ := subdivide hx hn hN hf
  have e : FaceEstimates u hτ.priced univ :=
    ⟨g,hw,fun f => g.faceLocalAll hw f,fun f => FaceLocalAll.lip (g.faceLocalAll hw f)⟩
  rw [← htr] at hk
  have hc : Covered u hτ.priced x r := covered_of_trace hx hk ho
  exact ⟨r,⟨hn,h,hT,ht,hz,hd,e,hc.assemble e h ht hz (hT.trans hs).symm⟩,htr⟩

end GP.Even
