import GPEven.Attainment
import GPEven.EveryNetwork
import GPEven.TierCount
import GPEven.ChargeUnique

/-! # Applying the comparison to the full set of terminals

Choose an actual optimizer of the finite price problem. The same prices
are used to estimate every trial, and in particular every representative
of a shortest network. The equality argument retains the whole image.
-/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {τ : Finset L → ℝ} {x : L → Plane} {N : Set Plane}

theorem bound_formula (v : Ultra L) : bound v = Real.sqrt (v.H ^ 2 + 1/4) := by
  have h : 0 ≤ bound v :=
    div_nonneg (by unfold ell; nlinarith [sq_nonneg v.H]) (denom_pos v).le
  apply (sq_eq_sq₀ h (Real.sqrt_nonneg _)).mp
  rw [bound,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  unfold ell
  field_simp
  ring

theorem bound_achieved [Nonempty L] (h : u.Feasible τ) (hc : u.cost τ = u.Bstar) :
    bound h.priced = Real.sqrt (u.Bstar^2 + 1/4) := by
  rw [bound_formula,h.priced_H,hc]

theorem optimum_estimate (hτ : u.Feasible τ) (hn : 4 ≤ Fintype.card L)
    (he : _root_.Even (Fintype.card L)) (hu : u.rho = 1)
    (hx : Spaced u univ x) (hN : OptNetwork (univ.image x) N) :
    bound hτ.priced ≤ S (univ.image x) ∧ (S (univ.image x) = bound hτ.priced →
      N ⊆ KG u hτ.priced univ x ∧ (N ∩ {p | OnGraph u univ x p}).Finite) := by
  have hw : (univ : Finset L).card % 2 = 0 := by rw [card_univ,Nat.even_iff.mp he]
  obtain ⟨ι,F,a,b,rfl,hc,hs,ht⟩ := hN
  have h := every_network hn hu.ge hτ hx hw univ (fun i => {i}) Pin.vertex
    (fun _ _ => singleton_nonempty _) (fun i _ j _ hij => by simpa using hij.symm)
    (by ext i; simp) (fun _ hi => Pin.vertex_valid hi) F a b hc
    (fun i hi => by rw [Pin.vertex_pt]; exact hs (mem_image_of_mem _ hi))
  simp only [edgeF_vertex_singleton,sum_const_zero,add_zero,ht] at h
  exact ⟨h.1,fun e => h.2 e.symm⟩

theorem norm_lower : NormLower := by
  intro L _ _ u x hn he hr hx
  letI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨τ,⟨hτ,hc⟩,_⟩ := u.Bstar_achieved (by omega)
  have hs : Spaced u univ x := fun i _ j _ => hx i j
  obtain ⟨N,hN⟩ := norm_attain L u x hn he hr hx
  rw [← bound_achieved hτ hc]
  exact (optimum_estimate hτ hn he hr hs hN).1

end GP.Even
