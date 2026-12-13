import GPEven.Models
import GPEven.OptimalTree

/-! # Explicit consequences in the independent vocabulary -/
noncomputable section
namespace GP199
open GP.Even Finset

/-- At equality the prescribed bounds of A coincide with the actual
bottlenecks for every pair. The witness maps each label to its own
terminal and includes all the terminals. -/
theorem actual_at_equality {I : Type} [Fintype I] [DecidableEq I]
    (d : I → I → ℝ) (x : I → Plane) (hn : 4 ≤ Fintype.card I)
    (he : _root_.Even (Fintype.card I)) (hd : PositiveUltra d)
    (hx : ∀ i j, d i j ≤ dist (x i) (x j))
    (h : S (univ.image x) = Real.sqrt (Bstar d ^ 2 + rho d ^ 2 / 4)) :
    let X := univ.image x
    spacing X = rho d ∧ ∃ f : I ≃ ↥X,
      (∀ i, (f i).val = x i) ∧ (∀ i k, bottleneck X (f i) (f k) = d i k) := by
  let X := univ.image x
  let u := ofPositive d hd
  have hs : GP.Spaced u univ x := fun i _ k _ => hx i k
  have hi : Function.Injective x := fun _ _ h => hs.injOn (mem_univ _) (mem_univ _) h
  have hc : X.card = Fintype.card I := (card_image_of_injective _ hi).trans card_univ
  let f : I ≃ ↥X := Equiv.ofBijective
    (fun i => (⟨x i,mem_image_of_mem x (mem_univ i)⟩ : X))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hi (congrArg Subtype.val h),by rw [Fintype.card_coe,hc]⟩)
  obtain ⟨_,_,_,hh,_⟩ := theoremA I d x hn he hd hx
  obtain ⟨e,j,t,_,ht,ho,hm⟩ := hh.mp h
  have hr : 0 < rho d := by
    rw [show d = u.d from rfl,library_rho u (by omega)]
    exact u.rho_pos (by omega)
  have hb : ∀ i k, bottleneck X (f i) (f k) = d i k := by
    intro i k
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective k
    rw [library_bottleneck,hm,library_prescribed]
    exact GP.Zig.real_bottleneck (e.trans f) j hr ht ((library_ordered _ _ _ _ _).mp ho) a b
  refine ⟨?_,f,fun _ => rfl,hb⟩
  obtain ⟨_,_,_,_,hr',_⟩ := theoremE X (by omega) (by rw [hc]; exact he)
  change spacing X = _
  rw [← hr']
  unfold rho
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨i,k,hik,h⟩
    obtain ⟨a,rfl⟩ := f.surjective i
    obtain ⟨b,rfl⟩ := f.surjective k
    exact ⟨a,b,mt (congrArg f) hik,(hb a b).symm.trans h⟩
  rintro ⟨i,k,hik,h⟩
  exact ⟨_,_,f.injective.ne hik,(hb i k).trans h⟩

/-- Separate from the extra-term sharpness in §5.7. The spacing term
in the coarser bound is sharp at every positive even cardinality. -/
theorem spacing_sharp (n : ℕ) (hn : 2 ≤ n) (he : _root_.Even n) (c : ℝ) (hc : 1 < c) :
    ∃ X : Finset Plane, X.card = n ∧
      4 * (S X)^2 = 3 * (M X)^2 + (spacing X)^2 ∧
      4 * (S X)^2 < 3 * (M X)^2 + c * (spacing X)^2 := by
  suffices ∃ X : Finset Plane, X.card = n ∧ 4 * (S X)^2 = 3 * (M X)^2 + (spacing X)^2 by
    obtain ⟨X,hX,h⟩ := this
    have h₁ : 2 ≤ X.card := hn.trans_eq hX.symm
    have hp : 0 < spacing X := by
      rw [library_spacing h₁,← GP.geoUltra_rho]
      exact (GP.geoUltra X).rho_pos (by simpa)
    exact ⟨X,hX,h,by linarith only [h,lt_mul_of_one_lt_left (pow_pos hp 2) hc]⟩
  by_cases h : n = 2
  · obtain ⟨a,b,hab⟩ := exists_pair_ne Plane
    let X : Finset Plane := {a,b}
    have hx : X.card = 2 := card_pair hab
    obtain ⟨_,_,_,_,hr,_,_,_,_,_,_,h₂⟩ := theoremE X hx.ge (by rw [hx]; decide)
    obtain ⟨hs,hm,_⟩ := h₂ hx a (by simp [X]) b (by simp [X]) hab
    have hρ : spacing X = dist a b := by
      rw [library_spacing hx.ge]
      obtain ⟨i,hi,k,hk,hik,hd⟩ := GP.spacing_attained hx.ge
      simp only [X,mem_insert,mem_singleton] at hi hk
      rw [← hd]
      rcases hi with rfl|rfl <;> rcases hk with rfl|rfl <;> first | contradiction | rfl | exact dist_comm _ _
    exact ⟨X,hx.trans h.symm,by rw [hm,hs,hρ]; ring⟩
  have hn' : 4 ≤ n := by obtain ⟨k,hk⟩ := he; omega
  obtain ⟨hx,_,hshape,_⟩ := chain_values hn' he (show 0+1 < n by omega) (le_refl (0 : ℝ))
  have hx' : (chainSet n 0 0).card = n := hx
  obtain ⟨_,_,_,_,_,_,_,_,_,h₀,_⟩ := theoremE _ (hn.trans_eq hx'.symm) (by rw [hx']; exact he)
  exact ⟨_,hx',h₀.mpr hshape⟩

end GP199
