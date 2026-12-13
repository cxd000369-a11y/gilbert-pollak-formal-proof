import GPEven.Multiplicity

/-! # Concrete checks for every cut, length and four-point exception

This file constructs actual subsets of the plane from the independent
coordinate formula. It proves the formulas for the invariants on those
subsets and the multiplicity as a function of the cut position.
-/
noncomputable section
namespace GP199
open GP.Even Finset

variable {n j : ℕ} {t : ℝ}

def chainSet (n j : ℕ) (t : ℝ) : Finset Plane := (range n).image (point j t)

theorem gap_parameter (L : ℝ) (h : 1 < L) :
    0 < Real.sqrt (L^2 - 1/4) - q ∧ gap (Real.sqrt (L^2 - 1/4) - q) = L :=
  ⟨GP.Zig.root_pos h,GP.Zig.gap_root h.le⟩

theorem chain_coordinates (hn : 3 ≤ n) (j : ℕ) (ht : 0 ≤ t) :
    let X := chainSet n j t
    X.card = n ∧ spacing X = 1 ∧
    ∃ e : Fin (Fintype.card ↥X) ≃ ↥X,
      (∀ i, (e i).val = point j t i.val) ∧ ordered Subtype.val e 1 j t ∧
      ∀ i k, bottleneck X (e i) (e k) = prescribed j t i.val k.val := by
  let X := chainSet n j t
  have hinj : Function.Injective (point j t) := by
    rw [library_point]
    exact GP.Zig.point_inj _ ht
  have hx : X.card = n := by
    unfold X chainSet
    rw [card_image_of_injective _ hinj,card_range]
  have hn' : 2 ≤ X.card := by omega
  have hs : spacing X = 1 := by
    rw [library_spacing hn']
    apply le_antisymm
    · obtain ⟨i,hi,hij⟩ : ∃ i, i+1 < n ∧ i ≠ j := by
        by_cases h : j = 0
        · exact ⟨1,by omega,by omega⟩
        exact ⟨0,by omega,Ne.symm h⟩
      have hr (k) (hk : k < n) : point j t k ∈ X := mem_image_of_mem _ (mem_range.mpr hk)
      refine (GP.spacing_le (hr i (by omega)) (hr _ hi) (hinj.ne (by omega))).trans_eq ?_
      rw [library_point,(GP.Zig.point_tight ht (by omega : i < i+1)).mpr (by omega)]
      rw [GP.Zig.sep,if_neg (by omega),if_pos (by omega)]
    obtain ⟨a,ha,b,hb,hab,hd⟩ := GP.spacing_attained hn'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    have hne := mt (congrArg (point j t)) hab
    rw [library_point] at hd
    exact (GP.Zig.one_le_sep j ht hne).trans ((GP.Zig.point_dist j ht i k).trans_eq hd)
  have hX : Fintype.card ↥X = n := by rw [Fintype.card_coe,hx]
  let f : Fin (Fintype.card ↥X) → ↥X := fun i =>
    ⟨point j t i.val,mem_image_of_mem _ (mem_range.mpr (i.isLt.trans_eq hX))⟩
  have hf : Function.Injective f := fun _ _ h =>
    Fin.ext (hinj (congrArg Subtype.val h))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by rw [Fintype.card_fin]⟩)
  have ho : ordered Subtype.val e 1 j t := by
    intro i k
    rw [one_mul]
    rfl
  exact ⟨hx,hs,e,fun _ => rfl,ho,fun i k => by rw [ho.actual zero_lt_one ht,one_mul]⟩

private theorem model_weight {I : Type} [Fintype I] [DecidableEq I]
    (u : GP.Ultra I) (e : Fin (Fintype.card I) ≃ I)
    (hn : 3 ≤ Fintype.card I) (hj : j+1 < Fintype.card I) (ht : 0 ≤ t)
    (hd : ∀ i k, u.d (e i) (e k) = GP.Zig.sep j t i.val k.val) :
    u.H = ((Fintype.card I : ℝ) - 2) + gap t := by
  let A := univ.filter (fun a => (e.symm a).val ≤ j)
  have mem (i : Fin (Fintype.card I)) : e i ∈ A ↔ i.val ≤ j := by simp [A]
  have ha : A.Nonempty := ⟨e ⟨0,by omega⟩,(mem _).mpr (Nat.zero_le _)⟩
  have hb : (univ \ A).Nonempty := by
    exact ⟨e ⟨j+1,hj⟩,mem_sdiff.mpr ⟨mem_univ _,mt (mem _).mp (Nat.not_succ_le_self j)⟩⟩
  have hm : ∀ i k, i ≠ k → u.d i k = if (i ∈ A ↔ k ∈ A) then 1 else GP.Zig.gap t := by
    intro i k
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨k,rfl⟩ := e.surjective k
    intro hik
    have hne : i.val ≠ k.val := fun h => hik (congrArg e (Fin.ext h))
    simp only [hd,GP.Zig.sep,if_neg hne,mem]
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [u.H_equidistant (t := 1) (by omega) (by
      intro i k hik
      rw [hm i k hik,GP.Zig.gap_zero,ite_self]),show gap 0 = 1 from GP.Zig.gap_zero]
    ring
  exact (u.binaryRoot_of_classes hn ha hb (GP.Zig.one_lt_gap h) hm).H_eq

/-- The explicit coordinates realize all nonempty cuts for each even size. -/
theorem chain_values (hn : 4 ≤ n) (he : _root_.Even n) (hj : j+1 < n) (ht : 0 ≤ t) :
    let X := chainSet n j t
    X.card = n ∧ spacing X = 1 ∧ shape X t ∧
    M X = (n : ℝ) - 2 + gap t ∧
    Bstar (bottleneck X) = q * ((n : ℝ) - 1) + t ∧
    S X = Real.sqrt ((q * ((n : ℝ) - 1) + t)^2 + 1/4) ∧
    (optima X).Nonempty ∧ countOK (bottleneck X) X := by
  let X := chainSet n j t
  obtain ⟨hc,hs,e,_,ho,hd⟩ := chain_coordinates (by omega : 3 ≤ n) j ht
  have hn' : 4 ≤ X.card := by rw [show X.card = n from hc]; exact hn
  have hX : Fintype.card ↥X = n := by rw [Fintype.card_coe,hc]
  have hx : X.Nonempty := card_pos.mp (by omega)
  have sh : shape X t := ⟨e,j,by rw [hc]; exact hj,by rw [hs]; exact ho⟩
  have hd' : ∀ i k, (GP.geoUltra X).d (e i) (e k) = GP.Zig.sep j t i.val k.val := by
    simp only [library_bottleneck,library_prescribed] at hd
    exact hd
  have h₃ : 3 ≤ Fintype.card ↥X := by rw [hX]; omega
  have hj' : j+1 < Fintype.card ↥X := by rw [hX]; exact hj
  have hm : M X = (n : ℝ) - 2 + gap t := by
    rw [library_M hx,← GP.geoUltra_H_eq_M hx,
        model_weight (GP.geoUltra X) e h₃ hj' ht hd',hX]
  have hb : Bstar (bottleneck X) = q * ((n : ℝ)-1) + t := by
    rw [library_bottleneck,library_Bstar _ (by omega),
      model_Bstar h₃ hj' ht hd',hX]
    rfl
  obtain ⟨_,_,_,ha,_,_,_,h₁,_,_,hcnt,_⟩ :=
    theoremE X (by omega) (by rw [hc]; exact he)
  have hz := h₁.mpr ⟨t,ht,sh⟩
  refine ⟨hc,hs,sh,hm,hb,?_,ha,hcnt hz⟩
  have hp : 0 ≤ S X := by
    rw [library_S hx]
    obtain ⟨a,ha⟩ := hx
    exact dist_nonneg.trans (GP.dist_le_S ha ha)
  apply (sq_eq_sq₀ hp (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  rw [hb,hs] at hz
  linarith only [hz]

theorem chain_four (hj : j < 3) (ht : 0 ≤ t) :
    let X := chainSet 4 j t
    (optima X).ncard = if t = 0 ∨ j = 0 ∨ j = 2 then 2 else 1 := by
  let X := chainSet 4 j t
  obtain ⟨hc,hs,e,_,ho,hd⟩ := chain_coordinates (by decide : 3 ≤ 4) j ht
  obtain ⟨_,_,_,_,_,_,_,_,hc'⟩ :=
    chain_values (by decide : 4 ≤ 4) (by decide) (by omega : j+1 < 4) ht
  have hX : Fintype.card ↥X = 4 := by rw [Fintype.card_coe,hc]
  let idx : ℕ → Fin (Fintype.card ↥X) := fun i => ⟨min i 3,by omega⟩
  have hidx (i) (hi : i ≤ 3) : (idx i).val = i := min_eq_left hi
  have hp : GP.Even.Ordering 3 (e ∘ idx) := by
    constructor
    · intro i k hi hk he
      have he' := congrArg Fin.val (e.injective he)
      rwa [hidx _ hi,hidx _ hk] at he'
    intro a
    obtain ⟨i,rfl⟩ := e.surjective a
    have hle : i.val ≤ 3 := by exact Nat.le_of_lt_succ (i.isLt.trans_eq hX)
    exact ⟨i.val,hle,congrArg e (Fin.ext (hidx _ hle))⟩
  have hn : 2 ≤ X.card := by rw [hc]; decide
  have hr : (GP.geoUltra X).rho = 1 := by
    rw [GP.geoUltra_rho,← library_spacing hn,hs]
  have hmodel : CutModel (GP.geoUltra X) Subtype.val (GP.geoUltra X).rho 3 (e ∘ idx) j t := by
    refine ⟨hj,ht,?_,?_⟩
    · intro i hi k hk
      simpa only [library_bottleneck,library_prescribed,Function.comp_apply,
        hr,one_mul,hidx i hi,hidx k hk] using hd (idx i) (idx k)
    intro i hi k hk
    simpa only [library_point,Function.comp_apply,hr,one_mul,hidx i hi,hidx k hk]
      using ho (idx i) (idx k)
  have hx : exceptionalFour (bottleneck X) ↔ t = 0 ∨ j = 0 ∨ j = 2 := by
    rw [library_bottleneck,library_exceptionalFour _ (show 2 ≤ Fintype.card ↥X by omega)]
    exact hmodel.exceptional_iff hp hX (by rw [hr]; exact zero_lt_one)
  refine hc'.trans ?_
  split_ifs with h h' h' <;> first | rfl | exact (h' (hx.mp h)).elim | exact (h (hx.mpr h')).elim

end GP199
