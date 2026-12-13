import GPEven.PassageShape

/-! From arbitrary prescribed positive ultrametrics to the full Euclidean
even statement, including all equality tests and optimizer counts. -/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {X : Finset Plane}

/-- The two-label convention is separate. The genuine Euclidean bottleneck
is used for every larger even set. -/
theorem first_bound (ha : StatementA) (hn : 2 ≤ X.card) (he : Even X.card) :
    (optima X).Nonempty ∧
    4 * (S X)^2 ≥ 4 * (geoUltra X).Bstar^2 + (spacing X)^2 ∧
    (4 * (S X)^2 = 4 * (geoUltra X).Bstar^2 + (spacing X)^2 ↔
      ∃ t : ℝ, 0 ≤ t ∧ GP199.shape X t) ∧
    (4 * (S X)^2 = 4 * (geoUltra X).Bstar^2 + (spacing X)^2 → countOK (geoUltra X) X) := by
  by_cases htwo : X.card = 2
  · obtain ⟨hN,hS,_,hc⟩ := two_data htwo
    have heq : 4 * (S X)^2 = 4 * (geoUltra X).Bstar^2 + (spacing X)^2 := by
      rw [hS,(geoUltra X).Bstar_two (by simpa),geoUltra_rho,mul_pow,q_sq]
      ring
    exact ⟨hN,heq.ge,⟨fun _ => ⟨0,le_rfl,shape_two htwo⟩,fun _ => heq⟩,fun _ => hc⟩
  have hn' : 4 ≤ Fintype.card ↥X := by
    rw [Fintype.card_coe]
    obtain ⟨r,hr⟩ := he
    omega
  have hi : univ.image (Subtype.val : ↥X → Plane) = X := by ext; simp
  have h := ha ↥X (geoUltra X) Subtype.val hn' (by simpa) geoUltra_le
  dsimp only at h
  rw [hi,geoUltra_rho,extremalData_iff_shape hn] at h
  obtain ⟨hS,hN,hD,hC⟩ := h
  let a := Real.sqrt ((geoUltra X).Bstar^2 + (spacing X)^2/4)
  have has : a^2 = (geoUltra X).Bstar^2 + (spacing X)^2/4 := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ a := Real.sqrt_nonneg _
  have hs : 0 ≤ S X := hp.trans hS
  have heq : 4 * (S X)^2 = 4 * (geoUltra X).Bstar^2 + (spacing X)^2 ↔ S X = a := by
    constructor
    · intro e
      exact le_antisymm ((sq_le_sq₀ hs hp).mp (by linarith only [e,has])) hS
    intro e
    rw [e,has]
    ring
  refine ⟨hN,?_,heq.trans hD,fun e => hC (heq.mp e)⟩
  linarith only [(sq_le_sq₀ hp hs).mpr hS,has]

theorem second_bound (hn : 2 ≤ X.card) :
    4 * (geoUltra X).Bstar^2 + (spacing X)^2 ≥ 3 * (M X)^2 + (spacing X)^2 ∧
    (4 * (geoUltra X).Bstar^2 + (spacing X)^2 = 3 * (M X)^2 + (spacing X)^2 ↔
      X.card = 2 ∨ ¬(geoUltra X).HasBinary) := by
  have hx : X.Nonempty := card_pos.mp (by omega)
  have hB := (geoUltra X).Bstar_lower (by simpa)
  rw [geoUltra_H_eq_M hx] at hB
  have hq := mul_nonneg q_pos.le (M_nonneg X)
  have hp := hq.trans hB
  have he : (q*M X)^2 = (3:ℝ)/4 * (M X)^2 := by rw [mul_pow,q_sq]
  have hh : 4 * (geoUltra X).Bstar^2 + (spacing X)^2 = 3 * (M X)^2 + (spacing X)^2
      ↔ (geoUltra X).Bstar = q*M X := by
    constructor
    · intro h
      exact le_antisymm ((sq_le_sq₀ hp hq).mp (by linarith only [h,he])) hB
    intro h
    rw [h,he]
    ring
  refine ⟨by linarith only [he,(sq_le_sq₀ hq hp).mpr hB],hh.trans ?_⟩
  rw [← geoUltra_H_eq_M hx]
  by_cases htwo : X.card = 2
  · have h' : Fintype.card ↥X = 2 := by simpa
    rw [(geoUltra X).Bstar_two h',(geoUltra X).H_two h']
    exact ⟨fun _ => Or.inl htwo,fun _ => rfl⟩
  have hn' : 3 ≤ Fintype.card ↥X := by rw [Fintype.card_coe]; omega
  rw [(geoUltra X).Bstar_eq_iff hn',or_iff_right htwo]


theorem theoremE_of (ha : StatementA) : GP199.E := by
  intro X hn he
  have hx : X.Nonempty := card_pos.mp (by omega)
  have hn' : 2 ≤ Fintype.card ↥X := by simpa
  obtain ⟨hN,h1,h1e,hC⟩ := first_bound ha hn he
  obtain ⟨h2,h2e⟩ := second_bound hn
  dsimp only
  rw [library_bottleneck,library_Bstar _ hn',library_spacing hn,library_M hx,
    library_S hx,library_costs hx,library_optima hx,library_rho _ hn',geoUltra_rho,
    library_binary,library_countOK _ hn' hx]
  refine ⟨?_,candidates_nonempty _,candidates_bddBelow _,hN,rfl,h1,h2,h1e,h2e,?_,hC,
    statementTwo X⟩
  · intro Y hy
    rw [library_M (hx.mono hy)]
    exact Standard.M_isLeast (hx.mono hy)
  constructor
  · intro h
    have h1' := le_antisymm (h.le.trans h2) h1
    have h2' := le_antisymm (h1.trans h.le) h2
    obtain ⟨t,ht,hs⟩ := h1e.mp h1'
    rcases h2e.mp h2' with htwo|hnb
    · exact shape_two htwo
    rcases ht.eq_or_lt with ht'|ht'
    · rwa [ht']
    exact (hnb (binary_of_translated hn ht' hs)).elim
  intro hs
  refine (h1e.mpr ⟨0,le_rfl,hs⟩).trans (h2e.mpr ?_)
  by_cases htwo : X.card = 2
  · exact Or.inl htwo
  exact Or.inr (no_binary_of_untranslated (by omega) hs)

end GP.Even
