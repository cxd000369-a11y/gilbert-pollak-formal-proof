import GPEven.PassageIndependent
import GPEven.ZigBottle
import GPEven.Binary
import GPEven.TwoPoints

/-! A translated cut forces the prescribed two-class partition for the
actual bottleneck. At translation zero it forces a single equidistant level. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {X : Finset Plane} {t : ℝ}

theorem library_spacing (hn : 2 ≤ X.card) : GP199.spacing X = spacing X := by
  apply IsLeast.csInf_eq
  refine ⟨spacing_attained hn,?_⟩
  rintro _ ⟨_,ha,_,hb,hne,rfl⟩
  exact spacing_le ha hb hne

theorem library_shape (hn : 2 ≤ X.card) :
    GP199.shape X t ↔
    ∃ (e : Fin (Fintype.card ↥X) ≃ ↥X) (j : ℕ), j+1 < Fintype.card ↥X ∧
      ordered Subtype.val e (geoUltra X).rho j t := by
  simp only [GP199.shape,library_ordered,library_spacing hn,geoUltra_rho,Fintype.card_coe]

theorem extremalData_iff_shape (hn : 2 ≤ X.card) :
    extremalData (geoUltra X) Subtype.val ↔ ∃ t : ℝ, 0 ≤ t ∧ GP199.shape X t := by
  constructor
  · rintro ⟨e,j,t,hj,ht,ho,_⟩
    exact ⟨t,ht,(library_shape hn).mpr ⟨e,j,hj,ho⟩⟩
  rintro ⟨t,ht,hs⟩
  obtain ⟨e,j,hj,ho⟩ := (library_shape hn).mp hs
  have hr := (geoUltra X).rho_pos (by simpa)
  exact ⟨e,j,t,hj,ht,ho,Zig.real_bottleneck e j hr ht ho⟩

theorem binary_of_translated (hn : 2 ≤ X.card) (ht : 0 < t)
    (hs : GP199.shape X t) : (geoUltra X).HasBinary := by
  let u := geoUltra X
  obtain ⟨e,j,hj,ho⟩ := (library_shape hn).mp hs
  let A := (univ : Finset ↥X).filter (fun a => (e.symm a).val ≤ j)
  have hm (i : Fin (Fintype.card ↥X)) : e i ∈ A ↔ i.val ≤ j := by simp [A]
  have ha : A.Nonempty := ⟨e ⟨0,by omega⟩,(hm _).mpr (Nat.zero_le j)⟩
  have hb : (univ \ A).Nonempty := ⟨e ⟨j+1,hj⟩,mem_sdiff.mpr
    ⟨mem_univ _,mt (hm _).mp (Nat.not_succ_le_self j)⟩⟩
  have hr := u.rho_pos (by simpa)
  have hT : u.rho < u.rho * Zig.gap t := lt_mul_of_one_lt_right hr (Zig.one_lt_gap ht)
  have hd : ∀ a b, a ≠ b →
      u.d a b = if (a ∈ A ↔ b ∈ A) then u.rho else u.rho * Zig.gap t := by
    intro a b hab
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨k,rfl⟩ := e.surjective b
    have hik : i.val ≠ k.val := fun h => hab (congrArg e (Fin.ext h))
    have he := Zig.real_bottleneck e j hr ht.le ho i k
    rw [Zig.sep,if_neg hik] at he
    rw [he]
    by_cases h : i.val ≤ j ↔ k.val ≤ j
    · rw [if_pos h,mul_one,if_pos ((hm i).trans (h.trans (hm k).symm))]
    rw [if_neg h,if_neg (fun h' => h ((hm i).symm.trans (h'.trans (hm k))))]
  exact ⟨univ,u.univ_node (by simpa),(u.two_classes_root ha hb hT hd).2.2⟩

theorem no_binary_of_untranslated (hn : 3 ≤ X.card)
    (hs : GP199.shape X 0) : ¬(geoUltra X).HasBinary := by
  have hn' : 2 ≤ X.card := by omega
  obtain ⟨e,j,_,ho⟩ := (library_shape hn').mp hs
  have hr := (geoUltra X).rho_pos (by simpa)
  refine (geoUltra X).no_binary_of_equidistant (t := (geoUltra X).rho) (by simpa) ?_
  intro a b hab
  obtain ⟨i,rfl⟩ := e.surjective a
  obtain ⟨k,rfl⟩ := e.surjective b
  have hik : i.val ≠ k.val := fun h => hab (congrArg e (Fin.ext h))
  rw [Zig.real_bottleneck e j hr le_rfl ho,Zig.sep,if_neg hik,Zig.gap_zero,ite_self,mul_one]


theorem two_data (hn : X.card = 2) :
    (optima X).Nonempty ∧ S X = spacing X ∧ M X = spacing X ∧ countOK (geoUltra X) X := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := spacing_attained hn.ge
  obtain ⟨hs,hm,hN⟩ := two_points hn ha hb hab
  have ne : ¬exceptionalFour (geoUltra X) := by
    intro h
    have h' := h.1
    rw [Fintype.card_coe,hn] at h'
    omega
  refine ⟨⟨_,hN.symm ▸ Set.mem_singleton (segment ℝ a b)⟩,hs.trans he,hm.trans he,?_⟩
  rw [countOK,if_neg ne,hN]
  exact ⟨Set.finite_singleton _,Set.ncard_singleton _⟩

theorem shape_two (hn : X.card = 2) : GP199.shape X 0 := by
  have hcard : Fintype.card ↥X = 2 := by simpa
  let e := (Fintype.equivFin ↥X).symm
  refine (library_shape hn.ge).mpr ⟨e,0,by omega,?_⟩
  have hdist (i k : Fin (Fintype.card ↥X)) (hik : i.val < k.val) :
      dist (e i).val (e k).val = (geoUltra X).rho *
        dist (Zig.point 0 0 i.val) (Zig.point 0 0 k.val) := by
    have hne : (e i).val ≠ (e k).val :=
      fun h => hik.ne (congrArg Fin.val (e.injective (Subtype.ext h)))
    have hd := (two_points hn (e i).property (e k).property hne).1
    have hz := (Zig.point_tight (j := 0) (t := 0) le_rfl hik).mpr (by omega)
    rw [← hd,(two_data hn).2.1,geoUltra_rho,hz,Zig.sep,if_neg hik.ne,Zig.gap_zero,ite_self,mul_one]
  intro i k
  rcases lt_trichotomy i.val k.val with h|h|h
  · exact hdist i k h
  · have he := Fin.ext h
    rw [he,dist_self,dist_self,mul_zero]
  rw [dist_comm,dist_comm (Zig.point _ _ _)]
  exact hdist k i h

end GP.Even
