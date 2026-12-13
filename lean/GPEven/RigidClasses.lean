import GPEven.RigidRay
import GPEven.RigidRoot
import GPEven.Binary

/-! # Lemmas 33–34. From the root crossing to a class cut on the tree -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
    {x : L → Plane} {N : Set Plane} {A B C : L} {U W : Finset L}
    {P Q : B3} {σ : ℝ} {i : Fin 3}

/-- A pair farther apart than one covers the labels by its two unit classes. -/
def TwoCover (u : Ultra L) : Prop :=
  ∀ a c, 1 < u.d a c → ∀ k, u.d a k ≤ 1 ∨ u.d c k ≤ 1

theorem root_cover {τ : Finset L → ℝ} (h : u.Feasible τ) (hn : 4 ≤ Fintype.card L)
    (hu : u.rho = 1) (hs : Spaced u univ x) (hc : IsConnected N)
    (hx : ∀ i, x i ∈ N) (hk : N ⊆ KG u h.priced univ x)
    (hf : (N ∩ {p | OnGraph u univ x p}).Finite) : TwoCover u := by
  intro a c hac
  have hl : 1 < u.height univ :=
    hac.trans_le (u.d_le_height (mem_univ a) (mem_univ c))
  obtain ⟨i,j,k,_,⟨hs',hv⟩,he⟩ := root_face (by omega) hs hc hx hk hf
  rw [hs',he,alt,one_pow] at hv
  obtain ⟨D,_,_,hD⟩ := h.critical_root hn hu hl he hv
  have low (l m : L) (hd : l ∈ D ↔ m ∈ D) : u.d l m ≤ 1 := by
    by_cases h : l = m
    · rw [h,u.self]; exact zero_le_one
    rw [(hD l m h).1,if_pos hd]
  have hnac : ¬ (a ∈ D ↔ c ∈ D) := fun e => not_le_of_gt hac (low a c e)
  intro l
  by_cases he : a ∈ D ↔ l ∈ D
  · exact Or.inl (low _ _ he)
  exact Or.inr (low c l (by tauto))

omit [DecidableEq L] [Fintype L] in
theorem same_of_long {a b c : L} (h : TwoCover u) (ha : 1 < u.d a c)
    (hb : 1 < u.d b c) : u.d a b ≤ 1 := by
  rw [u.symm b c] at hb
  exact (h _ _ ha b).resolve_right (not_le_of_gt hb)

omit [DecidableEq L] [Fintype L] in
theorem close_iff_other_far {a c k : L} (h : TwoCover u) (ha : 1 < u.d a c) :
    u.d a k ≤ 1 ↔ 1 < u.d c k := by
  constructor
  · intro he
    by_contra! hn
    rw [u.symm c k] at hn
    exact not_le_of_gt ha ((u.tri a c k).trans (max_le he hn))
  intro hh
  exact (h _ _ ha k).resolve_right (not_le_of_gt hh)

theorem delta_class {h : ℝ} (hd : delta u U A h = h) (hh : 1 < h)
    {k : L} (hak : u.d A k ≤ 1) : k ∈ U ↔ A ∈ U := by
  have he : bit U A = bit U k := by
    by_contra hn
    exact not_le_of_gt (hak.trans_lt hh) (hd ▸ delta_le_d u hn h)
  by_cases ha : A ∈ U <;> by_cases hk : k ∈ U <;> simp_all [bit]

/-- The two sides of a cut, expressed without naming the clusters. -/
def Separates (u : Ultra L) (U : Finset L) (a c : L) : Prop :=
  (∀ k ∈ U, u.d a k ≤ 1) ∧ ∀ k ∉ U, u.d c k ≤ 1

theorem Separates.compl (h : Separates u U A C) : Separates u Uᶜ C A :=
  ⟨fun k hk => h.2 k (mem_compl.mp hk), fun k hk => h.1 k (not_not.mp (mt mem_compl.mpr hk))⟩


theorem RayData.separates (h : RayData u W A B C U 2 σ)
    (hc : TwoCover u) (ha : 1 < u.d A C) (hb : u.d A B < u.d A C) :
    Separates u U C A := by
  have hd := (max_eq_iff.mp (h.base rfl)).resolve_left
    (fun h => hb.ne h.1)
  have hd' : delta u U A (u.d A C) = u.d A C := hd.1
  have hnot : A ∉ U := mt (h.owns 0).mp (by decide)
  have hmem : C ∈ U := (h.owns 2).mpr rfl
  constructor
  · intro k hk
    exact (hc A C ha k).resolve_left (fun e => hnot ((delta_class hd' ha e).mp hk))
  intro k hk
  exact (hc A C ha k).resolve_right (fun e => hk ((delta_class h.apex ha e).mpr hmem))

theorem RayData.base_class (h : RayData u W A B C U i σ)
    (hc : TwoCover u) (ha : 1 < u.d A C) (hi : i ≠ 2) :
    ∀ k ∈ U, u.d A k ≤ 1 := by
  intro k hk
  have hnot : C ∉ U := mt (h.owns 2).mp hi.symm
  exact (hc A C ha k).resolve_right (fun e => hnot ((delta_class h.apex ha e).mp hk))

theorem Ray.full_class (h : Ray u v W A B C P Q U i σ) (hc : TwoCover u)
    {j : Fin 3} (hj : j ≠ 2) (hl : 1 < u.d (corner A B C i) (corner A B C j)) :
    Separates u U (corner A B C i) (corner A B C j) := by
  have he : u.d A (corner A B C j) ≤ 1 := by
    fin_cases j
    · change u.d A A ≤ 1
      rw [u.self]
      exact zero_le_one
    · exact h.critical.1.le
    exact False.elim (hj rfl)
  have hi : i = 2 := by
    by_contra hne
    have hp : u.d A (corner A B C i) ≤ 1 := by
      fin_cases i
      · change u.d A A ≤ 1
        rw [u.self]
        exact zero_le_one
      · exact h.critical.1.le
      exact False.elim (hne rfl)
    rw [u.symm A] at hp
    exact not_le_of_gt hl ((u.tri _ _ A).trans (max_le hp he))
  subst i
  change 1 < u.d C _ at hl
  have hh : 1 < u.d A C := by
    rw [u.symm A]
    exact (lt_max_iff.mp (hl.trans_le (u.tri _ _ A))).resolve_right
      (not_lt_of_ge he)
  have hs := h.toRayData.separates hc hh (h.critical.1.trans_lt hh)
  refine ⟨hs.1,fun k hk => (u.tri _ _ A).trans (max_le ?_ (hs.2 k hk))⟩
  rwa [u.symm]

end GP.Even
