import GPEven.EdgeStrictDef

/-! Lemma 20. Strict secant bounds on affine pieces give a common
Lipschitz constant strictly below one, including zero-length pieces. -/
noncomputable section
namespace GP.Even.Uniform
open Finset

def Piece (f : ℝ → ℝ) (D l h : ℝ) : Prop :=
  ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧
    ∀ x y, l ≤ x → x ≤ y → y ≤ h → |f x - f y| ≤ σ * D * (y-x)

variable {f : ℝ → ℝ} {D l m h : ℝ}

theorem affine (hD : 0 < D) (a b : ℝ) (hf : ∀ t ∈ Set.Icc l h, f t = a*t+b)
    (hs : l < h → |f l - f h| < |l-h| * D) : Piece f D l h := by
  by_cases hl : l < h
  · have he (x y : ℝ) (hx : x ∈ Set.Icc l h) (hy : y ∈ Set.Icc l h) :
        |f x - f y| = |a| * |x-y| := by
      rw [hf x hx,hf y hy,add_sub_add_right_eq_sub,← mul_sub,abs_mul]
    have ha := hs hl
    rw [he l h ⟨le_rfl,hl.le⟩ ⟨hl.le,le_rfl⟩,mul_comm _ D] at ha
    have hh := (mul_lt_mul_iff_of_pos_right (abs_pos.mpr (sub_ne_zero.mpr hl.ne))).mp ha
    refine ⟨|a| / D,div_nonneg (abs_nonneg _) hD.le,(div_lt_one hD).mpr hh,?_⟩
    intro x y hx hxy hy
    rw [div_mul_cancel₀ _ hD.ne',he x y ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
  refine ⟨0,le_rfl,zero_lt_one,?_⟩
  intro x y hx hxy hy
  have he := le_antisymm hxy (hy.trans ((le_of_not_gt hl).trans hx))
  simp [he]

theorem Piece.join (hl : Piece f D l m) (hh : Piece f D m h) (hD : 0 ≤ D) : Piece f D l h := by
  obtain ⟨a,ha,ha',h1⟩ := hl
  obtain ⟨b,hb,hb',h2⟩ := hh
  let σ := max a b
  have h₁ (x y : ℝ) (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ m) :
      |f x - f y| ≤ σ * D * (y-x) :=
    (h1 x y hx hxy hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hD) (sub_nonneg.mpr hxy))
  have h₂ (x y : ℝ) (hx : m ≤ x) (hxy : x ≤ y) (hy : y ≤ h) :
      |f x - f y| ≤ σ * D * (y-x) :=
    (h2 x y hx hxy hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hD) (sub_nonneg.mpr hxy))
  refine ⟨σ,ha.trans (le_max_left _ _),max_lt ha' hb',?_⟩
  intro x y hx hxy hy
  rcases le_total m x with he|he
  · exact h₂ x y he hxy hy
  rcases le_total y m with he'|he'
  · exact h₁ x y hx hxy he'
  apply (abs_sub_le (f x) (f m) (f y)).trans
  rw [show σ * D * (y-x) = σ * D * (m-x) + σ * D * (y-m) by ring]
  exact add_le_add (h₁ x m hx he le_rfl) (h₂ m y le_rfl he' hy)

theorem Piece.bound (hp : Piece f D l h) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ x ∈ Set.Icc l h, ∀ y ∈ Set.Icc l h,
      |f x - f y| ≤ σ * |x-y| * D := by
  obtain ⟨σ,hn,hs,hσ⟩ := hp
  refine ⟨σ,hn,hs,?_⟩
  intro x hx y hy
  rcases le_total x y with h|h
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h),mul_right_comm]
    exact hσ x y hx.1 h hy.2
  rw [abs_sub_comm (f x),abs_of_nonneg (sub_nonneg.mpr h),mul_right_comm]
  exact hσ y x hy.1 h hx.2

/-- Include zero for the empty index type. -/
theorem finite {I : Type} [Finite I] (P : I → ℝ → Prop)
    (mono : ∀ i a b, a ≤ b → P i a → P i b)
    (hex : ∀ i, ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ P i a) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ i, P i σ := by
  classical
  letI := Fintype.ofFinite I
  choose g hg using hex
  let A := insert 0 (univ.image g)
  have h0 : (0:ℝ) ∈ A := mem_insert_self _ _
  have ha : A.Nonempty := ⟨0,h0⟩
  refine ⟨A.max' ha,le_max' _ _ h0,?_,?_⟩
  · rcases mem_insert.mp (max'_mem A ha) with hz|hm
    · exact hz.trans_lt zero_lt_one
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    exact he.symm.trans_lt (hg i).2.1
  intro i
  exact mono i (g i) _ (le_max' A _
    (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))) (hg i).2.2

end GP.Even.Uniform
