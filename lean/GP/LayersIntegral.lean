import GP.Fees
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Agreement with the integrals in §1

These are equalities on the entire nonnegative half-line. Integrability
also follows, so the values never arise from an undefined integral.
-/
noncomputable section
namespace GP.Ultra
open Finset MeasureTheory

variable {L : Type} [Fintype L] (u : Ultra L)

theorem staircase_indicator (f : ℝ → ℝ)
    (hstep : ∀ ⦃h t⦄, t ∈ Set.Ico h (u.nextLevel h) → f t = f h)
    (htail : ∀ ⦃t⦄, u.topLevel ≤ t → f t = 0) :
    (Set.Ici (0 : ℝ)).indicator f =
      fun t => ∑ h ∈ u.levels, (Set.Ico h (u.nextLevel h)).indicator (fun _ => f h) t := by
  funext t
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
    by_cases ht' : t < u.topLevel
    · obtain ⟨h, ⟨hh, hi⟩, huniq⟩ := u.existsUnique_interval ht ht'
      rw [sum_eq_single_of_mem h hh]
      · rw [Set.indicator_of_mem hi,hstep hi]
      · intro a ha hne
        exact Set.indicator_of_not_mem (fun hx => hne (huniq a ⟨ha,hx⟩)) _
    · have hge := le_of_not_gt ht'
      rw [htail hge]
      symm
      apply sum_eq_zero
      intro h hh
      apply Set.indicator_of_not_mem
      intro hI
      exact not_le_of_gt hI.2 ((u.le_topLevel (u.nextLevel_mem hh)).trans hge)
  · rw [Set.indicator_of_not_mem (show t ∉ Set.Ici (0 : ℝ) from ht)]
    symm
    apply sum_eq_zero
    intro h hh
    apply Set.indicator_of_not_mem
    intro hI
    exact ht ((u.level_nonneg hh).trans hI.1)

theorem int_eq_integral (f : ℝ → ℝ)
    (hstep : ∀ ⦃h t⦄, t ∈ Set.Ico h (u.nextLevel h) → f t = f h)
    (htail : ∀ ⦃t⦄, u.topLevel ≤ t → f t = 0) :
    IntegrableOn f (Set.Ici (0 : ℝ)) ∧ u.int f = ∫ t in Set.Ici (0 : ℝ), f t := by
  let F (h : ℝ) := (Set.Ico h (u.nextLevel h)).indicator (fun _ => f h)
  have hi : ∀ h ∈ u.levels, Integrable (F h) := by
    intro h _
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const.mpr (.inr (by simp))
  have he : (Set.Ici (0 : ℝ)).indicator f = fun t => ∑ h ∈ u.levels, F h t :=
    u.staircase_indicator f hstep htail
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ici,he]
    exact integrable_finset_sum u.levels hi
  · rw [← integral_indicator measurableSet_Ici,he, integral_finset_sum u.levels hi]
    apply sum_congr rfl
    intro h _
    dsimp only [F]
    rw [integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico_of_le (u.le_nextLevel h)]
    rfl

variable [DecidableEq L]

theorem layer_integrable [Nonempty L] :
    IntegrableOn u.layer (Set.Ici (0 : ℝ)) :=
  (u.int_eq_integral u.layer (fun _ _ => u.layer_on_interval)
    (fun _ => u.layer_of_topLevel_le)).1

theorem H_eq_integral [Nonempty L] :
    u.H = ∫ t in Set.Ici (0 : ℝ), (((u.classes t).card : ℝ) - 1) :=
  (u.int_eq_integral u.layer (fun _ _ => u.layer_on_interval)
    (fun _ => u.layer_of_topLevel_le)).2

theorem charge_integrable (i : L) (B : Finset L) :
    IntegrableOn (u.charge i B) (Set.Ici (0 : ℝ)) :=
  (u.int_eq_integral (u.charge i B) (fun _ _ h => u.charge_on_interval h i B)
    (fun _ h => u.charge_of_topLevel_le h i B)).1

theorem p_eq_integral (i : L) (B : Finset L) :
    u.p i B = -(∫ t in Set.Ici (0 : ℝ),
      ∑ C ∈ (u.classes t).erase (u.cls t i), fee C B) :=
  congrArg Neg.neg (u.int_eq_integral (u.charge i B)
    (fun _ _ h => u.charge_on_interval h i B) (fun _ h => u.charge_of_topLevel_le h i B)).2

end GP.Ultra

