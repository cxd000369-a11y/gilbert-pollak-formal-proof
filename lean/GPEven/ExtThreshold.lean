import GPEven.ExtMake
import GPEven.TableGrowth

/-!
# The first height at which all three groups meet a direction class

All changes of cap and price below use one fixed partition.  In particular
the maximum, not the minimum, of the three first splits is used.
-/

noncomputable section
namespace GP.Even
open Finset

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {i j : L} {X Y Z : Finset L} {r h : ℝ}

def tripleCut (u : Ultra L) (X Y Z : Finset L) (i : L) (h : ℝ) : ℝ :=
  max (delta u X i h) (max (delta u Y i h) (delta u Z i h))

theorem tripleCut_le (u : Ultra L) (X Y Z : Finset L) (i : L) (h : ℝ) :
    tripleCut u X Y Z i h ≤ h := max_le (delta_le ..) (max_le (delta_le ..) (delta_le ..))

theorem Geom.tripleCut_one (g : Geom u v) (X Y Z : Finset L) (i : L) (hh : 1 ≤ h) :
    1 ≤ tripleCut u X Y Z i h := (g.delta_one X i hh).trans (le_max_left _ _)

theorem tripleCut_min (u : Ultra L) (X Y Z : Finset L) (i : L) (hr : r ≤ h) :
    min (tripleCut u X Y Z i h) r = tripleCut u X Y Z i r := by
  unfold tripleCut
  rw [min_max_distrib_right,min_max_distrib_right,delta_min u X i hr,
    delta_min u Y i hr,delta_min u Z i hr]

theorem delta_level (u : Ultra L) (X : Finset L) (i j : L) :
    delta u X i (u.d i j) ∈ u.levels := by
  rcases delta_eq_or u X i (u.d i j) with he|⟨r,_,he⟩
  · rw [he]
    exact u.d_mem_levels i j
  · rw [he]
    exact u.d_mem_levels i r

theorem tripleCut_level (u : Ultra L) (X Y Z : Finset L) (i j : L) :
    tripleCut u X Y Z i (u.d i j) ∈ u.levels := by
  have hm {s t : ℝ} (hs : s ∈ u.levels) (ht : t ∈ u.levels) : max s t ∈ u.levels := by
    rcases le_total s t with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact hm (delta_level u X i j) (hm (delta_level u Y i j) (delta_level u Z i j))

theorem Geom.tripleCut_pair (g : Geom u v) (X Y Z : Finset L) (i j : L) :
    ∃ k, tripleCut u X Y Z i (u.d i j) = u.d i k ∧
      tripleCut v X Y Z i (v.d i j) = v.d i k := by
  have hm {x y a b : ℝ} (h₁ : ∃ k, x = u.d i k ∧ a = v.d i k)
      (h₂ : ∃ k, y = u.d i k ∧ b = v.d i k) :
      ∃ k, max x y = u.d i k ∧ max a b = v.d i k := by
    obtain ⟨k,rfl,rfl⟩ := h₁
    obtain ⟨l,rfl,rfl⟩ := h₂
    rcases le_total (u.d i k) (u.d i l) with h|h
    · exact ⟨l,max_eq_right h,max_eq_right ((g.order i k l).mpr h)⟩
    · exact ⟨k,max_eq_left h,max_eq_left ((g.order i l k).mpr h)⟩
  exact hm (g.delta_pair X i j) (hm (g.delta_pair Y i j) (g.delta_pair Z i j))

theorem Geom.D_pay3 (g : Geom u v) (X Y Z : Finset L) (hij : i ≠ j) :
    D (tripleCut u X Y Z i (u.d i j)) (u.d i j) (v.d i j) - 1 ≤
      ell v * (v.d i j - tripleCut v X Y Z i (v.d i j)) / 2 := by
  obtain ⟨k,hu,hv⟩ := g.tripleCut_pair X Y Z i j
  have hk := g.tripleCut_one X Y Z i (g.gap hij)
  have hl := tripleCut_le u X Y Z i (u.d i j)
  rw [hu] at hk hl ⊢
  rw [hv]
  apply g.D_pay _ hl
  intro he
  rw [← he,u.self] at hk
  norm_num at hk

theorem Geom.splitBlock_loss (g : Geom u v) (X Y Z : Finset L) (i : L)
    (hh : 1 ≤ h) (J : ℝ → ℝ) (hm : AntitoneOn J (Set.Icc (1:ℝ) h)) :
    (splitBlock u i h J).loss X Y Z = J (tripleCut u X Y Z i h) := by
  have he (U : Finset L) := g.delta_mem U i hh
  have hmax {s t : ℝ} (hs : s ∈ Set.Icc (1:ℝ) h) (ht : t ∈ Set.Icc (1:ℝ) h) :
      min (J s) (J t) = J (max s t) := by
    rcases le_total s t with hl|hl
    · rw [max_eq_right hl,min_eq_right (hm hs ht hl)]
    · rw [max_eq_left hl,min_eq_left (hm ht hs hl)]
  simp only [Block.loss,splitBlock,tripleCut]
  rw [hmax (he Y) (he Z)]
  exact hmax (he X) ⟨(he Y).1.trans (le_max_left _ _),max_le (he Y).2 (he Z).2⟩

theorem cls_meets (u : Ultra L) (X : Finset L) (i : L) (hr : 0 ≤ r) (hrh : r < h)
    (hd : delta u X i h ≤ r) : ¬ Disjoint (u.cls r i) X := by
  by_cases hx : i ∈ X
  · exact not_disjoint_iff.mpr ⟨i,u.self_mem_cls hr i,hx⟩
  rcases delta_eq_or u X i h with he|⟨k,hk,he⟩
  · exact False.elim (not_le.mpr hrh (he ▸ hd))
  have hy : k ∈ X := by
    by_cases hu : k ∈ X
    · exact hu
    · exact False.elim (hk (by simp [bit,hx,hu]))
  exact not_disjoint_iff.mpr ⟨k,u.mem_cls.mpr (he ▸ hd),hy⟩

end GP.Even
