import GPEven.Tier
import GPEven.TableGeom

/-! Assemble the local slope and interpolation hypotheses from (1.2). -/

noncomputable section
namespace GP.Ultra.Feasible
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
  {τ : Finset L → ℝ} (h : u.Feasible τ)

theorem geom (hn : 4 ≤ Fintype.card L) (he : 1 ≤ u.rho) : GP.Even.Geom u h.priced where
  gap := fun ne => he.trans (u.rho_le ne)
  order := h.priced_le_iff
  lower := h.priced_lower
  pair := h.priced_pair
  equi := h.priced_equilateral
  triple := by
    intro i j k ha hb hc
    have hn' : (4:ℝ) ≤ Fintype.card L := by exact_mod_cast hn
    refine le_trans ?_ (h.priced_triple ha hb hc he)
    exact mul_le_mul_of_nonneg_left (by linarith only [hn']) q_pos.le

end GP.Ultra.Feasible
