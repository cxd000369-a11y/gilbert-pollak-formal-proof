import GPEven.Charge
import GPEven.Library

/-! The independent optimization statement for all finite positive ultrametrics. -/

noncomputable section
namespace GP.Even

def ofPositive {I : Type} (d : I → I → ℝ) (hd : GP199.PositiveUltra d) : Ultra I where
  d := d
  self := hd.1
  symm := hd.2.1
  pos := hd.2.2.1 _ _
  tri := hd.2.2.2

theorem optimization : GP199.Optimization := by
  intro I _ _ d hd hn
  let u := ofPositive d hd
  change IsCompact {τ | GP199.admissible u.d τ} ∧
    ∃! τ, GP199.admissible u.d τ ∧ GP199.cost u.d τ = GP199.Bstar u.d
  simp only [library_admissible, library_cost, library_Bstar u (by omega)]
  exact ⟨u.feasible_compact hn, u.Bstar_achieved hn⟩

end GP.Even
