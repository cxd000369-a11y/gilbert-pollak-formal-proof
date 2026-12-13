import GPEven.Contest

/-! The closed comparison region for fixed support at zero defect. -/

noncomputable section
namespace GP.Even
open GP135

variable {L : Type}

def zone (u v : Ultra L) (s : Finset L) (x : L → Plane) : Set Plane :=
  {p | ∀ a b c, Drawn u s x a b c → Critical u v a b c →
    p ∉ interior (triangle (x a) (x b) (x c))}

theorem zone_closed (u v : Ultra L) (s : Finset L) (x : L → Plane) :
    IsClosed (zone u v s x) := by
  unfold zone
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isOpen_interior.isClosed_compl

end GP.Even
