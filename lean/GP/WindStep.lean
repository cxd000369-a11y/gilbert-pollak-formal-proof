import GP.WindPlane

noncomputable section
namespace GP.Wind
open GP135 Finset Filter Topology

variable {c : ℝ} {a b z : Plane}

def cut (c : ℝ) (a z : Plane) : ℝ := if X c a ≤ X c z then 1 else 0

def above (c : ℝ) (a b z : Plane) : ℝ := if 0 < height c a b z then 1 else 0

def crosses (c : ℝ) (a b z : Plane) : ℝ :=
  above c a b z * (cut c a z - cut c b z)

def correct (c : ℝ) (p a z : Plane) : ℝ :=
  (if Y a < Y p then 1 else 0) * cut c a z

def adjusted (c : ℝ) (p a b z : Plane) : ℝ :=
  crosses c a b z - correct c p a z + correct c p b z

def Joins (a b z : Plane) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t = z

theorem cut_const (h : X c z ≠ X c a) :
    ∀ᶠ w in 𝓝 z, cut c a w = cut c a z := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [(X c).continuous.continuousAt.eventually_lt continuousAt_const h] with w hw
    simp [cut, not_le.mpr h, not_le.mpr hw]
  · filter_upwards [continuousAt_const.eventually_lt (X c).continuous.continuousAt h] with w hw
    simp [cut,h.le,hw.le]

theorem above_const (h : height c a b z ≠ 0) :
    ∀ᶠ w in 𝓝 z, above c a b w = above c a b z := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [(height_cont c a b).continuousAt.eventually_lt continuousAt_const h] with w hw
    simp [above, not_lt.mpr h.le, not_lt.mpr hw.le]
  · filter_upwards [continuousAt_const.eventually_lt
      (height_cont c a b).continuousAt h] with w hw
    simp [above,h,hw]

theorem corrected_term_const (r : ℝ)
    (h : X c z = X c a → r = if Y a < Y z then 1 else 0) :
    ∀ᶠ w in 𝓝 z, r * cut c a w - correct c z a w =
      r * cut c a z - correct c z a z := by
  by_cases hx : X c z = X c a
  · exact Eventually.of_forall fun w => by simp only [correct, h hx, sub_self]
  filter_upwards [cut_const hx] with w hw
  simp only [correct, hw]

theorem adjusted_const (hab : X c a ≠ X c b) (h : ¬ Joins a b z) :
    ∀ᶠ w in 𝓝 z, adjusted c z a b w = adjusted c z a b z := by
  by_cases hh : height c a b z = 0
  · have hp : par c a b z ∉ Set.Icc (0 : ℝ) 1 :=
      fun hp => h ⟨_,hp,line_of_height hab hh⟩
    have hn : X c z ≠ X c a ∧ X c z ≠ X c b ∧ cut c a z = cut c b z := by
      rcases par_exterior_x hab hp with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨ha.ne,hb.ne,by simp [cut,not_le.mpr ha,not_le.mpr hb]⟩
      · exact ⟨ha.ne',hb.ne',by simp [cut,ha.le,hb.le]⟩
    filter_upwards [cut_const hn.1,cut_const hn.2.1] with w ha hb
    simp only [adjusted,crosses,correct,ha,hb,hn.2.2,sub_self,mul_zero]
  have ha : X c z = X c a → above c a b z = if Y a < Y z then 1 else 0 := by
    intro h
    simp only [above,height,par_endpoint_a h,zero_mul,sub_zero,sub_pos]
  have hb : X c z = X c b → above c a b z = if Y b < Y z then 1 else 0 := by
    intro h
    simp only [above,height,par_endpoint_b hab h,one_mul,sub_sub_sub_cancel_right,sub_pos]
  filter_upwards [above_const hh, corrected_term_const _ ha,
    corrected_term_const _ hb] with w hw h₁ h₂
  simp only [adjusted,crosses,hw]
  linarith only [h₁,h₂]

theorem step_ne (hab : X c a ≠ X c b) (hp : par c a b z ∈ Set.Ioo (0 : ℝ) 1) :
    cut c a z - cut c b z ≠ 0 := by
  rcases par_interior_x hab hp with ⟨ha,hb⟩|⟨hb,ha⟩
  · simp [cut,ha.le,not_le.mpr hb]
  · simp [cut,hb.le,not_le.mpr ha]

theorem crosses_ne (hab : X c a ≠ X c b) (hp : par c a b z ∈ Set.Ioo (0 : ℝ) 1)
    {u v : Plane} (hu : X c u = X c z)
    (hup : 0 < height c a b u) (hdown : height c a b v < 0) :
    crosses c a b u ≠ crosses c a b v := by
  simp only [crosses,above,if_pos hup,if_neg (not_lt.mpr hdown.le),one_mul,zero_mul]
  simpa only [cut,hu] using step_ne hab hp

theorem adjusted_jump (hab : X c a ≠ X c b) (hp : par c a b z ∈ Set.Ioo (0 : ℝ) 1)
    {u v : Plane} (hu : X c u = X c z) (hv : X c v = X c z)
    (hup : 0 < height c a b u) (hdown : height c a b v < 0) :
    adjusted c z a b u ≠ adjusted c z a b v := by
  intro he
  apply crosses_ne hab hp hu hup hdown
  simp only [adjusted,correct,cut,hu,hv] at he
  linarith only [he]

end GP.Wind
