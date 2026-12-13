import GPEven.RigidMetric
import GPEven.TableParams
import GPEven.Tier

/-! # Critical turns and barycentric displacements (5.1)

The total price strictly exceeds the price of either leg, even for very tall
triangles. This gives the sharp sign condition on both base coordinates for
a turn towards the apex. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {A B C : L}

private theorem fee_lt_total (hab : A ≠ B) (h : v.d A B < v.d A C) :
    v.d A C < v.H := by
  letI : Nonempty L := ⟨A⟩
  let a := v.joinNode A B
  let c := v.joinNode A C
  have hac : A ≠ C := fun e => by
    have he := (v.pos hab).trans h
    rw [e,v.self] at he
    exact lt_irrefl _ he
  have ha : a ∈ v.nodes := v.joinNode_mem hab
  have hc : c ∈ v.nodes := v.joinNode_mem hac
  have he : a ≠ c := (v.joinNode_ssubset_joinNode h).ne
  let w := fun D => ((v.children D).card : ℝ) - 1
  have hs : ({a,c} : Finset (Finset L)) ⊆ v.nodes := by
    intro d hd
    rcases mem_insert.mp hd with rfl|hh
    · exact ha
    rw [mem_singleton.mp hh]
    exact hc
  have hl : ∑ d ∈ ({a,c} : Finset (Finset L)), w d * v.height d ≤ v.H := by
    rw [v.H_eq_cost,Ultra.cost]
    exact sum_le_sum_of_subset_of_nonneg hs
      (fun d hd _ => mul_nonneg (v.weight_pos hd).le (v.height_nonneg d))
  rw [sum_insert (by simpa using he),sum_singleton] at hl
  have hpa : 0 < w a * v.height a := by
    rw [show v.height a = _ from v.height_joinNode A B]
    exact mul_pos (v.weight_pos ha) (v.pos hab)
  have hpc : v.d A C ≤ w c * v.height c := by
    rw [show v.height c = _ from v.height_joinNode A C]
    exact le_mul_of_one_le_left (v.nonneg _ _) (v.weight_ge_one hc)
  exact (hpc.trans_lt (lt_add_of_pos_left _ hpa)).trans_le hl

structure TurnBounds (E H : ℝ) : Prop where
  base : q ≤ H
  tall : 4*H < E

theorem Geom.turnBounds (g : Geom u v) (f : Face u A B C) (hc : Critical u v A B C) :
    TurnBounds (ell v) (alt (u.d A B) (u.d A C)) := by
  have h : v.d A C < v.H := by
    rcases f.short.eq_or_lt with he|he
    · rw [← (g.eq_iff _ _ _).mpr he,g.equi f.ne he (he.trans f.legs)]
      refine lt_of_lt_of_le ?_ (g.triple f.ne f.short f.legs)
      exact mul_lt_mul_of_pos_left (by linarith only [g.gap f.neAC]) q_pos
    exact fee_lt_total f.ne ((g.lt_iff _ _ _).mpr he)
  rw [← hc.2]
  exact ⟨(le_mul_of_one_le_right q_pos.le (g.gap f.neAC)).trans (g.lower _ _),
    mul_lt_mul_of_pos_left h (by norm_num)⟩

variable {E H ex ey σ x y z X Y Z w p r gx gy : ℝ}

theorem TurnBounds.el (h : TurnBounds E H) : 4*q < E :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.base (by norm_num)) h.tall

theorem TurnBounds.ep (h : TurnBounds E H) : 0 < E :=
  (mul_pos (by norm_num) q_pos).trans h.el

theorem TurnBounds.hp (h : TurnBounds E H) : 0 < H := q_pos.trans_le h.base

def turnD (H : ℝ) : ℝ := 2*q*H-1/2

theorem TurnBounds.dp (h : TurnBounds E H) : 1 ≤ turnD H := by
  have hh := mul_le_mul_of_nonneg_left h.base q_pos.le
  unfold turnD
  linarith only [hh,q_sq]

/-- The step parameter w is the length divided by sqrt(E²+4) for a
forward traversal. In the reverse direction its sign changes. -/
structure SpinStep (E H ex ey σ x y z X Y Z w : ℝ) : Prop where
  turn : σ = 1 ∨ σ = -1
  sum : X + Y + Z = x + y + z
  horizontal : ((Y-X)-(y-x))/2 = w*(E*ex-2*σ*ey)
  vertical : H*(Z-z) = w*(E*ey+2*σ*ex)


theorem SpinStep.reverse (h : SpinStep E H ex ey σ x y z X Y Z w) :
    SpinStep E H ex ey σ X Y Z x y z (-w) := by
  refine ⟨h.turn,h.sum.symm,?_,?_⟩
  · rw [neg_mul,← h.horizontal]
    ring
  rw [neg_mul,← h.vertical]
  ring

theorem Turn.step {s h t : ℝ} (a : Turn E p ex ey r gx gy σ)
    (hs : s = 1) (h0 : Bary x y z) (h1 : Bary X Y Z)
    (hx : faceDX s x y X Y = t*gx) (hy : faceDY s h z Z = t*gy) :
    SpinStep E (alt s h) ex ey σ x y z X Y Z (t / Real.sqrt (E^2+4)) := by
  have hp : (Real.sqrt (E^2+4)) ≠ 0 := by positivity
  refine ⟨a.1,h1.add.trans h0.add.symm,?_,?_⟩
  · rw [← a.2.1,← mul_assoc,div_mul_cancel₀ _ hp,← hx,faceDX]
    rw [hs,one_mul]
  rw [← a.2.2.1,← mul_assoc,div_mul_cancel₀ _ hp,← hy]
  rfl

theorem SpinStep.mirror (h : SpinStep E H ex ey σ x y z X Y Z w) :
    SpinStep E H (-ex) ey (-σ) y x z Y X Z w := by
  refine ⟨by rcases h.turn with h|h <;> simp [h],?_,?_,?_⟩
  · linarith only [h.sum]
  · rw [show E * -ex - 2 * -σ * ey = -(E*ex-2*σ*ey) by ring,mul_neg,← h.horizontal]
    ring
  rw [h.vertical]
  ring


theorem SpinStep.dY (h : SpinStep E H ex ey σ x y z X Y Z w) :
    H*(Y-y) = w*(H*(E*ex-2*σ*ey)-(E*ey+2*σ*ex)/2) := by
  linear_combination H*h.horizontal + (H/2)*h.sum - h.vertical/2

theorem SpinStep.toA (h : SpinStep E H (-q) (-1/2) σ x y z X Y Z w)
    (m : TurnBounds E H) (hw : 0 < w) :
    x < X ∧ Y < y ∧ Z < z ∧ Y - turnD H*Z - (y - turnD H*z) = 4*w*σ := by
  have hv : E*(-1/2)+2*σ*(-q) < 0 := by
    rcases h.turn with rfl|rfl <;> linarith only [m.el,q_pos]
  have hh : E*(-q)-2*σ*(-1/2) < 0 := by
    have hq := mul_lt_mul_of_pos_right m.el q_pos
    rcases h.turn with rfl|rfl <;> linarith only [hq,q_sq]
  have he : H*(E*(-q)-2*σ*(-1/2))-(E*(-1/2)+2*σ*(-q))/2 < 0 := by
    have h₀ := mul_le_mul_of_nonpos_right m.base hh.le
    have hq := congrArg (fun t : ℝ => E*t) q_sq
    dsimp at hq
    rcases h.turn with rfl|rfl <;> linarith only [h₀,hq,m.el,q_pos]
  have hy : Y < y := by
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ m.hp.le
    rw [h.dY]
    exact mul_neg_of_pos_of_neg hw he
  have hz : Z < z := by
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ m.hp.le
    rw [h.vertical]
    exact mul_neg_of_pos_of_neg hw hv
  refine ⟨by linarith only [hy,hz,h.sum],hy,hz,?_⟩
  unfold turnD
  linear_combination h.horizontal + h.sum/2 - 2*q*h.vertical + 4*w*σ*q_sq

theorem SpinStep.toB (h : SpinStep E H q (-1/2) σ x y z X Y Z w)
    (m : TurnBounds E H) (hw : 0 < w) :
    X < x ∧ y < Y ∧ Z < z ∧ turnD H*Z - X - (turnD H*z - x) = 4*w*σ := by
  obtain ⟨a,b,c,d⟩ := h.mirror.toA m hw
  exact ⟨b,a,c,by linarith only [d]⟩

theorem SpinStep.toC (h : SpinStep E H 0 1 σ x y z X Y Z w)
    (m : TurnBounds E H) (hw : 0 < w) :
    X < x ∧ Y < y ∧ z < Z ∧ X - Y - (x-y) = 4*w*σ := by
  have hx : X < x := by
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ m.hp.le
    rw [h.mirror.dY]
    apply mul_neg_of_pos_of_neg hw
    rcases h.turn with rfl|rfl <;> linarith only [m.tall,m.hp]
  have hy : Y < y := by
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ m.hp.le
    rw [h.dY]
    apply mul_neg_of_pos_of_neg hw
    rcases h.turn with rfl|rfl <;> linarith only [m.tall,m.hp]
  exact ⟨hx,hy,by linarith only [hx,hy,h.sum],by linarith only [h.horizontal]⟩

end GP.Even
