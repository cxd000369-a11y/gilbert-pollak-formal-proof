import GPEven.GradData

/-! # The three actual gradients of the interpolated ordinary potential (3.2) -/

noncomputable section
namespace GP.Even.Slope
open GP135

structure ChargeSlope (s h mA mB mC x y : ℝ) : Prop where
  base : mB-mA = s*x
  rise : mC-(mA+mB)/2 = alt s h*y

variable {s h a b k mA mB mC : ℝ}

private theorem Low.scaled (x : Low s h a b k) (d : PairData s h a b k) :
    2*s*x.costA + 2*alt s h*x.costP = b-x.c := by
  have hs := zero_lt_one.trans_le d.s1
  have hx := alt_pos hs d.sh
  rw [Low.costA,Low.costP,mul_div_cancel₀ _ (by positivity : 2*s ≠ 0),
    mul_div_cancel₀ _ (by positivity : 2*alt s h ≠ 0)]
  linarith only [min_add_max a x.c]

private theorem Low.scaled_base (x : Low s h a b k) (d : PairData s h a b k) (hx : x.c ≤ a) :
    2*s*x.costA = a-x.c := by
  have hs := zero_lt_one.trans_le d.s1
  rw [Low.costA,min_eq_right hx,mul_div_cancel₀ _ (by positivity : 2*s ≠ 0)]

namespace Cuts
variable (w : Cuts s h a b k) (d : PairData s h a b k)

theorem a_scale : 2*s*(w.group d).a+2*alt s h*(w.group d).P = b-w.A.c :=
  w.A.scaled d

theorem b_scale : 2*s*(w.group d).b+2*alt s h*(w.group d).P = b-w.B.c := by
  change 2*s*w.B.costA+2*alt s h*w.A.costP = _
  rw [w.p_eq]
  exact w.B.scaled d

theorem V_scale : 2*alt s h*(w.group d).V = b-w.C.c := by
  have hx := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  exact mul_div_cancel₀ _ (by positivity : 2*alt s h ≠ 0)

theorem u_scale : 2*alt s h*d.params.u = s := by
  rw [← d.params_H,mul_right_comm]
  exact d.params.axis_u

theorem β_scale : 2*alt s h*d.params.β = b := by
  have hx := alt_pos (zero_lt_one.trans_le d.s1) d.sh
  exact mul_div_cancel₀ _ (by positivity : 2*alt s h ≠ 0)

theorem α_scale : s*d.params.α = a := mul_div_cancel₀ _ (zero_lt_one.trans_le d.s1).ne'

theorem slopeA (ha : w.A.c ≤ a) (hb : w.B.c ≤ a)
    (hA : 2*(mA-mC) = w.A.c+w.C.c) (hB : 2*(mB-mC) = -w.B.c+w.C.c) :
    ChargeSlope s h mA mB mC (w.group d).xA (w.group d).yA := by
  have e : 2*s*(w.group d).a = a-w.A.c := w.A.scaled_base d ha
  have f : 2*s*(w.group d).b = a-w.B.c := w.B.scaled_base d hb
  have hu := congrArg (·*((w.group d).a-(w.group d).b)) (u_scale d)
  constructor
  · unfold Group.xA
    linarith only [hA,hB,e,f,α_scale d]
  · unfold Group.yA
    linear_combination - hA / 4 - hB / 4 - hu / 2 - e / 4 + f / 4 + β_scale d / 2 - w.V_scale d / 2


theorem slopeC (hA : 2*(mA-mC) = -w.A.c-w.C.c) (hB : 2*(mB-mC) = -w.B.c-w.C.c) :
    ChargeSlope s h mA mB mC (w.group d).xC (w.group d).yC := by
  have hu := congrArg (·*((w.group d).a+(w.group d).b)) (u_scale d)
  constructor
  · unfold Group.xC
    linarith only [hA,hB,w.a_scale d,w.b_scale d]
  · unfold Group.yC
    linear_combination - hA / 4 - hB / 4 + hu / 2 + w.a_scale d / 4 + w.b_scale d / 4 + w.V_scale d / 2 - β_scale d

theorem slopeN (hA : 2*(mA-mC) = -w.A.c+w.C.c) (hB : 2*(mB-mC) = -w.B.c+w.C.c) :
    ChargeSlope s h mA mB mC (w.group d).xC (w.group d).yN := by
  have hu := congrArg (·*((w.group d).a+(w.group d).b)) (u_scale d)
  constructor
  · unfold Group.xC
    linarith only [hA,hB,w.a_scale d,w.b_scale d]
  · unfold Group.yN
    linear_combination - hA / 4 - hB / 4 + hu / 2 + w.a_scale d / 4 + w.b_scale d / 4 - w.V_scale d / 2

end Cuts
end GP.Even.Slope


namespace GP.Even.Geom
open Slope

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L}
  {U : Finset L} {A B C : L} (g : Geom u v) (f : Face u A B C)

def costs (U : Finset L) := (g.cuts U f).group (g.pairData f)

private theorem charge (U : Finset L) :
    2*(v.p A U-v.p C U) = (2*bit U A-1)*(g.cuts U f).A.c-(2*bit U C-1)*(g.cuts U f).C.c ∧
    2*(v.p B U-v.p C U) = (2*bit U B-1)*(g.cuts U f).B.c-(2*bit U C-1)*(g.cuts U f).C.c :=
  ⟨p_delta v U A C (v.d_mem_levels A C) le_rfl,
    p_delta v U B C (v.d_mem_levels A C) (f.priced g).legs.ge⟩

theorem priceA (ha : A ∈ U) (hb : B ∉ U) (hc : C ∉ U) :
    ChargeSlope (u.d A B) (u.d A C) (v.p A U) (v.p B U) (v.p C U)
      (g.costs f U).xA (g.costs f U).yA := by
  obtain ⟨e,i⟩ := g.charge f U
  simp only [bit,if_pos ha,if_neg hb,if_neg hc] at e i
  apply (g.cuts U f).slopeA (g.pairData f)
  · exact delta_le_d v (show bit U A ≠ bit U B by simp [bit,ha,hb]) _
  · exact (delta_le_d v (show bit U B ≠ bit U A by simp [bit,ha,hb]) _).trans_eq (v.symm B A)
  · linarith only [e]
  · linarith only [i]


theorem priceC (ha : A ∉ U) (hb : B ∉ U) (hc : C ∈ U) :
    ChargeSlope (u.d A B) (u.d A C) (v.p A U) (v.p B U) (v.p C U)
      (g.costs f U).xC (g.costs f U).yC := by
  obtain ⟨e,i⟩ := g.charge f U
  simp only [bit,if_neg ha,if_neg hb,if_pos hc] at e i
  apply (g.cuts U f).slopeC (g.pairData f) <;> linarith only [e,i]

theorem priceN (ha : A ∉ U) (hb : B ∉ U) (hc : C ∉ U) :
    ChargeSlope (u.d A B) (u.d A C) (v.p A U) (v.p B U) (v.p C U)
      (g.costs f U).xC (g.costs f U).yN := by
  obtain ⟨e,i⟩ := g.charge f U
  simp only [bit,if_neg ha,if_neg hb,if_neg hc] at e i
  apply (g.cuts U f).slopeN (g.pairData f) <;> linarith only [e,i]

end GP.Even.Geom
