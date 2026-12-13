import GPEven.Ext
import GPEven.GradDef

/-! # Continuity of the common interpolation along every affine segment -/

noncomputable section
namespace GP.Even

private structure ContCol (f : ℝ → Col) : Prop where
  F : Continuous (fun t => (f t).F)
  G : Continuous (fun t => (f t).G)
  pos : Continuous (fun t => (f t).pos)
  neg : Continuous (fun t => (f t).neg)

private structure ContSplit (f : ℝ → Split) : Prop where
  pos : Continuous (fun t => (f t).pos)
  neg : Continuous (fun t => (f t).neg)

private theorem cont_val {f : ℝ → Col} {j : ℝ → Split} (hf : ContCol f)
    (hj : ContSplit j) (p : ℝ) : Continuous (fun t => (f t).value (j t) p) := by
  by_cases h : p = 0
  · simp only [Col.value,if_pos h]
    exact hf.F
  · simp only [Col.value,if_neg h]
    exact hf.G.add (hj.pos.sub hj.neg)

private theorem cont_M {f : ℝ → Col} {j : ℝ → Split} (hf : ContCol f)
    (hj : ContSplit j) : Continuous (fun t => (f t).M (j t)) :=
  ((((hf.F.sub hf.G).add hf.neg).sub (hj.pos.add hj.neg))).max
    (((hf.G.sub hf.F).add hf.pos).sub (hj.pos.add hj.neg))

section
variable {L : Type} [DecidableEq L]
private theorem cont_tab {a b c : ℝ → Col} {i j k : ℝ → Split}
    (ha : ContCol a) (hb : ContCol b) (hc : ContCol c)
    (hi : ContSplit i) (hj : ContSplit j) (hk : ContSplit k)
    (A B C : L) (U : Finset L) (p : ℝ) :
    Continuous (fun t => tabulate A B C U (a t) (b t) (c t) (i t) (j t) (k t) p) := by
  have hm : Continuous (fun t => noAngle (a t) (b t) (c t) (i t) (j t) (k t) p) := by
    by_cases h : p = 0
    · simp only [noAngle,if_pos h]
      exact continuous_const
    · simp only [noAngle,if_neg h]
      exact continuous_const.max ((cont_M ha hi).max ((cont_M hb hj).max (cont_M hc hk)))
  have hA := cont_val ha hi p
  have hB := cont_val hb hj p
  have hC := cont_val hc hk p
  by_cases h₁ : A ∈ U <;> by_cases h₂ : B ∈ U <;> by_cases h₃ : C ∈ U <;>
    simp only [tabulate,byCorners,h₁,h₂,h₃,if_true,if_false] <;>
    first | assumption | apply Continuous.sub continuous_const; assumption
end

section
variable {x y z : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
variable (s h a b i j k : ℝ)
include hx hy hz

private theorem cont_colA : ContCol (fun t => colA s h a b (x t) (y t) (z t)) := by
  constructor <;> simp only [colA,FA,GA,JA,JC] <;> fun_prop

private theorem cont_colC : ContCol (fun t => colC s h a b (x t) (y t) (z t)) := by
  constructor <;> simp only [colC,FC,GC,JA,JC,JP] <;> fun_prop

private theorem cont_splitA : ContSplit (fun t => splitA s h a b i j k (x t) (y t) (z t)) := by
  constructor <;> simp only [splitA,JA,JC] <;> fun_prop

private theorem cont_splitC : ContSplit (fun t => splitC s h a b i j k (x t) (y t) (z t)) := by
  constructor <;> simp only [splitC,JA,JC,JP] <;> fun_prop
end

variable {L : Type} [Fintype L] [DecidableEq L]
variable (u v : Ultra L) (W : Finset L) (A B C : L)
variable {x y z : ℝ → ℝ}

theorem continuous_faceK (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (U : Finset L) :
    Continuous (fun t => faceK u v W A B C (x t) (y t) (z t) U) := by
  let s := u.d A B
  let h := u.d A C
  let a := v.d A B
  let b := v.d A C
  let i := delta u U A h
  let j := delta u U B h
  let k := delta u U C h
  exact cont_tab (cont_colA hx hy hz s h a b) (cont_colA hy hx hz s h a b)
    (cont_colC hx hy hz s h a b) (cont_splitA hx hy hz s h a b i j k)
    (cont_splitA hy hx hz s h a b j i k) (cont_splitC hx hy hz s h a b i j k)
    A B C U (chi W U)

theorem continuous_faceF (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (U : Finset L) :
    Continuous (fun t => faceF u v W A B C (x t) (y t) (z t) U) := by
  have h : Continuous (fun t => faceP v A B C (x t) (y t) (z t) U) := by
    unfold faceP
    fun_prop
  exact ((continuous_const.mul h).sub (continuous_faceK u v W A B C hx hy hz U)).div_const _

theorem continuous_mixR (r t : ℝ) : Continuous (mixR r t) := by
  unfold mixR
  fun_prop

end GP.Even
