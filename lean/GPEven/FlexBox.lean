import GPEven.FlexAxes
import GPEven.FlexCycle

/-!
# Two directions at a triangle or a parallelogram

Each coordinate projection has two levels on the support. This observation
will treat the possible single rod with the same argument for both figures.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset

variable {L : Type} {u : Ultra L} {r : Trial L} {a b c d : L}

namespace Flex

def Binary (r : Trial L) (p : Plane →ₗ[ℝ] ℝ) : Prop :=
  ∃ a ∈ r.s, ∃ b ∈ r.s, p (r.x b) = p (r.x a) + 1 ∧
    ∀ i ∈ r.s, p (r.x i) = p (r.x a) ∨ p (r.x i) = p (r.x b)

structure Box (u : Ultra L) (r : Trial L) (f : Axes) : Prop where
  p : Binary r f.p
  q : Binary r f.q
  tight : ∀ i ∈ r.s, ∀ k ∈ r.s, dist (r.x i) (r.x k) = u.d i k →
    f.p (r.x i-r.x k) * f.q (r.x i-r.x k) = 0

variable (u r) (f : Axes)

def Along (i k : L) : Prop := dist (r.x i) (r.x k) = u.d i k →
    f.p (r.x i-r.x k) * f.q (r.x i-r.x k) = 0

theorem Along.refl (i : L) : Along u r f i i := by
  intro _
  simp

theorem Along.symm (i k : L) (h : Along u r f i k) : Along u r f k i := by
  intro he
  rw [dist_comm,u.symm] at he
  rw [←neg_sub,map_neg,map_neg,neg_mul_neg]
  exact h he

theorem Along.U {i k : L} (h : r.x k - r.x i = f.U) : Along u r f i k := by
  intro _
  rw [←neg_sub,h,map_neg,map_neg,Axes.q_U,neg_zero,mul_zero]

theorem Along.V {i k : L} (h : r.x k - r.x i = f.V) : Along u r f i k := by
  intro _
  rw [←neg_sub,h,map_neg,Axes.p_V,neg_zero,zero_mul]

theorem Along.loose {i k : L} (h : u.d i k < dist (r.x i) (r.x k)) :
    Along u r f i k := fun e => (h.ne' e).elim

end Flex
open Flex
variable [DecidableEq L]

theorem FlexTri.box (h : FlexTri u r a b c) : ∃ f, Box u r f := by
  let f : Axes := ⟨r.x a-r.x b,r.x c-r.x b,h.corner⟩
  have ha : a ∈ r.s := by simp [h.support]
  have hb : b ∈ r.s := by simp [h.support]
  have hc : c ∈ r.s := by simp [h.support]
  have h₁ : r.x a-r.x b = f.U := rfl
  have h₂ : r.x c-r.x b = f.V := rfl
  have pa : f.p (r.x a) = f.p (r.x b)+1 := by
    have e := f.p_U
    rw [←h₁,map_sub] at e
    linarith
  have pc : f.p (r.x c) = f.p (r.x b) := sub_eq_zero.mp (by rw [←map_sub,h₂,f.p_V])
  have qa : f.q (r.x a) = f.q (r.x b) := sub_eq_zero.mp (by rw [←map_sub,h₁,f.q_U])
  have qc : f.q (r.x c) = f.q (r.x b)+1 := by
    have e := f.q_V
    rw [←h₂,map_sub] at e
    linarith
  refine ⟨f,⟨b,hb,a,ha,pa,?_⟩,⟨b,hb,c,hc,qc,?_⟩,?_⟩
  · simp [h.support,pc]
  · simp [h.support,qa]
  exact h.all_pairs (P:=Flex.Along u r f) (Flex.Along.refl u r f) (Flex.Along.symm u r f)
    (Flex.Along.symm _ _ _ _ _ (Flex.Along.U _ _ _ h₁))
    (Flex.Along.V _ _ _ h₂) (Flex.Along.loose _ _ _ h.ac)

theorem FlexQuad.nonparallel (h : FlexQuad u r a b c d)
    (hp : r.x a + r.x c = r.x b + r.x d) : cross (r.x b-r.x a) (r.x d-r.x a) ≠ 0 := by
  have hne := left_ne_zero_of_mul h.opposite.ne
  have he : r.x c - r.x a = (r.x b-r.x a) + (r.x d-r.x a) := by
    linear_combination (norm := module) hp
  rw [he] at hne
  intro hz
  apply hne
  simp only [cross,PiLp.add_apply] at hz ⊢
  linarith only [hz]

theorem FlexQuad.box (h : FlexQuad u r a b c d)
    (hp : r.x a + r.x c = r.x b + r.x d) : ∃ f, Box u r f := by
  let f : Axes := ⟨r.x b-r.x a,r.x d-r.x a,h.nonparallel hp⟩
  have ha : a ∈ r.s := by simp [h.support]
  have hb : b ∈ r.s := by simp [h.support]
  have hd : d ∈ r.s := by simp [h.support]
  have hab : r.x b-r.x a = f.U := rfl
  have had : r.x d-r.x a = f.V := rfl
  have hdc : r.x c-r.x d = f.U := by
    rw [←hab]
    linear_combination (norm := module) hp
  have hbc : r.x c-r.x b = f.V := by
    rw [←had]
    linear_combination (norm := module) hp
  have pb : f.p (r.x b) = f.p (r.x a)+1 := by
    have e := f.p_U
    rw [←hab,map_sub] at e
    linarith
  have pc : f.p (r.x c) = f.p (r.x b) := sub_eq_zero.mp (by rw [←map_sub,hbc,f.p_V])
  have pd : f.p (r.x d) = f.p (r.x a) := sub_eq_zero.mp (by rw [←map_sub,had,f.p_V])
  have qb : f.q (r.x b) = f.q (r.x a) := sub_eq_zero.mp (by rw [←map_sub,hab,f.q_U])
  have qc : f.q (r.x c) = f.q (r.x d) := sub_eq_zero.mp (by rw [←map_sub,hdc,f.q_U])
  have qd : f.q (r.x d) = f.q (r.x a)+1 := by
    have e := f.q_V
    rw [←had,map_sub] at e
    linarith
  refine ⟨f,⟨a,ha,b,hb,pb,?_⟩,⟨a,ha,d,hd,qd,?_⟩,?_⟩
  · simp [h.support,pc,pd]
  · simp [h.support,qb,qc]
  exact h.all_pairs (P:=Flex.Along u r f) (Flex.Along.refl u r f) (Flex.Along.symm u r f)
    (Flex.Along.U _ _ _ hab) (Flex.Along.V _ _ _ hbc)
    (Flex.Along.symm _ _ _ _ _ (Flex.Along.U _ _ _ hdc))
    (Flex.Along.symm _ _ _ _ _ (Flex.Along.V _ _ _ had))
    (Flex.Along.loose _ _ _ h.ac) (Flex.Along.loose _ _ _ h.bd)

end GP.Even
