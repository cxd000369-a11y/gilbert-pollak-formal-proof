import GPEven.ExtEdgeBase

/-! # The parity and mask calculation on the boundary (Lemma 7) -/

noncomputable section
namespace GP.Even

variable {L : Type} [DecidableEq L] {A B C : L} {x y z J j P p : ℝ}

theorem byCorners_nearA (A B C : L) (U : Finset L) (m : ℝ) (h : x+y+z = 1) :
    byCorners A B C U (x-m) (y+m) (z+m) m =
      x*bit U A + y*bit U B + z*bit U C + (1-2*bit U A)*m := by
  by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> by_cases hc : C ∈ U <;>
    simp [byCorners,bit,ha,hb,hc] <;> linarith only [h]

theorem byCorners_nearC (A B C : L) (U : Finset L) (m : ℝ) (h : x+y+z = 1) :
    byCorners A B C U (x+m) (y+m) (z-m) m =
      x*bit U A + y*bit U B + z*bit U C + (1-2*bit U C)*m := by
  by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> by_cases hc : C ∈ U <;>
    simp [byCorners,bit,ha,hb,hc] <;> linarith only [h]

theorem byCorners_pair (A B C : L) (U : Finset L) (a a' b b' c m : ℝ)
    (h : bit U A ≠ bit U B → a = a' ∧ b = b') :
    byCorners A B C U a b c m = byCorners A B C U a' b' c m := by
  by_cases he : bit U A = bit U B
  · by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> simp_all [byCorners,bit]
  · rw [(h he).1,(h he).2]

theorem noAngle_single (h₁ : 0 ≤ j) (h₂ : j ≤ J) (h₃ : J ≤ x-y) :
    noAngle ⟨x,y,J,0⟩ ⟨y,x,0,J⟩ ⟨0,x-y,0,J⟩
      ⟨j,0⟩ ⟨0,j⟩ ⟨0,j⟩ 1 = x-y-j := by
  simp only [noAngle,Col.M,one_ne_zero,if_false]
  apply le_antisymm
  · repeat' first | apply max_le | linarith only [h₁,h₂,h₃]
  · exact (by linarith only : x-y-j ≤ x-y+0-(j+0)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))

theorem noAngle_leg (h₁ : 0 ≤ j) (h₂ : j ≤ J) (h₃ : J+P ≤ x-z)
    (h₄ : 0 ≤ p) (h₅ : p ≤ P) :
    noAngle ⟨x,z+P,J,0⟩ ⟨0,x-z-P,0,J⟩ ⟨z,x,0,J+P⟩
      ⟨j,0⟩ ⟨0,j⟩ ⟨0,j+p⟩ 1 = x-z-p-j := by
  simp only [noAngle,Col.M,one_ne_zero,if_false]
  apply le_antisymm
  · repeat' first | apply max_le | linarith only [h₁,h₂,h₃,h₄,h₅]
  · exact (by linarith only : x-z-p-j ≤ x-z+0-(0+(j+p))).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))

theorem noAngle_rot (a b c : Col) (i j k : Split) (p : ℝ) :
    noAngle a b c i j k p = noAngle c a b k i j p := by
  unfold noAngle
  rw [max_comm (b.M j) (c.M k),max_left_comm (a.M i) (c.M k)]

theorem tab_base (A B C : L) (W U : Finset L) (b : Bary x y 0)
    (h₁ : 0 ≤ j) (h₂ : j ≤ J) (h₃ : J ≤ x-y) :
    tabulate A B C U ⟨x,y,J,0⟩ ⟨y,x,0,J⟩ ⟨0,x-y,0,J⟩
      ⟨j,0⟩ ⟨0,j⟩ ⟨0,j⟩ (chi W U) =
      x*bit U A + y*bit U B + chi W U * ((1-2*bit U A)*(x-y-j)) := by
  rcases chi_cases W U with h|h
  · simpa [tabulate,Col.value,noAngle,h] using byCorners_nearA A B C U 0 b.add
  · rw [h,tabulate,noAngle_single h₁ h₂ h₃]
    simp only [Col.value,one_ne_zero,if_false,one_mul]
    rw [show y+(j-0) = x-(x-y-j) by ring,show x+(0-j) = y+(x-y-j) by ring,
      show x-y+(0-j) = 0+(x-y-j) by ring,byCorners_nearA A B C U _ b.add,zero_mul,add_zero]

theorem tab_legC (A B C : L) (W U : Finset L) (b : Bary x 0 z)
    (h₁ : 0 ≤ j) (h₂ : j ≤ J) (h₃ : J ≤ z-x) :
    tabulate A B C U ⟨x,z,0,J⟩ ⟨0,z-x,0,J⟩ ⟨z,x,J,0⟩
      ⟨0,j⟩ ⟨0,j⟩ ⟨j,0⟩ (chi W U) =
      z*bit U C + x*bit U A + chi W U * ((1-2*bit U C)*(z-x-j)) := by
  rcases chi_cases W U with h|h
  · rw [add_comm (z*_)]
    simpa [tabulate,Col.value,noAngle,h] using byCorners_nearC A B C U 0 b.add
  · rw [h,tabulate,noAngle_rot,noAngle_single h₁ h₂ h₃]
    simp only [Col.value,one_ne_zero,if_false,one_mul]
    rw [show z+(0-j) = x+(z-x-j) by ring,show z-x+(0-j) = 0+(z-x-j) by ring,
      show x+(j-0) = z-(z-x-j) by ring,byCorners_nearC A B C U _ b.add,zero_mul,add_zero,
      add_comm (z*_)]

theorem tab_legA (A B C : L) (W U : Finset L) (b : Bary x 0 z)
    (h₁ : 0 ≤ j) (h₂ : j ≤ J) (h₃ : J+P ≤ x-z) (h₄ : 0 ≤ p) (h₅ : p ≤ P)
    (hp : bit U A ≠ bit U B → p = P) :
    tabulate A B C U ⟨x,z+P,J,0⟩ ⟨0,x-z-P,0,J⟩ ⟨z,x,0,J+P⟩
      ⟨j,0⟩ ⟨0,j⟩ ⟨0,j+p⟩ (chi W U) =
      x*bit U A + z*bit U C + chi W U * ((1-2*bit U A)*(x-z-p-j)) := by
  rcases chi_cases W U with h|h
  · simpa [tabulate,Col.value,noAngle,h] using byCorners_nearA A B C U 0 b.add
  · rw [h,tabulate,noAngle_leg h₁ h₂ h₃ h₄ h₅]
    simp only [Col.value,one_ne_zero,if_false,one_mul]
    rw [show x+(0-(j+p)) = z+(x-z-p-j) by ring]
    refine (byCorners_pair A B C U _ (x-(x-z-p-j)) _ (0+(x-z-p-j)) _ _ ?_).trans ?_
    · intro he
      rw [hp he]
      constructor <;> ring
    · rw [byCorners_nearA A B C U _ b.add,zero_mul,add_zero]

end GP.Even
