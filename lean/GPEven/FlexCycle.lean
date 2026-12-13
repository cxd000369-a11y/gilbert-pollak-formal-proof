import GPEven.FlexDiag

/-! # Applying both diagonal variations to the original support labels -/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology Flex

variable {L : Type} [DecidableEq L] {u : Ultra L} {r : Trial L} {a b c d : L}

theorem FlexQuad.all_pairs (h : FlexQuad u r a b c d) {P : L → L → Prop}
    (refl : ∀ i, P i i) (symm : ∀ i k, P i k → P k i)
    (ab : P a b) (bc : P b c) (cd : P c d) (da : P d a) (ac : P a c) (bd : P b d) :
    ∀ i ∈ r.s, ∀ k ∈ r.s, P i k := by
  rw [h.support]
  simp only [mem_insert,mem_singleton]
  rintro i (rfl | rfl | rfl | rfl) k (rfl | rfl | rfl | rfl) <;>
    first | exact refl _ | assumption | apply symm; assumption

theorem FlexTri.all_pairs (h : FlexTri u r a b c) {P : L → L → Prop}
    (refl : ∀ i, P i i) (symm : ∀ i k, P i k → P k i)
    (ab : P a b) (bc : P b c) (ac : P a c) :
    ∀ i ∈ r.s, ∀ k ∈ r.s, P i k := by
  rw [h.support]
  simp only [mem_insert,mem_singleton]
  rintro i (rfl | rfl | rfl) k (rfl | rfl | rfl) <;>
    first | exact refl _ | assumption | apply symm; assumption

namespace FlexQuad

theorem corners (h : FlexQuad u r a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h₁ := h.opposite
  have hb : cross (r.x c-r.x a) (r.x b-r.x a) ≠ 0 := left_ne_zero_of_mul h₁.ne
  have hd : cross (r.x c-r.x a) (r.x d-r.x a) ≠ 0 := right_ne_zero_of_mul h₁.ne
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact hb (by rw [sub_self]; simp [cross])
  · rintro rfl
    exact hb (by rw [sub_self]; simp [cross])
  · rintro rfl
    exact hd (by rw [sub_self]; simp [cross])
  · rintro rfl
    exact hb (by rw [cross,mul_comm,sub_self])
  · rintro rfl
    exact not_lt.mpr (mul_self_nonneg _) h₁
  rintro rfl
  exact hd (by rw [cross,mul_comm,sub_self])

theorem comparison (h : FlexQuad u r a b c d) {A B C D : Plane}
    (hs : Sides (r.x a) (r.x b) (r.x c) (r.x d) A B C D)
    (hac : u.d a c < dist A C) (hbd : u.d b d < dist B D) :
    ∃ y : L → Plane, y a = A ∧ y b = B ∧ y c = C ∧ y d = D ∧ Spaced u r.s y ∧
    ∀ i ∈ r.s, ∀ k ∈ r.s, dist (r.x i) (r.x k) = u.d i k → dist (y i) (y k) = u.d i k := by
  obtain ⟨hab,hac',had,hbc,hbd',hcd⟩ := h.corners
  let y : L → Plane := fun i => if i = a then A else if i = b then B else if i = c then C else D
  have ya : y a = A := by simp [y]
  have yb : y b = B := by simp [y,hab.symm]
  have yc : y c = C := by simp [y,hac'.symm,hbc.symm]
  have yd : y d = D := by simp [y,had.symm,hbd'.symm,hcd.symm]
  let P (i k : L) : Prop := u.d i k ≤ dist (y i) (y k) ∧
    (dist (r.x i) (r.x k) = u.d i k → dist (y i) (y k) = u.d i k)
  have fixed (i k : L) (he : dist (y i) (y k) = u.d i k) : P i k :=
    ⟨he.ge,fun _ => he⟩
  have all : ∀ i ∈ r.s, ∀ k ∈ r.s, P i k := by
    refine h.all_pairs (P:=P) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; exact fixed _ _ (by rw [u.self,dist_self])
    · intro i k h
      unfold P at *
      rwa [u.symm k i,dist_comm (y k),dist_comm (r.x k)]
    · exact fixed _ _ (by rw [ya,yb,hs.ab,h.ab])
    · exact fixed _ _ (by rw [yb,yc,hs.bc,h.bc])
    · exact fixed _ _ (by rw [yc,yd,hs.cd,h.cd])
    · exact fixed _ _ (by rw [yd,ya,hs.da,h.da])
    · exact ⟨by rw [ya,yc]; exact hac.le,fun he => (h.ac.ne' he).elim⟩
    exact ⟨by rw [yb,yd]; exact hbd.le,fun he => (h.bd.ne' he).elim⟩
  exact ⟨y,ya,yb,yc,yd,fun i hi k hk => (all i hi k hk).1,fun i hi k hk => (all i hi k hk).2⟩

theorem parallelogram (h : FlexQuad u r a b c d) (he : EnergyComparison u r a b c d) :
    r.x a + r.x c = r.x b + r.x d := by
  obtain ⟨p,q,_,hq,he⟩ := he
  have bound {A B C D : Plane} (hs : Sides (r.x a) (r.x b) (r.x c) (r.x d) A B C D)
      (hac : u.d a c < dist A C) (hbd : u.d b d < dist B D) :
      p * dist (r.x a) (r.x c)^2 + q * dist (r.x b) (r.x d)^2 ≤
        p * dist A C ^ 2 + q * dist B D ^ 2 := by
    obtain ⟨y,ya,yb,yc,yd,hy,ht⟩ := h.comparison hs hac hbd
    simpa only [ya,yb,yc,yd] using he y hy ht
  obtain ⟨s,t,ht,ht',hj⟩ := intersection h.opposite
  obtain ⟨w,hw,_,⟨A,B,C,D,hp,ep,ap,bp⟩,⟨A',B',C',D',hm,em,am,bm⟩⟩ :=
    positive_small (stretch (u.nonneg _ _) (u.nonneg _ _) h.ac h.bd h.opposite)
  have hd : dist A C ^ 2 + dist A' C' ^ 2 = 2 * dist (r.x a) (r.x c) ^ 2 := by
    linarith only [ep,em]
  have hb : dist B D ^ 2 + dist B' D' ^ 2 = 2 * dist (r.x b) (r.x d) ^ 2 := by
    apply le_antisymm (hp.average hm hj ht ht' hd)
    apply le_of_mul_le_mul_left _ hq
    linarith only [bound hp ap bp,bound hm am bm,congrArg (fun z : ℝ => p*z) hd]
  exact hp.equality hm hj hd hb (by linarith only [ep,hw])

end FlexQuad
end GP.Even
