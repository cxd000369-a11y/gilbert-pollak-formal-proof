import GPEven.HullLine
import GPEven.ExtRules

/-!
# A three-point wall with two genuine tight sides

For a hypothetical further point k, the functional along k minus the
common endpoint of the two sides strictly separates k from the whole
wall. This uses strict acuteness at k and works without an angle sum.
-/
noncomputable section
namespace GP.Even.Rim
open GP135 Motion Hull Finset MST
open scoped RealInnerProductSpace

variable {L : Type} [DecidableEq L] {E : Finset (L × L)}
  {a b c : L} {z : Plane} {u : Ultra L} {r : Trial L}

theorem no_extra_three (hx : Spaced u r.s r.x) (hw : wall r.s r.x = {a,b,c})
    (hab : dist (r.x a) (r.x b) = u.d a b) (hbc : dist (r.x b) (r.x c) = u.d b c) :
    r.s = {a,b,c} := by
  rw [← hw]
  apply Subset.antisymm _ (wall_subset _ _)
  intro k hk
  by_contra hn
  have hb : b ∈ wall r.s r.x := by simp [hw]
  apply no_outside (x := r.x) ⟨_,hb⟩ hk
  refine ⟨innerₗ Plane (r.x k - r.x b),?_⟩
  intro i hi
  have hkb : k ≠ b := fun h => hn (h.symm ▸ hb)
  have hki : k ≠ i := fun h => hn (h.symm ▸ hi)
  have ht : dist (r.x b) (r.x i) = u.d b i := by
    simp only [hw,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rw [dist_comm,u.symm]; exact hab
    · rw [dist_self,u.self]
    exact hbc
  have h := acute_inner hx (wall_subset _ _ hb) (wall_subset _ _ hi) hk ht hkb hki
  change ⟪r.x k - r.x b,r.x i⟫ < ⟪r.x k - r.x b,r.x k⟫
  rw [← neg_sub (r.x b) (r.x k),inner_neg_left,inner_neg_left]
  rw [inner_sub_right] at h
  linarith only [h]

theorem orient (hw : r.s = {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (tab : dist (r.x a) (r.x b) = u.d a b)
    (tac : dist (r.x a) (r.x c) = u.d a c)
    (tbc : dist (r.x b) (r.x c) = u.d b c) :
    ∃ i j k, Drawn u r.s r.x i j k ∧ r.s = {i,j,k} := by
  have ma : a ∈ r.s := by simp [hw]
  have mb : b ∈ r.s := by simp [hw]
  have mc : c ∈ r.s := by simp [hw]
  rcases face_order u hab hac hbc with f|f|f
  · exact ⟨a,b,c,⟨f,ma,mb,mc,tab,tac,tbc⟩,hw⟩
  · exact ⟨a,c,b,⟨f,ma,mc,mb,tac,tab,by rw [dist_comm,u.symm]; exact tbc⟩,by
      rw [hw,pair_comm b c]⟩
  exact ⟨b,c,a,⟨f,mb,mc,ma,tbc,by rw [dist_comm,u.symm]; exact tab,
    by rw [dist_comm,u.symm]; exact tac⟩,by rw [hw,insert_comm a b,pair_comm a c]⟩

theorem three (hx : Spaced u r.s r.x) (ht : TightSet u r.s r.x E)
    (hz : InsideAll r.s r.x z) (hw : Three r.s E r.x) :
    (∃ a b c, Drawn u r.s r.x a b c ∧ r.s = {a,b,c}) ∨ (∃ a b c, FlexTri u r a b c) := by
  obtain ⟨a,b,c,hab,hac,hbc,he,ha,hb⟩ := hw
  have ma : a ∈ r.s := wall_subset r.s r.x (by simp [he])
  have mb : b ∈ r.s := wall_subset r.s r.x (by simp [he])
  have mc : c ∈ r.s := wall_subset r.s r.x (by simp [he])
  have tab := (ht.2.2 _ ma _ mb hab).mpr ha
  have tbc := (ht.2.2 _ mb _ mc hbc).mpr hb
  have hs := no_extra_three hx he tab tbc
  rcases (hx _ ma _ mc).eq_or_lt with h|h
  · exact .inl (orient hs hab hac hbc tab h.symm tbc)
  have hw' : wall r.s r.x = {b,a,c} := by rw [he,insert_comm a b]
  exact .inr ⟨a,b,c,hs,tab,tbc,h,triple_ne hx hz hw' hab.symm⟩

end GP.Even.Rim
