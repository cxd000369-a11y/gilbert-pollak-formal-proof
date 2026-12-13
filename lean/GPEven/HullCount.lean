import GPEven.HullBody
import GPEven.FlexBase

/-!
# Counting hull sides, GP-199 (4.5)

At most one elementary side can be missing. If one is missing we insert
just that side and the ordinary saturated count applies. The two remaining
triangle sides must already belong to the original tight set. When there
are four wall vertices all four sides are original.
-/
noncomputable section
namespace GP.Even.Rim
open GP135 Finset Hull MST

variable {L : Type} [DecidableEq L] {s : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {C : Set Plane} {z : Plane} {a c : L}

def Three (s : Finset L) (E : Finset (L × L)) (x : L → Plane) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ wall s x = {a,b,c} ∧ Adj E a b ∧ Adj E b c

theorem three_of_edge (hw : (wall s x).card = 3) (hz : InsideAll s x z)
    (ma : a ∈ wall s x) (mc : c ∈ wall s x) (hn : a ≠ c) {D : Finset (L × L)}
    (hs : Saturated s D x) (hsub : D ⊆ insert (a,c) E) : Three s E x := by
  have hm : ¬wall s x ⊆ {a,c} := by
    intro h
    have hh := card_le_card h
    simp [hn,hw] at hh
  obtain ⟨b,mb,hb⟩ := not_subset.mp hm
  simp only [mem_insert,mem_singleton,not_or] at hb
  obtain ⟨t,p,hp,hall,ht⟩ := hz.wall.triangle hw
  have h := hs.wall_complete hp hall ht
  have he : wall s x = {a,b,c} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset ma (insert_subset mb (singleton_subset_iff.mpr mc)))
    simp [hw,(Ne.symm hb.1),hn,hb.2]
  have orig (e : L × L) (hed : e ∈ D) (he' : e.1 = b ∨ e.2 = b) : e ∈ E := by
    rcases mem_insert.mp (hsub hed) with he|he
    · rw [he] at he'
      exact False.elim (he'.elim (Ne.symm hb.1) (Ne.symm hb.2))
    exact he
  exact ⟨a,b,c,(Ne.symm hb.1),hn,hb.2,he,
    (h _ ma _ mb (Ne.symm hb.1)).imp (fun he => orig _ he (.inr rfl)) (fun he => orig _ he (.inl rfl)),
    (h _ mb _ mc hb.2).imp (fun he => orig _ he (.inl rfl)) (fun he => orig _ he (.inr rfl))⟩

omit [DecidableEq L] in
theorem one_missing {D : Finset (L × L)} (hs : Saturated s D x)
    (hsub : ∀ d ∈ D, d = (a,c) ∨ d ∈ E) : (missing s E x).card ≤ 1 := by
  classical
  have hsub : missing s E x ⊆ {s(a,c)} := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨f,g,hfg⟩,he',hr⟩ := (mem_filter.mp he).2
    apply mem_singleton.mpr
    rcases hs hfg with h|h
    · have heq : e = (a,c) := (hsub _ h).resolve_right he'
      rw [heq]
    have heq : e.swap = (a,c) := (hsub _ h).resolve_right hr
    rw [← heq]
    exact Sym2.eq_swap
  exact (card_le_card hsub).trans (card_singleton _).le

theorem count (G : Drawing s E x) (hi : NoIsolates s E)
    (hC : IsConnected C) (hoff : ∀ z ∈ C, ¬ OnDrawing s E x z)
    (hsee : SeesAll s E x C) (hin : ∀ z ∈ C, InsideAll s x z)
    (hsize : 2 * s.card ≤ E.card + 4) :
    (missing s E x).card + (wall s x).card ≤ 4 ∧
    E.card + (missing s E x).card + (wall s x).card ≤ 2 * s.card ∧
    (Three s E x ∨ ((wall s x).card = 4 ∧ Saturated s E x ∧ E.card + 4 = 2 * s.card)) := by
  obtain ⟨p,hp⟩ := hC.nonempty
  have hz := hin p hp
  have hm := hz.card
  have hv := hz.wall.card
  by_cases hsat : Saturated s E x
  · have hk : C ⊆ region s x := fun y hy => interior_subset (InsideAll.mem_interior (hin y hy))
    have hcount := G.two_face_bound hm hi hC hoff hsee hk
      (region_locally_constant hsat hz.interior_nonempty) (wall_subset s x)
      (fun _ h => wall_visible h)
    have hg := hsat.no_missing
    refine ⟨by omega,by omega,?_⟩
    by_cases hw : (wall s x).card = 3
    · obtain ⟨a,b,c,_,hac,_,he⟩ := card_eq_three.mp hw
      exact .inl (three_of_edge (a := a) (c := c) hw hz (by simp [he]) (by simp [he]) hac
        hsat (subset_insert _ _))
    exact .inr ⟨by omega,hsat,by omega⟩
  unfold Saturated at hsat
  push_neg at hsat
  obtain ⟨f,g,a,c,H,hmiss1,hmiss2⟩ := hsat
  have hmiss : ¬((a,c) ∈ E ∨ (c,a) ∈ E) := not_or.mpr ⟨hmiss1,hmiss2⟩
  have G' := H.insert_drawing G hmiss
  have hno : NoIsolates s (insert (a,c) E) := by
    intro k hk
    obtain ⟨e,he,he'⟩ := hi k hk
    exact ⟨e,mem_insert_of_mem he,he'⟩
  have hsee' : SeesAll s (insert (a,c) E) x C := by
    intro k hk
    rcases hsee k hk with h|⟨e,he,he'⟩
    · exact .inl h
    exact .inr ⟨e,mem_insert_of_mem he,he'⟩
  have hnew := card_insert_of_not_mem hmiss1
  have hoff' := H.off_insert hoff hin
  obtain ⟨hw,_,hs⟩ := G'.hull_count hm hno hC hoff' hsee' hin (by omega)
  have hg := one_missing (a := a) (c := c) (E := E) hs (fun _ h => mem_insert.mp h)
  have hu := G'.face_bound hm hno hC hoff' hsee'
  have ma := mem_wall.mpr ⟨H.left,f,H.fne,H.high⟩
  have mc := mem_wall.mpr ⟨H.right,f,H.fne,fun j hj => (H.high j hj).trans_eq H.same.symm⟩
  exact ⟨by omega,by omega,.inl (three_of_edge hw hz ma mc H.ne hs Subset.rfl)⟩

end GP.Even.Rim
