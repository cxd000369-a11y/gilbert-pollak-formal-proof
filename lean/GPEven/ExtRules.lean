import GPEven.ExtBounds
import GPEven.ExtBoundary

/-!
# Rules for every prescribed face, edge and isolated vertex

The face in this file is an ordered metric triple.  No additional placed
labels are needed to apply the result to the edges of a support graph.
-/

noncomputable section
namespace GP.Even
open Finset GP135

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {A B C : L} {W X Y Z : Finset L} {P : Pin L}
variable {x y z t : ℝ}

theorem faceF_partition (g : Geom u v) (hw : W.card % 2 = 0)
    (f : Face u A B C) (w : Bary x y z) (s : Part3 X Y Z) :
    faceF u v W A B C x y z X + faceF u v W A B C x y z Y +
      faceF u v W A B C x y z Z ≤ -bound v := by
  have hm := face_table_merge g hw f w s
  rw [faceReserve_eq,(faceP_rules v A B C w).full] at hm
  unfold faceF bound
  rw [← add_div,← add_div,← neg_div]
  apply div_le_div_of_nonneg_right _ (denom_pos v).le
  linarith only [hm]

theorem faceF_union (g : Geom u v) (hw : W.card % 2 = 0)
    (f : Face u A B C) (w : Bary x y z) (X Y : Finset L) (d : Disjoint X Y) :
    faceF u v W A B C x y z X + faceF u v W A B C x y z Y ≤
      faceF u v W A B C x y z (X ∪ Y) := by
  have h : Disjoint (X ∪ Y) (univ \ (X ∪ Y)) :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have s : Part3 X Y (univ \ (X ∪ Y)) :=
    ⟨d,(disjoint_union_left.mp h).1,(disjoint_union_left.mp h).2,
      union_sdiff_of_subset (subset_univ _)⟩
  exact (add_le_add_iff_right _).mp
    ((faceF_partition g hw f w s).trans_eq (faceF_compl u v hw A B C w (X ∪ Y)).symm)

/-- Lemma 10 and the remaining pointwise rules. -/
theorem faceF_rules (g : Geom u v) (hw : W.card % 2 = 0) (f : Face u A B C)
    (w : Bary x y z) : Rules (bound v) (faceF u v W A B C x y z) :=
  ⟨faceF_empty u v W A B C w,faceF_nonpos g f w W,faceF_full u v hw A B C w,
    faceF_compl u v hw A B C w,faceF_union g hw f w⟩

/-- Strictness used at a trivalent junction with three distinct corners in §5.4.
This conclusion does not require the total marking to have even cardinality. -/
theorem faceF_strict_even (g : Geom u v) (f : Face u A B C) (w : Bary x y z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s : Part3 X Y Z)
    (ha : A ∈ X) (hb : B ∈ Y) (hc : C ∈ Z)
    (ex : chi W X = 0) (ey : chi W Y = 0) (ez : chi W Z = 0) :
    faceF u v W A B C x y z X + faceF u v W A B C x y z Y +
      faceF u v W A B C x y z Z < -bound v := by
  have h₁ : 1 < faceK u v W A B C x y z X + faceK u v W A B C x y z Y +
      faceK u v W A B C x y z Z := by
    simp only [faceK,tabulate,byCorners,ha,hb,hc,s.cross ha,s.swap.cross hb,s.rot.rot.cross hc,
      s.flip.cross ha,s.rot.cross hb,s.rot.swap.cross hc,ex,ey,ez,Col.value,if_true,if_false,
      colA,colC]
    exact (g.pairData f).baseShape.sum_F_strict w hx hy hz
  have h₂ := mul_nonneg (ell_nonneg v A) (s.faceReserve_nonneg v A B C w)
  rw [faceReserve_eq,(faceP_rules v A B C w).full] at h₂
  unfold faceF bound
  rw [← add_div,← add_div,← neg_div]
  apply (div_lt_div_iff_of_pos_right (denom_pos v)).mpr
  linarith only [h₁,h₂]

omit [DecidableEq L] [Fintype L] in
theorem short_leg (u : Ultra L) (ha : A ≠ C) (h : u.d A C < u.d B C) :
    Face u A C B := by
  have hk := u.tri B C A
  rw [u.symm B A] at hk
  have hb : u.d B C ≤ u.d A B := (le_max_iff.mp hk).resolve_right (not_le.mpr h)
  have he := u.tri A B C
  rw [u.symm C B,max_eq_right h.le] at he
  exact ⟨ha,h.le.trans hb,by rw [u.symm C B]; exact le_antisymm he hb⟩

omit [DecidableEq L] [Fintype L] in
theorem face_order (u : Ultra L) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    Face u A B C ∨ Face u A C B ∨ Face u B C A := by
  rcases lt_trichotomy (u.d A C) (u.d B C) with h|h|h
  · exact Or.inr (Or.inl (short_leg u hac h))
  · exact Or.inl ⟨hab,by simpa only [u.symm C B,← h,max_self] using u.tri A B C,h⟩
  · exact Or.inr (Or.inr (short_leg u hbc h))

theorem edgeF_rules_distinct (g : Geom u v) (hw : W.card % 2 = 0)
    (hn : 3 ≤ Fintype.card L) (hab : A ≠ B) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rules (bound v) (edgeF u v W ⟨A,B,t⟩) := by
  have hs : ({A,B} : Finset L).card < (univ : Finset L).card := by
    simp only [card_univ,card_insert_of_not_mem (by simpa using hab : A ∉ ({B} : Finset L)),
      card_singleton]
    omega
  obtain ⟨C,_,hc⟩ := exists_mem_not_mem_of_card_lt_card hs
  simp only [mem_insert,mem_singleton,not_or] at hc
  rcases face_order u hab (Ne.symm hc.1) (Ne.symm hc.2) with f|f|f
  · rw [← funext (faceF_AB g f W ht)]
    exact faceF_rules g hw f ⟨sub_nonneg.mpr ht.2,ht.1,le_rfl,by ring⟩
  · rw [← funext (faceF_AC g f W ht)]
    exact faceF_rules g hw f ⟨sub_nonneg.mpr ht.2,le_rfl,ht.1,by ring⟩
  · have ht' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [← funext (edgeF_rev u v W ⟨A,B,t⟩)]
    change Rules _ (edgeF u v W ⟨B,A,1-t⟩)
    rw [← funext (faceF_AC g f W ht')]
    exact faceF_rules g hw f ⟨sub_nonneg.mpr ht'.2,le_rfl,ht'.1,by ring⟩

theorem edgeF_rules_of_three (g : Geom u v) (hw : W.card % 2 = 0)
    (hn : 3 ≤ Fintype.card L) (ht : P.t ∈ Set.Icc (0:ℝ) 1) :
    Rules (bound v) (edgeF u v W P) := by
  rcases P with ⟨A,B,t⟩
  by_cases hab : A = B
  · subst B
    obtain ⟨i,_,hi⟩ := exists_ne_of_one_lt_card (s:=univ)
      (by rw [card_univ]; omega) A
    rw [funext (edgeF_self u v W A t),← funext (edgeF_zero u v W A i)]
    exact edgeF_rules_distinct g hw hn hi.symm ⟨le_rfl,zero_le_one⟩
  exact edgeF_rules_distinct g hw hn hab ht

/-- Vertices, including isolated labels and repeated pin descriptions, require
no cardinality premise. With fewer than three labels all disjoint unions are
empty-sided or complementary. -/
theorem edgeF_rules (g : Geom u v) (hw : W.card % 2 = 0)
    (ht : P.t ∈ Set.Icc (0:ℝ) 1) : Rules (bound v) (edgeF u v W P) := by
  by_cases hn : 3 ≤ Fintype.card L
  · exact edgeF_rules_of_three g hw hn ht
  refine ⟨edgeF_empty u v W P,edgeF_nonpos u v W ht,edgeF_full u v hw ht,
    edgeF_compl u v hw ht,?_⟩
  intro X Y d
  rcases eq_empty_or_nonempty X with hx|hx
  · simp only [hx,empty_union,edgeF_empty,zero_add,le_refl]
  rcases eq_empty_or_nonempty Y with hy|hy
  · simp only [hy,union_empty,edgeF_empty,add_zero,le_refl]
  have hall : X ∪ Y = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint d,card_univ]
    have h1 := card_pos.mpr hx
    have h2 := card_pos.mpr hy
    omega
  have hc : univ \ X = Y := by
    ext i
    have hi : i ∈ X ∨ i ∈ Y := mem_union.mp (hall.symm ▸ mem_univ i)
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨hi.resolve_left,fun hm hk => disjoint_left.mp d hk hm⟩
  rw [hall,edgeF_full u v hw ht,← hc,edgeF_compl u v hw ht]

end GP.Even
