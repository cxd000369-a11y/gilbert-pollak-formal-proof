import GPEven.ExtMerge

/-! # Realizing the abstract three-way estimate on the common face -/

noncomputable section
namespace GP.Even
open Finset

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {A B C : L} {X Y Z W : Finset L}
variable {s h a b k x y z : ℝ}

theorem delta_dom (u : Ultra L) (h : ℝ) (ha : A ∈ X) (hd : Disjoint X Y) :
    delta u X A h ≤ delta u Y A h := by
  apply le_delta (delta_le ..)
  intro j hj
  have hn : A ∉ Y := fun he => disjoint_left.mp hd ha he
  have hy : j ∈ Y := by
    by_contra he
    exact hj (by simp [bit,he,hn])
  have hx : j ∉ X := fun he => disjoint_left.mp hd he hy
  exact delta_le_d u (by simp [bit,ha,hx]) h

def splitBlock (u : Ultra L) (i : L) (h : ℝ) (J : ℝ → ℝ) : Block L :=
  ⟨J 1,fun U => J (delta u U i h)⟩

theorem Geom.follows (g : Geom u v) (i : L) (hh : 1 ≤ h) (J : ℝ → ℝ)
    (hp : ∀ {t}, t ∈ Set.Icc (1:ℝ) h → 0 ≤ J t)
    (hm : AntitoneOn J (Set.Icc (1:ℝ) h)) :
    (splitBlock u i h J).Follows i := by
  have he (U : Finset L) := g.delta_mem U i hh
  exact ⟨fun U => hp (he U), fun U => hm ⟨le_rfl,hh⟩ (he U) (he U).1,
    fun {X Y} hx hd => hm (he X) (he Y) (delta_dom u h hx hd)⟩

def triFrame (u v : Ultra L) (A B C : L) (x y z : ℝ) : Frame L :=
  let s := u.d A B
  let h := u.d A C
  let a := v.d A B
  let b := v.d A C
  let d := Real.sqrt 3 * (alt s h / s) - 1/2
  let l := D s h b
  let e := 2 * clipC s h b
  ⟨FA d l x y z, FA d l y x z, FC l e x y z,
   GA d l e x y z, GA d l e y x z, GC d e x y z,
   splitBlock u A h (fun t => JA s h a b t x y z),
   splitBlock u B h (fun t => JA s h a b t y x z),
   splitBlock u C h (fun t => JC h b t x y z),
   splitBlock u A h (fun t => JP s h b t x y z),
   splitBlock u B h (fun t => JP s h b t y x z)⟩

theorem faceK_frame (u v : Ultra L) (W : Finset L) (A B C : L) (x y z : ℝ) (U : Finset L) :
    faceK u v W A B C x y z U = (triFrame u v A B C x y z).K A B C W U := by
  simp only [faceK,triFrame,splitBlock,tabulate,colA,colC,splitA,splitC,Frame.K,
    Frame.colA,Frame.colB,Frame.colC,Frame.spA,Frame.spB,Frame.spC,Frame.noHit,
    jc_swap (x:=y) (y:=x)]

theorem Geom.follows_A (g : Geom u v) (i : L) (p : PairData s h a b k) (w : Bary x y z) :
    (splitBlock u i h (fun t => JA s h a b t x y z)).Follows i := by
  apply g.follows i p.long_one
  · exact fun ht => (p.JA_bound ht x w.y0 w.z0).1
  · exact fun _ ht _ _ he => JA_anti p.short_pos p.sh (zero_lt_one.trans_le ht.1) he a b x w.y0 w.z0

theorem Geom.follows_P (g : Geom u v) (i : L) (p : PairData s h a b k) (w : Bary x y z) :
    (splitBlock u i h (fun t => JP s h b t x y z)).Follows i := by
  apply g.follows i p.long_one
  · exact fun ht => (p.JP_bound ht x y w.z0).1
  · exact fun _ _ _ hr he => JP_anti p.short_pos p.sh he hr.2 b x y w.z0

theorem Geom.valid (g : Geom u v) (f : Face u A B C) (w : Bary x y z) :
    (triFrame u v A B C x y z).Valid A B C := by
  have p := g.pairData f
  have d := p.baseShape
  refine ⟨g.follows_A A p w,g.follows_A B p w.swap,?_,g.follows_P A p w,
    g.follows_P B p w.swap,?_,d.sum_F w,?_,?_,?_⟩
  · refine g.follows C p.long_one (fun t => JC (u.d A C) (v.d A C) t x y z) ?_ ?_
    · exact fun ht => (PairData.JC_bound (b:=v.d A C) ht z w.x0 w.y0).1
    · exact fun _ ht _ hr he => JC_anti (zero_lt_one.trans_le ht.1) he hr.2 (v.d A C) z w.x0 w.y0
  · intro U hu
    have hb : delta u U B (u.d A C) ≤ u.d A B := by
      rw [u.symm A B]
      exact delta_le_d u (Ne.symm hu) _
    exact ⟨p.jp_full (delta_le_d u hu _) x y z,p.jp_full hb y x z⟩
  · exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (JA_le _ _ _ _ _ _ _ _) (by norm_num : (0:ℝ) ≤ 2)) 1) (d.reserve_A w)
  · have he := d.reserve_A w.swap
    rw [gc_swap (x:=y) (y:=x)] at he
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (JA_le _ _ _ _ _ _ _ _) (by norm_num : (0:ℝ) ≤ 2)) 1) he
  · exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (JC_le _ _ _ _ _ _) (by norm_num : (0:ℝ) ≤ 2)) 1) (d.reserve_C w)

theorem faceK_partition (g : Geom u v) (hw : W.card % 2 = 0) (f : Face u A B C)
    (w : Bary x y z) (s : Part3 X Y Z) :
    1 ≤ faceK u v W A B C x y z X + faceK u v W A B C x y z Y +
      faceK u v W A B C x y z Z + (triFrame u v A B C x y z).loss X Y Z := by
  simp only [faceK_frame]
  exact (g.valid f w).partition hw s

end GP.Even
