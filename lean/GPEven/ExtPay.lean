import GPEven.ExtOrdinary

/-! # Paying all correction losses using one direction of the ordinary reserve -/

noncomputable section
namespace GP.Even
open Finset GP135

variable {s h a b t x y z : ℝ}

theorem JA_JP_gap (hs : 0 < s) (ha : q*s ≤ a)
    (ht : 0 < t) (hth : t ≤ h) (b : ℝ) (w : Bary x y z) :
    JA s h a b t x y z + JP s h b t x y z ≤
      (D (min t s) s a - 1) * y + (D t h b - 1) * z := by
  rw [JA_add_JP hs ha]
  have hl : 0 ≤ (D (min t s) s a - 1) * y :=
    mul_nonneg (sub_nonneg.mpr (D_lower (lt_min ht hs) (min_le_right _ _) a)) w.y0
  have hr : 0 ≤ (D t h b - 1) * z :=
    mul_nonneg (sub_nonneg.mpr (D_lower ht hth b)) w.z0
  rw [sub_le_iff_le_add]
  exact max_le (add_nonneg (add_nonneg hl hr) (le_max_left _ _))
    (by linarith only [le_max_right 0 (x - D (min t s) s a * y - D t h b * z)])

theorem JC_gap (ht : 0 < t) (hth : t ≤ h) (b : ℝ) (w : Bary x y z) :
    JC h b t x y z ≤ (D t h b - 1) * (x+y) := by
  have hr := mul_nonneg (sub_nonneg.mpr (D_lower ht hth b)) (add_nonneg w.x0 w.y0)
  rw [JC,sub_le_iff_le_add]
  exact max_le (add_nonneg hr (le_max_left _ _))
    (by linarith only [le_max_right 0 (z - D t h b * (x+y))])

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {A B C : L} {X Y Z : Finset L}

def lossA (u v : Ultra L) (A B C : L) (x y z : ℝ) (X Y Z : Finset L) : ℝ :=
  let t := tripleCut u X Y Z A (u.d A C)
  JA (u.d A B) (u.d A C) (v.d A B) (v.d A C) t x y z +
    JP (u.d A B) (u.d A C) (v.d A C) t x y z

def lossC (u v : Ultra L) (A C : L) (x y z : ℝ) (X Y Z : Finset L) : ℝ :=
  JC (u.d A C) (v.d A C) (tripleCut u X Y Z C (u.d A C)) x y z

def faceReserve (v : Ultra L) (A B C : L) (x y z : ℝ) (X Y Z : Finset L) : ℝ :=
  x * reserve v X Y Z A + y * reserve v X Y Z B + z * reserve v X Y Z C

theorem faceReserve_eq (v : Ultra L) (A B C : L) (x y z : ℝ) (X Y Z : Finset L) :
    faceReserve v A B C x y z X Y Z = faceP v A B C x y z univ -
      (faceP v A B C x y z X + faceP v A B C x y z Y + faceP v A B C x y z Z) := by
  unfold faceReserve reserve faceP
  ring

theorem Part3.faceReserve_nonneg (s : Part3 X Y Z) (v : Ultra L) (A B C : L) (w : Bary x y z) :
    0 ≤ faceReserve v A B C x y z X Y Z :=
  add_nonneg (add_nonneg (mul_nonneg w.x0 (s.reserve_nonneg v A))
    (mul_nonneg w.y0 (s.reserve_nonneg v B))) (mul_nonneg w.z0 (s.reserve_nonneg v C))

theorem Part3.payA (s : Part3 X Y Z) (g : Geom u v) (f : Face u A B C) (w : Bary x y z) :
    lossA u v A B C x y z X Y Z ≤ ell v * faceReserve v A B C x y z X Y Z := by
  have ht := zero_lt_one.trans_le (g.tripleCut_one X Y Z A (g.gap f.neAC))
  have hn := mul_nonneg (ell_nonneg v A) (mul_nonneg w.x0 (s.reserve_nonneg v A))
  refine (JA_JP_gap f.pos (g.lower A B) ht (tripleCut_le ..) (v.d A C) w).trans ?_
  rw [tripleCut_min u X Y Z A f.short,faceReserve]
  linarith only [hn,mul_le_mul_of_nonneg_right (s.pay g f.ne) w.y0,
    mul_le_mul_of_nonneg_right (s.pay g f.neAC) w.z0]

theorem Part3.payC (s : Part3 X Y Z) (g : Geom u v) (f : Face u A B C) (w : Bary x y z) :
    lossC u v A C x y z X Y Z ≤ ell v * faceReserve v A B C x y z X Y Z := by
  have ht := zero_lt_one.trans_le (g.tripleCut_one X Y Z C (g.gap f.neAC))
  have hn := mul_nonneg (ell_nonneg v A) (mul_nonneg w.z0 (s.reserve_nonneg v C))
  have ha := s.pay g f.neAC.symm
  have hb := s.pay g f.neBC.symm
  rw [u.symm C A,v.symm C A] at ha
  rw [u.symm C B,v.symm C B,← f.legs,← (f.priced g).legs] at hb
  refine (JC_gap ht (tripleCut_le ..) (v.d A C) w).trans ?_
  rw [faceReserve]
  linarith only [hn,mul_le_mul_of_nonneg_right ha w.x0,mul_le_mul_of_nonneg_right hb w.y0]

theorem lossA_zero (g : Geom u v) (f : Face u A B C) (w : Bary x y z)
    (hx : x ≤ y+z) (X Y Z : Finset L) :
    lossA u v A B C x y z X Y Z = 0 := by
  have hp := (g.pairData f).inactive_A
    ⟨g.tripleCut_one X Y Z A (g.gap f.neAC),tripleCut_le ..⟩ w.y0 w.z0 hx
  rw [lossA]
  rw [hp.1,hp.2,zero_add]

theorem lossC_zero (g : Geom u v) (f : Face u A B C) (w : Bary x y z)
    (hz : z ≤ x+y) (X Y Z : Finset L) :
    lossC u v A C x y z X Y Z = 0 :=
  PairData.inactive_C ⟨g.tripleCut_one X Y Z C (g.gap f.neAC),tripleCut_le ..⟩ w.x0 w.y0 hz

variable {k : ℝ}

theorem split_loss_A (g : Geom u v) (i : L) (p : PairData s h a b k)
    (w : Bary x y z) (X Y Z : Finset L) :
    (splitBlock u i h (fun t => JA s h a b t x y z)).loss X Y Z =
      JA s h a b (tripleCut u X Y Z i h) x y z :=
  g.splitBlock_loss X Y Z i p.long_one (fun t => JA s h a b t x y z)
    (fun _ ht _ _ he => JA_anti p.short_pos p.sh (zero_lt_one.trans_le ht.1) he a b x w.y0 w.z0)

theorem split_loss_P (g : Geom u v) (i : L) (p : PairData s h a b k)
    (w : Bary x y z) (X Y Z : Finset L) :
    (splitBlock u i h (fun t => JP s h b t x y z)).loss X Y Z =
      JP s h b (tripleCut u X Y Z i h) x y z :=
  g.splitBlock_loss X Y Z i p.long_one (fun t => JP s h b t x y z)
    (fun _ _ _ hr he => JP_anti p.short_pos p.sh he hr.2 b x y w.z0)

theorem triFrame_loss (g : Geom u v) (f : Face u A B C) (w : Bary x y z) (X Y Z : Finset L) :
    (triFrame u v A B C x y z).loss X Y Z =
      lossA u v A B C x y z X Y Z + lossA u v B A C y x z X Y Z +
      lossC u v A C x y z X Y Z := by
  have p := g.pairData f
  have hc := g.splitBlock_loss X Y Z C p.long_one (fun t => JC (u.d A C) (v.d A C) t x y z)
    (fun _ ht _ hr he => JC_anti (zero_lt_one.trans_le ht.1) he hr.2 (v.d A C) _ w.x0 w.y0)
  simp only [Frame.loss,triFrame,split_loss_A g A p w,split_loss_A g B p w.swap,hc,
    split_loss_P g A p w,split_loss_P g B p w.swap,lossA,lossC,
    u.symm B A,v.symm B A,← f.legs,← (f.priced g).legs]
  ring

/-- The ordinary reserve is spent only once. Two of the three directions vanish. -/
theorem Part3.pay_all (s : Part3 X Y Z) (g : Geom u v) (f : Face u A B C) (w : Bary x y z) :
    (triFrame u v A B C x y z).loss X Y Z ≤ ell v * faceReserve v A B C x y z X Y Z := by
  rw [triFrame_loss g f w]
  rcases le_total z (x+y) with hz|hz
  · rw [lossC_zero g f w hz,add_zero]
    rcases le_total y x with hy|hy
    · rw [lossA_zero g f.swap w.swap (by linarith only [hy,w.z0]),add_zero]
      exact s.payA g f w
    · rw [lossA_zero g f w (by linarith only [hy,w.z0]),zero_add]
      have hb := s.payA g f.swap w.swap
      rw [faceReserve,add_comm (y*_)] at hb
      exact hb
  · rw [lossA_zero g f w (by linarith only [hz,w.y0]),
      lossA_zero g f.swap w.swap (by linarith only [hz,w.x0]),zero_add,zero_add]
    exact s.payC g f w

theorem face_table_merge {W : Finset L} (g : Geom u v) (hw : W.card % 2 = 0)
    (f : Face u A B C) (w : Bary x y z) (s : Part3 X Y Z) :
    1 ≤ ell v * faceReserve v A B C x y z X Y Z +
      (faceK u v W A B C x y z X + faceK u v W A B C x y z Y +
        faceK u v W A B C x y z Z) := by
  rw [add_comm]
  exact (faceK_partition g hw f w s).trans (add_le_add_left (s.pay_all g f w) _)

end GP.Even
