import GPEven.ExtEdgeMask

/-! # Restricting the corrected columns to the boundary (Lemma 7) -/

noncomputable section
namespace GP.Even.PairData

variable {L : Type} [DecidableEq L]
variable {s h a b k i j r x y z : ℝ}
variable (p : PairData s h a b k)
include p

theorem column_base (A B C : L) (W U : Finset L)
    (hi : i ∈ Set.Icc (1:ℝ) h) (hj : j ∈ Set.Icc (1:ℝ) h) (hr : r ∈ Set.Icc (1:ℝ) h)
    (w : Bary x y 0) (hxy : y ≤ x) :
    tabulate A B C U (colA s h a b x y 0) (colA s h a b y x 0) (colC s h a b x y 0)
      (splitA s h a b i j r x y 0) (splitA s h a b j i r y x 0)
      (splitC s h a b i j r x y 0) (chi W U) =
      x*bit U A + y*bit U B +
        chi W U * ((1-2*bit U A)*max 0 (x-D (min i s) s a*y)) := by
  have t : (1:ℝ) ∈ Set.Icc 1 h := ⟨le_rfl,p.long_one⟩
  have b₀ := p.inactive_A t w.x0 w.z0 (by simpa using hxy : y ≤ x+0)
  have b₁ := p.inactive_A hj w.x0 w.z0 (by simpa using hxy : y ≤ x+0)
  have c₀ := inactive_C (b:=b) t w.x0 w.y0 (add_nonneg w.x0 w.y0)
  have c₁ := inactive_C (b:=b) hr w.x0 w.y0 (add_nonneg w.x0 w.y0)
  have e := p.baseShape
  have ap : ∀ t, JP s h b t x y 0 = 0 := by intro t'; simp [JP]
  have ha := p.JA_bound hi x w.y0 w.z0
  have hm : JA s h a b 1 x y 0 ≤ x-y := by
    simpa only [mul_zero,sub_zero,max_eq_right (sub_nonneg.mpr hxy)] using JA_le s h a b 1 x y 0
  have hv : x-y-JA s h a b i x y 0 = max 0 (x-D (min i s) s a*y) := by
    rw [JA,mul_zero,mul_zero,sub_zero,sub_zero,max_eq_right (sub_nonneg.mpr hxy)]
    ring
  simp only [colA,colC,splitA,splitC,b₀.1,b₀.2,b₁.1,b₁.2,c₀,c₁,
    jc_swap (x:=y) (y:=x),ap,e.fa_base w,e.fa_base w.swap,e.fc_base w,
    e.ga_base w,e.ga_base w.swap,Shape.gc_base w,abs_of_nonneg (sub_nonneg.mpr hxy),add_zero]
  rw [tab_base A B C W U w ha.1 ha.2 hm,hv]

theorem column_legC (A B C : L) (W U : Finset L)
    (hi : i ∈ Set.Icc (1:ℝ) h) (hj : j ∈ Set.Icc (1:ℝ) h) (hr : r ∈ Set.Icc (1:ℝ) h)
    (w : Bary x 0 z) (hxz : x ≤ z) :
    tabulate A B C U (colA s h a b x 0 z) (colA s h a b 0 x z) (colC s h a b x 0 z)
      (splitA s h a b i j r x 0 z) (splitA s h a b j i r 0 x z)
      (splitC s h a b i j r x 0 z) (chi W U) =
      z*bit U C + x*bit U A +
        chi W U * ((1-2*bit U C)*max 0 (z-D r h b*x)) := by
  have t : (1:ℝ) ∈ Set.Icc 1 h := ⟨le_rfl,p.long_one⟩
  have a₀ := p.inactive_A t w.y0 w.z0 (by simpa using hxz : x ≤ 0+z)
  have a₁ := p.inactive_A hi w.y0 w.z0 (by simpa using hxz : x ≤ 0+z)
  have b₀ := p.inactive_A t w.x0 w.z0 (add_nonneg w.x0 w.z0)
  have b₁ := p.inactive_A hj w.x0 w.z0 (add_nonneg w.x0 w.z0)
  have e := p.baseShape
  have hc := JC_bound (b:=b) hr z w.x0 w.y0
  have hm : JC h b 1 x 0 z ≤ z-x := by
    simpa only [add_zero,max_eq_right (sub_nonneg.mpr hxz)] using JC_le h b 1 x 0 z
  have hv : z-x-JC h b r x 0 z = max 0 (z-D r h b*x) := by
    rw [JC,add_zero,max_eq_right (sub_nonneg.mpr hxz)]
    ring
  have hga : GA (Real.sqrt 3*(alt s h/s)-1/2) (D s h b) (2*clipC s h b) x 0 z = z := by
    rw [e.ga_leg w,max_eq_right ((min_le_right _ _).trans hxz)]
  have hgb : GA (Real.sqrt 3*(alt s h/s)-1/2) (D s h b) (2*clipC s h b) 0 x z = z-x := by
    have hdz := le_mul_of_one_le_left w.z0 e.l1
    rw [Shape.gb_leg w,max_eq_left (sub_nonpos.mpr (hxz.trans hdz)),
      max_eq_right (sub_nonneg.mpr hxz)]
  simp only [colA,colC,splitA,splitC,b₀.1,b₀.2,b₁.1,b₁.2,a₀.1,a₀.2,a₁.1,a₁.2,
    jc_swap (x:=0) (y:=x),e.fa_leg w,e.fb_leg w,e.fc_leg w,hga,hgb,e.gc_leg w,
    add_zero,zero_add]
  rw [tab_legC A B C W U w hc.1 hc.2 hm,hv]

theorem column_legA (A B C : L) (W U : Finset L)
    (hi : i ∈ Set.Icc (1:ℝ) h) (hj : j ∈ Set.Icc (1:ℝ) h) (hr : r ∈ Set.Icc (1:ℝ) h)
    (hd : bit U A ≠ bit U B → i ≤ s) (w : Bary x 0 z) (hxz : z ≤ x) :
    tabulate A B C U (colA s h a b x 0 z) (colA s h a b 0 x z) (colC s h a b x 0 z)
      (splitA s h a b i j r x 0 z) (splitA s h a b j i r 0 x z)
      (splitC s h a b i j r x 0 z) (chi W U) =
      x*bit U A + z*bit U C +
        chi W U * ((1-2*bit U A)*max 0 (x-D i h b*z)) := by
  have t : (1:ℝ) ∈ Set.Icc 1 h := ⟨le_rfl,p.long_one⟩
  have b₀ := p.inactive_A t w.x0 w.z0 (add_nonneg w.x0 w.z0)
  have b₁ := p.inactive_A hj w.x0 w.z0 (add_nonneg w.x0 w.z0)
  have c₀ := inactive_C (b:=b) t w.x0 w.y0 (by simpa using hxz : z ≤ x+0)
  have c₁ := inactive_C (b:=b) hr w.x0 w.y0 (by simpa using hxz : z ≤ x+0)
  have e := p.baseShape
  have ha := p.JA_bound hi x w.y0 w.z0
  have hp := p.JP_bound hi x 0 w.z0
  have hm : JA s h a b 1 x 0 z + JP s h b 1 x 0 z ≤ x-z := by
    simpa only [sub_zero,max_eq_right (sub_nonneg.mpr hxz)] using
      JA_add_JP_le p.short_pos p.aq h b 1 x 0 z
  have hv : x-z-JP s h b i x 0 z-JA s h a b i x 0 z = max 0 (x-D i h b*z) := by
    rw [show x-z-JP s h b i x 0 z-JA s h a b i x 0 z =
      x-z-(JA s h a b i x 0 z + JP s h b i x 0 z) by ring,
      JA_add_JP p.short_pos p.aq,mul_zero,sub_zero,max_eq_right (sub_nonneg.mpr hxz)]
    ring
  have hP : JP s h b 1 x 0 z = x-z-max 0 (x-D s h b*z) := by
    rw [JP,max_eq_right p.s1,sub_zero,max_eq_right (sub_nonneg.mpr hxz)]
  have hga : GA (Real.sqrt 3*(alt s h/s)-1/2) (D s h b) (2*clipC s h b) x 0 z =
      z + JP s h b 1 x 0 z := by
    rw [e.ga_leg w,max_eq_left (le_min (le_mul_of_one_le_left w.z0 e.l1) hxz),hP]
    rcases le_total (D s h b*z) x with hl|hl
    · rw [min_eq_left hl,max_eq_right (sub_nonneg.mpr hl)]
      ring
    · rw [min_eq_right hl,max_eq_left (sub_nonpos.mpr hl)]
      ring
  have hgb : GA (Real.sqrt 3*(alt s h/s)-1/2) (D s h b) (2*clipC s h b) 0 x z =
      x-z-JP s h b 1 x 0 z := by
    rw [Shape.gb_leg w,max_eq_left ((sub_nonpos.mpr hxz).trans (le_max_left _ _)),hP]
    ring
  simp only [colA,colC,splitA,splitC,b₀.1,b₀.2,b₁.1,b₁.2,c₀,c₁,
    jc_swap (x:=0) (y:=x),e.fa_leg w,e.fb_leg w,e.fc_leg w,hga,hgb,e.gc_leg w,add_zero]
  rw [tab_legA A B C W U w ha.1 ha.2 hm hp.1 hp.2 (fun hv' => p.jp_full (hd hv') x 0 z),hv]

end GP.Even.PairData
