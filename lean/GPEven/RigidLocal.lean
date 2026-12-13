import GPEven.RigidMetric

/-! # Saturation at both ends of a chord

The directional estimate is local and one-sided. Equality on the full
chord forces equality on every initial subchord by the global Lipschitz
inequality. This works from either endpoint, with the same group. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {x y z X Y Z s h t σ : ℝ}

theorem mixR_nonneg (hx : 0 ≤ x) (hX : 0 ≤ X) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ mixR x X t := by
  rw [mixR,show x+t*(X-x)=(1-t)*x+t*X by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hX)

theorem Bary.mixed (h0 : Bary x y z) (h1 : Bary X Y Z) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Bary (mixR x X t) (mixR y Y t) (mixR z Z t) := by
  refine ⟨mixR_nonneg h0.x0 h1.x0 ht,mixR_nonneg h0.y0 h1.y0 ht,
    mixR_nonneg h0.z0 h1.z0 ht,?_⟩
  unfold mixR
  linear_combination (1-t)*h0.add + t*h1.add

theorem faceDX_symm (s x y X Y : ℝ) : faceDX s X Y x y = -faceDX s x y X Y := by
  unfold faceDX
  ring

theorem faceDY_symm (s h z Z : ℝ) : faceDY s h Z z = -faceDY s h z Z := by
  unfold faceDY
  ring

theorem faceDist_symm (s h x y z X Y Z : ℝ) :
    faceDist s h X Y Z x y z = faceDist s h x y z X Y Z := by
  rw [faceDist,faceDist,faceDX_symm s x y,faceDY_symm s h z,neg_sq,neg_sq]

theorem faceDist_sq (s h x y z X Y Z : ℝ) : faceDist s h x y z X Y Z^2 =
    faceDX s x y X Y ^ 2 + faceDY s h z Z ^ 2 := by
  rw [faceDist,Real.sq_sqrt (by positivity)]

theorem faceDist_tail (s h x y z X Y Z : ℝ) (ht : t ≤ 1) :
    faceDist s h (mixR x X t) (mixR y Y t) (mixR z Z t) X Y Z =
      (1-t)*faceDist s h x y z X Y Z := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (sub_nonneg.mpr ht)
    (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  have hx : faceDX s (mixR x X t) (mixR y Y t) X Y = (1-t)*faceDX s x y X Y := by
    unfold faceDX mixR
    ring
  have hy : faceDY s h (mixR z Z t) Z = (1-t)*faceDY s h z Z := by
    unfold faceDY mixR
    ring
  rw [hx,hy,mul_pow,mul_pow,mul_add]

theorem saturation_eq {gx gy dx dy d : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : 0 < d) (hsq : d^2 = dx^2 + dy^2)
    (hh : d ≤ σ*(gx*dx + gy*dy)) (hn : gx^2 + gy^2 ≤ 1) :
    gx^2 + gy^2 = 1 ∧ dx = σ*d*gx ∧ dy = σ*d*gy := by
  have he : (dx - σ*d*gx)^2 + (dy - σ*d*gy)^2 ≤ 0 := by
    have hs : (dx - σ*d*gx)^2 + (dy - σ*d*gy)^2 =
        dx^2 + dy^2 - 2*d*(σ*(gx*dx + gy*dy)) + d^2*(gx^2 + gy^2) := by
      rcases hσ with rfl|rfl <;> ring
    rw [hs,← hsq]
    linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg d),
      mul_le_mul_of_nonneg_left hh hd.le]
  have hx : dx = σ*d*gx := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [he,sq_nonneg (dy-σ*d*gy)]) (sq_nonneg _)))
  have hy : dy = σ*d*gy := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [he,sq_nonneg (dx-σ*d*gx)]) (sq_nonneg _)))
  refine ⟨?_,hx,hy⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
  rw [mul_one]
  rw [hx,hy] at hsq
  rcases hσ with rfl|rfl <;> linarith only [hsq]


variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {A B C : L}
  {W U : Finset L}

theorem FaceLip.signed (hl : FaceLip u v W A B C)
    (h0 : Bary x y z) (h1 : Bary X Y Z) (hσ : σ = 1 ∨ σ = -1) :
    σ*(faceF u v W A B C X Y Z U - faceF u v W A B C x y z U) ≤
      faceDist (u.d A B) (u.d A C) x y z X Y Z := by
  rcases hσ with rfl|rfl
  · rw [one_mul]
    exact hl h0 h1 U
  rw [neg_one_mul,neg_sub,faceDist_symm]
  exact hl h1 h0 U

theorem FaceLocal.saturated (h : FaceLocal u v W A B C x y z X Y Z U)
    (hl : FaceLip u v W A B C) (h0 : Bary x y z) (h1 : Bary X Y Z)
    (hσ : σ = 1 ∨ σ = -1)
    (hd : 0 < faceDist (u.d A B) (u.d A C) x y z X Y Z)
    (he : σ*(faceF u v W A B C X Y Z U - faceF u v W A B C x y z U) =
      faceDist (u.d A B) (u.d A C) x y z X Y Z) :
    ∃ gx gy,
      faceDX (u.d A B) x y X Y = σ*faceDist (u.d A B) (u.d A C) x y z X Y Z*gx ∧
      faceDY (u.d A B) (u.d A C) z Z = σ*faceDist (u.d A B) (u.d A C) x y z X Y Z*gy ∧
      Critical u v A B C ∧ (SingleTurn u v W A B C x y z U gx gy ∨
       SingleTurn u v W A B C x y z Uᶜ (-gx) (-gy)) := by
  obtain ⟨gx,gy,ε,hε,hm,hn,hs⟩ := h
  let t := min ε 1
  have ht : 0 < t := lt_min hε zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  have hr := hm t ⟨ht.le,min_le_left _ _⟩
  have hq := hl.signed (U:=U) (h0.mixed h1 ⟨ht.le,ht'⟩) h1 hσ
  rw [faceDist_tail _ _ _ _ _ _ _ _ ht'] at hq
  have hb : faceDist (u.d A B) (u.d A C) x y z X Y Z ≤
      σ*(gx*faceDX (u.d A B) x y X Y + gy*faceDY (u.d A B) (u.d A C) z Z) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [he,hq,congrArg (fun m : ℝ => σ*m) hr]
  obtain ⟨h1',hx,hy⟩ := saturation_eq hσ hd (faceDist_sq _ _ _ _ _ _ _ _) hb hn
  exact ⟨gx,gy,hx,hy,hs h1'⟩

/-- Forward and reverse applications force the very same gradient. -/
theorem FaceLocalAll.saturated (h : FaceLocalAll u v W A B C)
    (hl : FaceLip u v W A B C) (h0 : Bary x y z) (h1 : Bary X Y Z)
    (hd : 0 < faceDist (u.d A B) (u.d A C) x y z X Y Z)
    (he : faceF u v W A B C X Y Z U - faceF u v W A B C x y z U =
      faceDist (u.d A B) (u.d A C) x y z X Y Z) :
    ∃ gx gy,
      faceDX (u.d A B) x y X Y = faceDist (u.d A B) (u.d A C) x y z X Y Z*gx ∧
      faceDY (u.d A B) (u.d A C) z Z = faceDist (u.d A B) (u.d A C) x y z X Y Z*gy ∧
      Critical u v A B C ∧ (SingleTurn u v W A B C x y z U gx gy ∨
       SingleTurn u v W A B C x y z Uᶜ (-gx) (-gy)) ∧
      (SingleTurn u v W A B C X Y Z U gx gy ∨
       SingleTurn u v W A B C X Y Z Uᶜ (-gx) (-gy)) := by
  obtain ⟨a,b,hx,hy,hc,hp⟩ := (h h0 h1 U).saturated hl h0 h1 (Or.inl rfl)
    hd (by rw [one_mul,he])
  rw [one_mul] at hx hy
  obtain ⟨c,d,hx',hy',_,hq⟩ := (h h1 h0 U).saturated hl h1 h0 (Or.inr rfl)
    (by rw [faceDist_symm]; exact hd) (by rw [neg_one_mul,neg_sub,he,faceDist_symm])
  rw [faceDX_symm,faceDist_symm,neg_one_mul,neg_mul,neg_inj] at hx'
  rw [faceDY_symm,faceDist_symm,neg_one_mul,neg_mul,neg_inj] at hy'
  have hac := mul_left_cancel₀ hd.ne' (hx.symm.trans hx')
  have hbd := mul_left_cancel₀ hd.ne' (hy.symm.trans hy')
  subst c d
  exact ⟨a,b,hx,hy,hc,hp,hq⟩

end GP.Even
