import GPEven.MoveSector

/-! Local multiplicities of a common face on the two sides of a leaf. -/
noncomputable section
namespace GP.Even.Sector
open GP135 Motion Finset Filter Topology Wind Wind.Chart
open scoped RealInnerProductSpace Classical

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {D : Chart s E x} {A : Tag s E} {i : L} {q : Plane}
  {l : Plane →ₗ[ℝ] ℝ} {r : ℝ}

def sideHits (D : Chart s E x) (A : Tag s E) (i : L) (l : Plane →ₗ[ℝ] ℝ) :
    Finset (↥E × Bool) := univ.filter fun p => D.Hit A i p ∧ 0 < l (ray x i p.1)

theorem blocker (hn : (sideHits D A i l).card ≤ 1) (hl : l q = 0) (hq : q ≠ 0) :
    ∃ g : Plane →ₗ[ℝ] ℝ, 0 < g q ∧
      ∀ p, D.Hit A i p → 0 < l (ray x i p.1) → g (ray x i p.1) = 0 := by
  let f := innerₗ Plane q
  have hf : 0 < f q := by
    change 0 < ⟪q,q⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hq)
  by_cases he : (sideHits D A i l).Nonempty
  · obtain ⟨p,hp⟩ := he
    let d := ray x i p.1
    have hd : 0 < l d := (mem_filter.mp hp).2.2
    refine ⟨(l d) • f - (f d) • l,?_,?_⟩
    · simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hl,mul_zero,sub_zero]
      exact mul_pos hd hf
    intro b hb hb'
    have hm : b ∈ sideHits D A i l := mem_filter.mpr ⟨mem_univ _,hb,hb'⟩
    rw [card_le_one.mp hn b hm p hp]
    simp only [d,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm,sub_self]
  exact ⟨f,hf,fun p hp hp' => False.elim (he ⟨p,mem_filter.mpr ⟨mem_univ _,hp,hp'⟩⟩)⟩

theorem both_hits (hi : i ∈ s) (hq : q ≠ 0) (hl : l q = 0)
    (hpos : ∃ e : ↥E, Touch i e ∧ 0 < l (ray x i e))
    (ha : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x i + t • q ∈ D.carrier A ∧ x i - t • q ∈ D.carrier A) :
    2 ≤ (sideHits D A i l).card := by
  by_contra! hn
  obtain ⟨g,hg,hline⟩ := blocker (D := D) (A := A) (i := i) (l := l) (by omega) hl hq
  obtain ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp (near_vertex D.G hi)
  obtain ⟨t,ht,ht',hp,hm⟩ := positive_small (small_step (x i) q hr)
  have hpm := ha t ⟨ht,ht'⟩
  rw [neg_smul,← sub_eq_add_neg] at hm
  have every (w : Plane) (hw : w ∈ Metric.ball (x i) r) (hwo : ¬ OnDrawing s E x w)
      (hwl : 0 < l (w - x i)) : w ∈ D.carrier A := by
    rcases le_total 0 (g (w - x i)) with h|h
    · apply propagate (fun hw => hv hw) hline hp hpm.1 _ _ hw hwo hwl h
      · simp [hl]
      simp [mul_pos ht hg]
    have hline' : ∀ p, D.Hit A i p → 0 < l (ray x i p.1) → (-g) (ray x i p.1) = 0 := by
      intro p h' hh
      simp [hline _ h' hh]
    apply propagate (fun hw => hv hw) hline' hm hpm.2 _ _ hw hwo hwl (by simpa using h)
    · simp [sub_eq_add_neg,hl]
    simp [sub_eq_add_neg,mul_pos ht hg]
  obtain ⟨e,he,hp'⟩ := hpos
  obtain ⟨u,hu,hu',hb,_⟩ := positive_small (small_step (x i) (ray x i e) hr)
  obtain ⟨a,ha',heq⟩ := ray_backward (x := x) he ⟨hu,hu'⟩
  have hm' : point x e a ∈ Metric.ball (x i) r := by rw [heq]; exact hb
  have hl' : 0 < l (point x e a - x i) := by
    rw [heq,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact mul_pos hu hp'
  have hn' : ∀ᶠ w in 𝓝 (point x e a), w ∈ Metric.ball (x i) r ∧ 0 < l (w - x i) := by
    have hc : ContinuousAt (fun w : Plane => l (w - x i)) (point x e a) :=
      l.continuous_of_finiteDimensional.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    exact (show ∀ᶠ w in 𝓝 (point x e a), w ∈ Metric.ball (x i) r from
      Metric.isOpen_ball.mem_nhds hm').and (continuousAt_const.eventually_lt hc hl')
  have hh (b : Bool) : (e,b) ∈ sideHits D A i l := by
    obtain ⟨w,hw,hb',hlw⟩ := ((mem_closure_iff_frequently.mp
      (D.closure_side_open e b ha')).and_eventually hn').exists
    exact mem_filter.mpr ⟨mem_univ _,⟨hw.2.symm.trans (every w hb' hw.1 hlw).2,he⟩,hp'⟩
  exact (not_lt_of_ge (show 2 ≤ (sideHits D A i l).card from
    one_lt_card.mpr ⟨_,hh true,_,hh false,by simp⟩)) hn

end GP.Even.Sector
