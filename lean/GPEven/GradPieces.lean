import GPEven.GradDrop

/-! # Inner and outer one-sided pieces of the positive-part differences -/
noncomputable section
namespace GP.Even.Slope
open GP135

theorem Flat.part {v : Speed} {f g j : ℝ → ℝ} {a b c d : ℝ}
    (hf : Flat v f a b) (hg : Flat v g c d)
    (he : ∀ t, j t = max 0 (f t)-max 0 (g t)) (hn : Soon fun t => 0 ≤ j t) :
    Flat v j 0 0 ∨
    ((Soon fun t => 0 ≤ f t) ∧ Flat v j a b) ∨ Flat v j (a-c) (b-d) := by
  rcases hf.compare (Flat.const _ 0) with h|h
  · apply Or.inl
    exact (Flat.const _ 0).congr (hn.both h fun t hp hi =>
      le_antisymm hp (by rw [he,max_eq_left hi]; exact sub_le_self _ (le_max_left _ _)))
  rcases hg.compare (Flat.const _ 0) with k|k
  · exact Or.inr (Or.inl ⟨h,hf.congr (h.both k fun _ hi hk => by
      rw [he,max_eq_right hi,max_eq_left hk,sub_zero])⟩)
  · exact Or.inr (Or.inr ((hf.sub hg).congr (h.both k fun _ hi hk => by
      rw [he,max_eq_right hi,max_eq_right hk])))

namespace Walk
variable {s h a b k : ℝ} {d : PairData s h a b k}
  (w : Walk d.params)


theorem partA (l : Low s h a b k) :
    Flat w.v (w.blockA l.t) 0 0 ∨
    ((Soon fun t => w.y t ≤ w.x t-d.params.D*w.z t) ∧
      Flat w.v (w.blockA l.t) (-2) (-(d.params.R-d.params.u))) ∨
    (l.t < s ∧ Flat w.v (w.blockA l.t)
      (d.params.T*l.kDrop) (d.params.T*(l.jDrop-d.params.u*l.kDrop))) := by
  rcases lt_or_ge l.t s with ht|ht
  case inr =>
    apply Or.inl
    exact (Flat.const _ 0).congr (Soon.all fun t => by
      rw [blockA,JA,min_eq_right ht,D_diag d.short_pos d.aq,one_mul,sub_self])
  have hf := (w.dx.sub w.dy).sub (w.dz.scale d.params.D)
  have hg := (w.dx.sub (w.dy.scale (D l.t s a))).sub (w.dz.scale (D l.t h b))
  have hn : Soon fun t => 0 ≤ w.blockA l.t t :=
    w.bary.imp fun _ h₀ => JA_nonneg d.short_pos d.sh l.positive _ _ _ h₀.y0 h₀.z0
  rcases hf.part hg (j := w.blockA l.t) (fun _ => by
      rw [blockA,JA,min_eq_left ht.le,d.params_D]) hn with e|⟨e,f⟩|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨e.imp fun _ hi => by linarith only [hi],
      f.cast (by ring) (by linarith only [d.params.D_eq])⟩)
  · refine Or.inr (Or.inr ⟨ht,e.cast ?_ ?_⟩)
    · rw [l.k_scale d]
      ring
    · rw [l.ji_scale d,d.params_D]
      ring

theorem partC (l : Cut h b k) :
    Flat w.v (w.blockC l.t) 0 0 ∨ Flat w.v (w.blockC l.t) 0 (4*d.params.u) ∨
    Flat w.v (w.blockC l.t) 0 (-(d.params.T*l.vDrop s)) := by
  have hf := w.dz.sub (w.dx.add w.dy)
  have hg := w.dz.sub ((w.dx.add w.dy).scale (D l.t h b))
  have hn : Soon fun t => 0 ≤ w.blockC l.t t :=
    w.bary.imp fun _ h₀ => JC_nonneg l.positive l.th _ _ h₀.x0 h₀.y0
  rcases hf.part hg (j := w.blockC l.t) (fun _ => rfl) hn with e|⟨_,f⟩|e
  · exact Or.inl e
  · exact Or.inr (Or.inl (f.cast (by ring) (by ring)))
  · refine Or.inr (Or.inr (e.cast (by ring) ?_))
    rw [Cut.vDrop,scaled_vertical d]
    ring


theorem partAP (l : Low s h a b k) :
    Flat w.v (w.blockAP l.t) 0 0 ∨
    ((Soon fun t => w.y t ≤ w.x t) ∧ Flat w.v (w.blockAP l.t) (-2) (-2*d.params.u)) ∨
    (s ≤ l.t ∧ Flat w.v (w.blockAP l.t) 0 (d.params.T*l.pDrop)) ∨
    (l.t < s ∧ Flat w.v (w.blockAP l.t)
      (d.params.T*l.kDrop) (d.params.T*(l.iDrop+d.params.u*l.kDrop))) := by
  have hf := (w.dx.sub w.dy).sub w.dz
  have hg := (w.dx.sub (w.dy.scale (D (min l.t s) s a))).sub (w.dz.scale (D l.t h b))
  have hn : Soon fun t => 0 ≤ w.blockAP l.t t := w.bary.imp fun _ h₀ =>
    add_nonneg (JA_nonneg d.short_pos d.sh l.positive _ _ _ h₀.y0 h₀.z0)
      (JP_nonneg d.short_pos d.sh l.th _ _ _ h₀.z0)
  rcases hf.part hg (j := w.blockAP l.t) (fun _ => JA_add_JP d.short_pos d.aq _ _ _ _ _ _) hn
      with e|⟨e,f⟩|e
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨w.bary.both e fun _ hi hj => by linarith only [hi.z0,hj],
      f.cast (by ring) (by ring)⟩)
  · apply Or.inr
    apply Or.inr
    rcases lt_or_ge l.t s with ht|ht
    · refine Or.inr ⟨ht,e.cast ?_ ?_⟩
      · rw [l.k_scale d,min_eq_left ht.le]
        ring
      · rw [l.ik_scale d,min_eq_left ht.le]
        ring
    · refine Or.inl ⟨ht,e.cast ?_ ?_⟩
      · rw [min_eq_right ht,D_diag d.short_pos d.aq]
        ring
      · rw [Low.pDrop,scaled_vertical d,min_eq_right ht,D_diag d.short_pos d.aq]
        ring

end Walk
end GP.Even.Slope
