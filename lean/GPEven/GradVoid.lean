import GPEven.GradRows

/-! # Strictness of the common no-corner value in every direction -/
noncomputable section
namespace GP.Even.Slope

theorem Band.column {v : Speed} {l : ℝ} (u : ℝ → Col) (j : ℝ → Split)
    (hl : 0 ≤ l)
    (hf : Band v 5.25 (fun t => (u t).F-(u t).G))
    (hp : Band v l (fun t => (u t).pos-((j t).pos+(j t).neg)))
    (hn : Band v l (fun t => (u t).neg-((j t).pos+(j t).neg))) :
    Band v (5.25+l) (fun t => (u t).M (j t)) := by
  apply ((hf.add hn (by norm_num) hl).max (hf.neg.add hp (by norm_num) hl)).congr
  apply Soon.all
  intro t
  unfold Col.M
  congr 1 <;> ring

namespace Walk
variable {s h a b k : ℝ} {d : PairData s h a b k}
  (w : Walk d.params) (c : Cuts s h a b k)

theorem bandFG : Band w.v 5.25 (fun t => (w.rowA t).F-(w.rowA t).G) := by
  obtain ⟨x,y,hf,ef,_⟩ := w.FA_piece
  obtain ⟨X,Y,hg,eg,_⟩ := w.GA_piece
  refine ⟨x-X,y-Y,(hf.sub hg).congr ?_,(ef.diff eg).le⟩
  exact Soon.all fun _ => by rw [rowAF,rowAG]; rfl

theorem bandTopFG : Band w.v 5.25 (fun t => (w.rowC t).F-(w.rowC t).G) := by
  obtain ⟨x,y,hf,ef,_⟩ := w.FC_piece
  obtain ⟨X,Y,hg,eg,_⟩ := w.GC_piece
  refine ⟨x-X,y-Y,(hf.sub hg).congr ?_,(ef.diff eg).le⟩
  exact Soon.all fun _ => by rw [rowCF,rowCG]; rfl


theorem bandRowA :
    Band w.v (5.25+3.8*s) (fun t => (w.rowA t).M (w.partRowA c t)) := by
  have e : (1:ℝ) ∈ Set.Icc (1:ℝ) h := ⟨le_rfl,d.long_one⟩
  have f : h ∈ Set.Icc (1:ℝ) h := ⟨d.long_one,le_rfl⟩
  apply Band.column _ _ (by linarith only [d.s1]) w.bandFG
  · exact (w.smallTotal c false e f f).congr (Soon.all fun _ => by rw [rowAplus,partAsum])
  · exact (w.smallTotal c false f e e).congr (Soon.all fun _ => by rw [rowAminus,partAsum])

theorem bandRowC :
    Band w.v (5.25+3.8*s) (fun t => (w.rowC t).M (w.partRowC c t)) := by
  have e : (1:ℝ) ∈ Set.Icc (1:ℝ) h := ⟨le_rfl,d.long_one⟩
  have f : h ∈ Set.Icc (1:ℝ) h := ⟨d.long_one,le_rfl⟩
  apply Band.column _ _ (by linarith only [d.s1]) w.bandTopFG
  · exact (w.smallTotal c true f f e).congr (Soon.all fun _ => by rw [rowCplus,partCsum])
  · exact (w.smallTotal c true e e f).congr (Soon.all fun _ => by rw [rowCminus,partCsum])

theorem bandNone (i : ℝ) : Band w.v (5.25+3.8*s) (w.valueN c i) := by
  unfold valueN noAngle
  by_cases he : i = 0
  · simp only [he,if_pos]
    exact Band.zero _ _
  · simp only [if_neg he]
    exact (Band.zero _ _).max ((w.bandRowA c).max
      ((Band.flip (v := w.v) (w.flip.bandRowA c.flip)).max (w.bandRowC c)))

theorem rateNone (i : ℝ) :
    Rated w.v d.params (c.group d).xC (c.group d).yN (fun _ _ => False) (w.valueN c i) := by
  obtain ⟨x,y,hf,he⟩ := w.bandNone c i
  have ht := (c.group d).void_sq he
  exact ⟨x,y,hf,by linarith only [ht],fun eq => by linarith only [ht,eq]⟩

end Walk
end GP.Even.Slope
