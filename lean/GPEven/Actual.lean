import GPEven.Plot
import GP.Rename

/-! An arbitrary connected finite union, including all requested points
of subdivision, is represented exactly by a finite connected graph. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST
theorem actual_plot {ι : Type} (F : Finset ι) (a b : ι → Plane)
    (hc : IsConnected (rodUnion F a b)) (K : Finset Plane)
    (hk : ∀ p ∈ K, p ∈ rodUnion F a b) :
    ∃ V E, K ⊆ V ∧ Ends V E ∧ Linked V E ∧ plot V E id = rodUnion F a b ∧
      total E id ≤ ∑ j ∈ F, dist (a j) (b j) := by
  classical
  obtain ⟨V,hV,hKV,hmeet⟩ := Geometric.samples F a b K hk
  have ha (i) (hi : i ∈ F) := (hV i hi).1
  have hall (i) : ∃ E, i ∈ F → GTree (V i) E ∧ total E id ≤ dist (a i) (b i) := by
    by_cases hi : i ∈ F
    · obtain ⟨E,hE⟩ := Geometric.segment_tree (ha i hi) (hV i hi).2.2
      exact ⟨E,fun _ => hE⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  choose E hE using hall
  have ht (i) (hi : i ∈ F) := (hE i hi).1
  have hl := Geometric.merge hc ha hmeet ht
  have hend : Ends (F.biUnion V) (F.biUnion E) := by
    intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    obtain ⟨hp,hq⟩ := (ht i hi).rodEnds e he
    exact ⟨subset_biUnion_of_mem V hi hp,subset_biUnion_of_mem V hi hq⟩
  refine ⟨_,_,hKV,hend,hl,?_,(Geometric.union_total F E).trans
    (sum_le_sum (fun i hi => (hE i hi).2))⟩
  have hs (i) (hi : i ∈ F) : plot (V i) (E i) id = segment ℝ (a i) (b i) :=
    plot_segment_eq (ht i hi) (ha _ hi) (hV i hi).2.1 (hV i hi).2.2
  ext p
  rw [mem_rodUnion]
  constructor
  · intro hp
    rcases mem_plot.mp hp with ⟨x,hx,rfl⟩|⟨e,he,hp⟩
    · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact ⟨i,hi,(hV i hi).2.2 x hx⟩
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact ⟨i,hi,by rw [← hs i hi]; exact plot_segment he hp⟩
  rintro ⟨i,hi,hp⟩
  rw [← hs _ hi] at hp
  rcases mem_plot.mp hp with ⟨x,hx,rfl⟩|⟨e,he,hp⟩
  · exact plot_point (subset_biUnion_of_mem V hi hx)
  exact plot_segment (subset_biUnion_of_mem E hi he) hp

end GP.Even
