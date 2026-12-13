import GPEven.Opt
import GP.Surgery
import GPEven.TwoPoints

/-! Exact images in §4.2. No multiplicity of rods is erased from the
input length. Dropping an edge of a connected graph preserves its image
when the extracted tree still has the full length. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST
variable {ι κ : Type} {V : Finset ι} {E F : Finset (ι × ι)} {z : ι → Plane} {p : Plane}

def plot (V : Finset ι) (E : Finset (ι × ι)) (z : ι → Plane) : Set Plane :=
  z '' (↑V : Set ι) ∪ rodUnion E (fun e => z e.1) (fun e => z e.2)

theorem mem_plot : p ∈ plot V E z ↔
    (∃ i ∈ V, z i = p) ∨ ∃ e ∈ E, p ∈ segment ℝ (z e.1) (z e.2) :=
  or_congr Iff.rfl mem_rodUnion

theorem plot_point {i : ι} (h : i ∈ V) : z i ∈ plot V E z :=
  Or.inl ⟨_,h,rfl⟩

theorem plot_segment {e : ι × ι} (h : e ∈ E) :
    segment ℝ (z e.1) (z e.2) ⊆ plot V E z :=
  fun _ hp => Or.inr (mem_rodUnion.mpr ⟨_,h,hp⟩)

theorem plot_adj {i j : ι} (h : Adj E i j) :
    segment ℝ (z i) (z j) ⊆ plot V E z := by
  rcases h with h|h
  · exact plot_segment h
  rw [segment_symm]
  exact plot_segment h

theorem plot_image [DecidableEq κ] (V : Finset ι) (E : Finset (ι × ι)) (φ : ι → κ)
    (y : κ → Plane) : plot (V.image φ) (remap φ E) y = plot V E (y ∘ φ) := by
  ext p
  simp only [mem_plot,remap,Finset.exists_mem_image,Function.comp_apply]

theorem plot_congr {y : ι → Plane} (he : Ends V E) (hy : ∀ i ∈ V, z i = y i) :
    plot V E z = plot V E y := by
  ext p
  rw [mem_plot,mem_plot]
  refine or_congr (exists_congr fun i => and_congr_right fun hi => ?_)
    (exists_congr fun e => and_congr_right fun hh => ?_)
  · rw [hy i hi]
  rw [hy _ (he e hh).1,hy _ (he e hh).2]

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem plot_subedges (hf : Subedges F E) : plot V F z ⊆ plot V E z := by
  intro p hp
  rcases mem_plot.mp hp with hv|⟨e,he,hp⟩
  · exact Or.inl hv
  exact plot_adj (hf _ he) hp

theorem plot_of_tree (he : Ends V E) (ht : GTree V F) (hs : Subedges F E)
    (hl : total E z ≤ total F z) : plot V F z = plot V E z := by
  refine Set.Subset.antisymm (plot_subedges hs) ?_
  obtain ⟨φ,hφ,hsub,hor⟩ := orient ht hs
  have hle : total (F.image φ) z = total F z := by
    unfold total
    rw [sum_image hφ]
    refine sum_congr rfl ?_
    intro e _
    rcases hor e with h|h
    · rw [h]
    · rw [h]
      exact dist_comm _ _
  have hh : ∑ e ∈ E \ F.image φ, dist (z e.1) (z e.2) = 0 := by
    have h := sum_sdiff hsub (f := fun e => dist (z e.1) (z e.2))
    apply le_antisymm _ (sum_nonneg fun _ _ => dist_nonneg)
    unfold total at hl hle
    linarith only [hl,hle,h]
  intro p hp
  rcases mem_plot.mp hp with hv|⟨e,hh',hp⟩
  · exact Or.inl hv
  by_cases hhf : e ∈ F.image φ
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp hhf
    rcases hor d with h|h
    · rw [h] at hp
      exact plot_segment hd hp
    rw [h,segment_symm] at hp
    exact plot_segment hd hp
  have hzero := (sum_eq_zero_iff_of_nonneg
    (fun e (_ : e ∈ E \ F.image φ) => (show 0 ≤ dist (z e.1) (z e.2) from dist_nonneg))).mp hh
    e (mem_sdiff.mpr ⟨hh',hhf⟩)
  rw [dist_eq_zero.mp hzero,segment_same,Set.mem_singleton_iff] at hp
  exact hp.symm ▸ plot_point (he e hh').2

theorem plot_grow (V : Finset ι) (E : Finset (ι × ι)) (a b : ι) (z : ι → Plane) :
    plot (insert b V) (insert (a,b) E) z = segment ℝ (z a) (z b) ∪ plot V E z := by
  unfold plot
  rw [rodUnion_insert,coe_insert,Set.image_insert_eq]
  ext p
  simp only [Set.mem_union,Set.mem_insert_iff]
  have h : p = z b → p ∈ segment ℝ (z a) (z b) :=
    fun hp => hp.symm ▸ right_mem_segment _ _ _
  tauto

theorem plot_connected (t : GTree V E) (z : ι → Plane) : IsConnected (plot V E z) := by
  induction t with
  | single a => simp [plot,rodUnion,isConnected_singleton]
  | @grow V E a b t ha hb ih =>
    rw [plot_grow]
    exact IsConnected.union ⟨z a,left_mem_segment _ _ _,plot_point ha⟩
      ((convex_segment _ _).isConnected ⟨_,left_mem_segment _ _ _⟩) ih

theorem plot_eq_rodUnion (t : GTree V E) (hv : 2 ≤ V.card) (z : ι → Plane) :
    plot V E z = rodUnion E (fun e => z e.1) (fun e => z e.2) := by
  apply Set.union_eq_self_of_subset_left
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨j,hj⟩ := card_pos.mp (t.degree_pos hv hi)
  apply mem_rodUnion.mpr
  rcases mem_neighbors.mp hj with h|h
  · exact ⟨_,h,left_mem_segment _ _ _⟩
  exact ⟨_,h,right_mem_segment _ _ _⟩

theorem split_segment {a p b : Plane} (hp : p ∈ segment ℝ a b) :
    segment ℝ a p ∪ segment ℝ p b = segment ℝ a b := by
  apply connected_segment
  · exact IsConnected.union ⟨p,right_mem_segment _ _ _,left_mem_segment _ _ _⟩
      ((convex_segment _ _).isConnected ⟨_,left_mem_segment _ _ _⟩)
      ((convex_segment _ _).isConnected ⟨_,left_mem_segment _ _ _⟩)
  · exact Or.inl (left_mem_segment _ _ _)
  · exact Or.inr (right_mem_segment _ _ _)
  exact Set.union_subset ((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hp)
    ((convex_segment _ _).segment_subset hp (right_mem_segment _ _ _))

theorem plot_segment_eq (t : GTree V E) {a b : ι} (ha : a ∈ V) (hb : b ∈ V)
    (hs : ∀ i ∈ V, z i ∈ segment ℝ (z a) (z b)) :
    plot V E z = segment ℝ (z a) (z b) := by
  apply connected_segment (plot_connected t z) (plot_point ha) (plot_point hb)
  intro p hp
  rcases mem_plot.mp hp with ⟨i,hi,rfl⟩ | ⟨e,he,hp⟩
  · exact hs i hi
  exact (convex_segment _ _).segment_subset (hs _ (t.rodEnds _ he).1)
    (hs _ (t.rodEnds _ he).2) hp

end GP.Even
