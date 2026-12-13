import GP.Attach
import GPEven.Original
import GP.Real
import GPEven.ZigTasks

/-!
## Attainment without an existence assumption for Steiner trees

Prune to at most twice the number of terminals, then place every node
in a ball about one prescribed point. Allow coincident coordinates in
the compact set. Convert the minimum back to a finite geometric union.
-/

noncomputable section
namespace GP.Even
open GP135 Finset MST

private def shortCosts (X : Finset Plane) (c : Plane) : Set ℝ :=
  let N := range (2 * X.card)
  ⋃ V : ↥N.powerset, ⋃ E : ↥(N ×ˢ N).powerset, (total E.val) ''
    ({z | ∀ i, z i ∈ Metric.closedBall c (M X)} ∩
     {z | GTree V.val E.val ∧ X ⊆ V.val.image z})

private theorem compact_short (X : Finset Plane) (c : Plane) :
    IsCompact (shortCosts X c) := by
  apply isCompact_iUnion
  intro V
  apply isCompact_iUnion
  intro E
  apply IsCompact.image
  · refine (isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)).inter_right ?_
    refine (isClosed_const (p := GTree V.val E.val)).inter ?_
    simp only [Finset.subset_iff,mem_image]
    apply Scheme.closedAll
    intro p
    apply Scheme.closedAll
    intro _
    rw [show {z : ℕ → Plane | ∃ i ∈ V.val, z i = p} =
      ⋃ i ∈ V.val, {z | z i = p} from by ext; simp]
    exact isClosed_biUnion_finset (fun i _ => isClosed_eq (continuous_apply i) continuous_const)
  exact continuous_finset_sum _ fun e _ => (continuous_apply e.1).dist (continuous_apply e.2)

variable {X Y : Finset Plane} {c : Plane}

private theorem short_of_tree {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → Plane}
    (hc : c ∈ X) (hV : V.card ≤ 2 * X.card) (t : GTree V E) (hs : X ⊆ V.image z)
    (hl : total E z ≤ M X) : total E z ∈ shortCosts X c := by
  obtain ⟨φ,w,hw,hφ,hV'⟩ := finite_numbering V
  let y (i : ℕ) := if i ∈ V.image φ then z (w i) else c
  have hy (i) (hi : i ∈ V) : y (φ i) = z i := by
    simp only [y,if_pos (mem_image_of_mem _ hi),hw _ hi]
  have hsub : V.image φ ⊆ range (2*X.card) := by rw [hV']; exact range_mono hV
  have t' := t.reindex hφ
  have hes : remap φ E ⊆ range (2*X.card) ×ˢ range (2*X.card) :=
    fun e he => mem_product.mpr ⟨hsub (t'.rodEnds e he).1,hsub (t'.rodEnds e he).2⟩
  refine Set.mem_iUnion.mpr ⟨⟨_,mem_powerset.mpr hsub⟩,Set.mem_iUnion.mpr
    ⟨⟨_,mem_powerset.mpr hes⟩,y,⟨?_,t',?_⟩,?_⟩⟩
  · intro j
    rw [Metric.mem_closedBall]
    by_cases hj : j ∈ V.image φ
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨k,hk,hkc⟩ := mem_image.mp (hs hc)
      rw [hy _ hi,← hkc]
      exact (t.dist_le_total z i hi k hk).trans hl
    simpa only [y,if_neg hj,dist_self] using M_nonneg X
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs h)
    exact mem_image.mpr ⟨_,mem_image_of_mem φ hi,hy _ hi⟩
  · change total (remap φ E) y = _
    rw [total_remap t.rodEnds hφ]
    exact sum_congr rfl fun e he => congrArg₂ dist (hy _ (t.rodEnds e he).1) (hy _ (t.rodEnds e he).2)

private theorem short_compare (hc : c ∈ X) (hs : X ⊆ Y) (hl : M Y ≤ M X) :
    ∃ d ∈ shortCosts X c, d ≤ M Y := by
  obtain ⟨E,t,hE⟩ := M_attained ⟨c,hs hc⟩
  obtain ⟨r,hr,_,hx,hk,hm,_,hT⟩ := terminal_trial ⟨c,hc⟩ hs t
  obtain ⟨V,F,hkV,t',hlen,_,hir⟩ := reduce_rods hr.marked hr.sub hr.ends hr.link r.z
  have hV : V.card ≤ 2 * X.card := by
    rw [← hk]; exact hir.bound t' hr.marked hkV
  have hsub : X ⊆ V.image r.z := by
    intro p hp
    obtain ⟨k,hk,hp',_⟩ := hm ⟨p,hp⟩
    exact mem_image.mpr ⟨k,hkV hk,by rw [hr.placed _ hk,hp',Pin.vertex_pt,hx]⟩
  have he : total F r.z ≤ M Y := hlen.trans_eq (hT.trans hE)
  exact ⟨_,short_of_tree hc hV t' hsub (he.trans hl),he⟩

theorem S_attained (hX : 2 ≤ X.card) : (optima X).Nonempty := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨e,he,he'⟩ := short_compare hc (Subset.refl X) le_rfl
  obtain ⟨a,ha,hmin⟩ := (compact_short X c).exists_isMinOn ⟨e,he⟩ continuous_id.continuousOn
  have ha' : a ≤ S X := by
    apply le_S
    intro Y hy
    by_cases hl : M Y ≤ M X
    · obtain ⟨d,hd,hd'⟩ := short_compare hc hy hl
      exact (hmin hd).trans hd'
    exact (hmin he).trans (he'.trans (le_of_not_ge hl))
  obtain ⟨V,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨E,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨z,⟨_,t,hs⟩,rfl⟩ := ha
  have hv : 2 ≤ V.val.card := hX.trans ((card_le_card hs).trans card_image_le)
  have heq := plot_eq_rodUnion t hv z
  refine ⟨plot V.val E.val z, ℕ × ℕ,E.val,(fun e => z e.1),(fun e => z e.2),
    heq.symm,plot_connected t z,?_,le_antisymm ha' ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hp)
    exact plot_point hi
  exact graph_S_le (card_pos.mp (by omega)) t.rodEnds t.connected.linked hs

theorem norm_attain : NormAttain := by
  intro L _ _ u x hn _ _ hx
  have hs : Spaced u univ x := fun i _ j _ => hx i j
  apply S_attained
  rw [card_image_of_injOn hs.injOn,card_univ]
  omega

end GP.Even
