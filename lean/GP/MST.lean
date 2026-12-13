import GP.MSTCount
import GP.Layers

/-! The labels are precisely the original points. The complete graph used
to compute the bottleneck contains no vertices outside the original set. -/

noncomputable section
namespace GP
open GP135 Finset MST

def geoUltra (X : Finset Plane) : Ultra ↥X where
  d i j := bottleneck (X ×ˢ X) i.val j.val
  self i := bottleneck_self _ _
  symm i j := (connected_complete X _ i.property _ j.property).bottleneck_symm
  pos := by
    intro i j h
    exact (connected_complete X _ i.property _ j.property).bottleneck_pos (mt Subtype.ext h)
  tri i j k := (connected_complete X _ i.property _ k.property).bottleneck_triangle
    (connected_complete X _ k.property _ j.property)

variable {X : Finset Plane} {E : Finset (Plane × Plane)}

theorem geoUltra_isLeast (i j : X) :
    IsLeast {w : ℝ | ∃ V ⊆ X, Route (X ×ˢ X) i.val j.val V w} ((geoUltra X).d i j) := by
  obtain ⟨V,p⟩ := (connected_complete X _ i.property _ j.property).optimal
  refine ⟨⟨V,p.vertices i.property (Subset.refl _),p⟩,?_⟩
  rintro _ ⟨_,_,r⟩
  exact r.minimal

theorem geoUltra_le (i j : X) : (geoUltra X).d i j ≤ dist i.val j.val :=
  Adj.bottleneck_le (Or.inl (mem_product.mpr ⟨i.property,j.property⟩))

theorem geoSpaced (X : Finset Plane) :
    Spaced (geoUltra X) univ (fun i => i.val) :=
  fun i _ j _ => geoUltra_le i j

theorem geoUltra_tree_path (t : Spanning X E) (hmin : length E = M X)
    (i j : X) {V : Finset Plane} {w : ℝ} (p : Route E i.val j.val V w) :
    w = (geoUltra X).d i j :=
  p.mst_max t hmin i.property j.property

theorem geoUltra_threshold (t : Spanning X E) (hmin : length E = M X)
    (i j : X) {h : ℝ} (hh : 0 ≤ h) :
    (geoUltra X).d i j ≤ h ↔ Reach (thin E h) i.val j.val :=
  t.threshold hmin i.property j.property hh

theorem geoUltra_edge (t : Spanning X E) (hmin : length E = M X)
    (e : Plane × Plane) (he : e ∈ E) :
    weight e = (geoUltra X).d ⟨e.1,(mem_product.mp (t.valid he)).1⟩
      ⟨e.2,(mem_product.mp (t.valid he)).2⟩ :=
  t.edge_eq hmin he

theorem geoUltra_count (hX : X.Nonempty) (t : Spanning X E)
    (hmin : length E = M X) {h : ℝ} (hh : 0 ≤ h) :
    ((geoUltra X).classes h).card = (E.filter fun e => h < weight e).card + 1 := by
  let f (x : Plane) := if hx : x ∈ X then (geoUltra X).cls h ⟨x,hx⟩ else ∅
  have hf (x : Plane) (hx : x ∈ X) : f x = (geoUltra X).cls h ⟨x,hx⟩ := dif_pos hx
  have hcls : (geoUltra X).classes h = X.image f := by
    ext C
    rw [Ultra.classes,mem_image,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,i.property,hf _ i.property⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,mem_univ _,(hf x hx).symm⟩
  rw [hcls]
  apply t.count_components hmin hX hh f
  intro i hi j hj
  rw [hf i hi,hf j hj]
  exact (geoUltra X).cls_eq_iff hh _ _

theorem geoUltra_layer (hX : X.Nonempty) (t : Spanning X E)
    (hmin : length E = M X) (h : ℝ) (hh : 0 ≤ h) :
    (geoUltra X).layer h = ∑ e ∈ E, if h < weight e then (1 : ℝ) else 0 := by
  rw [Ultra.layer,geoUltra_count hX t hmin hh,sum_boole,Nat.cast_add,Nat.cast_one]
  exact add_sub_cancel_right _ _

/-- Integration uses the independent finite level sum from §1. Equal weights
produce several summands, even though levels form a set. -/
theorem geoUltra_H_eq_M (hX : X.Nonempty) : (geoUltra X).H = M X := by
  obtain ⟨E,t,hmin⟩ := M_attained hX
  change length E = M X at hmin
  refine Eq.trans ?_ hmin
  apply (geoUltra X).H_eq_sum_of_layer E weight _ (geoUltra_layer hX t.spanning hmin)
  intro e he
  rw [geoUltra_edge t.spanning hmin e he]
  exact (geoUltra X).d_mem_levels _ _

end GP
