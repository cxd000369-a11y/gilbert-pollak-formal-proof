import GPEven.Tier
import GP.MST

/-! The cost at merge heights is the true minimum spanning tree cost for the
prescribed ultrametric. The prescribed minimum in the geometric case is the
true Euclidean minimum spacing. -/

noncomputable section
namespace GP
open GP135 Finset MST

namespace Ultra

variable {L : Type} (u : Ultra L)

/-- Metric structure used locally to apply the finite MST results. -/
def metric : MetricSpace L where
  dist := u.d
  dist_self := u.self
  dist_comm := u.symm
  dist_triangle i j k :=
    (u.tri i k j).trans (max_le (le_add_of_nonneg_right (u.nonneg j k))
      (le_add_of_nonneg_left (u.nonneg i j)))
  eq_of_dist_eq_zero := (u.d_eq_zero_iff _ _).mp

variable [Fintype L] [DecidableEq L]

theorem metric_bottleneck (i j : L) :
    letI := u.metric
    bottleneck (univ ×ˢ univ) i j = u.d i j := by
  letI := u.metric
  have hm : Adj (univ ×ˢ univ) i j := Or.inl (mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
  refine le_antisymm hm.bottleneck_le ?_
  suffices hb : ∀ {x y : L} {V : Finset L} {w : ℝ}, Route (univ ×ˢ univ) x y V w → u.d x y ≤ w by
    obtain ⟨_,hp⟩ := (Reach.step hm).optimal
    exact hb hp
  intro x y V w h
  induction h with
  | stay a => exact (u.self a).le
  | @edge a b c _ _ _ _ _ ih =>
    exact (u.tri a c b).trans (max_le_max le_rfl ih)

theorem H_isLeast [Nonempty L] :
    IsLeast {x : ℝ | ∃ E : Finset (L × L), Spanning univ E ∧
      (∑ e ∈ E, u.d e.1 e.2) = x} u.H := by
  letI := u.metric
  obtain ⟨E,t,hmin⟩ := exists_minimum (univ_nonempty (α := L))
  have hh : u.H = ∑ e ∈ E, u.d e.1 e.2 := by
    apply u.H_eq_sum_of_layer _ _ (fun _ _ => u.d_mem_levels _ _)
    intro h hn
    have hcard := t.count_components hmin univ_nonempty hn (u.cls h) (by
      intro i _ j _
      rw [u.metric_bottleneck,u.cls_eq_iff hn])
    change u.layer h = ∑ e ∈ E, if h < weight e then (1:ℝ) else 0
    rw [layer,classes,hcard,sum_boole,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine ⟨⟨E,t,hh.symm⟩,?_⟩
  rintro _ ⟨E',t',rfl⟩
  exact hh.trans_le (hmin.trans_le (minimum_le t'))

theorem node_height_cost_isLeast [Nonempty L] :
    IsLeast {x : ℝ | ∃ E : Finset (L × L), Spanning univ E ∧
      (∑ e ∈ E, u.d e.1 e.2) = x} (u.cost u.height) := by
  rw [← u.H_eq_cost]
  exact u.H_isLeast

omit [DecidableEq L] in
theorem rho_of_small (hn : Fintype.card L < 2) : u.rho = 0 := by
  rw [rho]
  split
  · rename_i h
    obtain ⟨v,hv⟩ := h
    obtain ⟨hm,hp⟩ := mem_filter.mp hv
    rcases mem_insert.mp hm with rfl | hm
    · exact (lt_irrefl _ hp).elim
    obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp hm
    change u.d i j = _ at he
    have ne : i ≠ j := mt (u.d_eq_zero_iff i j).mpr (hp.trans_eq he.symm).ne'
    have hcard := one_lt_card.mpr ⟨i,mem_univ i,j,mem_univ j,ne⟩
    rw [card_univ] at hcard
    omega
  rfl

end Ultra


/-- The minimum actual distance over all distinct pairs in a finite set,
with the harmless value zero on a set of size less than two. -/
def spacing (X : Finset Plane) : ℝ :=
  let s := X.offDiag.image (fun p => dist p.1 p.2)
  if h : s.Nonempty then s.min' h else 0

theorem spacing_le {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) : spacing X ≤ dist x y := by
  have hm : dist x y ∈ X.offDiag.image (fun p => dist p.1 p.2) :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩
  rw [spacing,dif_pos (show (X.offDiag.image (fun p => dist p.1 p.2)).Nonempty from ⟨_,hm⟩)]
  exact min'_le _ _ hm

theorem spacing_attained {X : Finset Plane} (hn : 2 ≤ X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y = spacing X := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hn
  have hm : (X.offDiag.image (fun p => dist p.1 p.2)).Nonempty :=
    ⟨_,mem_image_of_mem _ (show (a,b) ∈ X.offDiag from mem_offDiag.mpr ⟨ha,hb,hab⟩)⟩
  obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp (min'_mem _ hm)
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
  exact ⟨x,hx,y,hy,ne,by rw [spacing,dif_pos hm]; exact he⟩

theorem spacing_pos {X : Finset Plane} (hn : 2 ≤ X.card) : 0 < spacing X := by
  obtain ⟨x,_,y,_,hxy,he⟩ := spacing_attained hn
  exact (dist_pos.mpr hxy).trans_eq he

theorem geoUltra_rho (X : Finset Plane) : (geoUltra X).rho = spacing X := by
  by_cases hn : 2 ≤ X.card
  · refine le_antisymm ?_ ?_
    · obtain ⟨x,hx,y,hy,hxy,he⟩ := spacing_attained hn
      let i : X := ⟨x,hx⟩
      let j : X := ⟨y,hy⟩
      have ne : i ≠ j := fun heq => hxy (congrArg Subtype.val heq)
      exact (geoUltra X).rho_le ne |>.trans ((geoUltra_le i j).trans_eq he)
    obtain ⟨i,j,hij,he⟩ := (geoUltra X).rho_attained (by simpa using hn)
    obtain ⟨_,_,hp⟩ := (geoUltra_isLeast i j).1
    rcases mem_insert.mp hp.weight_mem with hz | hm
    · exact (((geoUltra X).pos hij).ne' hz).elim
    obtain ⟨⟨x,y⟩,hm,hw⟩ := mem_image.mp hm
    have he' : dist x y = (geoUltra X).d i j := hw
    have ne := dist_pos.mp (((geoUltra X).pos hij).trans_eq he'.symm)
    exact (spacing_le (mem_product.mp hm).1 (mem_product.mp hm).2 ne).trans_eq (he'.trans he)
  rw [(geoUltra X).rho_of_small (by simpa using (lt_of_not_ge hn)),spacing]
  split
  · rename_i h
    obtain ⟨_,hm⟩ := h
    obtain ⟨⟨i,j⟩,hij,_⟩ := mem_image.mp hm
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
    exact (hn (one_lt_card.mpr ⟨i,hi,j,hj,hne⟩)).elim
  rfl

end GP
