import GP.HullBoundary

/-!
# Actual triangle sides and exclusion of all interior supports

Once the wall has three labels, the negative of a missing barycentric
coordinate exposes the opposite side. A diameter argument eliminates the
other labels without assuming that the graph was a polygon.
-/
noncomputable section
namespace GP.Hull
open GP135 Finset Module

variable {L : Type} {s : Finset L} {x : L → Plane} {E : Finset (L × L)}
  {f : Form} {i j : L} {u : Ultra L}

/-- A supporting line containing exactly two support labels gives one
of the original edges, in one of the two orientations. -/
theorem Saturated.two (hs : Saturated s E x) (hi : i ∈ s) (hj : j ∈ s) (hne : x i ≠ x j)
    (hf : f ≠ 0) (hm : ∀ k ∈ s, f (x k) ≤ f (x i)) (he : f (x j) = f (x i))
    (honly : ∀ k ∈ s, f (x k) = f (x i) → k = i ∨ k = j) :
    (i,j) ∈ E ∨ (j,i) ∈ E := by
  obtain ⟨g,hg⟩ := transverse hf
  have hne' : g (x i) ≠ g (x j) := fun e => hne (hg _ _ he.symm e)
  rcases lt_or_gt_of_ne hne' with h|h
  · apply hs (f := f) (g := g)
    refine ⟨hi,hj,hf,hg,hm,he,h,?_⟩
    intro k hk hk'
    rcases honly k hk hk' with rfl|rfl
    · exact .inl le_rfl
    · exact .inr le_rfl
  · apply Or.symm
    apply hs (f := f) (g := g)
    refine ⟨hj,hi,hf,hg,fun k hk => (hm k hk).trans_eq he.symm,he.symm,h,?_⟩
    intro k hk hk'
    rcases honly k hk (hk'.trans he) with rfl|rfl
    · exact .inr le_rfl
    · exact .inl le_rfl

private theorem third (i j : Fin 3) (h : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ v : Fin 3, v = i ∨ v = j ∨ v = k := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

/-- A linear functional which is maximal at exactly b i and b j on the
three vertices. This is the linear part of the negative k-th coordinate. -/
theorem pair_functional (b : Tri) {i j : Fin 3} (h : i ≠ j) :
    ∃ f : Form, f ≠ 0 ∧ f (b j) = f (b i) ∧ (∀ v, f (b v) ≤ f (b i)) ∧
      ∀ v, f (b v) = f (b i) → v = i ∨ v = j := by
  obtain ⟨k,hki,hkj,hall⟩ := third i j h
  let f := -(b.coord k).linear
  have hd (v : Fin 3) : f (b v) - f (b i) = -(b.coord k (b v)) := by
    have hc : (b.coord k).linear (b v - b i) = b.coord k (b v) - b.coord k (b i) :=
      (b.coord k).linearMap_vsub _ _
    rw [← map_sub]
    dsimp only [f,LinearMap.neg_apply]
    rw [hc,b.coord_apply_ne hki,sub_zero]
  have he : f (b j) = f (b i) := by
    apply sub_eq_zero.mp
    rw [hd,b.coord_apply_ne hkj,neg_zero]
  have hk : f (b k) < f (b i) := by
    apply sub_neg.mp
    rw [hd,b.coord_apply_eq]
    norm_num
  have hf : f ≠ 0 := by
    intro hf
    rw [hf] at hk
    exact lt_irrefl 0 hk
  refine ⟨f,hf,he,?_,?_⟩
  · intro v
    rcases hall v with rfl|rfl|rfl
    · exact le_rfl
    · exact he.le
    · exact hk.le
  · intro v hv
    rcases hall v with hvi|hvj|rfl
    · exact .inl hvi
    · exact .inr hvj
    · exact (hk.ne hv).elim

theorem Saturated.wall_complete (hs : Saturated s E x)
    {b : Tri} {a : Fin 3 → L} (ha : ∀ i, a i ∈ wall s x)
    (hall : ∀ i ∈ wall s x, ∃ j, a j = i) (hb : ∀ i, b i = x (a i)) :
    ∀ i ∈ wall s x, ∀ j ∈ wall s x, i ≠ j → (i,j) ∈ E ∨ (j,i) ∈ E := by
  intro i hi j hj hne
  obtain ⟨r,rfl⟩ := hall i hi
  obtain ⟨t,rfl⟩ := hall j hj
  have hrt : r ≠ t := fun h => hne (congrArg a h)
  obtain ⟨f,hf,he,hm,ho⟩ := pair_functional b hrt
  have hr := wall_subset s x (ha r)
  have ht := wall_subset s x (ha t)
  have hmax (k) (hk : k ∈ s) : f (x k) ≤ f (x (a r)) := by
    obtain ⟨l,hl,hl'⟩ := exists_wall_max (x := x) ⟨k,hk⟩ hf
    obtain ⟨v,rfl⟩ := hall l hl
    rw [← hb]
    exact (hl' k hk).trans (by rw [← hb];exact hm v)
  refine hs.two hr ht ?_ hf hmax ?_ ?_
  · rw [← hb,← hb]
    exact fun h => hrt (b.ind.injective h)
  · rw [← hb,← hb]
    exact he
  · intro k hk hk'
    have hkw := mem_wall.mpr ⟨hk,f,hf,fun l hl => (hmax l hl).trans_eq hk'.symm⟩
    obtain ⟨v,rfl⟩ := hall k hkw
    rw [← hb,← hb] at hk'
    exact (ho v hk').imp (congrArg a) (congrArg a)

/-- A point at maximal positive distance from any fixed point is exposed
by the scalar product with the displacement vector. -/
theorem farthest_wall {y : Plane} (hi : i ∈ s) (hp : 0 < dist (x i) y)
    (hm : ∀ k ∈ s, dist (x k) y ≤ dist (x i) y) : i ∈ wall s x := by
  let v := x i - y
  let f := innerₗ Plane v
  have hself : f v = ‖v‖^2 := real_inner_self_eq_norm_sq v
  have hv : 0 < ‖v‖ := (dist_eq_norm (x i) y) ▸ hp
  have hf : f ≠ 0 := by
    intro he
    rw [he,LinearMap.zero_apply] at hself
    exact (sq_pos_of_pos hv).ne hself
  refine mem_wall.mpr ⟨hi,f,hf,?_⟩
  intro k hk
  have hk' : ‖x k - y‖ ≤ ‖v‖ := by simpa only [dist_eq_norm,v] using hm k hk
  have he : f (x k - y) ≤ ‖v‖ * ‖x k - y‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm (𝕜 := ℝ) v (x k - y)
  have hm' : f (x k - y) ≤ f (x i - y) := by
    apply he.trans
    change ‖v‖ * ‖x k - y‖ ≤ f v
    rw [hself,sq]
    exact mul_le_mul_of_nonneg_left hk' hv.le
  rwa [map_sub,map_sub,sub_le_sub_iff_right] at hm'

/-- Once all pairs of wall labels are edges, there is no other label.
A maximal pair is on the wall. The ultrametric inequality at that tight
pair forces every third point to attain the diameter from one endpoint. -/
theorem eq_wall_of_complete (hm : 3 ≤ s.card) (ht : TightSet u s x E)
    (hsp : Spaced u s x)
    (hcomplete : ∀ i ∈ wall s x, ∀ j ∈ wall s x, i ≠ j → (i,j) ∈ E ∨ (j,i) ∈ E) :
    s = wall s x := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < s.card by omega)
  have hs : s.Nonempty := ⟨a,ha⟩
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := (s ×ˢ s).exists_max_image
    (fun p => dist (x p.1) (x p.2)) (hs.product hs)
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hdist (k) (hk : k ∈ s) (l) (hl : l ∈ s) : dist (x k) (x l) ≤ dist (x i) (x j) :=
    hmax (k,l) (mem_product.mpr ⟨hk,hl⟩)
  have hp := ((u.pos hab).trans_le (hsp a ha b hb)).trans_le (hdist a ha b hb)
  have hi' := farthest_wall hi hp (fun k hk => hdist k hk j hj)
  have hp' : 0 < dist (x j) (x i) := by rw [dist_comm];exact hp
  have hj' := farthest_wall hj hp' (fun k hk => by rw [dist_comm (x j)];exact hdist k hk i hi)
  have hne : i ≠ j := by
    intro h
    rw [h,dist_self] at hp
    exact lt_irrefl _ hp
  have he := (ht.2.2 i hi j hj hne).mpr (hcomplete i hi' j hj' hne)
  apply Subset.antisymm _ (wall_subset _ _)
  intro k hk
  have hdiam : dist (x i) (x j) ≤ max (dist (x k) (x i)) (dist (x k) (x j)) := by
    rw [he,dist_comm (x k) (x i)]
    exact (u.tri i j k).trans (max_le_max (hsp i hi k hk) (hsp k hk j hj))
  rcases le_max_iff.mp hdiam with h|h
  · exact farthest_wall hk (hp.trans_le h) (fun l hl => (hdist l hl i hi).trans h)
  · exact farthest_wall hk (hp.trans_le h) (fun l hl => (hdist l hl j hj).trans h)

theorem triangle_of_wall {z : Plane} (hz : InsideAll s x z) (hs : Saturated s E x)
    (hw : (wall s x).card ≤ 3) (ht : TightSet u s x E) (hsp : Spaced u s x) :
    s.card = 3 ∧ ∃ (b : Tri) (a : Fin 3 → L), (∀ i, a i ∈ s) ∧
      (∀ i ∈ s, ∃ j, a j = i) ∧ (∀ i, b i = x (a i)) ∧
      (∀ i j, dist (b i) (b j) = u.d (a i) (a j)) := by
  have hc := le_antisymm hw hz.wall.card
  obtain ⟨b,a,ha,hall,hb⟩ := hz.wall.triangle hc
  have hcomplete := hs.wall_complete ha hall hb
  have he := eq_wall_of_complete hz.card ht hsp hcomplete
  have ha' : ∀ i, a i ∈ s := fun i => wall_subset s x (ha i)
  refine ⟨by rw [he,hc],b,a,ha',?_,hb,?_⟩
  · intro i hi
    exact hall i (he ▸ hi)
  · intro i j
    rw [hb,hb]
    by_cases h : a i = a j
    · rw [h,dist_self,u.self]
    · exact (ht.2.2 _ (ha' i) _ (ha' j) h).mpr (hcomplete _ (ha i) _ (ha j) h)

end GP.Hull

