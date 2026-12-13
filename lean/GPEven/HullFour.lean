import GPEven.HullQuad

/-! Four wall labels give an ordered, genuinely four-sided support. -/
noncomputable section
namespace GP.Even.Rim
open GP135 Motion Hull Finset MST

variable {L : Type} [DecidableEq L] {s : Finset L} {E : Finset (L × L)}
  {x : L → Plane} {a b c d : L} {z : Plane} {u : Ultra L} {r : Trial L}

theorem diagonal_gap (hx : Spaced u s x) (ht : TightSet u s x E) (he : s = {a,b,c,d})
    (hc : s.card = 4) (hE : E.card = 4)
    (tab : dist (x a) (x b) = u.d a b) (tbc : dist (x b) (x c) = u.d b c)
    (tcd : dist (x c) (x d) = u.d c d) (tda : dist (x d) (x a) = u.d d a) :
    u.d a c < dist (x a) (x c) := by
  have ma : a ∈ s := by simp [he]
  have mb : b ∈ s := by simp [he]
  have mc : c ∈ s := by simp [he]
  have md : d ∈ s := by simp [he]
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := four_distinct hc he
  rcases (hx _ ma _ mc).eq_or_lt with h|h
  · let P := E.image Sym2.mk
    have mem {i j : L} (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j)
        (hd : dist (x i) (x j) = u.d i j) : s(i,j) ∈ P := by
      rcases (ht.2.2 _ hi _ hj hn).mp hd with h'|h'
      · exact mem_image_of_mem _ h'
      rw [Sym2.eq_swap]
      exact mem_image_of_mem _ h'
    let U : Finset (Sym2 L) := {s(a,b),s(b,c),s(c,d),s(d,a),s(a,c)}
    have hs : U ⊆ P :=
      insert_subset (mem ma mb ab tab) (insert_subset (mem mb mc bc tbc)
        (insert_subset (mem mc md cd tcd) (insert_subset (mem md ma ad.symm tda)
          (singleton_subset_iff.mpr (mem ma mc ac h.symm)))))
    have hu : U.card = 5 := by
      simp [U,Sym2.eq_iff,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
    have hc' : U.card ≤ E.card := (card_le_card hs).trans card_image_le
    omega
  exact h

theorem four (hx : Spaced u r.s r.x) (ht : TightSet u r.s r.x E)
    (hz : InsideAll r.s r.x z) (hc : (wall r.s r.x).card = 4)
    (hs : Saturated r.s E r.x) (hsize : E.card + 4 = 2 * r.s.card) :
    ∃ a b c d, FlexQuad u r a b c d := by
  obtain ⟨a,b,c,d,hw,hd,hc',hb⟩ := wedge hc hx.injOn hz
  obtain ⟨ab,ac,ad,bc,_,cd⟩ := four_distinct hc hw
  have ma : a ∈ r.s := wall_subset r.s r.x (by simp [hw])
  have mb : b ∈ r.s := wall_subset r.s r.x (by simp [hw])
  have mc : c ∈ r.s := wall_subset r.s r.x (by simp [hw])
  have md : d ∈ r.s := wall_subset r.s r.x (by simp [hw])
  have tab := tight_pair hx ht hs hw ab (mul_pos hd hc')
  have wad : wall r.s r.x = {a,d,b,c} := by
    ext i; simp only [hw,mem_insert,mem_singleton]; tauto
  have tad := tight_pair hx ht hs wad ad (by
    rw [swap (r.x a) (r.x d) (r.x b),swap (r.x a) (r.x d) (r.x c),neg_mul_neg]
    exact mul_pos hc' hb)
  have tda : dist (r.x d) (r.x a) = u.d d a := by rw [dist_comm,u.symm]; exact tad
  have ha := fourth hx ma mb mc md ac bc cd tab tad hb hd
  have wbc : wall r.s r.x = {b,c,a,d} := by
    ext i; simp only [hw,mem_insert,mem_singleton]; tauto
  have tbc := tight_pair hx ht hs wbc bc (by
    rw [← cycle (r.x a) (r.x b) (r.x c)]
    exact mul_pos hd ha)
  have wcd : wall r.s r.x = {c,d,a,b} := by
    ext i; simp only [hw,mem_insert,mem_singleton]; tauto
  have tcd := tight_pair hx ht hs wcd cd (by
    rw [← cycle (r.x a) (r.x c) (r.x d),← cycle (r.x b) (r.x c) (r.x d)]
    exact mul_pos hb ha)
  have he := no_extra_four hx hw tab tbc tcd tda
  have hcard : r.s.card = 4 := by rwa [he,← hw]
  have hE : E.card = 4 := by omega
  have he' : r.s = {b,c,d,a} := by
    ext i; simp only [he,mem_insert,mem_singleton]; tauto
  refine ⟨a,b,c,d,he,tab,tbc,tcd,tda,
    diagonal_gap hx ht he hcard hE tab tbc tcd tda,
    diagonal_gap hx ht he' hcard hE tbc tcd tda tab,?_⟩
  change area (r.x a) (r.x c) (r.x b) * area (r.x a) (r.x c) (r.x d) < 0
  rw [swap (r.x a) (r.x c) (r.x b)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hb

end GP.Even.Rim
