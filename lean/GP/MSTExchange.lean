import GP.MSTPath

/-!
An exchange proof for an arbitrary minimizing tree, with no assumption that
weights are distinct. This proof also shows that every simple tree path has
the same bottleneck, without first choosing a path algorithm.
-/

noncomputable section
namespace GP.MST
open Finset
variable {L : Type} [DecidableEq L] {v : Finset L} {E F : Finset (L × L)}
    {e : L × L} {x y : L}

/-- Adding a single edge can create reachability only between the components
of its two endpoints. This allows walks that use the edge more than once. -/
theorem Reach.insert_cases (r : Reach (insert e F) x y) :
    Reach F x y ∨ (Reach F x e.1 ∧ Reach F e.2 y) ∨ (Reach F x e.2 ∧ Reach F e.1 y) := by
  induction r with
  | refl => exact Or.inl (Reach.refl _)
  | @prepend x y z ha _ ih =>
    have aux (hx : Adj F x y) :
        Reach F x z ∨ (Reach F x e.1 ∧ Reach F e.2 z) ∨ (Reach F x e.2 ∧ Reach F e.1 z) := by
      have p := Reach.step hx
      rcases ih with h | ⟨h,k⟩ | ⟨h,k⟩
      · exact Or.inl (p.trans h)
      · exact Or.inr (Or.inl ⟨p.trans h,k⟩)
      · exact Or.inr (Or.inr ⟨p.trans h,k⟩)
    rcases ha with ha | ha
    · rcases mem_insert.mp ha with rfl | ha
      · rcases ih with h | ⟨_,h⟩ | ⟨_,h⟩
        · exact Or.inr (Or.inl ⟨Reach.refl _,h⟩)
        · exact Or.inr (Or.inl ⟨Reach.refl _,h⟩)
        · exact Or.inl h
      exact aux (Or.inl ha)
    · rcases mem_insert.mp ha with rfl | ha
      · rcases ih with h | ⟨_,h⟩ | ⟨_,h⟩
        · exact Or.inr (Or.inr ⟨Reach.refl _,h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨Reach.refl _,h⟩)
      exact aux (Or.inr ha)

theorem exchange_connected (hc : Connected v E) (he : e ∈ E)
    (hx : x ∈ v) (hy : y ∈ v) (hcut : ¬ Reach (E.erase e) x y) :
    Connected v (insert (x,y) (E.erase e)) := by
  let F := E.erase e
  let G := insert (x,y) F
  have hxy : Reach G x y := Reach.step (Or.inl (mem_insert_self _ _))
  have r : Reach (insert e F) x y := by
    rw [show insert e F = E from insert_erase he]
    exact hc _ hx _ hy
  have inc : F ⊆ G := subset_insert _ _
  have hlink : Reach G e.1 e.2 := by
    rcases r.insert_cases with h | ⟨h,k⟩ | ⟨h,k⟩
    · exact (hcut h).elim
    · exact (h.symm.mono inc).trans (hxy.trans (k.symm.mono inc))
    exact (k.mono inc).trans (hxy.symm.trans (h.mono inc))
  intro a ha b hb
  apply (hc _ ha _ hb).map
  intro f hf
  by_cases hfe : f = e
  · rw [hfe]
    exact hlink
  exact Reach.step (Or.inl (inc (mem_erase.mpr ⟨hfe,hf⟩)))

variable [MetricSpace L] {V : Finset L} {w h : ℝ}

/-- A discarded edge separates only pairs at least as far apart as that
edge. Reconnection is proved before comparing lengths. -/
theorem Spanning.cut (t : Spanning v E) (hmin : length E = minimum v)
    (he : e ∈ E) (hx : x ∈ v) (hy : y ∈ v) (hcut : ¬ Reach (E.erase e) x y) :
    weight e ≤ dist x y := by
  have hconn := exchange_connected t.conn he hx hy hcut
  have he' : (x,y) ∉ E.erase e := fun h => hcut (Reach.step (Or.inl h))
  have hvalid := insert_subset_iff.mpr (show (x,y) ∈ v ×ˢ v ∧ E.erase e ⊆ v ×ˢ v from
    ⟨mem_product.mpr ⟨hx,hy⟩,(erase_subset _ _).trans t.valid⟩)
  have hle := minimum_le_connected ⟨x,hx⟩ hvalid hconn
  rw [← hmin,length,length,← sum_erase_add _ weight he,sum_insert he',add_comm] at hle
  exact le_of_add_le_add_right hle

/-- All edges of a sufficiently short walk can be replaced by walks on the
original tree after erasing a heavier edge. -/
theorem Spanning.erased (t : Spanning v E) (hmin : length E = minimum v)
    (he : e ∈ E) (hh : h < weight e) (r : Reach (thin (v ×ˢ v) h) x y) :
    Reach (E.erase e) x y := by
  apply r.map
  intro f hf
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  obtain ⟨ha,hb⟩ := mem_product.mp hf
  by_contra hcut
  exact not_le_of_gt hh ((t.cut hmin he ha hb hcut).trans hf')

theorem Route.reach_erase (p : Route E x y V w) (hne : e.1 ∉ V ∨ e.2 ∉ V) :
    Reach (E.erase e) x y := by
  induction p with
  | stay => exact Reach.refl _
  | @edge a b c V w ha p _ ih =>
    have hV (h : e.1 ∈ insert a V ∧ e.2 ∈ insert a V) : False :=
      hne.elim (fun nh => nh h.1) (fun nh => nh h.2)
    have htail : e.1 ∉ V ∨ e.2 ∉ V := by
      rcases hne with h | h
      · exact Or.inl (fun he => h (mem_insert_of_mem he))
      · exact Or.inr (fun he => h (mem_insert_of_mem he))
    refine Reach.prepend ?_ (ih htail)
    rcases ha with ha | ha
    · refine Or.inl (mem_erase.mpr ⟨?_,ha⟩)
      rintro rfl
      exact hV ⟨mem_insert_self _ _,mem_insert_of_mem p.start⟩
    · refine Or.inr (mem_erase.mpr ⟨?_,ha⟩)
      rintro rfl
      exact hV ⟨mem_insert_of_mem p.start,mem_insert_self _ _⟩

/-- If, for each edge heavier than h, deletion still connects x with y,
then every simple x-to-y tree path has maximum weight at most h. -/
theorem Route.bounded_of_erasures (p : Route E x y V w) (t : Spanning v E) (hh : 0 ≤ h)
    (hc : ∀ f ∈ E, h < weight f → Reach (E.erase f) x y) : w ≤ h := by
  induction p with
  | stay => exact hh
  | @edge a b c V w ha p fresh ih =>
    have hhead : dist a b ≤ h := by
      by_contra! hd
      rcases ha with ha | ha
      · have r := hc (a,b) ha hd
        have s := p.reach_erase (e := (a,b)) (Or.inl fresh)
        exact t.essential _ ha (r.trans s.symm)
      · rw [dist_comm] at hd
        have r := hc (b,a) ha hd
        have s := p.reach_erase (e := (b,a)) (Or.inr fresh)
        exact t.essential _ ha (s.trans r.symm)
    refine max_le hhead (ih ?_)
    intro f hf hgt
    refine Reach.prepend ?_ (hc f hf hgt)
    rcases ha with ha | ha
    · refine Or.inr (mem_erase.mpr ⟨?_,ha⟩)
      rintro rfl
      exact not_le_of_gt hgt hhead
    · refine Or.inl (mem_erase.mpr ⟨?_,ha⟩)
      rintro rfl
      rw [dist_comm] at hhead
      exact not_le_of_gt hgt hhead

theorem Route.tree_max (p : Route E x y V w) (t : Spanning v E) :
    w = bottleneck E x y := by
  have r := (p.bounded le_rfl).mono (filter_subset _ _)
  apply le_antisymm _ p.minimal
  apply p.bounded_of_erasures t r.bottleneck_nonneg
  intro f _ hgt
  apply ((r.threshold r.bottleneck_nonneg).mp le_rfl).mono
  intro g hg
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  refine mem_erase.mpr ⟨?_,hg⟩
  rintro rfl
  exact not_le_of_gt hgt hg'

theorem Spanning.threshold (t : Spanning v E) (hmin : length E = minimum v)
    (hx : x ∈ v) (hy : y ∈ v) (hh : 0 ≤ h) :
    bottleneck (v ×ˢ v) x y ≤ h ↔ Reach (thin E h) x y := by
  rw [(connected_complete v _ hx _ hy).threshold hh]
  constructor
  · intro r
    obtain ⟨_,_,p⟩ := (t.conn _ hx _ hy).simple
    exact p.bounded (p.bounded_of_erasures t hh fun _ he hgt => t.erased hmin he hgt r)
  intro r
  apply r.mono
  intro f hf
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨t.valid hf,hf'⟩

theorem Spanning.bottleneck_eq (t : Spanning v E) (hmin : length E = minimum v)
    (hx : x ∈ v) (hy : y ∈ v) : bottleneck E x y = bottleneck (v ×ˢ v) x y := by
  have r := t.conn _ hx _ hy
  have hs := r.bottleneck_nonneg
  have hc := (connected_complete v _ hx _ hy).bottleneck_nonneg
  exact le_antisymm ((r.threshold hc).mpr ((t.threshold hmin hx hy hc).mp le_rfl))
    ((t.threshold hmin hx hy hs).mpr ((r.threshold hs).mp le_rfl))

/-- This statement quantifies over every simple path of every minimizing tree. -/
theorem Route.mst_max (p : Route E x y V w) (t : Spanning v E) (hmin : length E = minimum v)
    (hx : x ∈ v) (hy : y ∈ v) : w = bottleneck (v ×ˢ v) x y :=
  (p.tree_max t).trans (t.bottleneck_eq hmin hx hy)

theorem Spanning.edge_eq (t : Spanning v E) (hmin : length E = minimum v)
    (he : e ∈ E) : weight e = bottleneck (v ×ˢ v) e.1 e.2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (t.valid he)
  have hne : e.1 ≠ e.2 := by
    intro h
    apply t.essential _ he
    rw [h]
    exact Reach.refl _
  have p := Route.edge (x := e.1) (y := e.2) (E := E) (Or.inl he) (Route.stay _)
    (mt mem_singleton.mp hne)
  have hp := p.mst_max t hmin ha hb
  rwa [max_eq_left dist_nonneg] at hp

end GP.MST
