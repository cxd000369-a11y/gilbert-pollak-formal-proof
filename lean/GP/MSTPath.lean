import GP.MSTMinimum

/-!
The minimax distance is defined using finite simple paths. The set of
attainable maxima is contained in {0} together with the finite set of
weights. Shortening a walk to a simple path does not increase the maximum.
-/

noncomputable section
namespace GP.MST
open Finset
variable {L : Type} [DecidableEq L] [MetricSpace L]
    {E F : Finset (L × L)} {x y z : L} {V : Finset L} {h w : ℝ}

/-- `Route E x y V w` means a finite simple path from x to y with set of
visited vertices V and maximum edge length w. At each extension, freshness
is checked against *all* vertices of the tail. Traversal is unoriented. -/
inductive Route (E : Finset (L × L)) : L → L → Finset L → ℝ → Prop
  | stay (x : L) : Route E x x {x} 0
  | edge {x y z : L} {V : Finset L} {w : ℝ}
      (adj : Adj E x y) (tail : Route E y z V w) (fresh : x ∉ V) :
      Route E x z (insert x V) (max (dist x y) w)

/-- The graph obtained by keeping every edge of length at most h,
including all ties at h. -/
def thin (E : Finset (L × L)) (h : ℝ) : Finset (L × L) :=
  E.filter fun e => weight e ≤ h

omit [DecidableEq L] in
theorem adj_thin : Adj (thin E h) x y ↔ Adj E x y ∧ dist x y ≤ h := by
  simp only [Adj,thin,mem_filter,weight,dist_comm y x,or_and_right]

omit [DecidableEq L] in
theorem thin_mono (E : Finset (L × L)) {h k : ℝ} (hle : h ≤ k) : thin E h ⊆ thin E k := by
  intro e he
  obtain ⟨he,ht⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,ht.trans hle⟩

def weights (E : Finset (L × L)) : Finset ℝ := insert 0 (E.image weight)

namespace Route

theorem start (r : Route E x y V w) : x ∈ V := by
  cases r with
  | stay => exact mem_singleton_self _
  | edge => exact mem_insert_self _ _

theorem last (r : Route E x y V w) : y ∈ V := by
  induction r with
  | stay => exact mem_singleton_self _
  | edge _ _ _ ih => exact mem_insert_of_mem ih

theorem vertices {v : Finset L} (r : Route E x y V w) (hx : x ∈ v) (he : E ⊆ v ×ˢ v) :
    V ⊆ v := by
  induction r with
  | stay => exact singleton_subset_iff.mpr hx
  | edge ha _ _ ih => exact insert_subset_iff.mpr ⟨hx,ih (ha.ends he).2⟩

theorem nonneg (r : Route E x y V w) : 0 ≤ w := by
  cases r with
  | stay => exact le_rfl
  | edge => exact dist_nonneg.trans (le_max_left _ _)

theorem pos (r : Route E x y V w) (hne : x ≠ y) : 0 < w := by
  cases r with
  | stay => exact (hne rfl).elim
  | @edge x y _ _ _ _ tail fresh =>
    have hxy : x ≠ y := fun h => fresh (h.symm ▸ tail.start)
    exact (dist_pos.mpr hxy).trans_le (le_max_left _ _)

theorem weight_mem (r : Route E x y V w) : w ∈ weights E := by
  induction r with
  | stay => exact mem_insert_self _ _
  | @edge x y z V w ha _ _ ih =>
    rcases le_total (dist x y) w with h | h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    apply mem_insert_of_mem
    rcases ha with ha | ha
    · exact mem_image_of_mem weight ha
    rw [dist_comm]
    exact mem_image_of_mem weight ha

theorem suffix (r : Route E x y V w) (hz : z ∈ V) :
    ∃ U t, Route E z y U t ∧ t ≤ w := by
  induction r with
  | stay x =>
    rw [mem_singleton.mp hz]
    exact ⟨_,_,stay x,le_rfl⟩
  | @edge a b c V t ha r hn ih =>
    rcases mem_insert.mp hz with h | h
    · rw [h]
      exact ⟨_,_,edge ha r hn,le_rfl⟩
    obtain ⟨U,q,p,hq⟩ := ih h
    exact ⟨_,_,p,hq.trans (le_max_right _ _)⟩

theorem bounded (r : Route E x y V w) (hw : w ≤ h) : Reach (thin E h) x y := by
  induction r with
  | stay => exact Reach.refl _
  | edge he _ _ ih =>
    obtain ⟨ha,hb⟩ := max_le_iff.mp hw
    exact Reach.prepend (adj_thin.mpr ⟨he,ha⟩) (ih hb)

end Route

/-- On prepending a vertex already on the path, take its suffix. -/
theorem simple_of_reach (hh : 0 ≤ h) (r : Reach (thin E h) x y) :
    ∃ V w, Route E x y V w ∧ w ≤ h := by
  induction r with
  | refl x => exact ⟨_,_,Route.stay x,hh⟩
  | @prepend x y z he _ ih =>
    obtain ⟨V,w,p,hw⟩ := ih
    by_cases hx : x ∈ V
    · obtain ⟨U,t,q,ht⟩ := p.suffix hx
      exact ⟨U,t,q,ht.trans hw⟩
    obtain ⟨ha,hd⟩ := adj_thin.mp he
    exact ⟨_,_,Route.edge ha p hx,max_le hd hw⟩

theorem Reach.simple (r : Reach E x y) : ∃ V w, Route E x y V w := by
  have hz : 0 ∈ weights E := mem_insert_self _ _
  let h := (weights E).max' ⟨_,hz⟩
  have he : E ⊆ thin E h := by
    intro f hf
    have hf' : weight f ∈ weights E := mem_insert_of_mem (mem_image_of_mem _ hf)
    exact mem_filter.mpr ⟨hf,le_max' _ _ hf'⟩
  obtain ⟨V,w,p,_⟩ := simple_of_reach (le_max' _ _ hz) (r.mono he)
  exact ⟨V,w,p⟩

open scoped Classical in
def maxima (E : Finset (L × L)) (x y : L) : Finset ℝ :=
  (weights E).filter fun w => ∃ V, Route E x y V w

theorem mem_maxima : w ∈ maxima E x y ↔ ∃ V, Route E x y V w := by
  classical
  rw [maxima,mem_filter]
  exact ⟨And.right,fun h => by obtain ⟨V,p⟩ := h; exact ⟨p.weight_mem,V,p⟩⟩

/-- Minimum over path maxima. The disconnected case is never used. -/
def bottleneck (E : Finset (L × L)) (x y : L) : ℝ :=
  if h : (maxima E x y).Nonempty then (maxima E x y).min' h else 0

theorem Reach.optimal (r : Reach E x y) :
    ∃ V, Route E x y V (bottleneck E x y) := by
  obtain ⟨V,w,p⟩ := r.simple
  have hn : (maxima E x y).Nonempty := ⟨w,mem_maxima.mpr ⟨V,p⟩⟩
  rw [bottleneck,dif_pos hn]
  exact mem_maxima.mp (min'_mem _ _)

theorem Route.minimal (r : Route E x y V w) : bottleneck E x y ≤ w := by
  have hm := mem_maxima.mpr (show ∃ V, Route E x y V w from ⟨_,r⟩)
  rw [bottleneck,dif_pos (show (maxima E x y).Nonempty from ⟨w,hm⟩)]
  exact min'_le _ _ hm

theorem Reach.bottleneck_nonneg (r : Reach E x y) : 0 ≤ bottleneck E x y := by
  obtain ⟨_,p⟩ := r.optimal
  exact p.nonneg

theorem Reach.bottleneck_pos (r : Reach E x y) (hne : x ≠ y) : 0 < bottleneck E x y := by
  obtain ⟨_,p⟩ := r.optimal
  exact p.pos hne

theorem Reach.threshold (r : Reach E x y) (hh : 0 ≤ h) :
    bottleneck E x y ≤ h ↔ Reach (thin E h) x y := by
  constructor
  · obtain ⟨_,p⟩ := r.optimal
    exact p.bounded
  intro hr
  obtain ⟨_,_,p,hw⟩ := simple_of_reach hh hr
  exact p.minimal.trans hw

@[simp] theorem bottleneck_self (E : Finset (L × L)) (x : L) : bottleneck E x x = 0 :=
  le_antisymm (Route.stay x).minimal (Reach.refl x).bottleneck_nonneg

theorem Reach.bottleneck_symm (r : Reach E x y) :
    bottleneck E x y = bottleneck E y x := by
  have hxy := r.threshold r.bottleneck_nonneg
  have hyx := r.symm.threshold r.symm.bottleneck_nonneg
  exact le_antisymm ((r.threshold r.symm.bottleneck_nonneg).mpr (hyx.mp le_rfl).symm)
    ((r.symm.threshold r.bottleneck_nonneg).mpr (hxy.mp le_rfl).symm)

theorem Reach.bottleneck_triangle (r : Reach E x z) (s : Reach E z y) :
    bottleneck E x y ≤ max (bottleneck E x z) (bottleneck E z y) := by
  have hh := r.bottleneck_nonneg.trans (le_max_left _ (bottleneck E z y))
  apply ((r.trans s).threshold hh).mpr
  exact ((r.threshold hh).mp (le_max_left _ _)).trans ((s.threshold hh).mp (le_max_right _ _))

theorem Adj.bottleneck_le (ha : Adj E x y) : bottleneck E x y ≤ dist x y :=
  ((Reach.step ha).threshold dist_nonneg).mpr (Reach.step (adj_thin.mpr ⟨ha,le_rfl⟩))

end GP.MST
