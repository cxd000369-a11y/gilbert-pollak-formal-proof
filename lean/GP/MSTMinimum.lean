import GP.MSTGraph

/-!
The minimum is taken over the finite set of all undirected spanning trees on
a finite set. Each edge is entered once in either orientation. The zero value
assigned to the empty vertex set is immaterial to the application.
-/

noncomputable section
namespace GP
open GP135 Finset

namespace MST
variable {L : Type} [DecidableEq L] {v : Finset L} {E F : Finset (L × L)}

open scoped Classical in
def trees (v : Finset L) : Finset (Finset (L × L)) :=
  (v ×ˢ v).powerset.filter (Spanning v)

theorem mem_trees : E ∈ trees v ↔ Spanning v E := by
  classical
  rw [trees, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.valid,h⟩⟩

theorem trees_nonempty (hv : v.Nonempty) : (trees v).Nonempty := by
  obtain ⟨F,t,_⟩ := extract hv (Subset.refl _) (connected_complete v)
  exact ⟨F,mem_trees.mpr t.spanning⟩

variable [MetricSpace L]

def weight (e : L × L) : ℝ := dist e.1 e.2

def length (E : Finset (L × L)) : ℝ := ∑ e ∈ E, weight e

omit [DecidableEq L] in
theorem length_nonneg (E : Finset (L × L)) : 0 ≤ length E :=
  sum_nonneg fun _ _ => dist_nonneg

/-- The minimum of the set of real sums, without choosing any ordering
of the vertices or breaking ties among the trees. -/
def minimum (v : Finset L) : ℝ :=
  let T := (trees v).image length
  if h : T.Nonempty then T.min' h else 0

theorem minimum_nonneg (v : Finset L) : 0 ≤ minimum v := by
  unfold minimum
  dsimp only
  split
  next h =>
    obtain ⟨E,_,he⟩ := mem_image.mp (min'_mem _ h)
    rw [← he]
    exact length_nonneg _
  exact le_rfl

theorem minimum_le (h : Spanning v E) : minimum v ≤ length E := by
  have hm := mem_image_of_mem length (mem_trees.mpr h)
  simp only [minimum,dif_pos (show ((trees v).image length).Nonempty from ⟨_,hm⟩)]
  exact min'_le _ _ hm

theorem exists_minimum (hv : v.Nonempty) :
    ∃ E, Spanning v E ∧ length E = minimum v := by
  have hn := (trees_nonempty hv).image (length (L := L))
  obtain ⟨E,he,h⟩ := mem_image.mp (min'_mem _ hn)
  exact ⟨E,mem_trees.mp he,by rw [minimum,dif_pos hn]; exact h⟩

theorem reorient_length (j : L × L → L × L)
    (hinj : Set.InjOn j (↑F : Set (L × L)))
    (hor : ∀ f, j f = f ∨ j f = f.swap) : length (F.image j) = length F := by
  unfold length
  rw [sum_image hinj]
  apply sum_congr rfl
  intro e _
  rcases hor e with h | h
  · rw [h]
  rw [h]
  exact dist_comm _ _

theorem exists_rooted_minimum (hv : v.Nonempty) :
    ∃ E, GTree v E ∧ length E = minimum v := by
  obtain ⟨E,h,hE⟩ := exists_minimum hv
  obtain ⟨F,t,j,hinj,hj,hor⟩ := h.rooted hv
  exact ⟨F,t,(reorient_length j hinj hor).symm.trans (hj ▸ hE)⟩

theorem minimum_le_connected (hv : v.Nonempty) (he : E ⊆ v ×ˢ v)
    (hc : Connected v E) : minimum v ≤ length E := by
  obtain ⟨F,t,h⟩ := extract hv he hc
  obtain ⟨j,hinj,hj,hor⟩ := orient t h
  apply (minimum_le t.spanning).trans
  rw [← reorient_length j hinj hor]
  exact sum_le_sum_of_subset_of_nonneg hj fun _ _ _ => dist_nonneg

end MST

/-- Euclidean minimum spanning tree length on a finite point set. -/
def M (X : Finset Plane) : ℝ := MST.minimum X

theorem M_nonneg (X : Finset Plane) : 0 ≤ M X := MST.minimum_nonneg _

theorem M_attained {X : Finset Plane} (hX : X.Nonempty) :
    ∃ E : Finset (Plane × Plane), GTree X E ∧ (∑ e ∈ E, dist e.1 e.2) = M X :=
  MST.exists_rooted_minimum hX

theorem M_le {X : Finset Plane} {E : Finset (Plane × Plane)}
    (ht : MST.Spanning X E) : M X ≤ ∑ e ∈ E, dist e.1 e.2 :=
  MST.minimum_le ht

/-- Every edge of a spanning tree is a bridge. Equivalently its deletion
disconnects the two endpoints. This form identifies the original optimum. -/
theorem M_isLeast {X : Finset Plane} (hX : X.Nonempty) :
    IsLeast {r : ℝ | ∃ E : Finset (Plane × Plane),
      MST.Spanning X E ∧ (∑ e ∈ E, dist e.1 e.2) = r} (M X) := by
  obtain ⟨E,t,h⟩ := M_attained hX
  refine ⟨⟨E,t.spanning,h⟩,?_⟩
  rintro _ ⟨F,t',rfl⟩
  exact M_le t'

/-- All finite supersets, with no bound on their sizes. -/
def candidates (X : Finset Plane) : Set ℝ :=
  {r | ∃ Y : Finset Plane, X ⊆ Y ∧ M Y = r}

/-- No existence of a minimizing Steiner configuration is assumed. -/
def S (X : Finset Plane) : ℝ := sInf (candidates X)

theorem candidates_nonempty (X : Finset Plane) : (candidates X).Nonempty :=
  ⟨M X,X,Subset.refl _,rfl⟩

theorem candidates_bddBelow (X : Finset Plane) : BddBelow (candidates X) := by
  refine ⟨0,?_⟩
  rintro _ ⟨Y,_,rfl⟩
  exact M_nonneg _

theorem S_le {X Y : Finset Plane} (h : X ⊆ Y) : S X ≤ M Y :=
  csInf_le (candidates_bddBelow X) ⟨Y,h,rfl⟩

theorem le_S {X : Finset Plane} {a : ℝ} (h : ∀ Y : Finset Plane, X ⊆ Y → a ≤ M Y) :
    a ≤ S X := by
  apply le_csInf (candidates_nonempty X)
  rintro _ ⟨Y,hY,rfl⟩
  exact h Y hY

end GP
