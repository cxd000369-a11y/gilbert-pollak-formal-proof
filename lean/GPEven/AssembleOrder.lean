import GPEven.AssembleDef
import GPEven.Surface

/-!
# A common corner order at each interior tree vertex

The ordering is chosen once as a function of the unordered three-label
set. Two covering triangles meeting off the support graph have the same
three labels. On the support graph, the pin identity suffices instead.
-/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L]
variable {u v : Ultra L} {x : L → Plane} {r : Trial L}
variable {i j : ℕ} {p : Plane}

structure Patch (u v : Ultra L) (x : L → Plane) where
  a : L
  b : L
  c : L
  drawn : Drawn u univ x a b c
  critical : Critical u v a b c

namespace Patch

def labels (d : Patch u v x) : Set L := {d.a,d.b,d.c}

def body (d : Patch u v x) : Set Plane := triangle (x d.a) (x d.b) (x d.c)

theorem body_image (d : Patch u v x) : d.body = convexHull ℝ (x '' d.labels) := by
  simp [body,triangle,labels,Set.image_insert_eq]

theorem labels_range (d : Patch u v x) :
    d.labels = Set.range (corner d.a d.b d.c) := by
  ext i
  simp only [labels,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨k,rfl⟩
    fin_cases k <;> simp [corner]

theorem labels_subset (d e : Patch u v x) (hs : Spaced u univ x)
    (h : ¬ OnGraph u univ x p) (hd : p ∈ d.body) (he : p ∈ e.body) :
    d.labels ⊆ e.labels := by
  have hp : p ∈ interior d.body := by
    by_contra hn
    exact h (d.drawn.onGraph_of_boundary hs hd hn)
  have ht := (d.drawn.strict_iff hs).mp hp
  rw [d.labels_range,e.labels_range]
  rintro _ ⟨k,rfl⟩
  obtain ⟨l,hl⟩ := d.drawn.meet_at hs e.drawn hd he (ht k)
  exact ⟨l,hl.symm⟩

theorem labels_eq (d e : Patch u v x) (hs : Spaced u univ x)
    (h : ¬ OnGraph u univ x p) (hd : p ∈ d.body) (he : p ∈ e.body) :
    d.labels = e.labels :=
  Set.Subset.antisymm (d.labels_subset e hs h hd he) (e.labels_subset d hs h he hd)

/-- The choice depends only on the unordered label set. -/
def chooseOrder (S : Set L) (h : ∃ d : Patch u v x, d.labels = S) : Patch u v x :=
  Classical.choose h

def canon (d : Patch u v x) : Patch u v x := chooseOrder d.labels ⟨d,rfl⟩

theorem canon_labels (d : Patch u v x) : d.canon.labels = d.labels :=
  Classical.choose_spec (show ∃ e : Patch u v x, e.labels = d.labels from ⟨d,rfl⟩)

theorem canon_body (d : Patch u v x) : d.canon.body = d.body := by
  rw [body_image,d.canon_labels,← d.body_image]

theorem canon_eq (d e : Patch u v x) (h : d.labels = e.labels) : d.canon = e.canon := by
  unfold canon
  congr 1

theorem canon_idem (d : Patch u v x) : d.canon.canon = d.canon :=
  d.canon.canon_eq d d.canon_labels

end Patch

theorem Covered.patch (h : Covered u v x r) (ha : Adj r.E i j) :
    ∃ d : Patch u v x, d.canon = d ∧ r.z i ∈ d.body ∧ r.z j ∈ d.body := by
  obtain ⟨a,b,c,hf,hc,hi,hj⟩ := h ha
  let d : Patch u v x := ⟨a,b,c,hf,hc⟩
  exact ⟨d.canon,d.canon_idem,d.canon_body.symm ▸ hi,d.canon_body.symm ▸ hj⟩

end GP.Even
