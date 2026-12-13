import GPEven.Original
import GPEven.RigidValence
import GPEven.SurfaceTree

/-! # Equality data on the split original tree, §5.2 -/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {x : L → Plane} {r : Trial L} {i j : ℕ} {a : L}

/-- Every rod is covered by one closed critical face. The choice of order
of the corners and of a face containing a cut is not part of the input. -/
def Covered (u v : Ultra L) (x : L → Plane) (r : Trial L) : Prop :=
  ∀ {i j : ℕ}, Adj r.E i j → ∃ A B C, Drawn u univ x A B C ∧ Critical u v A B C ∧
    r.z i ∈ triangle (x A) (x B) (x C) ∧ r.z j ∈ triangle (x A) (x B) (x C)

omit [DecidableEq L] in
theorem Covered.of_edges (h : ∀ e ∈ r.E, ∃ A B C, Drawn u univ x A B C ∧
    Critical u v A B C ∧ r.z e.1 ∈ triangle (x A) (x B) (x C) ∧
    r.z e.2 ∈ triangle (x A) (x B) (x C)) :
    Covered u v x r := by
  intro i j he
  rcases he with he|he
  · exact h (i,j) he
  · obtain ⟨A,B,C,hf,hc,hj,hi⟩ := h (j,i) he
    exact ⟨A,B,C,hf,hc,hi,hj⟩

/-- A joint conclusion, so that the rods and the fork at an interior point
all use the very same ordered triangle. -/
structure Assembled (u v : Ultra L) (x : L → Plane) (r : Trial L) : Prop where
  incoming : ∀ {i j : ℕ}, Adj r.E i j → Incoming u v univ x (r.z i) (r.z j) (remote r i j)
  interior : ∀ i ∈ r.V, ¬ OnGraph u univ x (r.z i) →
    ∃ (A B C : L) (h : Drawn u univ x A B C) (hs : Spaced u univ x),
      Critical u v A B C ∧
      (∀ j ∈ neighbors r.E i, Gain v univ h hs (r.z i) (r.z j) (remote r i j)) ∧
      (∑ j ∈ neighbors r.E i, GP.Even.atB u v univ A B C
        (weights (h.frame hs) (r.z i)) (remote r i j)) = -bound v
  graph : ∀ i ∈ r.V, ∀ P : Pin L, P.Valid u univ x → P.pt x = r.z i →
    (if i ∈ r.K then edgeF u v univ P (r.B i) else 0) +
      (∑ j ∈ neighbors r.E i, edgeF u v univ P (remote r i j)) = -bound v

theorem Original.fullSpaced (hr : Original u x r) : Spaced u univ x := by
  simpa only [hr.full,hr.placement] using hr.spaced

theorem Original.pin_univ (hr : Original u x r) (hi : i ∈ r.K) :
    (r.P i).Valid u univ x ∧ (r.P i).pt x = r.z i := by
  constructor
  · simpa only [hr.full,hr.placement] using hr.pin i hi
  · simpa only [hr.placement] using (hr.placed i hi).symm

theorem Original.graph_mark (hr : Original u x r) (hi : i ∈ r.K) :
    OnGraph u univ x (r.z i) := ⟨r.P i,hr.pin_univ hi⟩

theorem Assembled.terminal (h : Assembled u v x r) (hr : Original u x r)
    (hi : i ∈ r.K) (he : r.z i = x a) :
    ∑ j ∈ neighbors r.E i, edgeF u v univ (Pin.vertex a) (remote r i j) = -bound v := by
  obtain ⟨b,hb,hg⟩ := hr.singleton i hi
  have hh := (hr.pin_univ hi).2.trans he
  rw [hb,Pin.vertex_pt] at hh
  have hab : b = a := hr.fullSpaced.injOn (mem_univ _) (mem_univ _) hh
  have hn := h.graph i (hr.sub hi) (Pin.vertex a) (Pin.vertex_valid (mem_univ _))
    ((Pin.vertex_pt a x).trans he.symm)
  simpa only [if_pos hi,hg,hab,edgeF_vertex_singleton,zero_add] using hn

end GP.Even
