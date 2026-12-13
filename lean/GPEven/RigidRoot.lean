import GPEven.RigidFaces
import GPEven.MergeNodes
import Mathlib.Analysis.Convex.Topology

/-! # Lemma 33. A connected image must use a critical face across the root.

This argument works directly with the image. Removing a finite exceptional set
cannot leave any point outside a finite union of closed triangles. A common point
of two tight triangles then supplies a common label by the power inequalities. -/
noncomputable section
namespace GP.Even
open Finset GP135

theorem subset_closed_of_finite_exceptions {N A F : Set Plane}
    (hc : IsConnected N) (hn : N.Nontrivial)
    (ha : IsClosed A) (hf : F.Finite) (hs : N ⊆ A ∪ F) : N ⊆ A := by
  intro p hp
  by_contra hp'
  have hs' : N ⊆ {p} ∪ (A ∪ (F \ {p})) := by
    intro q hq
    by_cases he : q = p
    · exact Or.inl he
    · exact Or.inr ((hs hq).imp_right (fun h => ⟨h,he⟩))
  obtain ⟨q,hq,hne⟩ := hn.exists_ne p
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp hc.isPreconnected _ _
    isClosed_singleton (ha.union (show (F \ {p}).Finite from hf.diff).isClosed) hs' ⟨p,hp,rfl⟩
    ⟨q,hq,(hs' hq).resolve_left hne⟩
  have he : z = p := hz
  subst z
  exact ((hz'.resolve_left hp').2 rfl).elim

variable {L : Type} [Fintype L] {u v : Ultra L} {x : L → Plane} {N : Set Plane}

def rootZone (u v : Ultra L) (x : L → Plane) (P : L → Prop) : Set Plane :=
  {p | ∃ a b c, Drawn u univ x a b c ∧ Critical u v a b c ∧
    (∀ i, P (corner a b c i)) ∧ p ∈ triangle (x a) (x b) (x c)}

theorem rootZone_closed (u v : Ultra L) (x : L → Plane) (P : L → Prop) :
    IsClosed (rootZone u v x P) := by
  have h : rootZone u v x P = ⋃ a, ⋃ b, ⋃ c,
      ⋃ (_ : Drawn u univ x a b c ∧ Critical u v a b c ∧ ∀ i, P (corner a b c i)),
        triangle (x a) (x b) (x c) := by
    ext p
    simp [rootZone,and_assoc]
  rw [h]
  refine isClosed_iUnion_of_finite (fun a => isClosed_iUnion_of_finite fun b =>
    isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun _ => ?_)
  exact ((Set.finite_singleton (x c)).insert (x b) |>.insert (x a)).isClosed_convexHull

theorem rootZone_terminal {P : L → Prop} (hs : Spaced u univ x) {i : L}
    (h : x i ∈ rootZone u v x P) : P i := by
  obtain ⟨a,b,c,hd,_,hp,hz⟩ := h
  rcases hd.only_vertices hs (mem_univ _) hz with rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2

theorem rootZone_disjoint (hs : Spaced u univ x) (P : L → Prop) :
    Disjoint (rootZone u v x P) (rootZone u v x (fun i => ¬ P i)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨a,b,c,h,_,ha,hz⟩ ⟨d,e,f,k,_,hd,hw⟩
  obtain ⟨i,j,he⟩ := h.meet hs k hz hw
  exact hd j (he ▸ ha i)

theorem root_face [DecidableEq L] (hn : 2 ≤ Fintype.card L) (hs : Spaced u univ x)
    (hc : IsConnected N) (hx : ∀ i, x i ∈ N) (hk : N ⊆ KG u v univ x)
    (hf : (N ∩ {p | OnGraph u univ x p}).Finite) :
    ∃ a b c, Drawn u univ x a b c ∧ Critical u v a b c ∧ u.d a c = u.height univ := by
  obtain ⟨i,j,hij,he⟩ := u.height_univ_attained hn
  have hnt : N.Nontrivial := ⟨x i,hx i,x j,hx j,fun h =>
    hij (hs.injOn (mem_univ i) (mem_univ j) h)⟩
  let P := fun a => u.d i a < u.height univ
  have hi : P i := by change u.d i i < _; rw [u.self,← he]; exact u.pos hij
  have hj : ¬ P j := he.not_lt
  have mono {a b : L} (h : u.d a b < u.height univ) : P a ↔ P b := by
    constructor
    · intro hh
      exact (u.tri i b a).trans_lt (max_lt hh h)
    · intro hh
      exact (u.tri i a b).trans_lt (max_lt hh (by rwa [u.symm b a]))
  by_contra! h
  have hcov : N ⊆ rootZone u v x P ∪ rootZone u v x (fun i => ¬ P i) := by
    refine subset_closed_of_finite_exceptions hc hnt
      ((rootZone_closed u v x P).union (rootZone_closed _ _ _ _)) hf ?_
    intro p hp
    rcases hk hp with hg|⟨a,b,c,hd,ht,hp'⟩
    · exact Or.inr ⟨hp,hg⟩
    have hl : u.d a c < u.height univ := lt_of_le_of_ne
      (u.d_le_height (mem_univ a) (mem_univ c)) (h a b c hd ht)
    have hall (r : Fin 3) : P a ↔ P (corner a b c r) := by
      fin_cases r
      · exact Iff.rfl
      · exact mono (hd.short.trans_lt hl)
      · exact mono hl
    left
    by_cases ha : P a
    · exact Or.inl ⟨a,b,c,hd,ht,fun r => (hall r).mp ha,hp'⟩
    · exact Or.inr ⟨a,b,c,hd,ht,fun r => mt (hall r).mpr ha,hp'⟩
  obtain ⟨p,_,ha,hb⟩ := isPreconnected_closed_iff.mp hc.isPreconnected _ _
    (rootZone_closed _ _ _ _) (rootZone_closed _ _ _ _) hcov
    ⟨x i,hx i,(hcov (hx i)).resolve_right (fun g => rootZone_terminal hs g hi)⟩
    ⟨x j,hx j,(hcov (hx j)).resolve_left (fun g => hj (rootZone_terminal hs g))⟩
  exact Set.disjoint_left.mp (rootZone_disjoint hs P) ha hb

end GP.Even
