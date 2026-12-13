import GP.Select
import GP.Trim
import GP.Avoid
import GP.Fork
import GP.CutTree
import GP.MotionSlope
import GP.Interior
import GP.Hull

/-!
# The global contact inequality

A counterexample with the fewest contacts admits a compactly selected
representative. Only this representative needs to avoid the supporting
segments. Its contact graph has enough edges for the two-face count.
-/
noncomputable section
namespace GP
open Finset GP135

variable {L : Type} [Fintype L]

/-- Select one orientation of every tight pair. This ordering has no
relation to lengths, their multiplicities or the bottleneck paths. -/
theorem tight_exists (u : Ultra L) (s : Finset L) (x : L → Plane) :
    ∃ E : Finset (L × L), TightSet u s x E := by
  classical
  let e := Fintype.equivFin L
  let E := (s ×ˢ s).filter (fun p => e p.1 < e p.2 ∧ dist (x p.1) (x p.2) = u.d p.1 p.2)
  refine ⟨E, fun _ he => mem_product.mp (mem_filter.mp he).1, ?_, ?_⟩
  · intro p hp
    have h := (mem_filter.mp hp).2.1
    exact ⟨fun he => h.ne (congrArg e he),fun hs => (not_lt.mpr h.le) (mem_filter.mp hs).2.1⟩
  · intro i hi j hj hn
    constructor
    · intro hh
      rcases lt_or_gt_of_ne (e.injective.ne hn) with h|h
      · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h,hh⟩)
      · exact .inr (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,h,
          (dist_comm _ _).trans (hh.trans (u.symm _ _))⟩)
    · rintro (h|h)
      · exact (mem_filter.mp h).2.2
      · exact (dist_comm _ _).trans ((mem_filter.mp h).2.2.trans (u.symm _ _))

variable [DecidableEq L] {u : Ultra L} {f : Fees u} {r : Trial L}

namespace Trial

theorem Best.full_balanced (h : r.Best f) (ht : GTree r.V r.E) :
    r.Full ∧ (∀ i ∈ r.I, (∑ j ∈ neighbors r.E i, arm (r.z i) (r.z j)) = 0) ∧
    ∀ i ∈ r.I, ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 →
      ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j) := by
  have hz := h.irreducible.injOn ht h.sub h.marks_inj
  have hd := h.irreducible.degree ht h.marked h.sub
  have hp : ∀ e ∈ r.E, r.z e.1 ≠ r.z e.2 := by
    rintro ⟨a,b⟩ he heq
    have hne : a ≠ b := by rintro rfl; exact ht.no_loops he
    exact hne (hz (h.ends _ he).1 (h.ends _ he).2 heq)
  have hs (i : ℕ) (hi : i ∈ r.I) :=
    GP.star (N := neighbors r.E i) (p := r.z i) (z := r.z)
      (fun j hj heq => ht.not_mem_neighbors i
        ((hz (mem_sdiff.mp hi).1 (ht.neighbor_mem hj) heq).symm ▸ hj))
      (h.pair_min ht i (mem_sdiff.mp hi).1) (hd i hi)
  have hle := h.leaves ht hd h.many
  have hde : ∀ i ∈ r.I, (neighbors r.E i).card = 3 := fun i hi => (hs i hi).1
  exact ⟨⟨h.many,hp,ht.card,ht.trivalent_count h.sub hde hle,hle,hde⟩,
    fun i hi => (hs i hi).2.1,fun i hi => (hs i hi).2.2⟩

theorem Valid.triangle (hr : r.Valid u) (f : Fees u) (hf : r.Full)
    (ht : GTree r.V r.E) {b : Tri} {v : Fin 3 → L}
    (hv : ∀ i, v i ∈ r.s) (cover : ∀ i ∈ r.s, ∃ j, v j = i)
    (hb : ∀ i, b i = r.x (v i))
    (he : ∀ i j, dist (b i) (b j) = u.d (v i) (v j))
    (hin : ∀ i ∈ r.I, Hull.InsideAll r.s r.x (r.z i)) :
    q * r.R f ≤ r.T := by
  have hinner : ∀ i ∈ r.I, Inside b (r.z i) :=
    fun i hi => Hull.inside_triangle hv cover hb (hin i hi)
  have hside : ∀ i ∈ r.K, OnSide b (r.z i) := by
    intro i hi
    rw [hr.placed i hi]
    exact Hull.onSide_of_valid cover hb (hr.pin i hi)
  obtain ⟨t,htp,htb,htlen,htleaf⟩ := hr.as_tree hf ht hinner hside
  have he' (i j) : dist (r.x (v i)) (r.x (v j)) = u.d (v i) (v j) := by
    rw [← hb,← hb,he]
  have hbound := triangle_contact f hr.spaced hv hb he' t htp htb
  have heq : t.R f.H (graphPot f r.s r.x) = r.R f := by
    rw [Tree.R,htleaf,R]
    apply congrArg (f.H + ·)
    refine sum_congr rfl ?_
    intro i hi
    rw [hr.placed i hi]
    exact graphPot_pin f hr.spaced (hr.pin i hi) (r.B i)
  rwa [htlen,heq] at hbound

theorem Best.impossible (h : r.Best f) (hn : r.Trim) (ht : GTree r.V r.E) : False := by
  obtain ⟨hf,hbal,hs⟩ := h.full_balanced ht
  obtain ⟨E,he⟩ := tight_exists u r.s r.x
  obtain ⟨⟨hsize,hconn⟩,_⟩ := h.motion_balanced hn hf ht hbal h.marks_inj he
  have hd := h.irreducible.degree ht h.marked h.sub
  have hi := h.avoid_inner ht hd hf.many
  have ho := h.avoid_open ht hd hf.many hf.pos
  have hm := support_three h.toValid hf ht hs
  obtain ⟨C,hC,hoff,hsee,hinside,hcenter⟩ := interior h.toValid hf hn ht hs hi ho he
  have G := he.drawing h.spaced
  obtain ⟨_,b,v,hv,hcov,hb,hreal⟩ := G.tight_triangle hm
    (hconn.noIsolates (by omega)) hC hoff hsee hinside hsize he h.spaced
  exact (not_lt_of_ge (h.toValid.triangle f hf ht hv hcov hb hreal
    (fun i hi => hinside _ (hcenter i hi)))) (sub_pos.mp h.bad)

end Trial

/-- The contact inequality for every placement, all finite partitions
and every finite connected network in the comparison class. -/
theorem network (f : Fees u) (r : Trial L) (h : r.Valid u) : q * r.R f ≤ r.T := by
  by_contra! hbad
  obtain ⟨z,hz⟩ := Trial.exists_best (f := f) r h (sub_pos.mpr hbad)
  obtain ⟨w,hw,ht,_⟩ := hz.tree
  obtain ⟨a,ha,htrim,hat⟩ := hw.trim ht
  exact ha.impossible htrim hat

end GP

