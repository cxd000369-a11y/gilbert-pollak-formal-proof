import GPEven.AssembleTable

/-!
# Equality across a tree cut at the graph, §5.2

Each original rod can be read in either direction.  The global summation
uses one table at each vertex, with no need for a common face containing
the entire tree.  At a point of the support graph all incident faces use
the same endpoint value. At an interior point the faces are canonically
ordered by their unordered set of labels.
-/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {x : L → Plane} {r : Trial L}
variable {i j : ℕ} {d : Patch u v x}

namespace Assembly

theorem tight (h : Covered u v x r) (e : FaceEstimates u v univ)
    (hr : Original u x r) (ht : GTree r.V r.E) (he : bound v = r.T) :
    FaceSum.Tight r (table e.geom hr.fullSpaced r) (bound v) := by
  have hs := FaceSum.total_bound_adj hr.toValid ht
    (fun _ hi => rules h e hr ht hi) (fun ha => lip h e hr.fullSpaced ha)
  apply hs.2
  rw [sum_eq_zero (fun _ hi => mark_zero e.geom hr hi),add_zero,he]

theorem gain {g : Geom u v} {hs : Spaced u univ x}
    (ht : GTree r.V r.E) (hz : Set.InjOn r.z (↑r.V : Set ℕ))
    (ht' : FaceSum.Tight r (table g hs r) (bound v)) (ha : Adj r.E i j)
    (hd : d.canon = d) (hi : r.z i ∈ d.body) (hj : r.z j ∈ d.body) :
    Gain v univ d.drawn hs (r.z i) (r.z j) (remote r i j) := by
  have hn : r.z i ≠ r.z j := fun hu => Cut.adj_ne ht.spanning ha
    (hz (ha.ends ht.ends).1 (ha.ends ht.ends).2 hu)
  have hm := ht'.rod ha
  rw [(fits g hs r i).patch d hd hi,(fits g hs r j).patch d hd hj] at hm
  exact ⟨hi,hj,hn,hm⟩

theorem at_graph {g : Geom u v} {hs : Spaced u univ x}
    (ht' : FaceSum.Tight r (table g hs r) (bound v))
    (hi : i ∈ r.V) (P : Pin L) (hv : P.Valid u univ x) (he : P.pt x = r.z i) :
    (if i ∈ r.K then edgeF u v univ P (r.B i) else 0) +
      (∑ j ∈ neighbors r.E i, edgeF u v univ P (remote r i j)) = -bound v := by
  have hm := ht'.node i hi
  rwa [FaceSum.own,(fits g hs r i).graph hv he] at hm

end Assembly

theorem Covered.assemble (h : Covered u v x r) (e : FaceEstimates u v univ)
    (hr : Original u x r) (ht : GTree r.V r.E) (hz : Set.InjOn r.z (↑r.V : Set ℕ))
    (he : bound v = r.T) : Assembled u v x r := by
  have hs := Assembly.tight h e hr ht he
  constructor
  · intro i j ha
    obtain ⟨d,hd,hi,hj⟩ := h.patch ha
    exact ⟨d.a,d.b,d.c,d.drawn,hr.fullSpaced,Assembly.gain ht hz hs ha hd hi hj⟩
  · intro i hi hg
    obtain ⟨d,hd,hp⟩ := h.incident hr ht hi hg
    refine ⟨d.a,d.b,d.c,d.drawn,hr.fullSpaced,d.critical,?_,?_⟩
    · intro j hj
      have ha := mem_neighbors.mp hj
      exact Assembly.gain ht hz hs ha hd hp (h.neighbor hr.fullSpaced hg hd hp ha)
    · have hi' : i ∈ r.I := mem_sdiff.mpr ⟨hi,fun hk => hg (hr.graph_mark hk)⟩
      have hm := hs.node_unmarked hi'
      rw [(Assembly.fits e.geom hr.fullSpaced r i).patch d hd hp] at hm
      exact hm
  · intro i hi P hv hp
    exact Assembly.at_graph hs hi P hv hp

end GP.Even
