import GPEven.AssembleOrder

/-! # Jointly reading the endpoint table for a fixed marked universe -/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {x : L → Plane} {r : Trial L}
variable {i j : ℕ} {p : Plane} {P : Pin L} {d : Patch u v x}

namespace Assembly

structure Fits (v : Ultra L) (hs : Spaced u univ x) (p : Plane) (F : Finset L → ℝ) : Prop where
  graph : ∀ {P : Pin L}, P.Valid u univ x → P.pt x = p → F = edgeF u v univ P
  patch : ∀ d : Patch u v x, d.canon = d → p ∈ d.body →
    F = d.drawn.value hs v univ p

theorem exists_fitting (g : Geom u v) (hs : Spaced u univ x) (p : Plane) :
    ∃ F, Fits v hs p F := by
  by_cases hg : OnGraph u univ x p
  · obtain ⟨P,hp,he⟩ := hg
    refine ⟨edgeF u v univ P,⟨?_,?_⟩⟩
    · intro Q hq hf
      exact funext (edgeF_pin_unique v univ hs hp hq (he.trans hf.symm))
    · intro d _ hd
      exact (funext (d.drawn.value_pin hs g univ hd hp he)).symm
  by_cases hw : ∃ d : Patch u v x, d.canon = d ∧ p ∈ d.body
  · obtain ⟨d,hd,hp⟩ := hw
    refine ⟨d.drawn.value hs v univ p,⟨?_,?_⟩⟩
    · exact fun {P} hv he => False.elim (hg ⟨P,hv,he⟩)
    · intro e he hh
      have hde : d = e := hd.symm.trans ((d.canon_eq e (d.labels_eq e hs hg hp hh)).trans he)
      subst e
      rfl
  · refine ⟨fun _ => 0,⟨?_,?_⟩⟩
    · exact fun {P} hv he => False.elim (hg ⟨P,hv,he⟩)
    · exact fun d hd hh => False.elim (hw ⟨d,hd,hh⟩)

def table (g : Geom u v) (hs : Spaced u univ x) (r : Trial L) (i : ℕ) : Finset L → ℝ :=
  Classical.choose (exists_fitting g hs (r.z i))

theorem fits (g : Geom u v) (hs : Spaced u univ x) (r : Trial L) (i : ℕ) :
    Fits v hs (r.z i) (table g hs r i) :=
  Classical.choose_spec (exists_fitting g hs (r.z i))

end Assembly

theorem Covered.incident (h : Covered u v x r) (hr : Original u x r) (ht : GTree r.V r.E)
    (hi : i ∈ r.V) (hg : ¬ OnGraph u univ x (r.z i)) :
    ∃ d : Patch u v x, d.canon = d ∧ r.z i ∈ d.body := by
  obtain ⟨j,hj⟩ := hr.marked
  have hne : j ≠ i := fun he => hg (he ▸ hr.graph_mark hj)
  obtain ⟨k,hk,_⟩ := Cut.side_exists ht.spanning hi (hr.sub hj) hne
  obtain ⟨d,hd,hp,_⟩ := h.patch hk
  exact ⟨d,hd,hp⟩

omit [DecidableEq L] in
theorem Covered.neighbor (h : Covered u v x r) (hs : Spaced u univ x)
    (hg : ¬ OnGraph u univ x (r.z i)) (hd : d.canon = d) (hp : r.z i ∈ d.body)
    (ha : Adj r.E i j) : r.z j ∈ d.body := by
  obtain ⟨e,he,hh,hj⟩ := h.patch ha
  have hde : d = e := hd.symm.trans ((d.canon_eq e (d.labels_eq e hs hg hp hh)).trans he)
  exact hde.symm ▸ hj

namespace Assembly

theorem rules (h : Covered u v x r) (e : FaceEstimates u v univ)
    (hr : Original u x r) (ht : GTree r.V r.E) (hi : i ∈ r.V) :
    Rules (bound v) (table e.geom hr.fullSpaced r i) := by
  have hf := fits e.geom hr.fullSpaced r i
  by_cases hg : OnGraph u univ x (r.z i)
  · obtain ⟨P,hp,he⟩ := hg
    rw [hf.graph hp he]
    exact edgeF_rules e.geom e.even hp.2.2.2
  obtain ⟨d,hd,hp⟩ := h.incident hr ht hi hg
  rw [hf.patch d hd hp]
  exact d.drawn.value_rules hr.fullSpaced e.geom e.even hp

theorem lip (h : Covered u v x r) (e : FaceEstimates u v univ) (hs : Spaced u univ x)
    (ha : Adj r.E i j) (U : Finset L) :
    table e.geom hs r j U - table e.geom hs r i U ≤ dist (r.z i) (r.z j) := by
  obtain ⟨d,hd,hi,hj⟩ := h.patch ha
  rw [(fits e.geom hs r j).patch d hd hj,(fits e.geom hs r i).patch d hd hi]
  exact d.drawn.value_le hs (e.directional d.drawn.toFace) hi hj U

theorem mark_zero (g : Geom u v) (hr : Original u x r) (hi : i ∈ r.K) :
    table g hr.fullSpaced r i (r.B i) = 0 := by
  obtain ⟨a,hp,hb⟩ := hr.singleton i hi
  obtain ⟨hv,he⟩ := hr.pin_univ hi
  rw [(fits g hr.fullSpaced r i).graph hv he,hp,hb,edgeF_vertex_singleton]

end Assembly
end GP.Even
