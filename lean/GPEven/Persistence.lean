import GPEven.MoveCore
import Mathlib.Analysis.Convex.Join

/-! Closedness of the allowed image as the supports move. In particular,
a specific witness to failure persists even if some tight edges disappear. -/

noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology
variable {L : Type}

private theorem compactExists {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] (P : X → K → Prop) (h : IsClosed {p : X × K | P p.1 p.2}) :
    IsClosed {x | ∃ y, P x y} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨(x,y),hy,rfl⟩, fun ⟨⟨_,y⟩,hy,rfl⟩ => ⟨y,hy⟩⟩

private theorem continuous_lm {X : Type} [TopologicalSpace X]
    {a b : X → Plane} {t : X → ℝ} (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous fun p => AffineMap.lineMap (a p) (b p) (t p) := by
  simp_rw [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub ht).smul ha).add (ht.smul hb)

theorem closed_segment {X : Type} [TopologicalSpace X] {a b z : X → Plane}
    (ha : Continuous a) (hb : Continuous b) (hz : Continuous z) :
    IsClosed {p | z p ∈ segment ℝ (a p) (b p)} := by
  let I := Set.Icc (0 : ℝ) 1
  convert compactExists (fun p (t : I) => AffineMap.lineMap (a p) (b p) t.val = z p)
    (isClosed_eq (continuous_lm (ha.comp continuous_fst) (hb.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)) (hz.comp continuous_fst)) using 1
  ext p
  simp [I,segment_eq_image_lineMap]

theorem closed_triangle {X : Type} [TopologicalSpace X] {a b c z : X → Plane}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hz : Continuous z) :
    IsClosed {p | z p ∈ triangle (a p) (b p) (c p)} := by
  let I := Set.Icc (0 : ℝ) 1
  convert compactExists (fun p (t : I) => z p ∈ segment ℝ (a p)
    (AffineMap.lineMap (b p) (c p) t.val))
    (closed_segment (ha.comp continuous_fst) (continuous_lm (hb.comp continuous_fst)
      (hc.comp continuous_fst) (continuous_subtype_val.comp continuous_snd))
      (hz.comp continuous_fst)) using 1
  ext p
  simp only [triangle, Set.mem_setOf_eq, convexHull_insert (Set.insert_nonempty _ _),
    convexJoin_singleton_left, convexHull_pair, Set.mem_iUnion]
  rw [segment_eq_image_lineMap]
  exact ⟨fun ⟨_,⟨t, ht, rfl⟩,hp⟩ => ⟨⟨t,ht⟩,hp⟩,
    fun ⟨t,ht⟩ => ⟨_,⟨t.val,t.property,rfl⟩,ht⟩⟩

private theorem closed_exists {X K : Type} [TopologicalSpace X] [Finite K]
    {P : X → K → Prop} (h : ∀ i, IsClosed {p | P p i}) : IsClosed {p | ∃ i, P p i} := by
  simpa only [← Set.setOf_exists] using isClosed_iUnion_of_finite h

private theorem closed_const {X : Type} [TopologicalSpace X] (P : Prop) :
    IsClosed {_p : X | P} := by
  by_cases h : P <;> simp [h]

theorem closed_graph [Finite L] {X : Type} [TopologicalSpace X]
    (u : Ultra L) (s : Finset L) {x : X → L → Plane} {z : X → Plane}
    (hx : Continuous x) (hz : Continuous z) :
    IsClosed {p | OnGraph u s (x p) (z p)} := by
  have h : IsClosed {p | ∃ a b : L, a ∈ s ∧ b ∈ s ∧ dist (x p a) (x p b) = u.d a b ∧
      z p ∈ segment ℝ (x p a) (x p b)} := by
    apply closed_exists
    intro a
    apply closed_exists
    intro b
    have ha := (continuous_apply a).comp hx
    have hb := (continuous_apply b).comp hx
    exact (closed_const _).inter ((closed_const _).inter
      ((isClosed_eq (ha.dist hb) continuous_const).inter (closed_segment ha hb hz)))
  convert h using 1
  ext p
  simp only [OnGraph, Set.mem_setOf_eq, segment_eq_image_lineMap]
  exact ⟨fun ⟨P, ⟨ha,hb,he,ht⟩,hf⟩ => ⟨P.a,P.b,ha,hb,he,P.t,ht,hf⟩,
    fun ⟨a,b,ha,hb,he,t,ht,hf⟩ => ⟨⟨a,b,t⟩,⟨ha,hb,he,ht⟩,hf⟩⟩

theorem closed_KG [Finite L] {X : Type} [TopologicalSpace X]
    (u v : Ultra L) (s : Finset L) {x : X → L → Plane} {z : X → Plane}
    (hx : Continuous x) (hz : Continuous z) :
    IsClosed {p | z p ∈ KG u v s (x p)} := by
  have h : IsClosed {p | ∃ a b c, Drawn u s (x p) a b c ∧ Critical u v a b c ∧
        z p ∈ triangle (x p a) (x p b) (x p c)} := by
    apply closed_exists
    intro a
    apply closed_exists
    intro b
    apply closed_exists
    intro c
    have ha := (continuous_apply a).comp hx
    have hb := (continuous_apply b).comp hx
    have hc := (continuous_apply c).comp hx
    have hd : IsClosed {p | Drawn u s (x p) a b c} := by
      have hd : ∀ (y : L → Plane), Drawn u s y a b c ↔ Face u a b c ∧ a ∈ s ∧
          b ∈ s ∧ c ∈ s ∧ dist (y a) (y b) = u.d a b ∧ dist (y a) (y c) = u.d a c ∧
          dist (y b) (y c) = u.d b c :=
        fun _ => ⟨fun h => ⟨h.toFace,h.ma,h.mb,h.mc,h.ab,h.ac,h.bc⟩,
          fun ⟨hf,hm,hn,ho,hab,hac,hbc⟩ => ⟨hf,hm,hn,ho,hab,hac,hbc⟩⟩
      simp only [hd]
      exact (closed_const _).inter ((closed_const _).inter ((closed_const _).inter
        ((closed_const _).inter ((isClosed_eq (ha.dist hb) continuous_const).inter
        ((isClosed_eq (ha.dist hc) continuous_const).inter
        (isClosed_eq (hb.dist hc) continuous_const))))))
    exact hd.inter ((closed_const _).inter (closed_triangle ha hb hc hz))
  exact (closed_graph u s hx hz).union h

theorem KG_closed [Finite L] (u v : Ultra L) (s : Finset L) (x : L → Plane) :
    IsClosed (KG u v s x) :=
  closed_KG u v s (continuous_const (y := x)) continuous_id

theorem trace_curve {r : Trial L} {p : Plane} (hp : p ∈ trace r)
    (w : L → Plane) (σ : ℕ → ℝ) (z : ℕ → Plane) :
    ∃ c : ℝ → Plane, Continuous c ∧ c 0 = p ∧ ∀ t, c t ∈ trace (r.act w σ z t) := by
  have hm (i : ℕ) : Continuous (fun t => move r.z z t i) :=
    continuous_const.add (continuous_id.smul continuous_const)
  rcases hp with ⟨i,hi,rfl⟩ | hp
  · exact ⟨_,hm i,move_zero _ _ _,fun _ => Or.inl ⟨i,hi,rfl⟩⟩
  obtain ⟨e,he,hp⟩ := mem_rodUnion.mp hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s,hs,rfl⟩ := hp
  refine ⟨_,continuous_lm (hm e.1) (hm e.2) (continuous_const (y := s)), by simp, fun t =>
    Or.inr (mem_rodUnion.mpr ⟨e,he,?_⟩)⟩
  rw [segment_eq_image_lineMap]
  exact ⟨s,hs,rfl⟩

variable [Fintype L] [DecidableEq L]

theorem Bad.stable {u v : Ultra L} {W : Finset L} {r : Trial L}
    (h : Bad u v W r) : StableBad u v W r := by
  intro w σ z
  rcases h with h | ⟨hd,h⟩
  · exact Eventually.of_forall (fun _ _ he => Or.inl (he.symm ▸ h))
  obtain ⟨p,hp,hn⟩ := Set.not_subset.mp h
  obtain ⟨c,hc,h0,ht⟩ := trace_curve hp w σ z
  have hw : Continuous (move r.x w) := continuous_pi fun _ =>
    continuous_const.add (continuous_id.smul continuous_const)
  have hnc : (0 : ℝ) ∈ {t | c t ∈ KG u v r.s (move r.x w t)}ᶜ := by
    have hh : move r.x w 0 = r.x := funext (move_zero _ _)
    exact show c 0 ∉ KG u v r.s (move r.x w 0) from by rw [hh,h0]; exact hn
  filter_upwards [(closed_KG u v r.s hw hc).isOpen_compl.eventually_mem hnc] with t he B hb
  exact Or.inr ⟨hb.trans hd,fun hs => he (hs (ht t))⟩

end GP.Even
