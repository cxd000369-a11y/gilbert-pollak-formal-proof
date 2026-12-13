import GP.Wind
import Mathlib.Analysis.Normed.Module.Convex

/-!
Every open edge carries two constant side labels, also for a bridge.
A label approaching the middle of a segment therefore approaches
both endpoints. All neighborhoods below are in the full plane.
-/

noncomputable section
namespace GP.Wind
open GP135 Finset Filter Topology
open scoped Classical

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}

theorem segment_constant {A : Type} (g : Plane → A) (p q : Plane)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (AffineMap.lineMap p q t),
       g z = g (AffineMap.lineMap p q t)) : g p = g q := by
  have hS := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image
    (AffineMap.lineMap p q) AffineMap.lineMap_continuous.continuousOn
  apply const_of_preconnected hS
  · rintro _ ⟨t,ht,rfl⟩
    exact h t ht
  · exact ⟨0,by simp,by simp⟩
  · exact ⟨1,by simp,by simp⟩

theorem near_segment (a b z : Plane) :
    ∀ᶠ w in 𝓝 z, Joins a b w → Joins a b z := by
  by_cases hz : Joins a b z
  · exact Eventually.of_forall fun _ _ => hz
  have h : IsClosed {w | Joins a b w} :=
    (isCompact_Icc.image (AffineMap.lineMap_continuous (p := a) (v := b) (R := ℝ))).isClosed
  filter_upwards [h.isOpen_compl.mem_nhds hz] with _ hw
  exact fun he => (hw he).elim

theorem near_drawing (s : Finset L) (E : Finset (L × L)) (x : L → Plane) (z : Plane) :
    ∀ᶠ w in 𝓝 z, (∀ i ∈ s, x i = w → x i = z) ∧
      ∀ e ∈ E, Joins (x e.1) (x e.2) w → Joins (x e.1) (x e.2) z := by
  have hv : ∀ᶠ w in 𝓝 z, ∀ i ∈ s, x i = w → x i = z := by
    simp only [← Finset.mem_coe (s := s),eventually_all_finite s.finite_toSet]
    intro i _
    by_cases hi : x i = z
    · exact Eventually.of_forall fun _ _ => hi
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show z ∉ ({x i} : Set Plane) from Ne.symm hi)] with w hw
    exact fun he => (hw he.symm).elim
  refine hv.and ?_
  simp only [← Finset.mem_coe (s := E),eventually_all_finite E.finite_toSet]
  exact fun _ _ => near_segment _ _ _

namespace Chart
variable (D : Chart s E x)

abbrev point (x : L → Plane) (e : ↥E) (t : ℝ) :=
  AffineMap.lineMap (x e.val.1) (x e.val.2) t
abbrev hgt (e : ↥E) (p : Plane) := height D.c (x e.val.1) (x e.val.2) p

theorem hgt_zero (e : ↥E) (t : ℝ) :
    D.hgt e (point x e t) = 0 := height_line (D.gen _ e.property) t

theorem near_interior (e : ↥E) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ w in 𝓝 (point x e t), OnDrawing s E x w ↔ D.hgt e w = 0 := by
  have hp : par D.c (x e.val.1) (x e.val.2) (point x e t) ∈ Set.Ioo (0 : ℝ) 1 := by
    rwa [point,par_line (D.gen _ e.property)]
  filter_upwards [near_drawing s E x (point x e t),
    (par_cont D.c (x e.val.1) (x e.val.2)).continuousAt
      (isOpen_Ioo.mem_nhds hp)] with w hw hpar
  constructor
  · rintro (⟨i,hi,he⟩|⟨d,hd,u,hu,he⟩)
    · exact False.elim (D.G.clear _ e.property i hi t ht (hw.1 i hi he).symm)
    · have heq := joins_other D.G e.property hd ht (hw.2 d hd ⟨u,⟨hu.1.le,hu.2.le⟩,he⟩)
      subst d
      rw [← he]
      exact D.hgt_zero e u
  · intro hh
    exact .inr ⟨_,e.property,_,hpar,line_of_height (D.gen _ e.property) hh⟩

/-- Upper and lower labels near a fixed interior point. -/
def Adjacent (e : ↥E) (z : Plane) (A B : Tag s E) : Prop :=
  ∀ᶠ w in 𝓝 z, (0 < D.hgt e w → D.tag w = A) ∧ (D.hgt e w < 0 → D.tag w = B)

theorem adjacent_exists (e : ↥E) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ A B, D.Adjacent e (point x e t) A B := by
  let z := point x e t
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp (D.near_interior e ht)
  have hh : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z r := Metric.ball_mem_nhds z hr
  obtain ⟨u,v,hu,hv,_,_,hup,hdown⟩ := vertical_pair (D.hgt_zero e t) hh
  refine ⟨D.tag u,D.tag v,?_⟩
  unfold Adjacent
  filter_upwards [hh] with w hw
  constructor
  · intro h
    apply segment_constant D.tag
    intro l hl
    apply D.tag_const
    rw [hs ((convex_ball z r).lineMap_mem hw hu hl)]
    unfold hgt
    rw [height_affine]
    change 0 < height D.c (x e.val.1) (x e.val.2) w at h
    rcases hl.1.eq_or_lt with h0|h0
    · simp [← h0,h.ne']
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hl.2) h.le)
      (mul_pos h0 hup)).ne'
  · intro h
    apply segment_constant D.tag
    intro l hl
    apply D.tag_const
    rw [hs ((convex_ball z r).lineMap_mem hw hv hl)]
    unfold hgt
    rw [height_affine]
    change height D.c (x e.val.1) (x e.val.2) w < 0 at h
    rcases hl.1.eq_or_lt with h0|h0
    · simp [← h0,h.ne]
    exact (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.2) h.le)
      (mul_neg_of_pos_of_neg h0 hdown)).ne


theorem adjacent_unique {e : ↥E} {t : ℝ} {A B A' B' : Tag s E}
    (h : D.Adjacent e (point x e t) A B) (h' : D.Adjacent e (point x e t) A' B') :
    A = A' ∧ B = B' := by
  obtain ⟨u,v,⟨hu,hu'⟩,⟨hv,hv'⟩,_,_,hup,hdown⟩ := vertical_pair (D.hgt_zero e t) (h.and h')
  exact ⟨(hu.1 hup).symm.trans (hu'.1 hup), (hv.2 hdown).symm.trans (hv'.2 hdown)⟩

theorem adjacent_all (e : ↥E) :
    ∃ A B, ∀ t ∈ Set.Ioo (0 : ℝ) 1, D.Adjacent e (point x e t) A B := by
  have hm : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨A,B,h⟩ := D.adjacent_exists e hm
  let p : ℝ → Prop := fun t => D.Adjacent e (point x e t) A B
  have hloc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ u in 𝓝 t, p u = p t := by
    intro t ht
    obtain ⟨a,b,ha⟩ := D.adjacent_exists e ht
    have he : ∀ᶠ u in 𝓝 t, D.Adjacent e (point x e u) a b := by
      have hc : Continuous (point x e) := AffineMap.lineMap_continuous
      exact hc.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr ha)
    filter_upwards [he] with u hu
    apply propext
    constructor
    · intro hp
      obtain ⟨rfl,rfl⟩ := D.adjacent_unique hu hp
      exact ha
    · intro hp
      obtain ⟨rfl,rfl⟩ := D.adjacent_unique ha hp
      exact hu
  exact ⟨A,B,fun _ ht => (const_of_preconnected isPreconnected_Ioo hloc hm ht).mp h⟩

def upper (e : ↥E) : Tag s E := (D.adjacent_all e).choose
def lower (e : ↥E) : Tag s E := (D.adjacent_all e).choose_spec.choose

theorem adjacent (e : ↥E) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    D.Adjacent e (point x e t) (D.upper e) (D.lower e) :=
  (D.adjacent_all e).choose_spec.choose_spec _ ht

def side (p : ↥E × Bool) : Tag s E := if p.2 then D.upper p.1 else D.lower p.1

@[simp] theorem side_true (e : ↥E) : D.side (e,true) = D.upper e := rfl
@[simp] theorem side_false (e : ↥E) : D.side (e,false) = D.lower e := rfl

theorem jump_zero (e : ↥E) (f : Flow s E)
    (h : (D.side (e,true)).1 f = (D.side (e,false)).1 f) : f.val e = 0 :=
  D.jump e (t := 1/2) (by constructor <;> norm_num)
    (D.adjacent e (by constructor <;> norm_num)) f h

def carrier (A : Tag s E) : Set Plane := {z | ¬ OnDrawing s E x z ∧ D.tag z = A}

theorem near_sides (e : ↥E) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ w in 𝓝 (point x e t), ¬ OnDrawing s E x w →
      D.tag w = D.upper e ∨ D.tag w = D.lower e := by
  filter_upwards [D.near_interior e ht,D.adjacent e ht] with w hw h hn
  rcases lt_or_gt_of_ne (mt hw.mpr hn) with h'|h'
  · exact .inr (h.2 h')
  · exact .inl (h.1 h')

theorem side_of_closure (e : ↥E) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {A : Tag s E} (ha : point x e t ∈ closure (D.carrier A)) :
    ∃ b, D.side (e,b) = A := by
  obtain ⟨z,⟨hz,hza⟩,hs⟩ :=
    ((mem_closure_iff_frequently.mp ha).and_eventually (D.near_sides e ht)).exists
  rcases hs hz with h|h
  · exact ⟨true,h.symm.trans hza⟩
  · exact ⟨false,h.symm.trans hza⟩

theorem closure_side_open (e : ↥E) (b : Bool) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    point x e t ∈ closure (D.carrier (D.side (e,b))) := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨u,v,⟨hu,hu',hu''⟩,⟨hv,hv',hv''⟩,_,_,hup,hdown⟩ :=
    vertical_pair (D.hgt_zero e t)
      ((show ∀ᶠ w in 𝓝 (point x e t), w ∈ U from hU).and
        ((D.near_interior e ht).and (D.adjacent e ht)))
  cases b with
  | true => exact ⟨u,hu,mt hu'.mp hup.ne',hu''.1 hup⟩
  | false => exact ⟨v,hv,mt hv'.mp hdown.ne,hv''.2 hdown⟩

theorem closure_side (e : ↥E) (b : Bool) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point x e t ∈ closure (D.carrier (D.side (e,b))) := by
  have hc : Continuous (point x e) := AffineMap.lineMap_continuous
  have hs : point x e '' Set.Ioo (0 : ℝ) 1 ⊆ closure (D.carrier (D.side (e,b))) := by
    rintro _ ⟨_,hu,rfl⟩
    exact D.closure_side_open e b hu
  apply closure_minimal hs isClosed_closure
  exact mem_closure_image hc.continuousAt (by rwa [closure_Ioo zero_ne_one])

theorem carrier_end (e : ↥E) (b : Bool) {i : L} (hi : e.val.1 = i ∨ e.val.2 = i) :
    x i ∈ closure (D.carrier (D.side (e,b))) := by
  rcases hi with rfl|rfl
  · simpa [point] using D.closure_side e b (t := 0) (by simp)
  · simpa [point] using D.closure_side e b (t := 1) (by simp)

theorem common_face {C : Set Plane} (hC : IsConnected C)
    (hoff : ∀ z ∈ C, ¬ OnDrawing s E x z) (hsee : SeesAll s E x C) :
    ∃ A, C ⊆ D.carrier A ∧ ∀ i ∈ s, x i ∈ closure (D.carrier A) := by
  obtain ⟨p,hp⟩ := hC.nonempty
  let A := D.tag p
  have hc : C ⊆ D.carrier A := fun z hz =>
    ⟨hoff z hz,const_of_preconnected hC.isPreconnected
      (fun _ hw => D.tag_const (hoff _ hw)) hz hp⟩
  refine ⟨A,hc,fun i hi => ?_⟩
  rcases hsee i hi with ha|⟨e,he,hi',t,ht,ha⟩
  · exact closure_mono hc ha
  let d : ↥E := ⟨e,he⟩
  obtain ⟨b,hb⟩ := D.side_of_closure d ht (closure_mono hc ha)
  rw [← hb]
  exact D.carrier_end d b hi'

end Chart
end GP.Wind
