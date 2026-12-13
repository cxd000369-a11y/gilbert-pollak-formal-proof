import GP.FacesBase
import GP.Trial
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Planar supporting lines and exposed labels for §§5.1–5.5

A label belongs to the boundary list if it maximizes a nonzero linear
functional. The definition retains collinear points, not just extreme points.
-/
noncomputable section
namespace GP.Hull
open GP135 Finset Module Filter Topology

abbrev Form := Plane →ₗ[ℝ] ℝ

/-- In dimension two a second linear coordinate separates points on every
line of a specified nonzero functional. -/
theorem transverse {f : Form} (hf : f ≠ 0) :
    ∃ g : Form, ∀ y z, f y = f z → g y = g z → y = z := by
  have hd := Dual.finrank_ker_add_one_of_ne_zero hf
  have hr : finrank ℝ (LinearMap.ker f) = 1 := by simpa [Plane] using hd
  obtain ⟨v,hv,hrep⟩ := finrank_eq_one_iff'.mp hr
  have hv' : (v : Plane) ∉ (⊥ : Submodule ℝ Plane) := by
    rw [Submodule.mem_bot]
    exact fun h => hv (Subtype.ext h)
  obtain ⟨g,hg,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hv' inferInstance
  refine ⟨g,?_⟩
  intro y z hfy hgy
  have hker : y-z ∈ LinearMap.ker f := by rw [LinearMap.mem_ker,map_sub,hfy,sub_self]
  obtain ⟨c,hc⟩ := hrep ⟨y-z,hker⟩
  have hce : c • (v : Plane) = y-z := congrArg Subtype.val hc
  have he := congrArg g hce
  rw [map_smul,smul_eq_mul,map_sub,hgy,sub_self] at he
  have hc0 := (mul_eq_zero.mp he).resolve_right hg
  rw [hc0,zero_smul] at hce
  exact sub_eq_zero.mp hce.symm

variable {L : Type} {s : Finset L} {x : L → Plane} {z : Plane}

def InsideAll (s : Finset L) (x : L → Plane) (z : Plane) : Prop :=
  ∀ l : Form, l ≠ 0 → ∃ i ∈ s, l z < l (x i)

/-- All support labels on supporting lines, including non-extreme ones. -/
def wall (s : Finset L) (x : L → Plane) : Finset L := by
  classical
  exact s.filter fun i => ∃ l : Form, l ≠ 0 ∧ ∀ j ∈ s, l (x j) ≤ l (x i)

theorem mem_wall {i : L} : i ∈ wall s x ↔
    i ∈ s ∧ ∃ l : Form, l ≠ 0 ∧ ∀ j ∈ s, l (x j) ≤ l (x i) := by
  classical
  exact mem_filter

theorem wall_subset (s : Finset L) (x : L → Plane) : wall s x ⊆ s :=
  fun _ hi => (mem_wall.mp hi).1

theorem exists_wall_max (hs : s.Nonempty) {f : Form} (hf : f ≠ 0) :
    ∃ i ∈ wall s x, ∀ j ∈ s, f (x j) ≤ f (x i) := by
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => f (x i)) hs
  exact ⟨i,mem_wall.mpr ⟨hi, f, hf, hm⟩,hm⟩

theorem InsideAll.wall (hz : InsideAll s x z) : InsideAll (wall s x) x z := by
  intro f hf
  obtain ⟨j,hj,hzj⟩ := hz f hf
  obtain ⟨i,hi,hm⟩ := exists_wall_max (x := x) ⟨j,hj⟩ hf
  exact ⟨i,hi,hzj.trans_le (hm j hj)⟩

/-- The two strict extrema against f and -f exclude every proper affine
subspace. This covers both the original set and its wall. -/
theorem InsideAll.span (hz : InsideAll s x z) :
    vectorSpan ℝ (x '' (s : Set L)) = ⊤ := by
  by_contra hne
  obtain ⟨l,hl,hm⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hne) inferInstance
  obtain ⟨i,hi,hzi⟩ := hz l hl
  obtain ⟨j,hj,hzj⟩ := hz (-l) (neg_ne_zero.mpr hl)
  have hmem : x i - x j ∈ vectorSpan ℝ (x '' (s : Set L)) :=
    vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem x hi) (Set.mem_image_of_mem x hj)
  have he : l (x i - x j) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hm]
    exact Submodule.mem_map.mpr ⟨_,hmem,rfl⟩
  rw [map_sub] at he
  rw [LinearMap.neg_apply,LinearMap.neg_apply] at hzj
  linarith

theorem InsideAll.affine (hz : InsideAll s x z) : affineSpan ℝ (x '' (s : Set L)) = ⊤ :=
  (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Plane Plane).mpr hz.span

theorem InsideAll.card (hz : InsideAll s x z) : 3 ≤ s.card := by
  let p : s → Plane := fun i => x i
  have he : Set.range p = x '' (s : Set L) := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := he.symm ▸ hz.affine
  haveI : Nonempty s := Fintype.card_pos_iff.mp
    (AffineSubspace.card_pos_of_affineSpan_eq_top ℝ Plane Plane hspan)
  have h := finrank_vectorSpan_range_add_one_le ℝ p
  rw [he,hz.span,finrank_top,Fintype.card_coe] at h
  simpa [Plane] using h

theorem InsideAll.triangle (hz : InsideAll s x z) (hc : s.card = 3) :
    ∃ (b : Tri) (a : Fin 3 → L),
      (∀ i, a i ∈ s) ∧ (∀ i ∈ s, ∃ j, a j = i) ∧ (∀ i, b i = x (a i)) := by
  let e : s ≃ Fin 3 := equivFinOfCardEq hc
  let a : Fin 3 → L := fun i => e.symm i
  let p : Fin 3 → Plane := fun i => x (a i)
  have ha (i) : a i ∈ s := (e.symm i).2
  have hall (i) (hi : i ∈ s) : ∃ j, a j = i :=
    ⟨e ⟨i,hi⟩,congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)⟩
  have he : Set.range p = x '' (s : Set L) := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨a i,ha i,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,rfl⟩ := hall i hi
      exact ⟨j,rfl⟩
  have hind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin 3),he,hz.span,finrank_top]
    simp [Plane]
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by rw [he,hz.affine]
  exact ⟨⟨p,hind,hspan⟩,a,ha,hall,fun _ => rfl⟩

end GP.Hull

