import GPEven.ZoneMotion
import GPEven.MoveCore

/-! If a sliding leaf lies on a triangle, its entire supporting segment
belongs to the triangle. This uses planarity of tight edges with all
support coordinates retained. -/

noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology

variable {L : Type} {u v : Ultra L} {r : Trial L} {W s : Finset L} {x : L → Plane}
    {a b c : L} {P : Pin L}

theorem Drawn.pin_ends (h : Drawn u s x a b c) (hs : Spaced u s x)
    (hp : P.Valid u s x) (ho : P.Open) (hz : P.pt x ∈ triangle (x a) (x b) (x c)) :
    x P.a ∈ triangle (x a) (x b) (x c) ∧ x P.b ∈ triangle (x a) (x b) (x c) := by
  obtain ⟨i,j,_,t,ht,he⟩ := h.on_side hs hz ⟨P,hp,rfl⟩
  let Q : Pin L := ⟨corner a b c i,corner a b c j,t⟩
  have hQ : Q.Valid u s x := ⟨h.listed i,h.listed j,h.tied_corners i j,ht⟩
  rw [edge,h.frame_corner hs,h.frame_corner hs] at he
  have hin (k : Fin 3) : x (corner a b c k) ∈ triangle (x a) (x b) (x c) := by
    apply subset_convexHull ℝ _
    rw [← h.range hs,← h.frame_corner hs]
    exact Set.mem_range_self k
  rcases planar hs hp hQ ho he with he'|he'
  · rw [he']; exact ⟨hin i,hin j⟩
  rw [he']; exact ⟨hin j,hin i⟩

variable [Fintype L] [DecidableEq L] {σ : ℕ → ℝ} {z : ℕ → Plane} {i : ℕ}

theorem zone_leaf (h : Top u v W r) (hd : Drawn u r.s r.x a b c) (hi : i ∈ r.K)
    (hs : r.SlideRate σ) (hf : r.Fit 0 σ z)
    (hp : r.z i ∈ triangle (r.x a) (r.x b) (r.x c)) :
    ∀ᶠ t : ℝ in 𝓝 0, r.z i + t • z i ∈ triangle (r.x a) (r.x b) (r.x c) := by
  by_cases ho : (r.P i).Open
  · have hp' := hp
    rw [h.placed i hi] at hp'
    obtain ⟨ha,hb⟩ := hd.pin_ends h.spaced (h.pin i hi) ho hp'
    filter_upwards [Pin.small_slide ho (σ i)] with t ht
    have he : r.z i + t • z i = ((r.P i).slide (σ i) t).pt r.x := by
      rw [h.placed i hi,hf i hi,Trial.rate,Pi.zero_apply,zero_add]
      simp only [Pin.pt,Pin.slide,AffineMap.lineMap_apply_module]
      module
    rw [he]
    exact (convex_convexHull ℝ _).lineMap_mem ha hb ⟨ht.2.1.le,ht.2.2.le⟩
  have hv : z i = 0 := by simp [hf i hi,Trial.rate,hs i hi ho]
  exact Eventually.of_forall fun t => by simpa only [hv,smul_zero,add_zero] using hp

end GP.Even
