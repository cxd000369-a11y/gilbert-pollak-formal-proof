import GP.HullBoundary

/-!
# Placing the selected network inside the actual triangle of §5

All unmarked vertices have strictly positive barycentric coordinates.
Marked vertices include endpoint parameters and the case of a single support.
-/
noncomputable section
namespace GP.Hull
open GP135

variable {L : Type} {s : Finset L} {x : L → Plane} {b : Tri} {v : Fin 3 → L}

theorem inside_triangle (hv : ∀ i, v i ∈ s)
    (cover : ∀ i ∈ s, ∃ j, v j = i) (hb : ∀ i, b i = x (v i))
    {z : Plane} (hz : ∀ l : Plane →ₗ[ℝ] ℝ, l ≠ 0 → ∃ i ∈ s, l z < l (x i)) :
    Inside b z := by
  have h : z ∈ interior (region s x) := InsideAll.mem_interior hz
  have he : x '' (s : Set L) = Set.range b := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,rfl⟩ := cover i hi
      exact ⟨j,hb j⟩
    · rintro ⟨i,rfl⟩
      exact ⟨v i,hv i,(hb i).symm⟩
  rw [region,he,b.interior_convexHull] at h
  exact fun i => (h i).le

theorem onSide_of_valid (cover : ∀ i ∈ s, ∃ j, v j = i)
    (hb : ∀ i, b i = x (v i)) {P : Pin L} {u : Ultra L}
    (hp : P.Valid u s x) : OnSide b (P.pt x) := by
  obtain ⟨i,hi⟩ := cover P.a hp.1
  obtain ⟨j,hj⟩ := cover P.b hp.2.1
  have he : P.pt x = edge b i j P.t := by
    rw [Pin.pt,edge,hb,hb,hi,hj]
  by_cases h : i = j
  · subst j
    obtain ⟨k,hk⟩ := exists_ne i
    refine ⟨i,k,hk.symm,0,⟨le_rfl,zero_le_one⟩,?_⟩
    rw [he]
    simp [edge]
  · exact ⟨i,j,h,P.t,hp.2.2.2,he⟩

end GP.Hull

