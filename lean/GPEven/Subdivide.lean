import GPEven.SubdivideMarked

/-!
# Subdivision at all contacts of an optimal network, GP-199 §5.1

The contact set is assumed finite here. Every terminal belongs to this
set as a vertex of the original drawing. The subdivision represents the
same network as a subset of the plane, each original label still occurs
once, and the length remains exactly the supertree infimum.
-/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
  {x : L → Plane} {N : Set Plane}

theorem subdivide (hx : Spaced u univ x) (hn : 4 ≤ Fintype.card L)
    (hN : OptNetwork (univ.image x) N)
    (hf : (N ∩ {p | OnGraph u univ x p}).Finite) :
    ∃ r, Original u x r ∧ r.T = S (univ.image x) ∧ trace r = N ∧
      GTree r.V r.E ∧ Set.InjOn r.z r.V ∧
      (∀ i ∈ r.I, 2 ≤ (neighbors r.E i).card) ∧
      (∀ i ∈ r.I, ¬ OnGraph u univ x (r.z i) → (neighbors r.E i).card = 3) ∧
      (∀ i j, Adj r.E i j → ∀ p ∈ openSegment ℝ (r.z i) (r.z j), ¬ OnGraph u univ x p) := by
  classical
  letI : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  let Y := hf.toFinset
  have hy (p : Plane) : p ∈ Y ↔ p ∈ N ∧ OnGraph u univ x p := hf.mem_toFinset
  have hs : univ.image x ⊆ Y := by
    intro p hp
    refine (hy p).mpr ⟨hN.covers hp,?_⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact ⟨Pin.vertex a,Pin.vertex_valid ha,Pin.vertex_pt _ _⟩
  obtain ⟨V,E,z,ht,hY,hz,hl,hp,htr,hopen⟩ :=
    hN.clean_on (univ_nonempty.image _) hs (fun p h => ((hy p).mp h).1)
  obtain ⟨r,hr,rfl,rfl,rfl⟩ := original_on hx ht (hs.trans hY)
  refine ⟨r,hr,hl,hp,ht,hz,hr.no_leaf hl ht hz,?_,?_⟩
  · intro i hi hn'
    exact htr i (mem_sdiff.mp hi).1 (fun h => hn' ((hy _).mp h).2)
  intro i j hij p hp' hg
  have hmem : p ∈ N := hp ▸ plot_adj (V := r.V) (z := r.z) hij (openSegment_subset_segment _ _ _ hp')
  exact hopen _ _ hij _ hp' ((hy _).mpr ⟨hmem,hg⟩)

end GP.Even
