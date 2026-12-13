import GPEven.SurfaceLip
import GPEven.ExtRules
import GPEven.RigidProjection
import GPEven.RigidFaces

/-! # The common table on the actual Euclidean triangle -/

noncomputable section
namespace GP.Even.Drawn
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {s W : Finset L} {A B C : L} {x : L → Plane}
variable {p r : Plane} {P : Pin L} {t : ℝ}

def value (h : Drawn u s x A B C) (hs : Spaced u s x) (v : Ultra L)
    (W : Finset L) (p : Plane) (U : Finset L) : ℝ :=
  GP.Even.atB u v W A B C (weights (h.frame hs) p) U

variable (h : Drawn u s x A B C) (hs : Spaced u s x)
variable (g : Geom u v) (hw : W.card % 2 = 0)
variable (hf : FaceLocalAll u v W A B C)

include g hw in
theorem value_rules (hp : p ∈ triangle (x A) (x B) (x C)) :
    Rules (bound v) (h.value hs v W p) :=
  faceF_rules g hw h.toFace (h.bary hs hp)

include hf in
theorem value_le (hp : p ∈ triangle (x A) (x B) (x C))
    (hr : r ∈ triangle (x A) (x B) (x C)) (U : Finset L) :
    h.value hs v W r U - h.value hs v W p U ≤ dist p r :=
  (hf.lip (h.bary hs hp) (h.bary hs hr) U).trans_eq (h.size hs p r)

include hf in
theorem value_strict (hp : p ∈ triangle (x A) (x B) (x C))
    (hr : r ∈ triangle (x A) (x B) (x C))
    (hnc : ¬ Critical u v A B C) (hd : 0 < dist p r) (U : Finset L) :
    h.value hs v W r U - h.value hs v W p U < dist p r :=
  (hf.strict (h.bary hs hp) (h.bary hs hr) hnc (hd.trans_eq (h.size hs p r).symm) U).trans_eq
    (h.size hs p r)

include g in
theorem value_AB (W : Finset L) (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    h.value hs v W (edge (h.frame hs) 0 1 t) U = edgeF u v W ⟨A,B,t⟩ U := by
  rw [← faceF_AB g h.toFace W ht]
  simp only [value,GP.Even.atB,weights,edge,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,
    AffineBasis.coord_apply]
  simp (config := {decide := true})

include g in
theorem value_AC (W : Finset L) (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    h.value hs v W (edge (h.frame hs) 0 2 t) U = edgeF u v W ⟨A,C,t⟩ U := by
  rw [← faceF_AC g h.toFace W ht]
  simp only [value,GP.Even.atB,weights,edge,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,
    AffineBasis.coord_apply]
  simp (config := {decide := true})

include g in
theorem value_BC (W : Finset L) (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    h.value hs v W (edge (h.frame hs) 1 2 t) U = edgeF u v W ⟨B,C,t⟩ U := by
  rw [← faceF_BC g h.toFace W ht]
  simp only [value,GP.Even.atB,weights,edge,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,
    AffineBasis.coord_apply]
  simp (config := {decide := true})

include g in
theorem value_edge_incr (W : Finset L) {i j : Fin 3} (he : i < j)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    h.value hs v W (edge (h.frame hs) i j t) U =
      edgeF u v W ⟨corner A B C i,corner A B C j,t⟩ U := by
  fin_cases i <;> fin_cases j <;> first
    | exact h.value_AB hs g W ht U
    | exact h.value_AC hs g W ht U
    | exact h.value_BC hs g W ht U
    | exact False.elim ((by decide : ¬ _ < _) he)

include g in
theorem value_edge (W : Finset L) {i j : Fin 3} (he : i ≠ j)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    h.value hs v W (edge (h.frame hs) i j t) U =
      edgeF u v W ⟨corner A B C i,corner A B C j,t⟩ U := by
  rcases lt_or_gt_of_ne he with hl|hl
  · exact h.value_edge_incr hs g W hl ht U
  · have h' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have e : edge (h.frame hs) i j t = edge (h.frame hs) j i (1-t) := by
      simp only [edge,AffineMap.lineMap_apply_module,sub_sub_cancel,add_comm]
    rw [e,h.value_edge_incr hs g W hl h']
    exact edgeF_rev u v W ⟨_,_,t⟩ U

include g in
theorem value_pin (W : Finset L) (hp : p ∈ triangle (x A) (x B) (x C))
    (hv : P.Valid u s x) (he : P.pt x = p) (U : Finset L) :
    h.value hs v W p U = edgeF u v W P U := by
  obtain ⟨i,j,hi,t,ht,he'⟩ := h.on_side hs hp ⟨P,hv,he⟩
  let Q : Pin L := ⟨corner A B C i,corner A B C j,t⟩
  have hQ : Q.Valid u s x := ⟨h.listed i,h.listed j,h.tied_corners i j,ht⟩
  have heQ : Q.pt x = P.pt x := by
    rw [he,he',edge,h.frame_corner hs i,h.frame_corner hs j]
    rfl
  exact (congrArg (fun y => h.value hs v W y U) he').trans
    ((h.value_edge hs g W hi ht U).trans (edgeF_pin_unique v W hs hQ hv heQ U))

end GP.Even.Drawn
