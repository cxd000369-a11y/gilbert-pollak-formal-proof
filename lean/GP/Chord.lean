import GP.ChordCore

/-! The boundary potential on the support graph, and its restriction
to the three sides of a triangle of actual tight edges. -/

noncomputable section
namespace GP
open GP135

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {s : Finset L} {x : L → Plane}

/-- All descriptions of a point by valid pins yield the same cost. -/
theorem pin_cost_unique (f : Fees u) (hx : Spaced u s x) {P Q : Pin L}
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (he : P.pt x = Q.pt x) (B : Finset L) :
    P.cost f B = Q.cost f B := by
  have h := chord f hx hp hq B
  rw [he,dist_self] at h
  by_contra hn
  exact not_le.mpr (mul_pos q_pos (abs_pos.mpr (sub_ne_zero.mpr hn))) h

/-- Defined arbitrarily as zero off the support graph. Theorems using this
function evaluate it only on the graph. -/
def graphPot (f : Fees u) (s : Finset L) (x : L → Plane) : Pot L := by
  classical
  exact fun B z => if h : OnGraph u s x z then h.choose.cost f B else 0

theorem graphPot_pin (f : Fees u) (hx : Spaced u s x) {P : Pin L}
    (hp : P.Valid u s x) (B : Finset L) :
    graphPot f s x B (P.pt x) = P.cost f B := by
  have he : OnGraph u s x (P.pt x) := ⟨P,hp,rfl⟩
  rw [graphPot,dif_pos he]
  exact pin_cost_unique f hx he.choose_spec.1 hp he.choose_spec.2 B

theorem graphPot_vertex (f : Fees u) (hx : Spaced u s x) {i : L} (hi : i ∈ s)
    (B : Finset L) : graphPot f s x B (x i) = f.p i B := by
  simpa only [Pin.vertex_pt, Pin.vertex_cost] using graphPot_pin f hx (Pin.vertex_valid hi) B

theorem graphPot_chord (f : Fees u) (hx : Spaced u s x) {z w : Plane}
    (hz : OnGraph u s x z) (hw : OnGraph u s x w) (B : Finset L) :
    q * |graphPot f s x B z - graphPot f s x B w| ≤ dist z w := by
  obtain ⟨P,hp,rfl⟩ := hz
  obtain ⟨Q,hq,rfl⟩ := hw
  rw [graphPot_pin f hx hp,graphPot_pin f hx hq]
  exact chord f hx hp hq B

theorem graphPot_edge (f : Fees u) (hx : Spaced u s x) {b : Tri} {v : Fin 3 → L}
    (hv : ∀ i, v i ∈ s) (hb : ∀ i, b i = x (v i))
    (ht : ∀ i j, dist (x (v i)) (x (v j)) = u.d (v i) (v j))
    (B : Finset L) (i j : Fin 3) (_hij : i ≠ j) (t : ℝ) (ht' : t ∈ Set.Icc (0 : ℝ) 1) :
    graphPot f s x B (edge b i j t) = interp (fun k => f.p (v k) B) i j t := by
  let P : Pin L := ⟨v i,v j,t⟩
  have hp : P.Valid u s x := ⟨hv i,hv j,ht i j,ht'⟩
  rw [edge,hb,hb]
  exact graphPot_pin f hx hp B

/-- The boundary hypothesis of GP135.Tree.section5_boundary, derived for
every label group from the actual edge lengths and the full ultrametric fees. -/
theorem triangle_chord (f : Fees u) (hx : Spaced u s x) {b : Tri} {v : Fin 3 → L}
    (hv : ∀ i, v i ∈ s) (hb : ∀ i, b i = x (v i))
    (ht : ∀ i j, dist (x (v i)) (x (v j)) = u.d (v i) (v j))
    (B : Finset L) : BoundaryChord b (fun i => f.p (v i) B) := by
  intro i j k l _ _ t ht' r hr
  let P : Pin L := ⟨v i,v j,t⟩
  let Q : Pin L := ⟨v k,v l,r⟩
  have hp : P.Valid u s x := ⟨hv i,hv j,ht i j,ht'⟩
  have hq : Q.Valid u s x := ⟨hv k,hv l,ht k l,hr⟩
  simp only [edge,hb]
  exact chord f hx hp hq B

/-- Apply the previous kernel-checked tree identity to the actual graph
potential. No boundary chord estimate is assumed here. -/
theorem triangle_contact (f : Fees u) (hx : Spaced u s x) {b : Tri} {v : Fin 3 → L}
    (hv : ∀ i, v i ∈ s) (hb : ∀ i, b i = x (v i))
    (ht : ∀ i j, dist (x (v i)) (x (v j)) = u.d (v i) (v j))
    (T : GP135.Tree L) (hp : T.Partition) (hT : T.Placed b) :
    q * T.R f.H (graphPot f s x) ≤ T.length := by
  exact (GP135.Tree.section5_boundary (a := fun B i => f.p (v i) B)
    (fun i => f.rules (v i)) (triangle_chord f hx hv hb ht) (graphPot f s x)
    (graphPot_edge f hx hv hb ht) T hp hT).2.2.2.2

end GP
