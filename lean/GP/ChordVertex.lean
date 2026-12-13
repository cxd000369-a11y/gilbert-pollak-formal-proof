import GP.Planar

/-! §2.2. Vertex to edge. The two distance cases are separated from
the Euclidean variance identity and the ultrametric estimates. -/

noncomputable section
namespace GP
open GP135

private theorem interp_sq {t X A B a b : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : |X-A| ≤ a) (hb : |X-B| ≤ b) :
    (X - ((1-t) * A + t * B)) ^ 2 ≤ ((1-t) * a + t * b) ^ 2 := by
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self _)
  rw [show X - ((1-t) * A + t * B) = (1-t) * (X-A) + t * (X-B) by ring]
  apply le_trans (abs_add_le _ _)
  have hw := sub_nonneg.mpr ht.2
  rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg ht.1]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hw) (mul_le_mul_of_nonneg_left hb ht.1)

/-- The scalar estimate uses the improved bound exactly in the mixed case. -/
private theorem vertex_sq {t X A B r R l : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hrR : r ≤ R)
    (hR : R ≤ max r l) (hlR : l ≤ max r R)
    (ha : |X-A| ≤ r) (hb : |X-B| ≤ R)
    (hsharp : r < l → X ≠ A → |X-B| ≤ r + (l-r)/2) :
    3 * (X - ((1-t) * A + t * B)) ^ 2 ≤
      4 * ((1-t) * r^2 + t * R^2 - t * (1-t) * l^2) := by
  rcases le_or_gt l r with h|h
  · have e : R = r := le_antisymm (by rwa [max_eq_left h] at hR) hrR
    subst R
    have h1 := interp_sq ht ha hb
    have h2 := (sq_le_sq₀ hl hr).mpr h
    have h3 := sq_nonneg ((2*t-1)*l)
    linarith only [h1,h2,h3]
  · have e : R = l := le_antisymm (by rwa [max_eq_right h.le] at hR)
      (by rwa [max_eq_right hrR] at hlR)
    subst R
    by_cases hx : X = A
    · have h1 := interp_sq ht (show |X-A| ≤ 0 by simp [hx]) hb
      have h2 := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg r)
      have h3 := sq_nonneg (t*l)
      linarith only [h1,h2,h3]
    · have h1 := interp_sq ht ha (hsharp h hx)
      have h2 := sq_nonneg (2*r - (r+3*l)*t)
      have h3 := mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hr hl).mpr h.le)) (sq_nonneg t)
      linarith only [h1,h2,h3]

theorem q_sq : q^2 = (3 : ℝ)/4 := by
  unfold q
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {s : Finset L} {x : L → Plane}

private theorem vertex_chord_sorted (f : Fees u) (hx : Spaced u s x)
    {i : L} (hi : i ∈ s) {P : Pin L} (hp : P.Valid u s x)
    (h : u.d i P.a ≤ u.d i P.b) (B : Finset L) :
    q * |f.p i B - P.cost f B| ≤ dist (x i) (P.pt x) := by
  have hf := vertex_sq hp.2.2.2 (u.nonneg i P.a) (u.nonneg P.a P.b) h
    (u.tri i P.b P.a) (by rw [u.symm i P.a]; exact u.tri P.a P.b i)
    (f.diff i P.a B) (f.diff i P.b B) (f.sharp i P.a P.b B)
  have ha := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (u.nonneg _ _) dist_nonneg).mpr (hx i hi P.a hp.1)) (sub_nonneg.mpr hp.2.2.2.2)
  have hb := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (u.nonneg _ _) dist_nonneg).mpr (hx i hi P.b hp.2.1)) hp.2.2.2.1
  apply (sq_le_sq₀ (mul_nonneg q_pos.le (abs_nonneg _)) dist_nonneg).mp
  rw [mul_pow, q_sq, sq_abs, Pin.pt, dist_line_sq, hp.2.2.1, Pin.cost]
  linarith only [hf,ha,hb]

theorem vertex_chord (f : Fees u) (hx : Spaced u s x) {i : L} (hi : i ∈ s)
    {P : Pin L} (hp : P.Valid u s x) (B : Finset L) :
    q * |f.p i B - P.cost f B| ≤ dist (x i) (P.pt x) := by
  rcases le_total (u.d i P.a) (u.d i P.b) with h|h
  · exact vertex_chord_sorted f hx hi hp h B
  · simpa only [Pin.rev_cost, Pin.rev_pt] using vertex_chord_sorted f hx hi hp.rev h B

end GP
