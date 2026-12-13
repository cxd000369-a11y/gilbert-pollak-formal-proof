import GPEven.PathOrder
import GPEven.RigidAngle
import GPEven.ZigMetric

/-! # Lemma 37. Rigid gluing from distances on consecutive triples

The two possible continuations from an edge are distinguished by the strict
angle test. The mixed Gram identity gives all distances to the new vertex
without choosing a global orientation. -/
noncomputable section
namespace GP.Even
open GP135 Motion Finset
open scoped RealInnerProductSpace

theorem mixed_gram (U V W : Plane) :
    cross U V * cross U W = ‖U‖ ^ 2 * ⟪V,W⟫ - ⟪U,V⟫ * ⟪U,W⟫ := by
  rw [coord_norm,coord_inner,coord_inner,coord_inner,cross,cross]
  ring

private theorem inner_equal {A B C a b c : Plane}
    (hab : dist A B = dist a b) (hac : dist A C = dist a c)
    (hbc : dist B C = dist b c) : ⟪B-A,C-A⟫ = ⟪b-a,c-a⟫ := by
  rw [dist_comm A B,dist_comm a b,dist_eq_norm,dist_eq_norm] at hab
  rw [dist_comm A C,dist_comm a c,dist_eq_norm,dist_eq_norm] at hac
  have hh := congrArg (fun z : ℝ => z^2) hbc
  dsimp at hh
  rw [dist_eq_norm,dist_eq_norm,show B-C=B-A-(C-A) by abel,show b-c=b-a-(c-a) by abel,
    norm_sub_sq_real (B-A) (C-A),norm_sub_sq_real (b-a) (c-a),hab,hac] at hh
  linarith

private theorem cross_pair_equal {U V W Z u v w z : Plane}
    (hu : ‖U‖ = ‖u‖) (hv : ‖V‖ = ‖v‖) (hw : ‖W‖ = ‖w‖)
    (huv : ⟪U,V⟫ = ⟪u,v⟫) (huw : ⟪U,W⟫ = ⟪u,w⟫)
    (huz : ⟪U,Z⟫ = ⟪u,z⟫) (hvz : ⟪V,Z⟫ = ⟪v,z⟫)
    (h : cross U V * cross U W < 0) (h' : cross u v * cross u w < 0) :
    cross U W * cross U Z = cross u w * cross u z := by
  have he : cross U V * cross U W = cross u v * cross u w := by
    have hs : (cross U V * cross U W)^2 = (cross u v * cross u w)^2 := by
      rw [mul_pow,mul_pow,gram_cross,gram_cross,gram_cross,gram_cross,hu,hv,hw,huv,huw]
    exact (sq_eq_sq₀ (neg_nonneg.mpr h.le) (neg_nonneg.mpr h'.le)).mp
      (by rw [neg_sq,neg_sq,hs]) |> neg_injective
  have hep : cross U V * cross U Z = cross u v * cross u z := by
    rw [mixed_gram,mixed_gram,hu,huv,huz,hvz]
  have hvp : cross U V ≠ 0 := left_ne_zero_of_mul h.ne
  apply mul_left_cancel₀ (pow_ne_zero 2 hvp)
  calc
    _ = (cross U V * cross U W) * (cross U V * cross U Z) := by ring
    _ = (cross u v * cross u w) * (cross u v * cross u z) := by rw [he,hep]
    _ = cross u v ^ 2 * (cross u w * cross u z) := by ring
    _ = _ := by rw [gram_cross,gram_cross,hu,hv,huv]

theorem glued_dist {A B C D P a b c d p : Plane}
    (hab : dist A B = dist a b) (hac : dist A C = dist a c)
    (had : dist A D = dist a d) (hap : dist A P = dist a p)
    (hbc : dist B C = dist b c) (hbd : dist B D = dist b d)
    (hbp : dist B P = dist b p) (hcp : dist C P = dist c p)
    (h : cross (B-A) (C-A) * cross (B-A) (D-A) < 0)
    (h' : cross (b-a) (c-a) * cross (b-a) (d-a) < 0) : dist D P = dist d p := by
  have hu : ‖B-A‖ = ‖b-a‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm B A,dist_comm b a,hab]
  have hv : ‖C-A‖ = ‖c-a‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm C A,dist_comm c a,hac]
  have hw : ‖D-A‖ = ‖d-a‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm D A,dist_comm d a,had]
  have hz : ‖P-A‖ = ‖p-a‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm P A,dist_comm p a,hap]
  have huv := inner_equal hab hac hbc
  have huw := inner_equal hab had hbd
  have huz := inner_equal hab hap hbp
  have hvz := inner_equal hac hap hcp
  have he := cross_pair_equal hu hv hw huv huw huz hvz h h'
  rw [mixed_gram,mixed_gram,huw,huz,hu] at he
  have hn : b-a ≠ 0 := by
    intro he
    rw [he] at h'; simp [cross] at h'
  have hin := mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) (sub_left_inj.mp he)
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm,dist_eq_norm,show D-P=D-A-(P-A) by abel,show d-p=d-a-(p-a) by abel,
    norm_sub_sq_real (D-A) (P-A),norm_sub_sq_real (d-a) (p-a),hw,hz,hin]

variable {N : ℕ} {P Q : ℕ → Plane}

/-- The five drawn distances on each adjoining pair of triangles put
their tips on opposite sides of the common edge. -/
def Alternates (N : ℕ) (P : ℕ → Plane) : Prop :=
  ∀ i, i+3 ≤ N → cross (P (i+2)-P (i+1)) (P i-P (i+1)) *
    cross (P (i+2)-P (i+1)) (P (i+3)-P (i+1)) < 0

theorem glued (hp : Alternates N P) (hq : Alternates N Q)
    (ht : ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 → dist (P i) (P k) = dist (Q i) (Q k)) :
    ∀ i ≤ N, ∀ k ≤ N, dist (P i) (P k) = dist (Q i) (Q k) := by
  have h (j) (hj : j ≤ N) : ∀ i ≤ j, ∀ k ≤ j, dist (P i) (P k) = dist (Q i) (Q k) := by
    induction j with
    | zero => exact fun i hi k hk => ht i (by omega) k (by omega) (by omega) (by omega)
    | succ j ih =>
      specialize ih (by omega)
      suffices hlast : ∀ i ≤ j+1, dist (P (j+1)) (P i) = dist (Q (j+1)) (Q i) by
        intro i hi k hk
        rcases Nat.eq_or_lt_of_le hi with rfl|hi
        · exact hlast k hk
        rcases Nat.eq_or_lt_of_le hk with rfl|hk
        · rw [dist_comm,dist_comm (Q i)]
          exact hlast i hi.le
        exact ih i (by omega) k (by omega)
      intro k hk
      by_cases hh : j+1 ≤ k+2
      · exact ht _ hj k (by omega) hh (by omega)
      let i := j-2
      have hi : i+3 = j+1 := by dsimp [i]; omega
      rw [← hi]
      exact glued_dist (ih (i+1) (by omega) (i+2) (by omega))
        (ih _ (by omega) i (by omega))
        (ht _ (by omega) _ (by omega) (by omega) (by omega))
        (ih _ (by omega) k (by omega)) (ih _ (by omega) _ (by omega))
        (ht _ (by omega) _ (by omega) (by omega) (by omega))
        (ih _ (by omega) _ (by omega)) (ih _ (by omega) _ (by omega))
        (hp i (by omega)) (hq i (by omega))
  exact h N le_rfl


theorem alternates_of_near {u : Ultra ℕ} (hs : Spaced u (range (N+1)) P)
    (ht : ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 → dist (P i) (P k) = u.d i k) :
    Alternates N P := by
  intro i hi
  exact tight_opposite hs (mem_range.mpr (show i+1 < N+1 by omega))
    (mem_range.mpr (show i+2 < N+1 by omega)) (mem_range.mpr (show i < N+1 by omega))
    (mem_range.mpr (show i+3 < N+1 by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (ht _ (by omega) _ (by omega) (by omega) (by omega))
    (ht _ (by omega) _ (by omega) (by omega) (by omega))
    (ht _ (by omega) _ (by omega) (by omega) (by omega))
    (ht _ (by omega) _ (by omega) (by omega) (by omega))

variable {L : Type} [Fintype L] {u : Ultra L} {x : L → Plane} {p : ℕ → L}
    {j : ℕ} {t : ℝ}

theorem zig_glue (hs : Spaced u univ x) (ht : 0 ≤ t)
    (hd : ∀ i ≤ N, ∀ k ≤ N, u.d (p i) (p k) = Zig.sep j t i k)
    (hnear : ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 →
      dist (x (p i)) (x (p k)) = u.d (p i) (p k)) :
    ∀ i ≤ N, ∀ k ≤ N, dist (x (p i)) (x (p k)) =
      dist (Zig.point j t i) (Zig.point j t k) := by
  let w : Ultra ℕ := {
    d := Zig.sep j t
    self := Zig.sep_self _ _
    symm := Zig.sep_symm _ _
    pos := fun h => lt_of_lt_of_le zero_lt_one (Zig.one_le_sep _ ht h)
    tri := Zig.sep_tri _ ht }
  have hp : Spaced w (range (N+1)) (x ∘ p) := by
    intro i hi k hk
    change Zig.sep j t i k ≤ _
    rw [← hd i (Nat.le_of_lt_succ (mem_range.mp hi)) k (Nat.le_of_lt_succ (mem_range.mp hk))]
    exact hs _ (mem_univ _) _ (mem_univ _)
  have hq : Spaced w (range (N+1)) (Zig.point j t) := fun i _ k _ => Zig.point_dist j ht i k
  have h1 : ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 →
      dist (x (p i)) (x (p k)) = w.d i k :=
    fun i hi k hk ha hb => (hnear i hi k hk ha hb).trans (hd _ hi _ hk)
  have h2 : ∀ i ≤ N, ∀ k ≤ N, i ≤ k+2 → k ≤ i+2 →
      dist (Zig.point j t i) (Zig.point j t k) = w.d i k := by
    intro i _ k _ ha hb
    rcases lt_trichotomy i k with h|h|h
    · exact (Zig.point_tight ht h).mpr hb
    · rw [h,dist_self,w.self]
    · rw [dist_comm,w.symm]
      exact (Zig.point_tight ht h).mpr ha
  exact glued (alternates_of_near hp h1) (alternates_of_near hq h2)
    (fun i hi k hk ha hb => (h1 _ hi _ hk ha hb).trans (h2 _ hi _ hk ha hb).symm)

end GP.Even
