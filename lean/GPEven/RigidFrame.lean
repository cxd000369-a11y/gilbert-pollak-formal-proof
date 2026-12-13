import GPEven.RigidBalance
import GPEven.RigidProjection

/-! # Physical junctions and their coordinates -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} {u : Ultra L} {A B C : L} {x : L → Plane}
  {s : Finset L} {p : Plane}
namespace Drawn

theorem balance (h : Drawn u s x A B C) (hs : Spaced u s x) {T : Fin 3 → Plane}
    (hb : ∑ i, (dist p (T i))⁻¹ • (T i - p) = (0 : Plane)) :
    BalanceX u A B C (weights (h.frame hs) p) (weights (h.frame hs) ∘ T) := by
  let t := h.frame hs
  have sumdiff (i : Fin 3) :
      ∑ j, (weights t (T j) i - weights t p i) / dist p (T j) = 0 := by
    have he := congrArg (t.coord i).linear hb
    rw [map_sum,map_zero] at he
    have hm (j) : (t.coord i).linear (T j-p) = weights t (T j) i - weights t p i :=
      (t.coord i).linearMap_vsub (T j) p
    simp only [map_smul,hm,smul_eq_mul] at he
    simpa only [div_eq_inv_mul] using he
  unfold BalanceX
  calc
    _ = ∑ i, (u.d A B / 2) * ((weights t (T i) 1 - weights t p 1) / dist p (T i) -
        (weights t (T i) 0 - weights t p 0) / dist p (T i)) := by
      apply sum_congr rfl
      intro i _
      rw [rayX,Function.comp_apply,h.size hs]
      unfold faceDX
      dsimp only [t]
      ring
    _ = 0 := by rw [← mul_sum,sum_sub_distrib,sumdiff,sumdiff,sub_self,mul_zero]

theorem zero_onGraph (h : Drawn u s x A B C) (hs : Spaced u s x)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hg : OnGraph u s x p) :
    ∃ k, weights (h.frame hs) p k = 0 := by
  have h0 : ¬ ∀ i, 0 < (h.frame hs).coord i p :=
    fun he => h.not_onGraph hs ((h.strict_iff hs).mpr he) hg
  push_neg at h0
  obtain ⟨k,hk⟩ := h0
  exact ⟨k,le_antisymm hk ((h.inside_iff hs).mp hp _)⟩

theorem vertex_at (h : Drawn u s x A B C) (hs : Spaced u s x)
    (hp : p ∈ triangle (x A) (x B) (x C)) (i : Fin 3) :
    VertexAt (weights (h.frame hs) p) i ↔ p = x (corner A B C i) := by
  rw [vertexAt_iff _ _ ((h.inside_iff hs).mp hp) i,h.frame_corner hs]

theorem vertex_of_label (h : Drawn u s x A B C) (hs : Spaced u s x)
    {a : L} (ha : a ∈ s) (hp : x a ∈ triangle (x A) (x B) (x C)) :
    ∃ i, corner A B C i = a ∧ VertexAt (weights (h.frame hs) (x a)) i := by
  have hm : ∃ i, corner A B C i = a := by
    rcases h.only_vertices hs ha hp with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,hi,(h.vertex_at hs hp i).mpr (congrArg x hi.symm)⟩


theorem edge_of_nonlabel (h : Drawn u s x A B C) (hs : Spaced u s x)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hg : OnGraph u s x p)
    (hn : ∀ i ∈ s, p ≠ x i) :
    ∃ i j, EdgeAt (weights (h.frame hs) p) i j := by
  let Q := weights (h.frame hs) p
  have hi : ∃ i, 0 < Q i := by
    by_contra! he
    have hh : Q 0 + Q 1 + Q 2 = 1 := weights_sum _ _
    linarith only [he 0,he 1,he 2,hh]
  obtain ⟨i,hi⟩ := hi
  have hj : ∃ j, j ≠ i ∧ 0 < Q j := by
    by_contra! hk
    apply hn _ (h.listed i)
    apply (h.vertex_at hs hp i).mp
    intro k
    constructor
    · intro he
      by_contra hne
      exact not_le_of_gt he (hk k hne)
    rintro rfl
    exact hi
  obtain ⟨j,hj,hj'⟩ := hj
  obtain ⟨k,hk⟩ := h.zero_onGraph hs hp hg
  have hki : k ≠ i := by rintro rfl; exact hi.ne' hk
  have hkj : k ≠ j := by rintro rfl; exact hj'.ne' hk
  have ha (l : Fin 3) : l = i ∨ l = j ∨ l = k :=
    (by decide : ∀ a b c l : Fin 3, b ≠ a → c ≠ a → c ≠ b → l = a ∨ l = b ∨ l = c)
      i j k l hj hki hkj
  refine ⟨i,j,hj.symm,?_⟩
  intro l
  constructor
  · intro hl
    exact (ha l).imp_right fun he => he.resolve_right (fun e => hl.ne' (e.symm ▸ hk))
  rintro (rfl|rfl)
  · exact hi
  exact hj'

variable [Fintype L] [DecidableEq L] {v : Ultra L} {W U : Finset L} {r : Plane}

theorem chord (h : Drawn u s x A B C) (hs : Spaced u s x)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hr : r ∈ triangle (x A) (x B) (x C))
    (hn : p ≠ r)
    (he : GP.Even.atB u v W A B C (weights (h.frame hs) r) U -
      GP.Even.atB u v W A B C (weights (h.frame hs) p) U = dist p r) :
    SatChord u v W A B C (weights (h.frame hs) p) (weights (h.frame hs) r) U :=
  ⟨h.bary hs hp,h.bary hs hr,(dist_pos.mpr hn).trans_eq (h.size hs p r).symm,
    he.trans (h.size hs p r).symm⟩

end Drawn
end GP.Even
