import GPEven.MoveForce

/-!
# Finding an uncarried exposed point

For a component carrying at most one open leaf we choose an exposed point
by taking a farthest vertex from the midpoint of that carrier. Tightness
excludes any third support in its closed diametral disk, even in case of a
tie among the relevant heights.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace

variable {L : Type} {u : Ultra L} {s A : Finset L} {x : L → Plane}
  {a b c : L} {r : Trial L} {E : Finset (L × L)}

theorem acute_sq (hs : Spaced u s x) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ht : dist (x a) (x b) = u.d a b) (hca : c ≠ a) (hcb : c ≠ b) :
    dist (x a) (x b) ^ 2 < dist (x c) (x a) ^ 2 + dist (x c) (x b) ^ 2 := by
  have ep := dist_pos.mpr (show x c ≠ x a from fun he => hca (hs.injOn hc ha he))
  have eq := dist_pos.mpr (show x c ≠ x b from fun he => hcb (hs.injOn hc hb he))
  rcases hs.two_step ha hb hc ht with hp|hp
  · exact lt_of_le_of_lt ((sq_le_sq₀ dist_nonneg ep.le).mpr hp) (lt_add_of_pos_right _ (sq_pos_of_pos eq))
  exact lt_of_le_of_lt ((sq_le_sq₀ dist_nonneg eq.le).mpr hp) (lt_add_of_pos_left _ (sq_pos_of_pos ep))

theorem acute_inner (hs : Spaced u s x) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ht : dist (x a) (x b) = u.d a b) (hca : c ≠ a) (hcb : c ≠ b) :
    0 < ⟪x a - x c,x b - x c⟫ := by
  have h := acute_sq hs ha hb hc ht hca hcb
  rw [dist_comm (x c) (x a),dist_comm (x c) (x b),dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show x a - x b = x a - x c - (x b - x c) by abel, norm_sub_sq_real] at h
  linarith only [h]

def Exposes (A : Finset L) (x : L → Plane) (a : L) (f : Plane) : Prop :=
  ∀ b ∈ A, b ≠ a → ⟪f,x b - x a⟫ < 0

theorem exposes_of_farthest (hd : Set.InjOn x A) {p : Plane} (ha : a ∈ A)
    (hm : ∀ b ∈ A, dist (x b) p ≤ dist (x a) p) : Exposes A x a (x a - p) := by
  intro b hb hn
  have h := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hm _ hb)
  rw [dist_eq_norm,dist_eq_norm, show x b - p = x a - p + (x b - x a) by abel,norm_add_sq_real] at h
  have hp := sq_pos_of_pos (dist_pos.mpr (show x b ≠ x a from fun h => hn (hd hb ha h)))
  rw [dist_eq_norm] at hp
  linarith only [hp,h]

namespace Component
variable [DecidableEq L] [Fintype L]

theorem exposed (ha : Component r.s E A) (he : TightSet u r.s r.x E)
    (hv : r.Valid u) (hcnt : (carriers r A).card ≤ 1)
    (hm : 3 ≤ A.card ∨ (carriers r A).card = 0) :
    ∃ a ∈ A, ∃ f, Exposes A r.x a f ∧ Uncarried r a := by
  have hfar : ∃ p : Plane, ∀ i ∈ carriers r A, ∃ c ∈ A,
      dist (r.x (r.P i).a) p < dist (r.x c) p ∧ dist (r.x (r.P i).b) p < dist (r.x c) p := by
    by_cases hn : (carriers r A).Nonempty
    · obtain ⟨i,hi⟩ := hn
      have hpos := card_pos.mpr (show (carriers r A).Nonempty from ⟨_,hi⟩)
      have hmany := hm.resolve_right hpos.ne'
      let a := (r.P i).a
      let b := (r.P i).b
      obtain ⟨hsi,_⟩ := mem_filter.mp hi
      obtain ⟨hki,_⟩ := Trial.mem_sliders.mp hsi
      obtain ⟨has,hbs,ht,_⟩ := hv.pin i hki
      have hsmall : ¬ A ⊆ {a,b} := by
        intro hs
        have h' := (card_le_card hs).trans (card_insert_le a {b})
        rw [card_singleton] at h'
        omega
      obtain ⟨c,hc,hec⟩ := not_subset.mp hsmall
      simp only [mem_insert,mem_singleton,not_or] at hec
      have hd := acute_sq hv.spaced has hbs (ha.sub hc) ht hec.1 hec.2
      refine ⟨AffineMap.lineMap (r.x a) (r.x b) (1/2 : ℝ),?_⟩
      intro k hk
      rw [card_le_one.mp hcnt k hk i hi]
      refine ⟨c,hc,?_⟩
      change dist (r.x a) _ < _ ∧ dist (r.x b) _ < _
      change dist (r.x a) (r.x b) ^ 2 < dist (r.x c) (r.x a) ^ 2 + dist (r.x c) (r.x b) ^ 2 at hd
      constructor <;> rw [← sq_lt_sq₀ dist_nonneg dist_nonneg,dist_line_sq,dist_line_sq,
        dist_self] <;> try rw [dist_comm (r.x b) (r.x a)]
      all_goals linarith only [hd]
    exact ⟨0,fun i hi => False.elim (hn ⟨_,hi⟩)⟩
  obtain ⟨p,hp⟩ := hfar
  obtain ⟨a,haa,hmax⟩ := exists_max_image A (fun i => dist (r.x i) p) ha.nonempty
  refine ⟨a,haa,_,exposes_of_farthest (fun _ h _ h' he => hv.spaced.injOn
    (ha.sub h) (ha.sub h') he) haa hmax,?_⟩
  intro i hi
  have hmem : (r.P i).a ∈ A ↔ (r.P i).b ∈ A := by
    obtain ⟨has,hbs,ht,_⟩ := hv.pin i (Trial.mem_sliders.mp hi).1
    exact ha.tight he has hbs ht
  constructor
  · intro he'
    obtain ⟨c,hc,hlt,_⟩ := hp i (mem_filter.mpr ⟨hi,he'.symm ▸ haa⟩)
    rw [he'] at hlt
    exact (not_lt_of_ge (hmax _ hc)) hlt
  intro he'
  obtain ⟨c,hc,_,hlt⟩ := hp i (mem_filter.mpr ⟨hi,hmem.mpr (he'.symm ▸ haa)⟩)
  rw [he'] at hlt
  exact (not_lt_of_ge (hmax _ hc)) hlt

end Component
end GP.Even
