import GP.Trial
import GP.MSTGraph

/-!
Removing an undirected rod partitions a finite tree into two sides.
An oriented side starts *past* its initial node.  The corresponding limb
includes the cut rod, so that the initial node can be placed at a contact.
-/
noncomputable section

namespace GP.Cut
open Finset MST

variable {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i j k l a b : ℕ}

/-- Choose the actual stored orientation, independent of how the edge is traversed. -/
def rod (E : Finset (ℕ × ℕ)) (i j : ℕ) : ℕ × ℕ :=
  if (i,j) ∈ E then (i,j) else (j,i)

def side (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) : Finset ℕ := by
  classical
  exact V.filter (fun k => Reach (E.erase (rod E i j)) j k)

def limb (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) : Finset (ℕ × ℕ) :=
  E.filter fun e => e.1 ∈ side V E i j ∨ e.2 ∈ side V E i j

theorem rod_cases (E : Finset (ℕ × ℕ)) (i j : ℕ) :
    rod E i j = (i,j) ∨ rod E i j = (j,i) := by
  unfold rod
  split <;> simp

theorem rod_mem (h : Adj E i j) : rod E i j ∈ E := by
  unfold rod
  split
  · assumption
  · next hne => exact h.resolve_left hne

theorem rod_swap (t : Spanning V E) (h : Adj E i j) : rod E j i = rod E i j := by
  unfold rod
  rcases h with h | h
  · rw [if_pos h, if_neg (show (j,i) ∉ E from t.simple h)]
  · rw [if_pos h, if_neg (show (i,j) ∉ E from t.simple h)]

theorem adj_ne (t : Spanning V E) (h : Adj E i j) : i ≠ j := by
  rintro rfl
  have he : (i,i) ∈ E := h.elim id id
  exact t.simple he he

theorem sep (t : Spanning V E) (h : Adj E i j) : ¬ Reach (E.erase (rod E i j)) i j := by
  have hn := t.essential _ (rod_mem h)
  rcases rod_cases E i j with h' | h' <;> rw [h'] at hn ⊢
  · exact hn
  · exact fun h => hn h.symm

theorem mem_side :
    k ∈ side V E i j ↔ k ∈ V ∧ Reach (E.erase (rod E i j)) j k := by
  classical
  exact mem_filter

theorem side_subset (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) :
    side V E i j ⊆ V := by
  intro k hk
  exact (mem_side.mp hk).1

theorem side_self (t : Spanning V E) (h : Adj E i j) : j ∈ side V E i j :=
  mem_side.mpr ⟨(h.ends t.valid).2, Reach.refl _⟩

theorem side_excl (t : Spanning V E) (h : Adj E i j) : i ∉ side V E i j :=
  fun hm => sep t h (mem_side.mp hm).2.symm

theorem side_other (t : Spanning V E) {i j : ℕ} {e : ℕ × ℕ} (he : e ∈ E)
    (hne : e ≠ rod E i j) :
    e.1 ∈ side V E i j ↔ e.2 ∈ side V E i j := by
  obtain ⟨ha,hb⟩ := mem_product.mp (t.valid he)
  have hstep : Reach (E.erase (rod E i j)) e.1 e.2 :=
    Reach.step (Or.inl (mem_erase.mpr ⟨hne,he⟩))
  exact ⟨fun hm => mem_side.mpr ⟨hb,(mem_side.mp hm).2.trans hstep⟩,
         fun hm => mem_side.mpr ⟨ha,(mem_side.mp hm).2.trans hstep.symm⟩⟩

theorem side_step (t : Spanning V E) (h : Adj E i j) (hab : Adj E a b)
    (ha : a ∈ side V E i j) : b ∈ side V E i j ∨ (a = j ∧ b = i) := by
  have hai : a ≠ i := fun he => side_excl t h (he ▸ ha)
  rcases hab with he | he
  · by_cases hx : (a,b) = rod E i j
    · rcases rod_cases E i j with hx' | hx'
      · exact (hai (congrArg Prod.fst (hx.trans hx'))).elim
      · exact Or.inr (Prod.mk.inj (hx.trans hx'))
    exact Or.inl ((side_other t he hx).mp ha)
  · by_cases hx : (b,a) = rod E i j
    · rcases rod_cases E i j with hx' | hx'
      · exact Or.inr (Prod.mk.inj (hx.trans hx')).symm
      · exact (hai (congrArg Prod.snd (hx.trans hx'))).elim
    exact Or.inl ((side_other t he hx).mpr ha)

theorem side_disjoint (t : Spanning V E) (h : Adj E i j) :
    Disjoint (side V E i j) (side V E j i) := by
  apply disjoint_left.mpr
  intro k hk hk'
  apply sep t h
  have he := (mem_side.mp hk').2
  rw [rod_swap t h] at he
  exact he.trans (mem_side.mp hk).2.symm

theorem side_cover (t : Spanning V E) (h : Adj E i j) :
    side V E i j ∪ side V E j i = V := by
  apply Subset.antisymm (union_subset (side_subset _ _ _ _) (side_subset _ _ _ _))
  intro k hk
  apply (t.conn i (h.ends t.valid).1 k hk).closed
    (P := fun x => x ∈ side V E i j ∪ side V E j i) (mem_union_right _ (side_self t h.symm))
  intro a b hab ha
  rcases mem_union.mp ha with ha | ha
  · rcases side_step t h hab ha with hb | ⟨_,rfl⟩
    · exact mem_union_left _ hb
    exact mem_union_right _ (side_self t h.symm)
  · rcases side_step t h.symm hab ha with hb | ⟨_,rfl⟩
    · exact mem_union_right _ hb
    exact mem_union_left _ (side_self t h)

theorem mem_side_opp (t : Spanning V E) (h : Adj E i j) (hk : k ∈ V) :
    k ∈ side V E i j ↔ k ∉ side V E j i := by
  refine ⟨fun hm => disjoint_left.mp (side_disjoint t h) hm, fun hn => ?_⟩
  exact (mem_union.mp ((side_cover t h).symm ▸ hk : k ∈ side V E i j ∪ side V E j i)).resolve_right hn



theorem sibling_disjoint (t : Spanning V E) (h : Adj E i j) (h' : Adj E i k) (hne : j ≠ k) :
    Disjoint (side V E i j) (side V E i k) := by
  apply disjoint_left.mpr
  intro l hl
  have hj : j ∉ side V E i k := by
    intro hm
    rcases side_step t h' h.symm hm with hi | ⟨he,_⟩
    · exact side_excl t h' hi
    exact hne he
  have hl' : l ∈ side V E i j ∧ l ∉ side V E i k := by
    apply (mem_side.mp hl).2.closed
      (P := fun x => x ∈ side V E i j ∧ x ∉ side V E i k) ⟨side_self t h,hj⟩
    intro a b hab ha
    have hab' : Adj E a b :=
      hab.imp (fun e => (mem_erase.mp e).2) (fun e => (mem_erase.mp e).2)
    refine ⟨mem_side.mpr ⟨(hab'.ends t.valid).2,
      (mem_side.mp ha.1).2.trans (Reach.step hab)⟩, ?_⟩
    intro hb
    rcases side_step t h' hab'.symm hb with hm | ⟨_,rfl⟩
    · exact ha.2 hm
    exact side_excl t h ha.1
  exact hl'.2

theorem side_strict (t : Spanning V E) (h : Adj E i j) (h' : Adj E j k) (hne : k ≠ i) :
    side V E j k ⊂ side V E i j := by
  constructor
  · intro l hl
    apply (mem_side_opp t h (side_subset _ _ _ _ hl)).mpr
    exact disjoint_left.mp (sibling_disjoint t h' h.symm hne) hl
  · exact fun hsub => side_excl t h' (hsub (side_self t h))

theorem neighbor_of_side (t : Spanning V E) (h : Adj E i j)
    (h' : Adj E i k) (hm : k ∈ side V E i j) : k = j := by
  exact ((side_step t h h'.symm hm).resolve_left (side_excl t h)).1

theorem side_exists (t : Spanning V E) (hi : i ∈ V) (hk : k ∈ V) (hne : k ≠ i) :
    ∃ j, Adj E i j ∧ k ∈ side V E i j := by
  have hx : k = i ∨ ∃ j, Adj E i j ∧ k ∈ side V E i j := by
    apply (t.conn _ hi _ hk).closed
      (P := fun x => x = i ∨ ∃ j, Adj E i j ∧ x ∈ side V E i j) (Or.inl rfl)
    intro a b hab ha
    rcases ha with rfl | ⟨j,hij,haj⟩
    · exact Or.inr ⟨b,hab,side_self t hab⟩
    rcases side_step t hij hab haj with hb | ⟨_,hb⟩
    · exact Or.inr ⟨j,hij,hb⟩
    exact Or.inl hb
  exact hx.resolve_left hne

theorem mem_limb {e : ℕ × ℕ} :
    e ∈ limb V E i j ↔ e ∈ E ∧ (e.1 ∈ side V E i j ∨ e.2 ∈ side V E i j) :=
  mem_filter

theorem limb_subset (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (i j : ℕ) :
    limb V E i j ⊆ E := fun _ he => (mem_limb.mp he).1

theorem rod_limb (t : Spanning V E) (h : Adj E i j) : rod E i j ∈ limb V E i j := by
  refine mem_limb.mpr ⟨rod_mem h, ?_⟩
  rcases rod_cases E i j with he | he <;> rw [he]
  · exact Or.inr (side_self t h)
  exact Or.inl (side_self t h)

theorem limb_ends_aux (t : Spanning V E) (h : Adj E i j) (hab : Adj E a b)
    (ha : a ∈ side V E i j ∨ b ∈ side V E i j) : a ∈ insert i (side V E i j) := by
  rcases ha with ha | hb
  · exact mem_insert_of_mem ha
  rcases side_step t h hab.symm hb with ha | ⟨_,rfl⟩
  · exact mem_insert_of_mem ha
  exact mem_insert_self _ _

theorem limb_ends (t : Spanning V E) (h : Adj E i j) :
    Ends (insert i (side V E i j)) (limb V E i j) := by
  intro e he
  obtain ⟨he,hm⟩ := mem_limb.mp he
  have hadj : Adj E e.1 e.2 := Or.inl he
  exact ⟨limb_ends_aux t h hadj hm, limb_ends_aux t h hadj.symm hm.symm⟩

theorem limb_link (t : Spanning V E) (h : Adj E i j) :
    Linked (insert i (side V E i j)) (limb V E i j) := by
  intro c hc
  let p (a : ℕ) : Prop := a ∈ side V E i j → (c i ↔ c a)
  have hp : ∀ a ∈ V, p a := by
    intro a ha
    apply (t.conn _ (h.ends t.valid).1 _ ha).closed (P := p)
      (fun hi => (side_excl t h hi).elim)
    intro a b hab ha hb
    have he : c a ↔ c b := by
      rcases hab with he | he
      · exact hc _ (mem_limb.mpr ⟨he,Or.inr hb⟩)
      exact (hc _ (mem_limb.mpr ⟨he,Or.inl hb⟩)).symm
    rcases side_step t h hab.symm hb with hm | ⟨_,rfl⟩
    · exact (ha hm).trans he
    exact he
  have hm : ∀ a ∈ insert i (side V E i j), c i ↔ c a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact Iff.rfl
    exact hp a (side_subset _ _ _ _ ha) ha
  exact fun a ha b hb => (hm a ha).symm.trans (hm b hb)

theorem limb_disjoint (t : Spanning V E) (h : Adj E i j) (h' : Adj E i k) (hne : j ≠ k) :
    Disjoint (limb V E i j) (limb V E i k) := by
  apply disjoint_left.mpr
  intro e he he'
  have hd := disjoint_left.mp (sibling_disjoint t h h' hne)
  have ha : e.1 ∉ side V E i k := by
    intro hk
    rcases mem_insert.mp (limb_ends t h e he).1 with hi | hj
    · exact side_excl t h' (hi ▸ hk)
    exact hd hj hk
  have hb : e.2 ∉ side V E i k := by
    intro hk
    rcases mem_insert.mp (limb_ends t h e he).2 with hi | hj
    · exact side_excl t h' (hi ▸ hk)
    exact hd hj hk
  exact (mem_limb.mp he').2.elim ha hb

theorem limb_exists (t : Spanning V E) (hi : i ∈ V) {e : ℕ × ℕ} (he : e ∈ E) :
    ∃ j, Adj E i j ∧ e ∈ limb V E i j := by
  obtain ⟨ha,hb⟩ := mem_product.mp (t.valid he)
  by_cases ha' : e.1 = i
  · have hb' : e.2 ≠ i := ha' ▸ (adj_ne t (show Adj E e.1 e.2 from Or.inl he)).symm
    obtain ⟨j,hj,h⟩ := side_exists t hi hb hb'
    exact ⟨j,hj,mem_limb.mpr ⟨he,Or.inr h⟩⟩
  obtain ⟨j,hj,h⟩ := side_exists t hi ha ha'
  exact ⟨j,hj,mem_limb.mpr ⟨he,Or.inl h⟩⟩


theorem mem_strip (t : Spanning V E) (h : Adj E i j) {e : ℕ × ℕ} :
    e ∈ (limb V E i j).erase (rod E i j) ↔
      e ∈ E ∧ e.1 ∈ side V E i j ∧ e.2 ∈ side V E i j := by
  constructor
  · intro hm
    obtain ⟨hne,hm⟩ := mem_erase.mp hm
    obtain ⟨he,hm⟩ := mem_limb.mp hm
    have hiff := side_other t he hne
    exact ⟨he,hm.elim id hiff.mpr,hm.elim hiff.mp id⟩
  rintro ⟨he,ha,hb⟩
  refine mem_erase.mpr ⟨?_, mem_limb.mpr ⟨he,Or.inl ha⟩⟩
  rintro rfl
  rcases rod_cases E i j with he | he
  · rw [he] at ha
    exact side_excl t h ha
  rw [he] at hb
  exact side_excl t h hb

theorem limb_union_strip (t : Spanning V E) (h : Adj E i j) :
    limb V E i j ∪ (limb V E j i).erase (rod E j i) = E := by
  apply Subset.antisymm (union_subset (limb_subset _ _ _ _)
    ((erase_subset _ _).trans (limb_subset _ _ _ _)))
  intro e he
  obtain ⟨ha,hb⟩ := mem_product.mp (t.valid he)
  by_cases hm : e.1 ∈ side V E i j ∨ e.2 ∈ side V E i j
  · exact mem_union_left _ (mem_limb.mpr ⟨he,hm⟩)
  exact mem_union_right _ ((mem_strip t h.symm).mpr ⟨he,
    (mem_side_opp t h.symm ha).mpr (fun h => hm (Or.inl h)),
    (mem_side_opp t h.symm hb).mpr (fun h => hm (Or.inr h))⟩)

theorem limb_disjoint_strip (t : Spanning V E) (h : Adj E i j) :
    Disjoint (limb V E i j) ((limb V E j i).erase (rod E j i)) := by
  apply disjoint_left.mpr
  intro e he hm
  obtain ⟨_,ha,hb⟩ := (mem_strip t h.symm).mp hm
  exact (mem_limb.mp he).2.elim (fun he => disjoint_left.mp (side_disjoint t h) he ha)
    (fun he => disjoint_left.mp (side_disjoint t h) he hb)

open GP135

theorem rod_dist (E : Finset (ℕ × ℕ)) (z : ℕ → Plane) (i j : ℕ) :
    dist (z (rod E i j).1) (z (rod E i j).2) = dist (z i) (z j) := by
  rcases rod_cases E i j with he|he <;> rw [he]
  exact dist_comm _ _

theorem limb_total (t : Spanning V E) (h : Adj E i j) (z : ℕ → Plane) :
    total (limb V E i j) z = dist (z i) (z j) +
      total ((limb V E i j).erase (rod E i j)) z := by
  unfold total
  rw [← add_sum_erase _ _ (rod_limb t h), rod_dist]

theorem limb_total_update (t : Spanning V E) (h : Adj E i j) (z : ℕ → Plane) (x : Plane) :
    total (limb V E i j) (Function.update z i x) = dist x (z j) +
      total ((limb V E i j).erase (rod E i j)) z := by
  rw [limb_total t h, Function.update_self, Function.update_of_ne (adj_ne t h).symm]
  congr 1
  unfold total
  refine sum_congr rfl ?_
  intro e he
  obtain ⟨_,ha,hb⟩ := (mem_strip t h).mp he
  rw [Function.update_of_ne (ne_of_mem_of_not_mem ha (side_excl t h)),
      Function.update_of_ne (ne_of_mem_of_not_mem hb (side_excl t h))]

theorem split_total (t : Spanning V E) (h : Adj E i j) (z : ℕ → Plane) {x : Plane}
    (hx : dist x (z j) + dist x (z i) = dist (z i) (z j)) :
    total (limb V E i j) (Function.update z i x) +
    total (limb V E j i) (Function.update z j x) = total E z := by
  have he : total (limb V E i j) z +
      total ((limb V E j i).erase (rod E j i)) z = total E z := by
    unfold total
    rw [← sum_union (limb_disjoint_strip t h),limb_union_strip t h]
  rw [limb_total t h] at he
  rw [limb_total_update t h, limb_total_update t h.symm]
  linarith only [hx,he]

end GP.Cut
