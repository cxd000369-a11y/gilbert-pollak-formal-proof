import GPEven.RankCore

/-! The connected components of a support, keeping the chosen edge orientation. -/

noncomputable section
namespace GP.Even
open GP135 Motion Finset

variable {L : Type} [DecidableEq L] {s A B : Finset L} {E : Finset (L × L)}
  {i j : L} {u : Ultra L} {x : L → Plane} {r : Trial L}

def block (E : Finset (L × L)) (A : Finset L) : Finset (L × L) := E.filter (fun e => e.1 ∈ A)

def carriers (r : Trial L) (A : Finset L) : Finset ℕ :=
  r.sliders.filter (fun i => (r.P i).a ∈ A)

structure Component (s : Finset L) (E : Finset (L × L)) (A : Finset L) : Prop where
  nonempty : A.Nonempty
  sub : A ⊆ s
  closed : ∀ e ∈ E, e.1 ∈ A ↔ e.2 ∈ A
  link : Linked A (block E A)

namespace Component

theorem all (hc : Linked s E) (he : Ends s E) (hs : s.Nonempty) : Component s E s := by
  refine ⟨hs,Subset.rfl,fun e h => iff_of_true (he e h).1 (he e h).2,?_⟩
  rwa [show block E s = E from filter_true_of_mem (fun e h => (he e h).1)]

theorem exists_of_mem (he : Ends s E) (hi : i ∈ s) : ∃ A, Component s E A ∧ i ∈ A := by
  classical
  let C := fun b => ∀ c : L → Prop, (∀ e ∈ E, c e.1 ↔ c e.2) → (c i ↔ c b)
  let A := s.filter C
  have ma : i ∈ A := mem_filter.mpr ⟨hi,fun _ _ => Iff.rfl⟩
  have hc (e : L × L) (h : e ∈ E) : e.1 ∈ A ↔ e.2 ∈ A := by
    obtain ⟨hf,hs⟩ := he e h
    simp only [A,mem_filter,hf,hs,true_and]
    exact ⟨fun b c hc => (b c hc).trans (hc e h), fun b c hc => (b c hc).trans (hc e h).symm⟩
  refine ⟨A,⟨⟨i,ma⟩,filter_subset _ _,hc,?_⟩,ma⟩
  intro c dc j hj k hk
  let P := fun j => j ∈ A ∧ c j
  have hp : ∀ e ∈ E, P e.1 ↔ P e.2 := by
    intro e h
    by_cases hm : e.1 ∈ A
    · exact and_congr (hc _ h) (dc e (mem_filter.mpr ⟨h,hm⟩))
    simp [P,← hc e h,hm]
  have same (j : L) (hj : j ∈ A) : c i ↔ c j := by
    have hj' := (mem_filter.mp hj).2 P hp
    simpa only [P,ma,hj,true_and] using hj'
  exact (same _ hj).symm.trans (same _ hk)

theorem split (ha : Component s E A) (hb : Component s E B) (hne : A ≠ B) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro i hi hi'
  apply hne
  have inc {A B} (ha : Component s E A) (hb : Component s E B) (hi : i ∈ A) (hi' : i ∈ B) :
      A ⊆ B :=
    fun j hj => (ha.link (· ∈ B) (fun _ h => hb.closed _ (mem_filter.mp h).1) i hi j hj).mp hi'
  exact Subset.antisymm (inc ha hb hi hi') (inc hb ha hi' hi)

theorem tight (ha : Component s E A) (he : TightSet u s x E)
    (hi : i ∈ s) (hj : j ∈ s) (h : dist (x i) (x j) = u.d i j) : i ∈ A ↔ j ∈ A := by
  by_cases hn : i = j
  · rw [hn]
  rcases (he.2.2 i hi j hj hn).mp h with h'|h'
  · exact ha.closed _ h'
  exact (ha.closed _ h').symm

theorem tightSet (ha : Component s E A) (he : TightSet u s x E) : TightSet u A x (block E A) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨h,hi⟩ := mem_filter.mp hp
    exact ⟨hi,(ha.closed p h).mp hi⟩
  · intro p hp
    obtain ⟨hn,hr⟩ := he.2.1 p (mem_filter.mp hp).1
    exact ⟨hn,fun h => hr (mem_filter.mp h).1⟩
  intro i hi j hj hn
  simpa only [block,mem_filter,hi,hj,and_true] using (he.2.2 i (ha.sub hi) j (ha.sub hj) hn)

theorem all_block (he : Ends s E) : block E s = E := filter_true_of_mem (fun e h => (he e h).1)

theorem all_carriers [Fintype L] (hv : r.Valid u) : carriers r r.s = r.sliders :=
  filter_true_of_mem (fun i hi => (hv.pin i (Trial.mem_sliders.mp hi).1).1)

theorem apart (r : Trial L) (ha : Component s E A) (hb : Component s E B) (hne : A ≠ B) :
    Disjoint (carriers r A) (carriers r B) :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp (ha.split hb hne)
    (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem count (r : Trial L) (ha : Component s E A) (hb : Component s E B) (hne : A ≠ B) :
    (carriers r A).card + (carriers r B).card ≤ r.sliders.card := by
  rw [← card_union_of_disjoint (apart r ha hb hne)]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

end Component
end GP.Even
