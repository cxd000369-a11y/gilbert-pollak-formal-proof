import GPEven.EqualityBase

/-! # The two kinds of node alternate

At a trivalent junction the groups partition the three corners of the face.
A rod with two interior endpoints would have complementary groups both
claiming exactly one corner of the same face. At the other extreme, a rod
between graph contacts would have two one-corner claims by the cut rules. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} {A B C D E F : L} {U : Finset L} {S : Finset ℕ} {R : ℕ → Finset L}
  {u v : Ultra L} {x : L → Plane} {r : Trial L} {i j k : ℕ}

theorem three_claims (hS : S.card = 3) (ha : ∀ i ∈ S, ∃ k, corner A B C k ∈ R i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j)) :
    ∀ i ∈ S, ∃ k, OneAt A B C (R i) k := by
  classical
  have hy (i) : ∃ k, i ∈ S → corner A B C k ∈ R i := by
    by_cases h : i ∈ S
    · obtain ⟨k,hk⟩ := ha i h
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose y h using hy
  have inj : Set.InjOn y (↑S : Set ℕ) := by
    intro i hi j hj he
    by_contra hn
    exact disjoint_left.mp (hd i hi j hj hn) (h i hi) (he.symm ▸ h j hj)
  have hc : S.image y = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr inj,hS]
    simp
  intro i hi
  refine ⟨y i,?_⟩
  intro k
  constructor
  · intro hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show k ∈ S.image y by rw [hc]; exact mem_univ _)
    have he : i = j := by
      by_contra hn
      exact disjoint_left.mp (hd i hi j hj hn) hk (h j hj)
    rw [he]
  rintro rfl
  exact h _ hi

variable [Fintype L]

def Hub (u : Ultra L) (x : L → Plane) (r : Trial L) (i : ℕ) : Prop :=
  i ∈ r.V ∧ ¬ OnGraph u univ x (r.z i)

def hubs (u : Ultra L) (x : L → Plane) (r : Trial L) : Finset ℕ := by
  classical
  exact r.V.filter fun i => ¬ OnGraph u univ x (r.z i)

theorem mem_hubs : i ∈ hubs u x r ↔ Hub u x r i := by
  classical
  exact mem_filter

variable [DecidableEq L]

theorem Drawn.no_two_claims (h : Drawn u univ x A B C) (g : Drawn u univ x D E F)
    (hs : Spaced u univ x) {p : Plane} (ho : ¬ OnGraph u univ x p)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hq : p ∈ triangle (x D) (x E) (x F))
    {a b : Fin 3} (ha : OneAt A B C U a) (hb : OneAt D E F Uᶜ b) : False := by
  have ht := (h.strict_iff hs).mp (by
    by_contra hn
    exact ho (h.onGraph_of_boundary hs hp hn))
  have hh (k : Fin 3) (hk : k ≠ a) : corner A B C k = corner D E F b := by
    obtain ⟨l,hl⟩ := h.meet_at hs g hp hq (ht k)
    have hu : corner A B C k ∈ Uᶜ := mem_compl.mpr (mt (ha k).mp hk)
    rw [hl] at hu
    rwa [(hb l).mp hu] at hl
  obtain ⟨k,hk,_⟩ := third_exists a a
  obtain ⟨l,hl,hl'⟩ := third_exists a k
  exact hl' (h.corner_inj hs ((hh l hl).trans (hh k hk).symm))

namespace SplitTree
variable (h : SplitTree u v x r)
include h

theorem hub_degree (hi : Hub u x r i) : (neighbors r.E i).card = 3 :=
  h.degree i (h.internal hi.1 hi.2) hi.2

theorem hub_claim (hi : Hub u x r i)
    {g : Drawn u univ x A B C} {hs : Spaced u univ x}
    (hg : ∀ j ∈ neighbors r.E i, Gain v univ g hs (r.z i) (r.z j) (remote r i j)) :
    ∀ j ∈ neighbors r.E i, ∃ k, OneAt A B C (remote r i j) k :=
  three_claims (h.hub_degree hi) (fun j hj => ((hg j hj).claims h.estimates).some)
    (fun _ hj _ hk => h.apart _ hj hk)

theorem graph_of_hub (hi : Hub u x r i) (he : Adj r.E i j) : OnGraph u univ x (r.z j) := by
  by_contra hn
  have hj : Hub u x r j := ⟨(he.ends h.tree.ends).2,hn⟩
  obtain ⟨A,B,C,f,hs,_,hg,_⟩ := h.assembly.interior i hi.1 hi.2
  obtain ⟨D,E,F,g,hs',_,hg',_⟩ := h.assembly.interior j hj.1 hj.2
  have h₁ := mem_neighbors.mpr he
  have h₂ := mem_neighbors.mpr he.symm
  obtain ⟨a,ha⟩ := h.hub_claim hi hg j h₁
  obtain ⟨b,hb⟩ := h.hub_claim hj hg' i h₂
  rw [h.reverse he] at hb
  exact f.no_two_claims g hs hi.2 (hg j h₁).source (hg' i h₂).target ha hb

theorem hub_of_graph (hi : OnGraph u univ x (r.z i)) (he : Adj r.E i j) : Hub u x r j := by
  refine ⟨(he.ends h.tree.ends).2,?_⟩
  intro hj
  obtain ⟨_,_,_,_,_,hg⟩ := h.assembly.incoming he
  apply hg.no_both h.estimates hi hj _ (h.opposite he hj)
  intro hn
  rw [h.reverse he.symm]
  exact h.opposite he.symm hi hn

theorem edge_types (he : Adj r.E i j) :
    (Hub u x r i ∧ OnGraph u univ x (r.z j)) ∨
    (Hub u x r j ∧ OnGraph u univ x (r.z i)) := by
  by_cases hi : OnGraph u univ x (r.z i)
  · exact Or.inr ⟨h.hub_of_graph hi he,hi⟩
  have hh : Hub u x r i := ⟨(he.ends h.tree.ends).1,hi⟩
  exact Or.inl ⟨hh,h.graph_of_hub hh he⟩

theorem hub_exists : ∃ i, Hub u x r i := by
  obtain ⟨i,hi⟩ := h.orig.marked
  obtain ⟨j,hj⟩ := h.neighbor (h.orig.sub hi)
  exact ⟨j,h.hub_of_graph (h.onGraph hi) (mem_neighbors.mp hj)⟩


theorem tagged (hc : TwoCover u) (hi : Hub u x r i) :
    ∃ f tag, TaggedFork u x (neighbors r.E i) r.z (remote r i) f tag := by
  obtain ⟨A,B,C,g,hs,_,hg,hq⟩ := h.assembly.interior i hi.1 hi.2
  have graph (j) (hj : j ∈ neighbors r.E i) := h.graph_of_hub hi (mem_neighbors.mp hj)
  exact tagged_fork h.estimates hc g hs
    (fun _ hj _ hk => h.apart i hj hk)
    (h.int_group (h.internal hi.1 hi.2)) hg graph
    (fun j hj => h.opposite (mem_neighbors.mp hj) (graph _ hj)) (h.balance hi.1 hi.2) hq

theorem hub_total :
    ∑ i ∈ hubs u x r, ∑ j ∈ neighbors r.E i, dist (r.z i) (r.z j) = r.T := by
  classical
  let F := fun i j => if ¬ OnGraph u univ x (r.z i) then dist (r.z i) (r.z j) else 0
  have hi (i) : ∑ j ∈ neighbors r.E i, F i j =
      if ¬ OnGraph u univ x (r.z i) then
        ∑ j ∈ neighbors r.E i, dist (r.z i) (r.z j) else 0 := by
    by_cases he : OnGraph u univ x (r.z i) <;> simp [F,he]
  have he := h.tree.incident_sum F
  simp only [hi] at he
  rw [hubs,sum_filter,he,Trial.T,total]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  change F i j + F j i = dist (r.z i) (r.z j)
  rcases h.edge_types (show Adj r.E i j from .inl hij) with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [show F i j = _ from if_pos ha.2,show F j i = _ from if_neg (not_not.mpr hb),add_zero]
  rw [show F j i = _ from if_pos ha.2,show F i j = _ from if_neg (not_not.mpr hb),zero_add,dist_comm]

end SplitTree

/-- One simultaneous choice of fixed-leaf index at each fork. -/
structure ForkMap (u v : Ultra L) (x : L → Plane) (r : Trial L) where
  split : SplitTree u v x r
  fixed : ℕ → ℕ
  tag : ℕ → ℕ → L
  data : ∀ i, Hub u x r i →
    TaggedFork u x (neighbors r.E i) r.z (remote r i) (fixed i) (tag i)

theorem SplitTree.map_exists (h : SplitTree u v x r) (hc : TwoCover u) :
    Nonempty (ForkMap u v x r) := by
  classical
  have hk (i) : ∃ f tag, Hub u x r i →
      TaggedFork u x (neighbors r.E i) r.z (remote r i) f tag := by
    by_cases hi : Hub u x r i
    · obtain ⟨f,tag,ha⟩ := h.tagged hc hi
      exact ⟨f,tag,fun _ => ha⟩
    obtain ⟨j,hj⟩ := h.orig.marked
    obtain ⟨a,_⟩ := h.label hj
    exact ⟨0,fun _ => a,fun hh => False.elim (hi hh)⟩
  choose f tag ht using hk
  exact ⟨h,f,tag,ht⟩

end GP.Even
