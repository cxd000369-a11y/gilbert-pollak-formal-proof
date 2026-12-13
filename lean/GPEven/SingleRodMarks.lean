import GPEven.SplitRod
import GPEven.EdgeStrictDef

/-!
# Carrier endpoints at a cut of a single rod

Each mark uses at most two supporting labels. If the original pair and
one of the cut pairs both use all supports and the cut carrier is
incomparable with the original carriers, the three carriers make a
triangle of tight edges.
-/
noncomputable section
namespace GP.Even.Single
open GP135 Finset

variable {L : Type} [DecidableEq L] {u v : Ultra L} {s : Finset L} {x : L → Plane}
  {P Q H : Pin L} {a b c : L}

def ends (P : Pin L) : Finset L := {P.a,P.b}

theorem on_carrier (hp : P.Valid u s x) (hsub : ends P ⊆ ends Q) :
    P.pt x ∈ segment ℝ (x Q.a) (x Q.b) := by
  have hends (i : L) (hi : i ∈ ends P) : x i ∈ segment ℝ (x Q.a) (x Q.b) := by
    have h := hsub hi
    simp only [ends,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact left_mem_segment _ _ _
    exact right_mem_segment _ _ _
  refine (convex_segment (x Q.a) (x Q.b)).segment_subset
    (hends P.a (by simp [ends])) (hends P.b (by simp [ends])) ?_
  rw [segment_eq_image_lineMap]
  exact ⟨P.t,hp.2.2.2,rfl⟩

theorem tight (hp : P.Valid u s x) (hab : a ≠ b) (ha : a ∈ ends P) (hb : b ∈ ends P) :
    ends P = {a,b} ∧ dist (x a) (x b) = u.d a b := by
  simp only [ends,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hab rfl).elim
  · exact ⟨rfl,hp.2.2.1⟩
  · exact ⟨pair_comm _ _,by rw [dist_comm,u.symm]; exact hp.2.2.1⟩
  exact (hab rfl).elim

theorem three (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : s = {a,b,c}) (h₁ : dist (x a) (x b) = u.d a b)
    (h₂ : dist (x a) (x c) = u.d a c) (h₃ : dist (x b) (x c) = u.d b c) :
    ∃ i j k, Drawn u s x i j k ∧ s = {i,j,k} := by
  have ha : a ∈ s := by simp [hs]
  have hb : b ∈ s := by simp [hs]
  have hc : c ∈ s := by simp [hs]
  rcases face_order u hab hac hbc with h | h | h
  · exact ⟨a,b,c,⟨h,ha,hb,hc,h₁,h₂,h₃⟩,hs⟩
  · refine ⟨a,c,b,⟨h,ha,hc,hb,h₂,h₁,by rw [dist_comm,u.symm]; exact h₃⟩,?_⟩
    rw [hs,pair_comm b c]
  refine ⟨b,c,a,⟨h,hb,hc,ha,h₃,by rw [dist_comm,u.symm]; exact h₁,
    by rw [dist_comm,u.symm]; exact h₂⟩,?_⟩
  ext i
  simp only [hs,mem_insert,mem_singleton]
  tauto

theorem force_triangle (hp : P.Valid u s x) (hq : Q.Valid u s x) (hh : H.Valid u s x)
    (h₁ : ends P ∪ ends Q = s) (h₂ : ends H ∪ ends Q = s)
    (hn : ¬ ends H ⊆ ends Q) (hn' : ¬ ends P ⊆ ends H) (hn'' : ¬ ends H ⊆ ends P) :
    ∃ i j k, Drawn u s x i j k ∧ s = {i,j,k} := by
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hn'
  obtain ⟨c,hc,hc'⟩ := not_subset.mp hn''
  have ap : a ∈ ends P := (mem_union.mp
    (show a ∈ ends P ∪ ends Q by rw [h₁,←h₂]; exact mem_union_left _ ha)).resolve_right ha'
  have bq : b ∈ ends Q := (mem_union.mp
    (show b ∈ ends H ∪ ends Q by rw [h₂,←h₁]; exact mem_union_left _ hb)).resolve_left hb'
  have cq : c ∈ ends Q := (mem_union.mp
    (show c ∈ ends P ∪ ends Q by rw [h₁,←h₂]; exact mem_union_left _ hc)).resolve_left hc'
  have hab := ne_of_mem_of_not_mem ha hb'
  have hac := ne_of_mem_of_not_mem ap hc'
  have hbc := ne_of_mem_of_not_mem hb hc'
  obtain ⟨ep,hp'⟩ := tight hp hab ap hb
  obtain ⟨eq,hq'⟩ := tight hq hbc bq cq
  refine three hab hac hbc ?_ hp' (tight hh hac ha hc).2 hq'
  ext i
  rw [←h₁,ep,eq]
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem used_pair {r : Trial L} {i j : ℕ} (h : r.K = {i,j}) :
    r.usedEnds = ends (r.P i) ∪ ends (r.P j) := by
  ext a
  simp only [Trial.usedEnds,h,image_insert,image_singleton,ends,mem_union,mem_insert,mem_singleton]
  tauto

variable [Fintype L] {W : Finset L}

theorem incomparable (he : EdgeStrict u v) (hw : W.card % 2 = 0) (hs : Spaced u s x)
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (hn : P.pt x ≠ Q.pt x) {U : Finset L}
    (hl : dist (P.pt x) (Q.pt x) ≤ edgeF u v W P U - edgeF u v W Q U) :
    (¬ ends P ⊆ ends Q) ∧ (¬ ends Q ⊆ ends P) := by
  have hlt := hl.trans (le_abs_self _)
  constructor
  · intro h
    exact not_lt.mpr hlt (he.carrier hw hs hp hq hq.1 hq.2.1 hq.2.2.1
      (on_carrier hp h) (on_carrier hq (Subset.refl _)) hn U)
  intro h
  exact not_lt.mpr hlt (he.carrier hw hs hp hq hp.1 hp.2.1 hp.2.2.1
    (on_carrier hp (Subset.refl _)) (on_carrier hq h) hn U)

theorem used_full {r w : Trial L} (h : Top u v W r) (hw : w.Valid u)
    (hk : w.k = r.k) (hs : w.s = r.s) (hb : Bad u v W w) : w.usedEnds = r.s := by
  let z : Trial L := {w with s := w.usedEnds}
  have hv : z.Valid u := restrict_support hw hw.used_sub (Subset.refl _)
  have hz : Bad u v W z := hb.transfer hw.used_sub rfl (Set.Subset.rfl) le_rfl
  exact eq_of_subset_of_card_le (hw.used_sub.trans hs.le) (h.leastM _ hv hk W h.parity hz)

end GP.Even.Single
