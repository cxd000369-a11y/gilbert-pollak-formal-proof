import GPEven.PathWalk
import GPEven.PathCut

/-! # Recover the terminal order from the traversal

The incoming prefix, singleton side and outgoing suffix partition the entire
set of labels. The transition enlarges the prefix by adjoining the current
singleton. This identifies the actual two sides on every principal rod. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {r : Trial L} {m : ForkMap u v x r} {N : ℕ} {s : ℕ → Cursor m} {i j : ℕ}

def positions (N : ℕ) (s : ℕ → Cursor m) (i : ℕ) : L :=
  if i = 0 then (s 0).lo else if i = N then (s (N-2)).hi else (s (i-1)).here

def bends (N : ℕ) (s : ℕ → Cursor m) (i : ℕ) : Plane :=
  if i = 0 ∨ i = N then x (positions N s i) else r.z (s (i-1)).mid

theorem bends_zero (N : ℕ) (s : ℕ → Cursor m) : bends N s 0 = x (positions N s 0) :=
  if_pos (Or.inl rfl)

theorem bends_last (N : ℕ) (s : ℕ → Cursor m) : bends N s N = x (positions N s N) :=
  if_pos (Or.inr rfl)

theorem bends_mid (hi : i+2 ≤ N) (s : ℕ → Cursor m) :
    bends N s (i+1) = r.z (s i).mid := by
  rw [bends,if_neg (by omega),Nat.add_sub_cancel]

theorem pos_zero (N : ℕ) (s : ℕ → Cursor m) : positions N s 0 = (s 0).lo := if_pos rfl

theorem pos_last (hn : 0 < N) (s : ℕ → Cursor m) :
    positions N s N = (s (N-2)).hi := by rw [positions,if_neg hn.ne',if_pos rfl]

theorem pos_here (hi : i+2 ≤ N) (s : ℕ → Cursor m) :
    positions N s (i+1) = (s i).here := by
  rw [positions,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]

namespace Traversal
variable (t : Traversal m N s)
include t

theorem pos_lo (hi : i+2 ≤ N) : positions N s i = (s i).lo := by
  cases i with
  | zero => exact pos_zero _ _
  | succ i =>
    rw [pos_here (by omega) s]
    exact (t.step i (by omega)).labels.2

theorem pos_hi (hi : i+2 ≤ N) : positions N s (i+2) = (s i).hi := by
  rcases hi.eq_or_lt with he|he
  · rw [he,pos_last (by omega),show N-2=i by omega]
  rw [show i+2=i+1+1 by rfl,pos_here (by omega)]
  exact (t.step i (by omega)).labels.1.symm

theorem near (hi : i+2 ≤ N) :
    (s i).near = (range (i+1)).image (positions N s) := by
  induction i with
  | zero =>
    rw [t.near_zero,show 0+1=1 by decide,range_one,image_singleton,pos_zero]
  | succ i ih =>
    rw [(t.step i (by omega)).extend,ih (by omega),(show range (i+1+1) = insert (i+1) (range (i+1)) from range_add_one),
      image_insert,pos_here (by omega)]


theorem onto (a : L) : ∃ j ≤ N, positions N s j = a := by
  have hn := t.lower
  let i := N-2
  have hi : i+2 ≤ N := by dsimp [i]; omega
  have he : a ∈ (s i).near ∪ {(s i).here} ∪ (s i).far := (s i).cover.symm ▸ mem_univ _
  rw [t.near hi,(s i).far_eq t.last,mem_union,mem_union,mem_singleton,mem_singleton] at he
  rcases he with (hh|hh)|hh
  · obtain ⟨j,hj,hj'⟩ := mem_image.mp hh
    exact ⟨j,(Nat.le_of_lt_succ (mem_range.mp hj)).trans (by omega),hj'⟩
  · exact ⟨i+1,by omega,(pos_here hi s).trans hh.symm⟩
  exact ⟨i+2,hi,(t.pos_hi hi).trans hh.symm⟩

theorem order : Ordering N (positions N s) := by
  have him : (range (N+1)).image (positions N s) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨i,hi,he⟩ := t.onto a
    exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),he⟩
  have hc : ((range (N+1)).image (positions N s)).card = (range (N+1)).card := by
    rw [him,card_univ,card_range,t.size]
  have h := card_image_iff.mp hc
  refine ⟨?_,t.onto⟩
  exact fun i j hi hj => h (mem_range.mpr (Nat.lt_succ_of_le hi))
    (mem_range.mpr (Nat.lt_succ_of_le hj))

theorem tight : NearTriples u x N (positions N s) := by
  intro i hi
  rw [t.pos_lo hi,t.pos_hi hi,pos_here hi]
  exact (s i).tight


theorem near_iff (hi : i+2 ≤ N) (hj : j ≤ N) :
    positions N s j ∈ (s i).near ↔ j ≤ i := by
  rw [t.near hi]
  constructor
  · intro ha
    obtain ⟨k,hk,he⟩ := mem_image.mp ha
    have hh := mem_range.mp hk
    have := t.order.inj (show k ≤ N by omega) hj he
    omega
  intro ha
  exact mem_image_of_mem _ (mem_range.mpr (by omega))

theorem far_iff (hi : i+2 ≤ N) (hj : j ≤ N) :
    positions N s j ∈ (s i).far ↔ i+1 < j := by
  have he : positions N s j = positions N s (i+1) ↔ j = i+1 :=
    ⟨t.order.inj hj (by omega),congrArg _⟩
  rw [(s i).mem_far,← pos_here hi s,t.near_iff hi hj,ne_eq,he]
  omega

theorem class_cuts : ClassCuts u N (positions N s) := by
  intro j hj hl
  have hn := t.lower
  cases j with
  | zero =>
    have hi : 0+2 ≤ N := by omega
    have ha := (s 0).near_cut
    rw [← t.pos_lo hi,← pos_here hi s] at ha
    obtain ⟨h₁,h₂⟩ := ha hl
    constructor
    · intro k hk
      rw [u.symm]
      exact h₁ _ ((t.near_iff hi (by omega)).mpr hk)
    intro k hk hh
    rw [u.symm]
    exact h₂ _ (mt (t.near_iff hi hk).mp (not_le_of_gt hh))
  | succ j =>
    have hi : j+2 ≤ N := hj
    have ha := (s j).far_cut
    rw [← t.pos_hi hi,← pos_here hi s,u.symm] at ha
    obtain ⟨h₁,h₂⟩ := ha hl
    constructor
    · intro k hk
      rw [u.symm]
      exact h₂ _ (mt (t.far_iff hi (by omega)).mp (not_lt_of_ge hk))
    intro k hk hh
    rw [u.symm]
    exact h₁ _ ((t.far_iff hi hk).mpr hh)

theorem mark_zero : r.z (s 0).prev = x (positions N s 0) := by
  rw [pos_zero]
  exact (s 0).tag_mark (s 0).prev_mem t.first

theorem mark_last : r.z (s (N-2)).next = x (positions N s N) := by
  rw [pos_last (by have := t.lower; omega)]
  exact (s (N-2)).tag_mark (s (N-2)).next_mem t.last


end Traversal
end GP.Even
