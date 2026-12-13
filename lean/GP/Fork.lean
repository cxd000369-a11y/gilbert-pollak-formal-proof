import GP.Reduce
import GP.Star
import GP.CutGraph

/-!
The local two-arm comparison uses a fresh abstract node. It does not
assume a planar embedding or any degree bound on the tested network.
Every new network is tested in the original global domain.
-/
noncomputable section
namespace GP
open GP135 Finset MST Cut

namespace Fork
variable {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {i a b g : ℕ}

def keep (E : Finset (ℕ × ℕ)) (i a b : ℕ) : Finset (ℕ × ℕ) :=
  (E.erase (rod E i a)).erase (rod E i b)

def rods (E : Finset (ℕ × ℕ)) (i a b g : ℕ) : Finset (ℕ × ℕ) :=
  insert (i,g) (insert (g,a) (insert (g,b) (keep E i a b)))

theorem kept : keep E i a b ⊆ E := (erase_subset _ _).trans (erase_subset _ _)

theorem ends (he : Ends V E) (hi : i ∈ V) (ha : a ∈ V) (hb : b ∈ V) (g : ℕ) :
    Ends (insert g V) (rods E i a b g) := by
  intro e hm
  rcases mem_insert.mp hm with rfl|hm
  · exact ⟨mem_insert_of_mem hi,mem_insert_self _ _⟩
  rcases mem_insert.mp hm with rfl|hm
  · exact ⟨mem_insert_self _ _,mem_insert_of_mem ha⟩
  rcases mem_insert.mp hm with rfl|hm
  · exact ⟨mem_insert_self _ _,mem_insert_of_mem hb⟩
  obtain ⟨hp,hq⟩ := he e (kept hm)
  exact ⟨mem_insert_of_mem hp,mem_insert_of_mem hq⟩

theorem link (hc : Linked V E) (hi : i ∈ V) (a b g : ℕ) :
    Linked (insert g V) (rods E i a b g) := by
  intro c h
  have h₀ : c i ↔ c g := h (i,g) (mem_insert_self _ _)
  have h₁ : c i ↔ c a :=
    h₀.trans (h (g,a) (mem_insert_of_mem (mem_insert_self _ _)))
  have h₂ : c i ↔ c b :=
    h₀.trans (h (g,b) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
  have hj (j : ℕ) (hij : c i ↔ c j) :
      c (rod E i j).1 ↔ c (rod E i j).2 := by
    rcases rod_cases E i j with he|he <;> rw [he]
    · exact hij
    exact hij.symm
  have hE : ∀ e ∈ E, c e.1 ↔ c e.2 := by
    intro e he
    by_cases ha' : e = rod E i a
    · rw [ha']
      exact hj a h₁
    by_cases hb' : e = rod E i b
    · rw [hb']
      exact hj b h₂
    have hm : e ∈ keep E i a b := mem_erase.mpr ⟨hb',mem_erase.mpr ⟨ha',he⟩⟩
    exact h e (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hm)))
  have hnode (v : ℕ) (hv : v ∈ insert g V) : c i ↔ c v := by
    rcases mem_insert.mp hv with rfl|hv
    · exact h₀
    exact hc c hE _ hi _ hv
  exact fun v hv w hw => (hnode v hv).symm.trans (hnode w hw)

theorem original (ht : GTree V E) (ha : a ∈ neighbors E i)
    (hb : b ∈ neighbors E i) (hab : a ≠ b) (z : ℕ → Plane) :
    total E z = dist (z i) (z a) + dist (z i) (z b) + total (keep E i a b) z := by
  have hma := rod_mem (mem_neighbors.mp ha)
  have hmb := rod_mem (mem_neighbors.mp hb)
  have hne : rod E i b ≠ rod E i a := by
    intro he
    have hx := rod_limb ht.spanning (mem_neighbors.mp hb)
    rw [he] at hx
    exact disjoint_left.mp (limb_disjoint ht.spanning (mem_neighbors.mp ha)
      (mem_neighbors.mp hb) hab) (rod_limb ht.spanning (mem_neighbors.mp ha)) hx
  have hmb' := mem_erase.mpr ⟨hne,hmb⟩
  unfold total
  rw [← add_sum_erase _ _ hma, ← add_sum_erase _ _ hmb', ← add_assoc, rod_dist,rod_dist]
  rfl

theorem new_length (he : Ends V E) (hi : i ∈ V) (ha : a ∈ V)
    (hb : b ∈ V) (hab : a ≠ b) (hg : g ∉ V) (z : ℕ → Plane) (y : Plane) :
    total (rods E i a b g) (Function.update z g y) =
      dist (z i) y + dist y (z a) + dist y (z b) + total (keep E i a b) z := by
  have hig := ne_of_mem_of_not_mem hi hg
  have hag := ne_of_mem_of_not_mem ha hg
  have hbg := ne_of_mem_of_not_mem hb hg
  have hremain : total (keep E i a b) (Function.update z g y) = total (keep E i a b) z := by
    unfold total
    refine sum_congr rfl ?_
    intro e hm
    obtain ⟨hp,hq⟩ := he _ (kept hm)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hp hg),
        Function.update_of_ne (ne_of_mem_of_not_mem hq hg)]
  have hnot₁ (j) : (g,j) ∉ keep E i a b := fun h => hg (he _ (kept h)).1
  have hnot₂ : (i,g) ∉ keep E i a b := fun h => hg (he _ (kept h)).2
  have hnot₃ : (g,a) ∉ insert (g,b) (keep E i a b) := by simp [hab,hnot₁]
  have hnot₄ : (i,g) ∉ insert (g,a) (insert (g,b) (keep E i a b)) := by simp [hig,hnot₂]
  rw [← hremain]
  unfold rods total
  rw [sum_insert hnot₄,sum_insert hnot₃,sum_insert (hnot₁ _), ← add_assoc, ← add_assoc]
  simp only [Function.update_self,Function.update_of_ne hig,Function.update_of_ne hag,
    Function.update_of_ne hbg]

end Fork

namespace Trial
variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
    {r : Trial L} {f : Fees u}

theorem Valid.add_node (h : r.Valid u) {V : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hs : r.K ⊆ V) (he : Ends V E) (hl : Linked V E) {g : ℕ} (hg : g ∉ r.V) (y : Plane) :
    ({r with V := V, E := E, z := Function.update r.z g y} : Trial L).Valid u := by
  refine ⟨he,hl,hs,h.marked,h.groups,h.disj,h.cover,h.spaced,h.pin,?_⟩
  intro v hv
  change Function.update r.z g y v = _
  rw [Function.update_of_ne (ne_of_mem_of_not_mem (h.sub hv) hg)]
  exact h.placed v hv

/-- Replace two arms at i by three rods meeting at the prescribed point y.
The original node and all marked positions remain in place. -/
theorem Best.pair_min (h : r.Best f) (ht : GTree r.V r.E) (i : ℕ) (hi : i ∈ r.V) :
    ∀ a ∈ neighbors r.E i, ∀ b ∈ neighbors r.E i, a ≠ b → ∀ y : Plane,
      dist (r.z i) (r.z a) + dist (r.z i) (r.z b) ≤
        dist (r.z i) y + dist y (r.z a) + dist y (r.z b) := by
  intro a ha b hb hab y
  obtain ⟨g,hg⟩ := r.V.exists_not_mem
  have hav := ht.neighbor_mem ha
  have hbv := ht.neighbor_mem hb
  have hs : r.K ⊆ insert g r.V := h.sub.trans (subset_insert _ _)
  have he := Fork.ends h.ends hi hav hbv g
  have hl := Fork.link h.link hi a b g
  have hw := h.toValid.add_node hs he hl hg y
  have hbest := h.shortest hw rfl rfl
  change total r.E r.z ≤ total (Fork.rods r.E i a b g) (Function.update r.z g y) at hbest
  rw [Fork.original ht ha hb hab, Fork.new_length h.ends hi hav hbv hab hg] at hbest
  exact (add_le_add_iff_right _).mp hbest

end Trial
end GP
