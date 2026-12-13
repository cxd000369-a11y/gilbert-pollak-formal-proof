import GP.Geometric
import GP.MSTMinimum

/-!
# Geometric network interpretation of S

The defining infimum over MSTs of finite supersets equals the infimum
over all connected finite unions of indexed rods containing the terminals.
Neither comparison requires existence of a minimizing Steiner network.
-/

noncomputable section
namespace GP
open GP135 Finset

/-- Here the position of a mark may be any point of any rod. Repeated
rods are charged once per index, not once per geometric segment. -/
def geometricCandidates (X : Finset Plane) : Set ℝ :=
  {c | ∃ (ι : Type) (F : Finset ι) (a b : ι → Plane),
    IsConnected (rodUnion F a b) ∧ (∀ p ∈ X, p ∈ rodUnion F a b) ∧
      (∑ i ∈ F, dist (a i) (b i)) = c}

theorem S_le_geometric {ι : Type} {F : Finset ι} {a b : ι → Plane} {X : Finset Plane}
    (hc : IsConnected (rodUnion F a b)) (hx : ∀ p ∈ X, p ∈ rodUnion F a b) :
    S X ≤ ∑ i ∈ F, dist (a i) (b i) := by
  obtain ⟨V,E,hV,ht,he⟩ := geometric_tree F a b hc X hx
  exact (S_le hV).trans ((M_le ht.spanning).trans he)

theorem rodUnion_insert {ι : Type} [DecidableEq ι] {F : Finset ι} {a b : ι → Plane} {i : ι} :
    rodUnion (insert i F) a b = segment ℝ (a i) (b i) ∪ rodUnion F a b := by
  ext p
  simp only [mem_rodUnion,Set.mem_union,mem_insert]
  constructor
  · rintro ⟨j,(rfl|hj),hp⟩
    · exact Or.inl hp
    exact Or.inr ⟨j,hj,hp⟩
  rintro (hp|⟨j,hj,hp⟩)
  · exact ⟨i,Or.inl rfl,hp⟩
  exact ⟨j,Or.inr hj,hp⟩

/-- Realize an abstract tree as a connected geometric network. A single
zero rod at the initial vertex also covers the one-point base case. -/
theorem GTree.realize {V : Finset Plane} {E : Finset (Plane × Plane)} (t : GTree V E) :
    ∃ F : Finset (Plane × Plane), Ends V F ∧ IsConnected (rodUnion F Prod.fst Prod.snd) ∧
      (∀ p ∈ V, p ∈ rodUnion F Prod.fst Prod.snd) ∧ total F id = total E id := by
  induction t with
  | single x =>
    refine ⟨{(x,x)},?_,?_,?_,?_⟩
    · intro e he
      rw [mem_singleton.mp he]
      exact ⟨mem_singleton_self _,mem_singleton_self _⟩
    · simpa [rodUnion,segment_same] using (isConnected_singleton (x := x))
    · intro p hp
      rw [mem_singleton.mp hp]
      exact mem_rodUnion.mpr ⟨(x,x),mem_singleton_self _,left_mem_segment _ _ _⟩
    · simp [total]
  | @grow V E a b t ha hb ih =>
    obtain ⟨F,hf,hc,hp,ht⟩ := ih
    have hnew : (a,b) ∉ F := fun he => hb (hf _ he).2
    refine ⟨insert (a,b) F,?_,?_,?_,?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact ⟨mem_insert_of_mem ha,mem_insert_self _ _⟩
      exact ⟨mem_insert_of_mem (hf e he).1,mem_insert_of_mem (hf e he).2⟩
    · rw [rodUnion_insert]
      have hs : IsConnected (segment ℝ a b) := by
        rw [segment_eq_image_lineMap]
        have hl : Continuous (fun s : ℝ => AffineMap.lineMap a b s) := by
          simp only [AffineMap.lineMap_apply_module']
          exact (continuous_id.smul continuous_const).add continuous_const
        exact (isConnected_Icc zero_le_one).image _ hl.continuousOn
      exact IsConnected.union ⟨a,left_mem_segment _ _ _,hp a ha⟩ hs hc
    · intro p hm
      rw [rodUnion_insert]
      rcases mem_insert.mp hm with rfl|hm
      · exact Or.inl (right_mem_segment _ _ _)
      exact Or.inr (hp _ hm)
    · unfold total at ht ⊢
      rw [sum_insert hnew,sum_insert (t.fresh hb),ht]

theorem geometric_of_superset {X Y : Finset Plane} (hy : Y.Nonempty) (hxy : X ⊆ Y) :
    M Y ∈ geometricCandidates X := by
  obtain ⟨E,t,he⟩ := M_attained hy
  obtain ⟨F,_,hc,hp,ht⟩ := t.realize
  exact ⟨Plane × Plane,F,Prod.fst,Prod.snd,hc,fun p h => hp p (hxy h),ht.trans he⟩

theorem geometricCandidates_nonempty {X : Finset Plane} (hx : X.Nonempty) :
    (geometricCandidates X).Nonempty :=
  ⟨M X,geometric_of_superset hx Subset.rfl⟩

theorem geometricCandidates_bddBelow (X : Finset Plane) : BddBelow (geometricCandidates X) := by
  refine ⟨S X,?_⟩
  rintro _ ⟨ι,F,a,b,hc,hx,rfl⟩
  exact S_le_geometric hc hx

theorem S_eq_geometric_inf {X : Finset Plane} (hx : X.Nonempty) :
    S X = sInf (geometricCandidates X) := by
  apply le_antisymm
  · apply le_csInf (geometricCandidates_nonempty hx)
    rintro _ ⟨ι,F,a,b,hc,hx',rfl⟩
    exact S_le_geometric hc hx'
  apply le_S
  intro Y hy
  exact csInf_le (geometricCandidates_bddBelow X) (geometric_of_superset (hx.mono hy) hy)

end GP
