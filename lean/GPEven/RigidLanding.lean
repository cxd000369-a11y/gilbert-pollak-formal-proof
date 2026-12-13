import GPEven.RigidRay

/-! # Lemma 35. Which labels can be claimed at a cut?

At a boundary point the incoming group owns at least one corner, and
every corner it owns has a positive barycentric coordinate there. A cut
at a vertex therefore determines the incoming corner and odd parity. -/
noncomputable section
namespace GP.Even
open GP135 Finset

def VertexAt (Q : B3) (i : Fin 3) : Prop := ∀ k, 0 < Q k ↔ k = i

structure EdgeAt (Q : B3) (i j : Fin 3) : Prop where
  ne : i ≠ j
  pos : ∀ k, 0 < Q k ↔ k = i ∨ k = j

theorem EdgeAt.symm {Q : B3} {i j : Fin 3} (h : EdgeAt Q i j) : EdgeAt Q j i :=
  ⟨h.ne.symm,fun k => (h.pos k).trans or_comm⟩

variable {L : Type} {u v : Ultra L} {A B C : L} {U W : Finset L}
  {P Q : B3} {i j k : Fin 3} {σ : ℝ}

structure Claims (A B C : L) (Q : B3) (U : Finset L) : Prop where
  some : ∃ i, corner A B C i ∈ U
  support : ∀ i, corner A B C i ∈ U → 0 < Q i

theorem Claims.vertex (h : Claims A B C Q U) (hv : VertexAt Q i) :
    OneAt A B C U i := by
  obtain ⟨j,hj⟩ := h.some
  have he := (hv _).mp (h.support _ hj)
  subst j
  exact fun k => ⟨fun hk => (hv _).mp (h.support _ hk),fun e => e.symm ▸ hj⟩

theorem Claims.edge (h : Claims A B C Q U) (he : EdgeAt Q i j) :
    (corner A B C i ∈ U ∨ corner A B C j ∈ U) ∧
      ∀ k, k ≠ i → k ≠ j → corner A B C k ∉ U := by
  constructor
  · obtain ⟨l,hl⟩ := h.some
    rcases (he.pos l).mp (h.support l hl) with rfl|rfl
    · exact Or.inl hl
    exact Or.inr hl
  intro k hi hj hk
  exact hj (((he.pos k).mp (h.support k hk)).resolve_left hi)

theorem Claims.at_one (h : Claims A B C Q U) (he : EdgeAt Q i j)
    (hj : corner A B C j ∉ U) : OneAt A B C U i := by
  intro k
  constructor
  · intro hk
    exact ((he.pos k).mp (h.support k hk)).resolve_right (fun e => hj (e ▸ hk))
  rintro rfl
  exact (h.edge he).1.resolve_right hj

variable [Fintype L] [DecidableEq L]

theorem Ray.positive (h : Ray u v W A B C P Q U i σ) (g : Geom u v) (f : Face u A B C) :
    0 < Q i := by
  have m := g.turnBounds f h.critical
  exact (bary_nonneg (P:=P) h.start i).trans_lt ((m.lift_lt P Q i).mp h.sweep.rise)

theorem Ray.others (h : Ray u v W A B C P Q U i σ) (g : Geom u v) (f : Face u A B C)
    (hj : j ≠ i) : 0 < P j := by
  have m := g.turnBounds f h.critical
  exact (bary_nonneg (P:=Q) h.finish j).trans_lt ((m.lift_lt Q P j).mp (h.sweep.fall _ hj))

theorem Ray.odd_vertex (h : Ray u v W A B C P Q U i σ)
    (g : Geom u v) (f : Face u A B C) (hv : VertexAt Q i) : chi W U = 1 := by
  rcases chi_cases W U with he|he
  · have hh := (h.sweep.even he).2
    have hz (k : Fin 3) (hk : k ≠ i) : liftB (faceH u A B C) Q k = 0 := by
      refine ((g.turnBounds f h.critical).lift_zero Q k).mpr ?_
      exact le_antisymm (le_of_not_gt (mt (hv k).mp hk)) (bary_nonneg (P:=Q) h.finish _)
    have n1 : i+1 ≠ i := (by decide : ∀ j : Fin 3, j+1 ≠ j) i
    have n2 : i+2 ≠ i := (by decide : ∀ j : Fin 3, j+2 ≠ j) i
    rw [skew,hz _ n1,hz _ n2,sub_self,mul_zero] at hh
    exact (lt_irrefl _ hh).elim
  exact he

theorem SatChord.claims (h : SatChord u v W A B C P Q U)
    (g : Geom u v) (f : Face u A B C)
    (l : FaceLocalAll u v W A B C) (hl : FaceLip u v W A B C) : Claims A B C Q U := by
  rcases h.orient g f l hl with ⟨j,σ,a⟩|⟨j,σ,b⟩
  · refine ⟨⟨j,(a.owns _).mpr rfl⟩,?_⟩
    intro k hk
    rw [(a.owns _).mp hk]
    exact a.positive g f
  refine ⟨?_,?_⟩
  · obtain ⟨k,hk,_⟩ := third_exists j j
    exact ⟨k,not_not.mp (mt mem_compl.mpr (mt (b.owns k).mp hk))⟩
  intro k hk
  exact b.others g f (fun e => (mem_compl.mp ((b.owns k).mpr e)) hk)

theorem SatChord.vertex (h : SatChord u v W A B C P Q U)
    (g : Geom u v) (f : Face u A B C)
    (l : FaceLocalAll u v W A B C) (hl : FaceLip u v W A B C)
    (hv : VertexAt Q i) : OneAt A B C U i ∧ chi W U = 1 := by
  have ha := (h.claims g f l hl).vertex hv
  obtain ⟨_,hr⟩ := h.forward g f l hl ha
  exact ⟨ha,hr.odd_vertex g f hv⟩

end GP.Even
