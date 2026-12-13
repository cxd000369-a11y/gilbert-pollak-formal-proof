import GP.MST
import GP.Fees
import GP.Rename

/-! A finite Euclidean spanning tree as an actual trial network. The original
terminals retain their own singleton groups, while all auxiliary points are
unmarked nodes. Numbering the nodes preserves every edge and its length. -/

noncomputable section
namespace GP
open GP135 Finset

variable {X Y : Finset Plane} {E : Finset (Plane × Plane)}

theorem terminal_trial (hX : X.Nonempty) (hsub : X ⊆ Y) (t : GTree Y E) :
    ∃ r : Trial ↥X, r.Valid (geoUltra X) ∧ r.s = univ ∧ r.x = Subtype.val ∧
      r.k = X.card ∧ (∀ i : X, ∃ k ∈ r.K, r.P k = Pin.vertex i ∧ r.B k = {i}) ∧
      r.R (geoUltra X).fees = (geoUltra X).H ∧ r.T = ∑ e ∈ E, dist e.1 e.2 := by
  obtain ⟨φ,z,hz,hinj,_⟩ := finite_numbering Y
  obtain ⟨x₀,h₀⟩ := hX
  let l (n : ℕ) : X := if hn : z n ∈ X then ⟨z n,hn⟩ else ⟨x₀,h₀⟩
  have hl (x : Plane) (hx : x ∈ X) : l (φ x) = ⟨x,hx⟩ := by
    have he := hz x (hsub hx)
    have hm : z (φ x) ∈ X := he.symm ▸ hx
    unfold l
    rw [dif_pos hm]
    exact Subtype.ext he
  have hr (n : ℕ) (hn : n ∈ X.image φ) : φ (l n).val = n := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    rw [hl x hx]
  let r : Trial ↥X := {
    V := Y.image φ
    E := remap φ E
    K := X.image φ
    B := fun n => {l n}
    P := fun n => Pin.vertex (l n)
    s := univ
    x := Subtype.val
    z := z
  }
  refine ⟨r,?_,rfl,rfl,?_,?_,?_,?_⟩
  · refine ⟨t.rodEnds.remap _,t.connected.linked.remap _,image_mono φ hsub,
      ⟨_,mem_image_of_mem _ h₀⟩,fun i _ => singleton_nonempty _,?_,?_,geoSpaced X,
      fun _ _ => Pin.vertex_valid (mem_univ _),?_⟩
    · intro i hi j hj hij
      change Disjoint ({l i} : Finset ↥X) {l j}
      apply disjoint_singleton.mpr
      intro he
      exact hij ((hr i hi).symm.trans ((congrArg (fun a : X => φ a.val) he).trans (hr j hj)))
    · ext i
      refine iff_of_true ?_ (mem_univ _)
      refine mem_biUnion.mpr ⟨φ i.val,mem_image_of_mem _ i.property,?_⟩
      change i ∈ ({l (φ i.val)} : Finset ↥X)
      rw [hl _ i.property]
      exact mem_singleton_self _
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      change z (φ x) = (Pin.vertex (l (φ x))).pt Subtype.val
      rw [Pin.vertex_pt,hl x hx,hz _ (hsub hx)]
  · exact card_image_of_injOn (hinj.mono (coe_subset.mpr hsub))
  · intro i
    refine ⟨φ i.val,mem_image_of_mem _ i.property,?_⟩
    change Pin.vertex (l (φ i.val)) = Pin.vertex i ∧ ({l (φ i.val)} : Finset ↥X) = {i}
    rw [hl _ i.property]
    exact ⟨rfl,rfl⟩
  · have hzero (n : ℕ) (_ : n ∈ r.K) : (r.P n).cost (geoUltra X).fees (r.B n) = 0 := by
      change (Pin.vertex (l n)).cost (geoUltra X).fees {l n} = 0
      rw [Pin.vertex_cost]
      exact (geoUltra X).fees.singleton _
    rw [Trial.R,sum_eq_zero hzero,add_zero]
    rfl
  · change total (remap φ E) z = _
    rw [total_remap t.rodEnds hinj]
    apply sum_congr rfl
    intro e he
    obtain ⟨ha,hb⟩ := t.rodEnds e he
    simp only [Function.comp_apply,hz _ ha,hz _ hb]

end GP
