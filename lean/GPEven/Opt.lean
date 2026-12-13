import GP.GeometricInf

/-! A network is counted by its underlying subset of the plane. -/
noncomputable section
namespace GP.Even
open GP135 Finset

def OptNetwork (X : Finset Plane) (N : Set Plane) : Prop :=
  ∃ (ι : Type) (F : Finset ι) (a b : ι → Plane), rodUnion F a b = N ∧
    IsConnected N ∧ (↑X : Set Plane) ⊆ N ∧ (∑ i ∈ F, dist (a i) (b i)) = S X

def optima (X : Finset Plane) : Set (Set Plane) := {N | OptNetwork X N}

theorem OptNetwork.connected {X : Finset Plane} {N : Set Plane} (h : OptNetwork X N) :
    IsConnected N := by
  obtain ⟨_,_,_,_,_,hc,_,_⟩ := h
  exact hc

theorem OptNetwork.covers {X : Finset Plane} {N : Set Plane} (h : OptNetwork X N) :
    (↑X : Set Plane) ⊆ N := by
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := h
  exact hc

theorem attained_iff_optima (X : Finset Plane) :
    S X ∈ geometricCandidates X ↔ (optima X).Nonempty := by
  constructor
  · rintro ⟨ι,F,a,b,hc,hx,he⟩
    exact ⟨_,ι,F,a,b,rfl,hc,fun p hp => hx p hp,he⟩
  · rintro ⟨N,ι,F,a,b,rfl,hc,hx,he⟩
    exact ⟨ι,F,a,b,hc,fun p hp => hx hp,he⟩

end GP.Even
