import GP.Attach
import GP.GeometricInf
import GP.Network

/-! The contact inequality for a connected union of finitely many
geometric segments. Markers may coincide or lie in segment interiors. -/
namespace GP
open GP135 Finset

theorem geometric_contact {L ι J : Type} [Fintype L] [DecidableEq L] (u : Ultra L)
    {s : Finset L} {x : L → Plane} (hsp : Spaced u s x)
    (K : Finset ι) (B : ι → Finset L) (P : ι → Pin L) (hk : K.Nonempty)
    (hg : ∀ i ∈ K, (B i).Nonempty)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (B i) (B j))
    (hc : K.biUnion B = univ)
    (hP : ∀ i ∈ K, (P i).Valid u s x)
    (F : Finset J) (a b : J → Plane) (hconn : IsConnected (rodUnion F a b))
    (hm : ∀ i ∈ K, (P i).pt x ∈ rodUnion F a b) :
    q * (u.H + ∑ i ∈ K, (P i).cost u.fees (B i)) ≤ ∑ j ∈ F, dist (a j) (b j) := by
  classical
  obtain ⟨V,E,hsub,ht,hlen⟩ :=
    geometric_tree F a b hconn (K.image fun i => (P i).pt x) (by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact hm i hi)
  obtain ⟨r,hr,_,_,_,_,hR,hT⟩ := mark_tree u.fees hsp ht K B P hk hg hd hc hP
    (fun _ hi => hsub (mem_image_of_mem _ hi))
  have h := network u.fees r hr
  rw [hR,hT] at h
  exact h.trans hlen

end GP