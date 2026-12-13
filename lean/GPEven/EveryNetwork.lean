import GPEven.EveryNetworkTrial
import GPEven.Exclusion
import GPEven.GradFace
import GPEven.TierGeom

/-!
# Proposition P of GP-199, for arbitrary geometric networks

The network uses an arbitrary finite family of closed segments in the
Euclidean plane. Its length counts every index. Segments may coincide,
overlap or have length zero, and contacts may coincide or land in the
interior of any segment. The price uses the whole label set even when
the placed support is a proper subset. No parity is imposed on the
number of labels, only on the marking table.
-/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L ι κ : Type} [Fintype L] [DecidableEq L]
variable {u : Ultra L} {τ : Finset L → ℝ} {s W : Finset L} {x : L → Plane}

/-- Any feasible price and any partial placement. Equality localizes the
entire original geometric image and implies finite intersection with the
original support graph, including at zero length. -/
theorem every_network (hn : 4 ≤ Fintype.card L) (he : 1 ≤ u.rho) (h : u.Feasible τ)
    (hs : Spaced u s x) (hw : W.card % 2 = 0)
    (K : Finset ι) (B : ι → Finset L) (P : ι → Pin L)
    (hg : ∀ i ∈ K, (B i).Nonempty)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (B i) (B j))
    (hc : K.biUnion B = univ) (hp : ∀ i ∈ K, (P i).Valid u s x)
    (F : Finset κ) (a b : κ → Plane) (hl : IsConnected (rodUnion F a b))
    (hv : ∀ i ∈ K, (P i).pt x ∈ rodUnion F a b) :
    bound h.priced + (∑ i ∈ K, edgeF u h.priced W (P i) (B i)) ≤
        (∑ j ∈ F, dist (a j) (b j)) ∧
    (bound h.priced + (∑ i ∈ K, edgeF u h.priced W (P i) (B i)) =
        (∑ j ∈ F, dist (a j) (b j)) →
      rodUnion F a b ⊆ KG u h.priced s x ∧
        (rodUnion F a b ∩ {p | OnGraph u s x p}).Finite) := by
  have hk : K.Nonempty := by
    obtain ⟨l⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card L by omega)
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp (show l ∈ K.biUnion B by rw [hc]; exact mem_univ _)
    exact ⟨i,hi⟩
  obtain ⟨r,hr,rs,rx,htrace,hT,_,hR⟩ :=
    trial_of_network hs K B P hk hg hd hc hp F a b hl hv
  have g := h.geom hn he
  have est : LocalEstimates u h.priced := by
    intro W' hw' A B C f
    exact g.faceLocalAll hw' f
  have good := est.good g hn hw hr
  rw [← hR h.priced W]
  refine ⟨good.bound.trans hT,?_⟩
  intro heq
  have he' : R u h.priced W r = r.T := le_antisymm good.bound (hT.trans_eq heq.symm)
  have hi := good.eq he'
  have hf := est.finite g hn hw hr he'
  rw [rs,rx,htrace] at hi hf
  exact ⟨hi,hf⟩

end GP.Even
