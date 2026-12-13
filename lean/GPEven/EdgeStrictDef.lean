import GPEven.EdgeFeeUnique
import GPEven.Contest

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L]

/-- On a whole abstract carrier interval. No assumption that that
carrier actually occurs in a drawing. -/
def EdgeStrict (u v : Ultra L) : Prop :=
  ∀ {W : Finset L}, W.card % 2 = 0 → ∀ {a b : L}, a ≠ b →
    ∀ {s t : ℝ}, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → s ≠ t →
    ∀ U : Finset L, |edgeF u v W ⟨a,b,s⟩ U - edgeF u v W ⟨a,b,t⟩ U| < |s-t| * u.d a b

variable {u v : Ultra L} {W s : Finset L} {x : L → Plane} {P Q : Pin L} {a b : L}

theorem EdgeStrict.carrier (h : EdgeStrict u v) (hw : W.card % 2 = 0) (hs : Spaced u s x)
    (hp : P.Valid u s x) (hq : Q.Valid u s x) (ha : a ∈ s) (hb : b ∈ s)
    (he : dist (x a) (x b) = u.d a b)
    (hp' : P.pt x ∈ segment ℝ (x a) (x b)) (hq' : Q.pt x ∈ segment ℝ (x a) (x b))
    (hne : P.pt x ≠ Q.pt x) (U : Finset L) :
    |edgeF u v W P U - edgeF u v W Q U| < dist (P.pt x) (Q.pt x) := by
  have hab : a ≠ b := by
    intro H
    rw [H,segment_same,Set.mem_singleton_iff] at hp' hq'
    exact hne (hp'.trans hq'.symm)
  rw [segment_eq_image_lineMap] at hp' hq'
  obtain ⟨r,hr,hpr⟩ := hp'
  obtain ⟨t,ht,hqt⟩ := hq'
  have hrt : r ≠ t := by rintro rfl; exact hne (hpr.symm.trans hqt)
  have hP : (⟨a,b,r⟩ : Pin L).Valid u s x := ⟨ha,hb,he,hr⟩
  have hQ : (⟨a,b,t⟩ : Pin L).Valid u s x := ⟨ha,hb,he,ht⟩
  rw [edgeF_pin_unique v W hs hp hP hpr.symm,
    edgeF_pin_unique v W hs hq hQ hqt.symm,← hpr,← hqt,
    dist_lineMap_lineMap,Real.dist_eq,he]
  exact h hw hab hr ht hrt U

end GP.Even
