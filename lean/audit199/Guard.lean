import GPEven

/-!
These applications pin quantifiers, direction of each implication, and
the objects being counted. This file isn't imported by any proof module.
Read GPEven/Problem.lean and GPEven/ContactProblem.lean alongside them.
-/

namespace Audit199
open GP199 Finset
open scoped Classical

example (I ι κ : Type) [Fintype I] [DecidableEq I] (d : I → I → ℝ) (τ : Finset I → ℝ)
    (s W : Finset I) (x : I → Plane) (hn : 4 ≤ Fintype.card I) (hd : PositiveUltra d)
    (hr : rho d = 1) (hτ : admissible d τ) (hs : s.Nonempty)
    (hx : ∀ i ∈ s, ∀ j ∈ s, d i j ≤ dist (x i) (x j)) (hw : W.card % 2 = 0)
    (K : Finset ι) (U : ι → Finset I) (a b : ι → I) (t : ι → ℝ)
    (hg : ∀ i ∈ K, (U i).Nonempty)
    (hj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (U i) (U j)) (hc : K.biUnion U = univ)
    (hp : ∀ i ∈ K, a i ∈ s ∧ b i ∈ s ∧ dist (x (a i)) (x (b i)) = d (a i) (b i) ∧
       t i ∈ Set.Icc (0:ℝ) 1)
    (F : Finset κ) (y z : κ → Plane)
    (hl : IsConnected (⋃ j ∈ F, segment ℝ (y j) (z j)))
    (hv : ∀ i ∈ K, AffineMap.lineMap (x (a i)) (x (b i)) (t i) ∈
       ⋃ j ∈ F, segment ℝ (y j) (z j)) :
    let N := ⋃ j ∈ F, segment ℝ (y j) (z j)
    let ℓ := 4 * cost d τ
    let R := (ℓ * cost d τ + 1) / Real.sqrt (ℓ ^ 2 + 4) +
       ∑ i ∈ K, Contact.edgeValue d τ W (U i) (a i) (b i) (t i)
    let T := ∑ j ∈ F, dist (y j) (z j)
    R ≤ T ∧ (R = T → N ⊆ Contact.region d τ s x ∧ (N ∩ Contact.graph d s x).Finite) :=
  theoremP I ι κ d τ s W x hn hd hr hτ hs hx hw K U a b t hg hj hc hp F y z hl hv

example : Plane = EuclideanSpace ℝ (Fin 2) := rfl

example (X : Finset Plane) :
    S X = sInf {t | ∃ Y : Finset Plane, X ⊆ Y ∧
      sInf {r | ∃ G : SimpleGraph ↥Y, G.IsTree ∧
        (∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun i j : Y => dist i.val j.val, fun _ _ => dist_comm _ _⟩ e) = r} = t} := rfl

example (I : Type) [Fintype I] [DecidableEq I] (d : I → I → ℝ)
    (hd : PositiveUltra d) (hn : 3 ≤ Fintype.card I) :
    IsCompact {τ | admissible d τ} ∧
    ∃! τ, admissible d τ ∧ cost d τ = Bstar d :=
  optimal_prices I d hd hn

example (I : Type) [Fintype I] [DecidableEq I] (d : I → I → ℝ)
    (τ : Finset I → ℝ) (h : admissible d τ) (C D : Finset I)
    (hc : C ∈ nodes d) (hd : D ∈ nodes d) (hs : C ⊂ D) :
    τ C ^ 2 / height d C ^ 2 +
      τ D ^ 2 / (4 * height d D ^ 2 - height d C ^ 2) ≤ 1 :=
  h.2.2.2 C hc D hd hs

example (I : Type) [Fintype I] [DecidableEq I] (d : I → I → ℝ)
    (x : I → EuclideanSpace ℝ (Fin 2)) (hn : 4 ≤ Fintype.card I)
    (he : Even (Fintype.card I)) (hd : PositiveUltra d)
    (hx : ∀ i j, d i j ≤ dist (x i) (x j)) :
    let X := univ.image x
    let b := Real.sqrt ((Bstar d)^2 + (rho d)^2/4)
    (∀ N r, lengthOn X N r → b ≤ r) ∧ b ≤ S X ∧
    (optima X).Nonempty ∧
    (S X = b ↔ ∃ (e : Fin (Fintype.card I) ≃ I) (j : ℕ) (t : ℝ),
      j+1 < Fintype.card I ∧ 0 ≤ t ∧ ordered x e (rho d) j t ∧
      ∀ i k, d (e i) (e k) = rho d * prescribed j t i.val k.val) ∧
    (S X = b → (optima X).Finite ∧
      (optima X).ncard = if exceptionalFour d then 2 else 1) :=
  theoremA I d x hn he hd hx

example (X : Finset (EuclideanSpace ℝ (Fin 2))) (hn : 2 ≤ X.card) (he : Even X.card) :
    let d := bottleneck X
    let b := 4 * (Bstar d)^2 + (spacing X)^2
    let c := 3 * (M X)^2 + (spacing X)^2
    (∀ Y, X ⊆ Y → IsLeast (treeLengths Y) (M Y)) ∧
    (costs X).Nonempty ∧ BddBelow (costs X) ∧ (optima X).Nonempty ∧
    rho d = spacing X ∧ 4 * (S X)^2 ≥ b ∧ b ≥ c ∧
    (4 * (S X)^2 = b ↔ ∃ t : ℝ, 0 ≤ t ∧ shape X t) ∧
    (b = c ↔ X.card = 2 ∨ ¬ ∃ C ∈ nodes d, (children d C).card = 2) ∧
    (4 * (S X)^2 = c ↔ shape X 0) ∧
    (4 * (S X)^2 = b → (optima X).Finite ∧
      (optima X).ncard = if X.card = 4 ∧
        ((∀ i j, i ≠ j → d i j = rho d) ∨ (∃ i, ∀ j, i ≠ j → rho d < d i j))
        then 2 else 1) ∧
    (X.card = 2 → ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
      S X = dist a b ∧ M X = dist a b ∧ optima X = {segment ℝ a b}) := by
  simpa only [E, binary, countOK, exceptionalFour, Fintype.card_coe] using theoremE X hn he

example (n : ℕ) (hn : 4 ≤ n) (he : Even n) (c : ℝ) (hc : 1 < c) :
    ∃ X : Finset Plane, X.card = n ∧
      S X ^ 2 < (Real.sqrt 3 / 2)^2 * M X ^ 2 + spacing X ^ 2 / 4 +
        c * (Bstar (bottleneck X) ^ 2 - (Real.sqrt 3 / 2)^2 * M X ^ 2) :=
  sharpness n hn he c hc

end Audit199
