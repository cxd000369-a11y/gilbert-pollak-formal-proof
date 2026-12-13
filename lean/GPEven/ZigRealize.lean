import GPEven.ZigEmbed

/-!
# Optimal chain of a specified ordering

The statements in this file concern an arbitrary positive similarity of
the coordinates, encoded solely by the distances of the labelled points.
No hypothesis on the orientation of the similarity is used.
-/
noncomputable section
namespace GP.Zig
open GP135 Finset

variable {N j : ℕ} {r t : ℝ} {P Z W : ℕ → Plane} {e : Plane ≃ Plane}

theorem fit (hN : 1 ≤ N) (ht : 0 ≤ t) (hr : 0 < r)
    (hp : ∀ i ≤ N, ∀ l ≤ N, dist (P i) (P l) = r * dist (point j t i) (point j t l)) :
    ∃ e : Plane ≃ Plane, Scales r e ∧ ∀ i ≤ N, e (tip N j t i) = P i := by
  obtain ⟨f,hf,h⟩ := similarity hN ht hr hp
  refine ⟨(tilt N t).symm.trans f,?_,?_⟩
  · intro x y
    rw [Equiv.trans_apply,Equiv.trans_apply,hf _ _,untilt_scales N t _ _,one_mul]
  intro i hi
  rw [Equiv.trans_apply,tip,Function.comp_apply,Equiv.symm_apply_apply,h i hi]

theorem realize (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t)
    (hr : 0 < r)
    (hp : ∀ i ≤ N, ∀ l ≤ N, dist (P i) (P l) = r * dist (point j t i) (point j t l)) :
    ∃ Z, Embedded N P Z ∧ chainLength N P Z = r * target N t := by
  obtain ⟨f,hf,h⟩ := fit (by omega) ht hr hp
  refine ⟨f ∘ branch N j t,((branch_embedded hN he hj ht).map hr hf).change_terminals h,?_⟩
  rw [← chainLength_congr (P:=f ∘ tip N j t) (P':=P) (Z:=f ∘ branch N j t)
      (Z':=f ∘ branch N j t) h (fun _ _ => rfl),hf.chainLength_map,branch_length hN he hj ht]

/-- The weighted projection (5.3) bounds every realization of the topology,
also when individual rods in the trial have zero length. -/
theorem chain_bound (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t)
    (hr : 0 < r)
    (hp : ∀ i ≤ N, ∀ l ≤ N, dist (P i) (P l) = r * dist (point j t i) (point j t l))
    (hz : Z 0 = P 0) (hz' : Z N = P N) : r * target N t ≤ chainLength N P Z := by
  obtain ⟨f,hf,h⟩ := fit (by omega) ht hr hp
  let Y := f.symm ∘ Z
  have hy : Y 0 = tip N j t 0 := by
    rw [show Y 0 = f.symm (Z 0) from rfl,hz,← h 0 (Nat.zero_le _),Equiv.symm_apply_apply]
  have hy' : Y N = tip N j t N := by
    rw [show Y N = f.symm (Z N) from rfl,hz',← h N le_rfl,Equiv.symm_apply_apply]
  have hl := mul_le_mul_of_nonneg_left (score_le hy hy') hr.le
  rw [tip_score he hj t,←hf.chainLength_map,
    chainLength_congr (P:=f ∘ tip N j t) (Z:=f ∘ Y) (P':=P) (Z':=Z) h (fun i _ => f.apply_symm_apply (Z i))] at hl
  exact hl

theorem chain_rigidity (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t)
    (hr : 0 < r)
    (hp : ∀ a ≤ N, ∀ b ≤ N, dist (P a) (P b) = r * dist (point j t a) (point j t b))
    (hz : Z 0 = P 0) (hz' : Z N = P N) (hw : W 0 = P 0) (hw' : W N = P N)
    (hlz : chainLength N P Z ≤ r * target N t)
    (hlw : chainLength N P W ≤ r * target N t) :
    ∀ i ≤ N, Z i = W i := by
  obtain ⟨f,hf,h⟩ := fit (by omega) ht hr hp
  have lift (Z : ℕ → Plane) (hz : Z 0 = P 0) (hz' : Z N = P N)
      (hlz : chainLength N P Z ≤ r * target N t) :
      (f.symm ∘ Z) 0 = tip N j t 0 ∧ (f.symm ∘ Z) N = tip N j t N ∧
      chainLength N (tip N j t) (f.symm ∘ Z) ≤ score N (tip N j t) := by
    refine ⟨?_,?_,?_⟩
    · rw [Function.comp_apply,hz,← h 0 (Nat.zero_le _),Equiv.symm_apply_apply]
    · rw [Function.comp_apply,hz',← h N le_rfl,Equiv.symm_apply_apply]
    apply le_of_mul_le_mul_left _ hr
    rw [tip_score he hj t,←hf.chainLength_map,
      chainLength_congr (P:=f ∘ tip N j t) (Z:=f ∘ f.symm ∘ Z) (P':=P) (Z':=Z) h (fun i _ => f.apply_symm_apply (Z i))]
    exact hlz
  obtain ⟨a,b,c⟩ := lift Z hz hz' hlz
  obtain ⟨d,g,k⟩ := lift W hw hw' hlw
  intro i hi
  exact f.symm.injective (score_unique a b d g c k i hi)

theorem chain_unique (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t)
    (hr : 0 < r)
    (hp : ∀ a ≤ N, ∀ b ≤ N, dist (P a) (P b) = r * dist (point j t a) (point j t b))
    (hz : Z 0 = P 0) (hz' : Z N = P N) (hw : W 0 = P 0) (hw' : W N = P N)
    (hlz : chainLength N P Z ≤ r * target N t)
    (hlw : chainLength N P W ≤ r * target N t) :
    chain N P Z = chain N P W :=
  chain_congr (fun _ _ => rfl) (chain_rigidity hN he hj ht hr hp hz hz' hw hw' hlz hlw)

/-- Compare with the actual infimum over all competing finite supersets. -/
theorem S_le_target {X : Finset Plane}
    (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t) (hr : 0 < r)
    (hp : ∀ a ≤ N, ∀ b ≤ N, dist (P a) (P b) = r * dist (point j t a) (point j t b))
    (hx : ∀ p ∈ X, ∃ i ≤ N, P i = p) :
    S X ≤ r * target N t := by
  obtain ⟨Z,_,hl⟩ := realize hN he hj ht hr hp
  exact (chain_upper hx Z).trans_eq hl

theorem opt_chain {X : Finset Plane}
    (hN : 3 ≤ N) (he : Even (N+1)) (hj : j < N) (ht : 0 ≤ t) (hr : 0 < r)
    (hp : ∀ a ≤ N, ∀ b ≤ N, dist (P a) (P b) = r * dist (point j t a) (point j t b))
    (hx : ∀ p ∈ X, ∃ i ≤ N, P i = p) (hmin : r * target N t ≤ S X) :
    ∃ Z, Embedded N P Z ∧ chainLength N P Z = S X ∧
      GP.Even.OptNetwork X (chain N P Z) := by
  obtain ⟨Z,hu,hl⟩ := realize hN he hj ht hr hp
  have h := le_antisymm (hl.le.trans hmin) (chain_upper hx Z)
  exact ⟨Z,hu,h,chain_optimal hx h⟩

end GP.Zig
