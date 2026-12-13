import GPEven.BinaryBound
import GPEven.ZigTasks

/-!
# Sufficiency of the ordered data

With unit minimum separation the fee of a single cut is exactly the
horizontal amount in the complex length formula. The unit and non-unit
cases use the proved one-level and two-level optimization results.
-/
noncomputable section
namespace GP.Even
open GP135 Finset
open scoped Classical

variable {L : Type} [Fintype L] {u : Ultra L} {x : L → Plane}
    {r t : ℝ} {j : ℕ} {e : Fin (Fintype.card L) ≃ L}

/-- The finite indexing used in the independent statement can be extended
to natural indices. Only the closed interval of indices is constrained. -/
theorem ordered.extend (h : ordered x e r j t) (hn : 1 ≤ Fintype.card L) :
    ∃ p : ℕ → L, Ordering (Fintype.card L - 1) p ∧
      ∀ i ≤ Fintype.card L - 1, ∀ k ≤ Fintype.card L - 1,
        dist (x (p i)) (x (p k)) = r * dist (Zig.point j t i) (Zig.point j t k) := by
  let idx : ℕ → Fin (Fintype.card L) :=
    fun i => ⟨min i (Fintype.card L - 1),by omega⟩
  have hi (i : ℕ) (h : i ≤ Fintype.card L - 1) : (idx i).val = i := min_eq_left h
  refine ⟨e ∘ idx,⟨?_,?_⟩,?_⟩
  · intro i k hi' hk' he
    have hh := congrArg Fin.val (e.injective he)
    rwa [hi i hi',hi k hk'] at hh
  · intro l
    obtain ⟨i,rfl⟩ := e.surjective l
    have hh : i.val ≤ Fintype.card L - 1 := by have := i.isLt; omega
    exact ⟨i.val,hh,congrArg e (Fin.ext (hi _ hh))⟩
  intro i hi' k hk'
  simpa only [Function.comp_apply,hi i hi',hi k hk'] using h (idx i) (idx k)

/-- The single-cut upper bound uses a real connected geometric competitor,
without assuming that a minimizer for the unrestricted problem exists. -/
theorem ordered.upper (h : ordered x e r j t) (hn : 4 ≤ Fintype.card L)
    (he : _root_.Even (Fintype.card L)) (hj : j+1 < Fintype.card L) (ht : 0 ≤ t)
    (hr : 0 < r) :
    S (univ.image x) ≤ r * Real.sqrt ((Zig.amount (Fintype.card L) t)^2 + 1/4) := by
  obtain ⟨p,ho,hp⟩ := h.extend (by omega)
  have hn' : Fintype.card L - 1 + 1 = Fintype.card L := by omega
  have hl := Zig.S_le_target (N:=Fintype.card L - 1) (P:=x ∘ p) (by omega)
    (by rw [hn']; exact he) (by omega : j < Fintype.card L - 1) ht hr hp (ho.covers x)
  rwa [Zig.target,hn'] at hl

variable [DecidableEq L]

theorem model_Bstar (hn : 3 ≤ Fintype.card L) (hj : j+1 < Fintype.card L)
    (ht : 0 ≤ t) (hd : ∀ i k, u.d (e i) (e k) = Zig.sep j t i.val k.val) :
    u.Bstar = Zig.amount (Fintype.card L) t := by
  let A := univ.filter (fun a => (e.symm a).val ≤ j)
  have mem (i : Fin (Fintype.card L)) : e i ∈ A ↔ i.val ≤ j := by simp [A]
  have ha : A.Nonempty := ⟨e ⟨0,by omega⟩,(mem _).mpr (Nat.zero_le _)⟩
  have hb : (univ \ A).Nonempty := by
    refine ⟨e ⟨j+1,hj⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    rw [mem]
    exact Nat.not_succ_le_self j
  have hd' : ∀ i k, i ≠ k → u.d i k = if (i ∈ A ↔ k ∈ A) then 1 else Zig.gap t := by
    intro i k
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨k,rfl⟩ := e.surjective k
    intro hik
    have hne : i.val ≠ k.val := fun h => hik (congrArg e (Fin.ext h))
    simp only [hd,Zig.sep,if_neg hne,mem]
  rcases ht.eq_or_lt with e₀ | hpos
  · subst t
    rw [u.Bstar_unit hn ?_,Zig.amount,add_zero]
    intro i k hik
    rw [hd' i k hik,Zig.gap_zero,ite_self]
  rw [u.Bstar_two_classes hn ha hb (Zig.one_lt_gap hpos) hd',Zig.gap_inv ht,Zig.amount]
  ring

theorem extremalData.upper (h : extremalData u x) (hn : 4 ≤ Fintype.card L)
    (he : _root_.Even (Fintype.card L)) (hu : u.rho = 1) :
    S (univ.image x) ≤ Real.sqrt (u.Bstar^2 + 1/4) := by
  obtain ⟨e,j,t,hj,ht,hord,hd⟩ := h
  simp only [hu,one_mul] at hd
  have hle := hord.upper hn he hj ht (by rw [hu]; exact zero_lt_one)
  rwa [hu,one_mul,← model_Bstar (by omega) hj ht hd] at hle

end GP.Even
