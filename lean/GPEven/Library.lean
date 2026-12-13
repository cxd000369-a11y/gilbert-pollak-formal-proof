import GPEven.Problem
import GPEven.MergeNodes
import GPEven.Opt
import GPEven.ZigModel
import GP.MST
import GP.Standard

/-! Equivalence between the stand-alone statement and the working definitions. -/

noncomputable section
namespace GP.Even
open GP135 Finset MST

theorem library_M {X : Finset Plane} (hx : X.Nonempty) : GP199.M X = M X :=
  (Standard.M_isLeast hx).csInf_eq

theorem library_costs {X : Finset Plane} (hx : X.Nonempty) :
    GP199.costs X = candidates X := by
  ext t
  exact ⟨fun ⟨Y,h,e⟩ => ⟨Y,h,(library_M (hx.mono h)).symm.trans e⟩,
    fun ⟨Y,h,e⟩ => ⟨Y,h,(library_M (hx.mono h)).trans e⟩⟩

theorem library_S {X : Finset Plane} (hx : X.Nonempty) : GP199.S X = S X :=
  congrArg sInf (library_costs hx)

theorem library_optima {X : Finset Plane} (hx : X.Nonempty) :
    GP199.optima X = optima X := by
  unfold GP199.optima
  rw [library_S hx]
  rfl

theorem library_bottleneck (X : Finset Plane) :
    GP199.bottleneck X = (geoUltra X).d := by
  funext i j
  let d := (geoUltra X).d i j
  let g (a b : X) := dist a.val b.val ≤ d
  have hn : 0 ≤ d := (geoUltra X).nonneg i j
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨hn, ?_⟩
    have H : Reach (thin (X ×ˢ X) d) i.val j.val :=
      ((connected_complete X _ i.property _ j.property).threshold hn).mp le_rfl
    have h' : ∃ hz : j.val ∈ X, Relation.ReflTransGen g i ⟨j.val,hz⟩ := by
      apply H.closed (P := fun y => ∃ hy : y ∈ X, Relation.ReflTransGen g i ⟨y,hy⟩)
        ⟨i.property,.refl⟩
      rintro a b hab ⟨ha,hr⟩
      have hb := ((adj_thin.mp hab).1.ends (Subset.refl _)).2
      exact ⟨hb,hr.tail ((adj_thin.mp hab).2)⟩
    exact h'.choose_spec
  · rintro t ⟨ht,hh⟩
    induction hh with
    | refl => simpa only [Ultra.self] using ht
    | @tail j k _ hk ih =>
      exact ((geoUltra X).tri i k j).trans (max_le (ih ((geoUltra X).nonneg i j)) ((geoUltra_le j k).trans hk))

variable {L : Type} [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem library_rho (u : Ultra L) (hn : 2 ≤ Fintype.card L) :
    GP199.rho u.d = u.rho := by
  apply IsLeast.csInf_eq
  refine ⟨u.rho_attained hn,?_⟩
  rintro t ⟨i,j,h,rfl⟩
  exact u.rho_le h

theorem library_admissible (u : Ultra L) (τ : Finset L → ℝ) :
    GP199.admissible u.d τ ↔ u.Feasible τ :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem library_cost (u : Ultra L) : GP199.cost u.d = u.cost := rfl

theorem library_binary (u : Ultra L) : GP199.binary u.d ↔ u.HasBinary := Iff.rfl

theorem library_Bstar (u : Ultra L) (hn : 2 ≤ Fintype.card L) :
    GP199.Bstar u.d = u.Bstar := by
  have h : {τ | GP199.admissible u.d τ} = {τ | u.Feasible τ} :=
    Set.ext (fun τ => library_admissible u τ)
  unfold GP199.Bstar Ultra.Bstar
  rw [library_rho u hn,h]
  rfl

theorem library_point (j : ℕ) (t : ℝ) : GP199.point j t = Zig.point j t :=
  funext fun i => (Zig.formula j t i).symm

theorem library_prescribed (j : ℕ) (t : ℝ) :
    GP199.prescribed j t = Zig.sep j t := rfl

end GP.Even
