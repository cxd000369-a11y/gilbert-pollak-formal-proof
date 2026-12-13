import GPEven.PassageShape
import GPEven.MergeTree

/-! # Semantic bridges for the independent definitions

An arbitrary minimizing simple graph gives the same reachability at
every threshold. Node identities use the actual sets of labels. The
geometric infimum counts the lengths of indexed segments before merging.
-/
noncomputable section
namespace GP199
open GP.Even Finset
open scoped Classical

variable {X : Finset Plane}

/-- Actual threshold components on every minimizing tree, including ties. -/
theorem mst_threshold (G : SimpleGraph ↥X) (ht : G.IsTree)
    (hm : (∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun i j : X => dist i.val j.val, fun _ _ => dist_comm _ _⟩ e) = M X)
    (i j : X) (t : ℝ) (ht₀ : 0 ≤ t) :
    bottleneck X i j ≤ t ↔ Relation.ReflTransGen
      (fun a b : X => G.Adj a b ∧ dist a.val b.val ≤ t) i j := by
  obtain ⟨E,h,rfl⟩ := GP.Standard.represent ht
  change GP.Standard.length (GP.Standard.graph h) = M X at hm
  rw [GP.Standard.graph_length,library_M ⟨_,i.property⟩] at hm
  rw [library_bottleneck,GP.geoUltra_threshold h hm i j ht₀]
  constructor
  · intro hr
    let r := fun a b : X => (GP.Standard.graph h).Adj a b ∧ dist a.val b.val ≤ t
    have hp : ∃ hz : j.val ∈ X, Relation.ReflTransGen r i ⟨j.val,hz⟩ := by
      apply hr.closed (P := fun z => ∃ hz : z ∈ X, Relation.ReflTransGen r i ⟨z,hz⟩)
        ⟨i.property,.refl⟩
      rintro a b hab ⟨ha,hp⟩
      have hh := GP.MST.adj_thin.mp hab
      exact ⟨(hh.1.ends h.valid).2,hp.tail hh⟩
    exact hp.choose_spec
  intro hr
  induction hr with
  | refl => exact .refl _
  | tail _ he ih => exact ih.trans (.step (GP.MST.adj_thin.mpr he))

theorem merge_weight (hx : X.Nonempty) :
    cost (bottleneck X) (height (bottleneck X)) = M X := by
  letI : Nonempty ↥X := hx.to_subtype
  rw [library_bottleneck,library_M hx]
  exact ((GP.geoUltra X).H_eq_cost).symm.trans (GP.geoUltra_H_eq_M hx)

theorem network_infimum (hx : X.Nonempty) :
    S X = sInf {r : ℝ | ∃ N, lengthOn X N r} := by
  rw [library_S hx,GP.S_eq_geometric_inf hx]
  congr 1
  ext r
  constructor
  · rintro ⟨ι,F,a,b,hc,hs,hr⟩
    exact ⟨_,ι,F,a,b,rfl,hc,fun _ hp => hs _ hp,hr⟩
  rintro ⟨N,ι,F,a,b,rfl,hc,hs,hr⟩
  exact ⟨ι,F,a,b,hc,fun _ hp => hs hp,hr⟩

variable {I : Type} [Fintype I] [DecidableEq I]
  {d : I → I → ℝ} {C D : Finset I}

/-- All nonsingleton threshold classes occur, with their first height. -/
theorem merge_nodes (hd : PositiveUltra d) :
    (C ∈ nodes d ↔ 2 ≤ C.card ∧
      ∃ t : ℝ, 0 ≤ t ∧ ∃ i, univ.filter (fun j => d i j ≤ t) = C) ∧
    (C ∈ nodes d → IsLeast {t : ℝ | 0 ≤ t ∧
      ∃ i, univ.filter (fun j => d i j ≤ t) = C} (height d C)) := by
  let u := ofPositive d hd
  constructor
  · constructor
    · intro hc
      obtain ⟨i,j,_,h⟩ := u.mem_nodes.mp hc
      exact ⟨u.two_le_node hc,u.d i j,u.nonneg i j,i,h⟩
    rintro ⟨hn,t,ht,i,hi⟩
    have h : u.cls t i = C := hi
    have hc : u.Cluster C := h ▸ (u.closed_cluster ht i).1
    rcases u.cluster_iff.mp hc with hm|⟨a,rfl⟩
    · exact hm
    simp at hn
  intro hc
  have he : {t : ℝ | 0 ≤ t ∧ ∃ i, univ.filter (fun j => d i j ≤ t) = C} =
      {t : ℝ | 0 ≤ t ∧ C ∈ u.classes t} := by
    ext t
    simp only [GP.Ultra.classes,mem_image,mem_univ,true_and,Set.mem_setOf_eq]
    rfl
  rw [he]
  exact u.node_first_height hc

/-- Equal-height branches remain separate variables in (1.2). -/
theorem distinct_branches (hd : PositiveUltra d) (hc : C ∈ nodes d)
    (hD : D ∈ nodes d) (he : height d C = height d D) (hne : C ≠ D) :
    Disjoint C D :=
  (ofPositive d hd).disjoint_of_eq_height hc hD he hne

theorem child_clusters (hd : PositiveUltra d) (hc : C ∈ nodes d) :
    let cluster := fun B => B ∈ nodes d ∨ ∃ i, B = {i}
    D ∈ children d C ↔ cluster D ∧ D ⊂ C ∧
      ∀ F, cluster F → D ⊆ F → F ⊂ C → F = D := by
  let u := ofPositive d hd
  have h := u.child_iff_maximal (D := D) hc
  simp only [u.cluster_iff] at h
  exact h

theorem ordinary_admissible (hd : PositiveUltra d) :
    admissible d (fun C => if C ∈ nodes d then q * height d C else 0) :=
  (library_admissible (ofPositive d hd) _).mpr (ofPositive d hd).ordinary_feasible

end GP199
