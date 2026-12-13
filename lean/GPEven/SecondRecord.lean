import GPEven.Junction
import GPEven.ZoneDef
import GPEven.EdgeStrictDef

/-! Compact parameters for the second comparison, with supports and their
coordinates kept fixed. In contrast to the first selection the tree is
recorded at its actual location, including its entire geometric image. -/
noncomputable section
namespace GP.Even.Second
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
    {r : Trial L} {n : ℕ}

def radius (u v : Ultra L) (x : L → Plane) : ℝ :=
  bound v + u.topLevel + ∑ a, dist (x a) 0

def params (r : Trial L) : Params L :=
  (r.x,fun i => if i ∈ r.V then r.z i else 0,fun i => if i ∈ r.K then (r.P i).t else 0)

theorem params_box (h : r.Valid u) (hd : 0 ≤ defect u v W r) :
    params r ∈ Scheme.box L (radius u v r.x) := by
  obtain ⟨c,hc⟩ := h.marked
  have hm (a : L) : dist (r.x a) 0 ≤ ∑ a, dist (r.x a) 0 :=
    single_le_sum (f := fun a => dist (r.x a) 0) (fun _ _ => dist_nonneg) (mem_univ a)
  have hb := dist_nonneg.trans (end_bound h hd (h.sub hc) (Trial.endsA hc))
  have he (a : L) : dist (r.x a) 0 ≤ radius u v r.x :=
    (hm a).trans (le_add_of_nonneg_left hb)
  have hz : 0 ≤ radius u v r.x := dist_nonneg.trans (he (r.P c).a)
  refine ⟨fun a => Metric.mem_closedBall.mpr (he a),?_,?_⟩
  · intro i
    rw [Metric.mem_closedBall]
    by_cases hi : i ∈ r.V
    · simp only [params,if_pos hi]
      have h1 := end_bound h hd hi (Trial.endsA hc)
      rw [dist_comm] at h1
      exact (dist_triangle _ (r.x (r.P c).a) _).trans (add_le_add h1 (hm _))
    simpa [params,hi] using hz
  intro i
  by_cases hi : i ∈ r.K
  · simpa only [params,if_pos hi] using (h.pin i hi).2.2.2
  simp [params,hi]

/-- No support coordinates are dropped, even when a pin lies at an endpoint. -/
def data (h : r.Valid u) (hv : r.V ⊆ range n) : Scheme L n :=
  { h.scheme hv with supports := r.s }

theorem data_eq (h : r.Valid u) (hv : r.V ⊆ range n) (v : Ultra L) (W : Finset L) :
    let w := (data h hv).make (params r)
    w.Valid u ∧ w.k = r.k ∧ w.s = r.s ∧ w.x = r.x ∧ w.T = r.T ∧
      w.A u = r.A u ∧ defect u v W w = defect u v W r ∧ trace w = trace r := by
  let w := (data h hv).make (params r)
  have he (i : ℕ) (hi : i ∈ r.K) : w.B i = r.B i ∧ w.P i = r.P i := by
    have hn := mem_range.mp (hv (h.sub hi))
    simp [w,data,Trial.Valid.scheme,Scheme.make,Scheme.left,Scheme.right,params,hi,hn]
  have hp (i) (hi : i ∈ r.K) := (he i hi).2
  have hb (i) (hi : i ∈ r.K) := (he i hi).1
  have hz (i) (hi : i ∈ r.V) : w.z i = r.z i := if_pos hi
  have hs : w.Valid u := by
    refine ⟨h.ends,h.link,h.sub,h.marked,?_,?_,?_,h.spaced,?_,?_⟩
    · intro i hi
      rw [hb i hi]
      exact h.groups i hi
    · intro i hi j hj hne
      rw [hb i hi,hb j hj]
      exact h.disj i hi j hj hne
    · exact (biUnion_congr rfl hb).trans h.cover
    · intro i hi
      rw [hp i hi]
      exact h.pin i hi
    intro i hi
    rw [hz _ (h.sub hi),h.placed i hi,hp i hi]
    rfl
  have ht : w.T = r.T := sum_congr rfl fun e he => by
    rw [hz _ (h.ends e he).1,hz _ (h.ends e he).2]
  have hr : R u v W w = R u v W r := by
    unfold R
    apply congrArg (bound v + ·)
    exact sum_congr rfl fun i hi => by rw [hp i hi,hb i hi]
  refine ⟨hs,rfl,rfl,rfl,ht,?_,?_,plot_congr h.ends hz⟩
  · exact sum_congr rfl fun i hi => by rw [hp i hi]
  exact congrArg₂ (· - ·) hr ht

end GP.Even.Second
