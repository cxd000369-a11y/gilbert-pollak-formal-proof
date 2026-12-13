import GP.Scheme
import GP.Planar
import GP.Fees
import GP.Rename

/-!
Coordinates not serving any mark are discarded here. For a pin at an endpoint
both support coordinates are retained until after the compact selection.
-/
noncomputable section
namespace GP
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {f : Fees u} {r : Trial L}

def Fees.radius (f : Fees u) := q * f.H + u.topLevel

namespace Trial

def usedEnds (r : Trial L) :=
  r.K.image (fun i => (r.P i).a) ∪ r.K.image (fun i => (r.P i).b)

omit [Fintype L] in
theorem endsA {i : ℕ} (hi : i ∈ r.K) : (r.P i).a ∈ r.usedEnds :=
  mem_union_left _ (mem_image_of_mem _ hi)

omit [Fintype L] in
theorem endsB {i : ℕ} (hi : i ∈ r.K) : (r.P i).b ∈ r.usedEnds :=
  mem_union_right _ (mem_image_of_mem _ hi)

theorem Valid.used_sub (h : r.Valid u) : r.usedEnds ⊆ r.s := by
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (h.pin i hi).1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (h.pin i hi).2.1

theorem Valid.le_total (h : r.Valid u) (hd : 0 ≤ r.D f) : r.T ≤ q * f.H := by
  have hr : r.R f ≤ f.H := by
    unfold R
    apply add_le_of_nonpos_right
    exact sum_nonpos fun i hi => ((r.P i).cost_rules f (h.pin i hi).2.2.2).nonpos _
  exact (sub_nonneg.mp hd).trans (mul_le_mul_of_nonneg_left hr q_pos.le)

theorem Valid.node_bound (h : r.Valid u) (hd : 0 ≤ r.D f)
    {c i : ℕ} (hc : c ∈ r.V) (hi : i ∈ r.V) : dist (r.z i) (r.z c) ≤ q * f.H :=
  (h.link.dist_le_total h.ends r.z hi hc).trans (h.le_total hd)

theorem Valid.end_bound (h : r.Valid u) (hd : 0 ≤ r.D f)
    {c : ℕ} (hc : c ∈ r.V) {a : L} (ha : a ∈ r.usedEnds) :
    dist (r.x a) (r.z c) ≤ f.radius := by
  have hh (i : ℕ) (hi : i ∈ r.K) :
      dist ((r.P i).pt r.x) (r.z c) ≤ q * f.H := by
    rw [← h.placed _ hi]
    exact h.node_bound hd hc (h.sub hi)
  have hb (i : ℕ) (hi : i ∈ r.K) :
      dist (r.x (r.P i).a) (r.x (r.P i).b) ≤ u.topLevel := by
    rw [(h.pin i hi).2.2.1]
    exact u.le_topLevel (u.d_mem_levels _ _)
  rw [dist_comm,Fees.radius]
  rcases mem_union.mp ha with ha|ha <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp ha <;>
    refine (dist_triangle _ ((r.P i).pt r.x) _).trans
      (add_le_add (by rw [dist_comm]; exact hh i hi) ?_)
  · rw [(h.pin i hi).dist_a]
    exact (mul_le_of_le_one_left dist_nonneg (h.pin i hi).2.2.2.2).trans (hb i hi)
  · rw [(h.pin i hi).dist_b]
    exact (mul_le_of_le_one_left dist_nonneg
      (sub_le_self _ (h.pin i hi).2.2.2.1)).trans (hb i hi)

def shifted (r : Trial L) (c : ℕ) : Params L :=
  (fun a => if a ∈ r.usedEnds then r.x a - r.z c else 0,
   fun i => if i ∈ r.V then r.z i - r.z c else 0,
   fun i => if i ∈ r.K then (r.P i).t else 0)

theorem Valid.shifted_box (h : r.Valid u) (hd : 0 ≤ r.D f)
    {c : ℕ} (hc : c ∈ r.V) : r.shifted c ∈ Scheme.box L f.radius := by
  have hle : q * f.H ≤ f.radius :=
    le_add_of_nonneg_right (u.le_topLevel u.zero_mem_levels)
  have hzero : 0 ≤ f.radius :=
    dist_nonneg.trans ((h.node_bound hd hc hc).trans hle)
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [Metric.mem_closedBall]
    by_cases ha : a ∈ r.usedEnds
    · simpa only [shifted,if_pos ha,dist_zero_right,← dist_eq_norm] using
        (h.end_bound hd hc ha)
    simp [shifted,ha,hzero]
  · intro i
    rw [Metric.mem_closedBall]
    by_cases hi : i ∈ r.V
    · simpa only [shifted,if_pos hi,dist_zero_right,← dist_eq_norm] using
        ((h.node_bound hd hc hi).trans hle)
    simp [shifted,hi,hzero]
  · intro i
    by_cases hi : i ∈ r.K
    · simpa only [shifted,if_pos hi] using (h.pin i hi).2.2.2
    simp [shifted,hi]

variable {n : ℕ}

def Valid.scheme (h : r.Valid u) (hv : r.V ⊆ range n) : Scheme L n where
  nodes := ⟨r.V, mem_powerset.mpr hv⟩
  rods := ⟨r.E, mem_powerset.mpr (fun _ he =>
    mem_product.mpr ⟨hv (h.ends _ he).1,hv (h.ends _ he).2⟩)⟩
  marks := ⟨r.K, mem_powerset.mpr (h.sub.trans hv)⟩
  groups i := r.B i
  pins i := ((r.P i).a,(r.P i).b)
  supports := r.usedEnds
  filler := (r.P 0).a

def Valid.record (h : r.Valid u) (hv : r.V ⊆ range n) (c : ℕ) :=
  (h.scheme hv).make (r.shifted c)

theorem Valid.record_mark (h : r.Valid u) (hv : r.V ⊆ range n)
    (c : ℕ) {i : ℕ} (hi : i ∈ r.K) :
    (h.record hv c).B i = r.B i ∧ (h.record hv c).P i = r.P i := by
  have hn := mem_range.mp (hv (h.sub hi))
  simp [record,scheme,Scheme.make,Scheme.left,Scheme.right,shifted,hi,hn]

theorem Valid.record_node (h : r.Valid u) (hv : r.V ⊆ range n) (c : ℕ)
    {i : ℕ} (hi : i ∈ r.V) : (h.record hv c).z i = r.z i - r.z c :=
  if_pos hi

theorem Valid.record_end (h : r.Valid u) (hv : r.V ⊆ range n) (c : ℕ)
    {a : L} (ha : a ∈ r.usedEnds) : (h.record hv c).x a = r.x a - r.z c :=
  if_pos ha

theorem Valid.record_valid (h : r.Valid u) (hv : r.V ⊆ range n) (c : ℕ) :
    (h.record hv c).Valid u := by
  let w := h.record hv c
  have hp (i : ℕ) (hi : i ∈ r.K) : w.P i = r.P i := (h.record_mark hv c hi).2
  have hb (i : ℕ) (hi : i ∈ r.K) : w.B i = r.B i := (h.record_mark hv c hi).1
  have hx (a : L) (ha : a ∈ r.usedEnds) : w.x a = r.x a - r.z c := h.record_end hv c ha
  have hz (i : ℕ) (hi : i ∈ r.V) : w.z i = r.z i - r.z c := h.record_node hv c hi
  change w.Valid u
  refine ⟨h.ends,h.link,h.sub,h.marked,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hb i hi]
    exact h.groups i hi
  · intro i hi j hj hne
    rw [hb i hi,hb j hj]
    exact h.disj i hi j hj hne
  · exact (biUnion_congr rfl hb).trans h.cover
  · intro a ha b hb'
    rw [hx a ha,hx b hb',dist_sub_right]
    exact h.spaced a (h.used_sub ha) b (h.used_sub hb')
  · intro i hi
    rw [hp i hi]
    refine ⟨endsA hi,endsB hi,?_,(h.pin i hi).2.2.2⟩
    rw [hx _ (endsA hi),hx _ (endsB hi),dist_sub_right]
    exact (h.pin i hi).2.2.1
  · intro i hi
    rw [hz _ (h.sub hi),h.placed i hi,hp i hi,Pin.pt,Pin.pt,hx _ (endsA hi),hx _ (endsB hi)]
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,smul_sub,smul_sub,
      sub_add_sub_comm,← add_smul,sub_add_cancel,one_smul]

theorem Valid.record_score (h : r.Valid u) (hv : r.V ⊆ range n)
    (c : ℕ) (f : Fees u) : (h.record hv c).score f = r.score f := by
  let w := h.record hv c
  have he (i : ℕ) (hi : i ∈ r.V) (j : ℕ) (hj : j ∈ r.V) :
      dist (w.z i) (w.z j) = dist (r.z i) (r.z j) := by
    dsimp only [w]
    rw [h.record_node hv c hi,h.record_node hv c hj,dist_sub_right]
  have hp (i : ℕ) (hi : i ∈ r.K) : w.P i = r.P i := (h.record_mark hv c hi).2
  have hb (i : ℕ) (hi : i ∈ r.K) : w.B i = r.B i := (h.record_mark hv c hi).1
  have ht : w.T = r.T :=
    sum_congr rfl fun e hu => he _ (h.ends e hu).1 _ (h.ends e hu).2
  have hr : w.R f = r.R f := by
    unfold R
    apply congrArg (f.H + ·)
    refine sum_congr rfl ?_
    intro i hi
    rw [hp _ hi,hb _ hi]
  have ha : w.A u = r.A u := by
    unfold A
    refine sum_congr rfl ?_
    intro i hi
    rw [hp _ hi]
  change w.score f = r.score f
  rw [score,score,D,D,hr,ht,ha]
  rfl

theorem Valid.scores_of_small (h : r.Valid u) (hd : 0 ≤ r.D f)
    (hs : r.V.card ≤ 2 * r.k) : r.score f ∈ scores f r.k f.radius := by
  obtain ⟨w,hw,hwV,hwk,hT,hR,hA⟩ := h.rename f
  have hv : w.V ⊆ range (2 * r.k) := by rw [hwV]; exact range_mono hs
  have hV : w.V.card = r.V.card := by rw [hwV,card_range]
  have hD : w.D f = r.D f := by rw [D,D,hT,hR]
  obtain ⟨c,hc⟩ := hw.marked
  apply Set.mem_iUnion.mpr
  refine ⟨hw.scheme hv, w.shifted c, ⟨⟨hw.shifted_box (hD.symm ▸ hd) (hw.sub hc),
    hw.record_valid hv c⟩,hwk⟩,?_⟩
  exact (hw.record_score hv c f).trans (by rw [score,score,hD,hT,hA,hV])

end Trial
end GP

