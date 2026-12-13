import GPEven.SecondCompact

/-! Any relevant tied competitor is a first-order maximizer with a witness.
Cleaning and renumbering it preserves the score and the full trace. -/

noncomputable section
namespace GP.Even.Second
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W B : Finset L}
    {r w : Trial L} {Z : Set Plane}

def Witnesses (u v : Ultra L) (W : Finset L) (r : Trial L) (Z : Set Plane) : Prop :=
  ∀ {B : Finset L} {w : Trial L}, w.Valid u → B.card % 2 = 0 → w.k = r.k → w.s = r.s →
    w.x = r.x → defect u v B w = defect u v W r → defect u v W r = 0 → 0 < w.T →
    trace w ⊆ Z → Bad u v B w

theorem Eligible.top (hw : Eligible u v W r Z B w) (h : Selected u v W r)
    (hf : Witnesses u v W r Z) : Top u v B w := by
  obtain ⟨hv,⟨hb,hk,hs⟩,hx,hi,hd,ht⟩ := hw
  refine h.copy hv hk hs hx hb hd ?_
  rcases h.bad.nonneg.eq_or_lt with hz|hp
  · exact hf hv hb hk hs hx hd hz.symm (h.length_pos.trans_le (ht hz.symm)) hi
  exact Or.inl (hp.trans_eq hd.symm)

omit [Fintype L] [DecidableEq L] in
theorem score_eq {a b : Trial L} (u : Ultra L) (D : ℝ) (ht : a.T = b.T)
    (ha : a.A u = b.A u) : score u D a = score u D b := by
  rw [score,score,ht,ha]

theorem Eligible.mem_of_small (hw : Eligible u v W r Z B w) (h : Selected u v W r)
    (hv : w.V ⊆ range (2*r.k)) :
    score u (defect u v W r) w ∈ options u v W r Z := by
  obtain ⟨ha,⟨hb,hk,hs⟩,hx,hi,hd,ht⟩ := hw
  obtain ⟨hc,hk',hs',hx',ht',ha',hd',hi'⟩ := data_eq ha hv v B
  apply Set.mem_iUnion.mpr
  refine ⟨B,Set.mem_iUnion.mpr ⟨data ha hv,params w,⟨?_,?_⟩,score_eq u _ ht' ha'⟩⟩
  · rw [← hx]
    exact params_box ha (h.bad.nonneg.trans_eq hd.symm)
  exact ⟨hc,⟨hb,hk'.trans hk,hs'.trans hs⟩,hx'.trans hx,hi'.subset.trans hi,hd'.trans hd,
    fun hz => (ht hz).trans_eq ht'.symm⟩

theorem Eligible.mem_of_selected (hw : Eligible u v W r Z B w) (h : Selected u v W r)
    (hsw : Selected u v B w) :
    score u (defect u v W r) w ∈ options u v W r Z := by
  obtain ⟨ha,⟨hb,hk,hs⟩,hx,hi,hd,ht⟩ := hw
  obtain ⟨a,hv,hV,hk',ht',hr',ha',hs',hx',hi'⟩ := numbered ha v B
  have hd' : defect u v B a = defect u v B w := congrArg₂ (· - ·) hr' ht'
  have hc : Eligible u v W r Z B a :=
    ⟨hv,⟨hb,hk'.trans hk,hs'.trans hs⟩,hx'.trans hx,hi'.subset.trans hi,hd'.trans hd,
      fun hz => (ht hz).trans_eq ht'.symm⟩
  rw [← score_eq u _ ht' ha']
  apply hc.mem_of_small h
  rw [hV,← hk]
  exact range_mono (small_of_degree hsw.tree hsw.sub hsw.marked hsw.degree)

theorem Eligible.mem (hw : Eligible u v W r Z B w) (h : Selected u v W r)
    (g : Geom u v) (hf : Witnesses u v W r Z) :
    score u (defect u v W r) w ∈ options u v W r Z := by
  obtain ⟨a,hsel,hs',hx',hk',hd',ht',ha',hi'⟩ := (hw.top h hf).select g
  obtain ⟨_,⟨hb,hk,hs⟩,hx,hi,hd,ht⟩ := hw
  have hc : Eligible u v W r Z B a :=
    ⟨hsel.toValid,⟨hb,hk'.trans hk,hs'.trans hs⟩,hx'.trans hx,hi'.subset.trans hi,hd'.trans hd,
      fun hz => (ht hz).trans_eq ht'.symm⟩
  rw [← score_eq u _ ht' ha']
  exact hc.mem_of_selected h hsel

end GP.Even.Second
