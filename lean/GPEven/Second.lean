import GPEven.SecondRepresent

/-! §4.2. Select minimum length at positive defect, maximum length at zero
defect, and finally minimum A. The resulting comparisons apply to arbitrary
trial records, with no bound on the number of auxiliary vertices. -/

noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W B : Finset L}
    {r w : Trial L} {Z : Set Plane}

namespace Second

theorem Eligible.best (hw : Eligible u v W r Z B w) (h : Selected u v W r)
    (hf : Witnesses u v W r Z)
    (win : ∀ {C a}, Eligible u v W r Z C a →
      Wins (score u (defect u v W r) w) (score u (defect u v W r) a)) :
    Best u v B w Z := by
  refine ⟨hw.top h hf,hw.2.2.2.1,?_,?_⟩
  · obtain ⟨_,⟨_,hk,hs⟩,hx,_,hd,ht⟩ := hw
    intro a hv hak has hax hi C hc had
    have he (hh : defect u v W r = 0 → r.T ≤ a.T) : Eligible u v W r Z C a :=
      ⟨hv,⟨hc,hak.trans hk,has.trans hs⟩,hax.trans hx,hi,had.trans hd,hh⟩
    constructor
    · intro hp
      have hn := (hp.trans_eq hd).ne'
      have hle := (win (he (fun h0 => (hn h0).elim))).minT rfl
      simpa only [score,if_neg hn] using hle
    intro hz
    have h0 := hd.symm.trans hz
    by_cases ha : r.T ≤ a.T
    · have hle := (win (he (fun _ => ha))).minT rfl
      simpa only [score,if_pos h0,neg_le_neg_iff] using hle
    exact (le_of_not_ge ha).trans (ht h0)
  obtain ⟨_,⟨_,hk,hs⟩,hx,_,hd,ht⟩ := hw
  intro a hv hak has hax hi C hc had he
  have ha : Eligible u v W r Z C a :=
    ⟨hv,⟨hc,hak.trans hk,has.trans hs⟩,hax.trans hx,hi,had.trans hd,
      fun hz => (ht hz).trans_eq he.symm⟩
  exact (win ha).minA rfl (by simp only [score,he])

theorem choose (h : Selected u v W r) (g : Geom u v)
    (hc : IsClosed Z) (hi : trace r ⊆ Z) (hf : Witnesses u v W r Z) :
    ∃ B w, Best u v B w Z ∧ Selected u v B w ∧ w.s = r.s ∧ w.x = r.x ∧
      defect u v B w = defect u v W r := by
  have hr : Eligible u v W r Z W r :=
    ⟨h.toValid,⟨h.parity,rfl,rfl⟩,rfl,hi,rfl,fun _ => le_rfl⟩
  obtain ⟨a,ha,hwin⟩ := compact_winner (compact_options u v W r hc)
    ⟨_,hr.mem_of_selected h h⟩
  obtain ⟨B,w,hw,rfl⟩ := of_options ha
  have hb := hw.best h hf (fun hw' => hwin _ (hw'.mem h g hf))
  obtain ⟨b,hb',hs,hbs,hbx,hbd⟩ := hb.select g
  obtain ⟨_,⟨_,_,hw'⟩,hx,_,hd,_⟩ := hw
  exact ⟨B,b,hb',hs,hbs.trans hw',hbx.trans hx,hbd.trans hd⟩

end Second

/-- The geometric hypotheses are used upstream to obtain the witness rule.
The compact choice itself only uses this rule and the stated closedness. -/
theorem choose_second (h : Selected u v W r) (g : Geom u v) (_hs : EdgeStrict u v)
    {Z : Set Plane} (hc : IsClosed Z) (hi : trace r ⊆ Z)
    (_hz : defect u v W r = 0 → Z ⊆ zone u v r.s r.x)
    (hf : ∀ {B : Finset L} {w : Trial L}, w.Valid u → B.card % 2 = 0 →
      w.k = r.k → w.s = r.s → w.x = r.x → defect u v B w = defect u v W r →
      defect u v W r = 0 → 0 < w.T → trace w ⊆ Z → Bad u v B w) :
    ∃ B w, Best u v B w Z ∧ Selected u v B w ∧ w.s = r.s ∧ w.x = r.x ∧
      defect u v B w = defect u v W r :=
  Second.choose h g hc hi hf

end GP.Even
