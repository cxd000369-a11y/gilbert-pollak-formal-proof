import GP.Center

/-! Global comparison. The first three continuous choices are followed by
minimum node count to discard redundant vertices. -/
noncomputable section
namespace GP
open GP135

structure Wins (a b : Score) : Prop where
  maxD : b.1 ≤ a.1
  minT : b.1 = a.1 → a.2.1 ≤ b.2.1
  minA : b.1 = a.1 → b.2.1 = a.2.1 → a.2.2.1 ≤ b.2.2.1
  minV : b.1 = a.1 → b.2.1 = a.2.1 → b.2.2.1 = a.2.2.1 →
    a.2.2.2 ≤ b.2.2.2

theorem compact_winner {S : Set Score} (hc : IsCompact S) (hn : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, Wins a b := by
  have d : Continuous (fun a : Score => a.1) := continuous_fst
  have t : Continuous (fun a : Score => a.2.1) := continuous_snd.fst
  have a : Continuous (fun a : Score => a.2.2.1) := continuous_snd.snd.fst
  have v : Continuous (fun a : Score => a.2.2.2) := continuous_snd.snd.snd
  obtain ⟨p,hp,hd⟩ := hc.exists_isMaxOn hn d.continuousOn
  let U := S ∩ {b | b.1 = p.1}
  have cu : IsCompact U := hc.inter_right (isClosed_eq d continuous_const)
  obtain ⟨q,hq,ht⟩ := cu.exists_isMinOn ⟨p,hp,rfl⟩ t.continuousOn
  let V := U ∩ {b | b.2.1 = q.2.1}
  have cv : IsCompact V := cu.inter_right (isClosed_eq t continuous_const)
  obtain ⟨r,hr,ha⟩ := cv.exists_isMinOn ⟨q,hq,rfl⟩ a.continuousOn
  let W := V ∩ {b | b.2.2.1 = r.2.2.1}
  have cw : IsCompact W := cv.inter_right (isClosed_eq a continuous_const)
  obtain ⟨s,hs,hv⟩ := cw.exists_isMinOn ⟨r,hr,rfl⟩ v.continuousOn
  obtain ⟨⟨⟨hs',ed⟩,et⟩,ea⟩ := hs
  refine ⟨s,hs',?_⟩
  intro b hb
  refine ⟨(hd hb).trans_eq (Eq.symm ed),?_,?_,?_⟩
  · intro bd
    exact le_trans (le_of_eq et) (ht (show b ∈ U from ⟨hb,bd.trans ed⟩))
  · intro bd bt
    exact le_trans (le_of_eq ea) (ha (show b ∈ V from ⟨⟨hb,bd.trans ed⟩,bt.trans et⟩))
  · intro bd bt ba
    exact hv (show b ∈ W from ⟨⟨⟨hb,bd.trans ed⟩,bt.trans et⟩,ba.trans ea⟩)

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L} {f : Fees u}

theorem score_bound {k : ℕ} {a : Score} (h : a ∈ scores f k f.radius) :
    a.2.2.2 ≤ 2*k := by
  obtain ⟨d,hd⟩ := Set.mem_iUnion.mp h
  obtain ⟨y,_,rfl⟩ := hd
  exact (Finset.card_le_card (Finset.mem_powerset.mp d.nodes.property)).trans_eq
    (Finset.card_range _)

namespace Trial

theorem Valid.represent {r : Trial L} (h : r.Valid u) (hd : 0 < r.D f) :
    ∃ w : Trial L, w.score f ∈ scores f r.k f.radius ∧
      r.D f ≤ w.D f ∧ w.R f = r.R f ∧ w.A u = r.A u := by
  obtain ⟨w,hw,hk,hr,ha,ht,hv⟩ := h.reduce f
  have hD : r.D f ≤ w.D f := by
    rw [D,D,hr]
    exact sub_le_sub_left ht _
  have hm := hw.scores_of_small (hd.le.trans hD) (by rw [hk]; exact hv)
  rw [hk] at hm
  exact ⟨w,hm,hD,hr,ha⟩

/-- The unrestricted comparison, with no a priori limit on the number of
vertices. Compare the last tie-breaker on the uncompressed trial. -/
theorem compete {a : Score} {k : ℕ} (ha : a ∈ scores f k f.radius)
    (hp : 0 < a.1) (hmax : ∀ b ∈ scores f k f.radius, Wins a b)
    (r : Trial L) (h : r.Valid u) (hk : r.k = k) : Wins a (r.score f) := by
  by_cases hd : 0 < r.D f
  · by_cases hs : r.V.card ≤ 2*r.k
    · exact hmax _ (hk ▸ h.scores_of_small hd.le hs)
    obtain ⟨w,hm,hD,hR,hA⟩ := h.represent hd
    rw [hk] at hm
    have hw := hmax _ hm
    have hle : w.D f ≤ a.1 := hw.maxD
    have hT (he : r.D f = a.1) : w.T = r.T := by
      have eq : w.D f = r.D f := le_antisymm (hle.trans_eq he.symm) hD
      rw [D,D,hR] at eq
      linarith only [eq]

    have hv : a.2.2.2 < r.V.card := (score_bound ha).trans_lt
      (by rw [← hk]; exact lt_of_not_ge hs)
    refine ⟨hD.trans hle,?_,?_,fun _ _ _ => hv.le⟩
    · intro he
      exact (hw.minT (le_antisymm hle (he.symm.trans_le hD))).trans_eq (hT he)
    · intro he ht
      exact (hw.minA (le_antisymm hle (he.symm.trans_le hD)) ((hT he).trans ht)).trans_eq hA
  · have hh : (r.score f).1 < a.1 := lt_of_le_of_lt (le_of_not_gt hd) hp
    exact ⟨hh.le,fun e => (hh.ne e).elim,fun e => (hh.ne e).elim,
      fun e => (hh.ne e).elim⟩

/-- A positive deficit anywhere gives an optimizer over *all* valid trials. -/
theorem exists_best (r : Trial L) (hr : r.Valid u) (hd : 0 < r.D f) :
    ∃ z : Trial L, z.Best f := by
  classical
  let P (k : ℕ) := ∃ y : Trial L, y.Valid u ∧ 0 < y.D f ∧ y.k = k
  have hex : ∃ k, P k := ⟨r.k,r,hr,hd,rfl⟩
  obtain ⟨x,hx,hpos,hk⟩ := Nat.find_spec hex
  obtain ⟨w,hm,hD,_,_⟩ := hx.represent hpos
  obtain ⟨a,ha,hwin⟩ := compact_winner (compact_scores f x.k f.radius) ⟨_,hm⟩
  have hp : 0 < a.1 := (hpos.trans_le hD).trans_le (hwin _ hm).maxD
  obtain ⟨z,hz,hzk,rfl⟩ := of_mem_scores ha
  have hw (b : Trial L) (hb : b.Valid u) (hb' : b.k = z.k) :
      Wins (z.score f) (b.score f) := compete ha hp hwin b hb (hb'.trans hzk)
  refine ⟨z,hz,hp,?_,fun b hb h => (hw b hb h).maxD,fun b hb h => (hw b hb h).minT,
    fun b hb h => (hw b hb h).minA,fun b hb h => (hw b hb h).minV⟩
  intro y hy hy'
  rw [hzk,hk]
  exact Nat.find_min' hex ⟨y,hy,hy',rfl⟩

end Trial
end GP

