import GPEven.FirstChoice
import GPEven.Contraction
import GP.Cut
import GP.Fork
import GP.Trim
import GPEven.MoveFull

/-! Comparison and normalization of a witness, §§4.1–4.3. -/
noncomputable section
namespace GP.Even
open GP135 Finset Cut MST
variable {L : Type} {u v : Ultra L} {r w : Trial L} {s : Finset L} {x : L → Plane}

theorem KG_mono (u v : Ultra L) {s t : Finset L} (hs : s ⊆ t) (x : L → Plane) :
    KG u v s x ⊆ KG u v t x := by
  rintro p (⟨P,hp,he⟩|⟨a,b,c,hf,hc,hp⟩)
  · exact .inl ⟨P,⟨hs hp.1,hs hp.2.1,hp.2.2⟩,he⟩
  exact .inr ⟨a,b,c,⟨hf.toFace,hs hf.ma,hs hf.mb,hs hf.mc,hf.ab,hf.ac,hf.bc⟩,hc,hp⟩

variable [Fintype L] [DecidableEq L] {W B : Finset L}

structure Good (u v : Ultra L) (W : Finset L) (r : Trial L) : Prop where
  bound : R u v W r ≤ r.T
  eq : R u v W r = r.T → trace r ⊆ KG u v r.s r.x

theorem good_iff : Good u v W r ↔ ¬ Bad u v W r := by
  constructor
  · rintro h (hp|⟨he,hp⟩)
    · exact not_lt.mpr h.bound (sub_pos.mp hp)
    exact hp (h.eq (sub_eq_zero.mp he))
  exact fun h => ⟨le_of_not_gt (fun hp => h (.inl (sub_pos.mpr hp))),
    fun he => Classical.byContradiction fun hp => h (.inr ⟨sub_eq_zero.mpr he,hp⟩)⟩

theorem Top.smaller (h : Top u v W r) (hw : w.Valid u) (hk : w.k < r.k) :
    Good u v W w := good_iff.mpr (fun hb => not_le.mpr hk (h.least w hw W h.parity hb))

theorem Top.smaller_s (h : Top u v W r) (hw : w.Valid u) (hk : w.k = r.k)
    (hs : w.s.card < r.s.card) : Good u v W w :=
  good_iff.mpr (fun hb => not_le.mpr hs (h.leastM w hw hk W h.parity hb))

theorem Top.bound_of_zero (h : Top u v W r) (hz : defect u v W r = 0)
    (hw : w.Valid u) (hk : w.k ≤ r.k) (hm : w.s.card = r.s.card) :
    R u v W w ≤ w.T := by
  rcases lt_or_eq_of_le hk with hk|hk
  · exact (h.smaller hw hk).bound
  exact sub_nonpos.mp ((h.maxD w hw hk hm W h.parity).trans_eq hz)

theorem Top.copy (h : Top u v W r) (hw : w.Valid u) (hk : w.k = r.k)
    (hs : w.s = r.s) (hx : w.x = r.x) (hb : B.card % 2 = 0)
    (hd : defect u v B w = defect u v W r) (hbad : Bad u v B w) :
    Top u v B w := by
  refine ⟨hw,hb,hbad,?_,?_,?_,?_⟩
  · rw [hk]
    exact h.least
  · rw [hk,hs]
    exact h.leastM
  · rw [hk,hs,hd]
    exact h.maxD
  · rw [hk,hs,hx,hd]
    exact h.minE

theorem Bad.transfer (h : Bad u v W r)
    (hs : w.s ⊆ r.s) (hx : w.x = r.x) (ht : trace r ⊆ trace w)
    (hd : defect u v W r ≤ defect u v B w) : Bad u v B w := by
  rcases h with hp|⟨he,hn⟩
  · exact Or.inl (hp.trans_le hd)
  rcases hd.eq_or_lt with h'|h'
  · exact Or.inr ⟨h'.symm.trans he,fun hf => hn (ht.trans
      (hf.trans (hx.symm ▸ KG_mono u v hs r.x)))⟩
  exact Or.inl (he.symm.trans_lt h')

theorem Top.short (h : Top u v W r) : Short r.K r.z r.T := by
  intro V E y hk he hl hy
  let w : Trial L := {r with V := V, E := E, z := y}
  have hw : w.Valid u := ⟨he,hl,hk,h.marked,h.groups,h.disj,h.cover,h.spaced,h.pin,
    fun i hi => (hy _ hi).trans (h.placed _ hi)⟩
  have hd := h.maxD w hw rfl rfl W h.parity
  change R u v W r - total E y ≤ R u v W r - r.T at hd
  exact (sub_le_sub_iff_left _).mp hd

theorem Top.two_le (h : Top u v W r) : 2 ≤ r.k := by
  by_contra! hk
  have hk' : r.K.card = 1 := by
    have := card_pos.mpr h.marked
    unfold Trial.k at hk
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hk'
  have hmi := hi.symm ▸ mem_singleton_self i
  have hb := h.cover
  rw [hi,singleton_biUnion] at hb
  have hr : R u v W r = 0 := by
    rw [R,hi,sum_singleton,hb,edgeF_full _ _ h.parity (h.pin i hmi).2.2.2,add_neg_cancel]
  have hz : r.T = 0 := le_antisymm ((sub_nonneg.mp h.bad.nonneg).trans_eq hr)
    (total_nonneg _ _)
  have hh (j) (hj : j ∈ r.V) : r.z j = r.z i :=
    dist_eq_zero.mp (le_antisymm ((h.link.dist_le_total h.ends r.z hj (h.sub hmi)).trans_eq hz)
      dist_nonneg)
  have hm : r.z i ∈ KG u v r.s r.x := Or.inl ⟨r.P i,h.pin _ hmi,(h.placed _ hmi).symm⟩
  apply good_iff.mp _ h.bad
  refine ⟨by rw [hr,hz],fun _ => trace_sub.mpr ⟨fun j hj => by rwa [hh j hj],?_⟩⟩
  intro e he
  rw [hh _ (h.ends e he).1,hh _ (h.ends e he).2,segment_same]
  exact Set.singleton_subset_iff.mpr hm

theorem Top.clean (h : Top u v W r) (hz : Set.InjOn r.z r.K) :
    ∃ w, Top u v W w ∧ w.K = r.K ∧ w.B = r.B ∧ w.P = r.P ∧
      w.s = r.s ∧ w.x = r.x ∧ w.z = r.z ∧ w.T = r.T ∧ trace w = trace r ∧
      GTree w.V w.E ∧ Set.InjOn w.z w.V ∧ ∀ i ∈ w.I, 3 ≤ (neighbors w.E i).card := by
  obtain ⟨V,E,hv,t,ht,hp,htight⟩ := h.short.clean h.ends h.link h.sub h.marked
  let w : Trial L := {r with V := V,E := E}
  have hd : defect u v W w = defect u v W r := congrArg (R u v W r - ·) ht
  have hb := h.bad.transfer (w := w) (Subset.refl _) rfl hp.ge hd.ge
  have hm : Short w.K w.z (total E w.z) := by
    change Short r.K r.z (total E r.z)
    rw [ht]
    exact h.short
  exact ⟨w,h.copy (h.toValid.regraph hv t.rodEnds t.connected.linked) rfl rfl rfl h.parity hd hb,
    rfl,rfl,rfl,rfl,rfl,rfl,ht,hp,t,htight.inj t hm hv hz,
    htight.degree t hm hv h.marked hz⟩

theorem restrict_support (hr : r.Valid u) (hs : s ⊆ r.s) (hu : r.usedEnds ⊆ s) :
    ({r with s := s} : Trial L).Valid u :=
  ⟨hr.ends,hr.link,hr.sub,hr.marked,hr.groups,hr.disj,hr.cover,
    fun i hi j hj => hr.spaced i (hs hi) j (hs hj),
    fun i hi => ⟨hu (Trial.endsA hi),hu (Trial.endsB hi),(hr.pin i hi).2.2⟩,hr.placed⟩

theorem Top.used (h : Top u v W r) : r.usedEnds = r.s := by
  let w : Trial L := {r with s := r.usedEnds}
  have hw : w.Valid u := restrict_support h.toValid h.toValid.used_sub (Subset.refl _)
  have hb : Bad u v W w := h.bad.transfer h.toValid.used_sub rfl (Set.Subset.rfl) le_rfl
  exact eq_of_subset_of_card_le h.toValid.used_sub (h.leastM w hw rfl W h.parity hb)

def trimmed (r : Trial L) : Trial L := {r with P := fun i => (r.P i).normPin}

theorem trimmed_top (h : Top u v W r) : Top u v W (trimmed r) ∧
    (trimmed r).Trim ∧ (trimmed r).A u = r.A u ∧ defect u v W (trimmed r) = defect u v W r := by
  have hp (i) (hi : i ∈ r.K) := (h.pin i hi).normPin
  have hv : (trimmed r).Valid u := ⟨h.ends,h.link,h.sub,h.marked,h.groups,h.disj,h.cover,
    h.spaced,fun i hi => (hp i hi).1,fun i hi => (h.placed _ hi).trans (hp i hi).2.1.symm⟩
  have hd : defect u v W (trimmed r) = defect u v W r := by
    exact congrArg (fun d => bound v + d - r.T) (sum_congr rfl fun i hi =>
      edgeF_pin_unique v W h.spaced (hp i hi).1 (h.pin _ hi) (hp i hi).2.1 (r.B i))
  have ht := h.copy hv rfl rfl rfl h.parity hd (h.bad.transfer (Subset.refl _) rfl
    (Set.Subset.refl _) hd.ge)
  refine ⟨ht,⟨fun i hi => (hp i hi).2.2.1,?_⟩,sum_congr rfl (fun i hi => (hp i hi).2.2.2),hd⟩
  intro a ha
  rw [← ht.used] at ha
  rcases mem_union.mp ha with ha|ha
  · obtain ⟨i,hi,he⟩ := mem_image.mp ha
    exact ⟨_,hi,Or.inl he⟩
  obtain ⟨i,hi,he⟩ := mem_image.mp ha
  exact ⟨_,hi,Or.inr he⟩

end GP.Even
