import GPEven.Sample

/-! §4.1. Choose a least pair of integers first. Maximize over a compact
set only if there is a *positive* example. A boundary witness never has
to be preserved by the operation of taking a maximum. -/

noncomputable section
namespace GP.Even
open GP135 Finset
variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {r : Trial L} {W : Finset L} {k m : ℕ}

def numbers (u v : Ultra L) (k m : ℕ) : Set ℝ :=
  ⋃ W : Finset L, ⋃ d : Scheme L (2*k), (fun y => defect u v W (d.make y)) ''
    (Scheme.box L (bound v + u.topLevel) ∩ {y | (d.make y).Valid u} ∩
     {y | (d.make y).k = k ∧ (d.make y).s.card ≤ m ∧ W.card % 2 = 0})

theorem compact_numbers (u v : Ultra L) (k m : ℕ) : IsCompact (numbers u v k m) := by
  refine isCompact_iUnion fun W => isCompact_iUnion fun d => IsCompact.image ?_
    (cont_defect u v W d)
  exact ((Scheme.compact_box L _).inter_right (d.closedValid u)).inter_right
    (isClosed_const (p := d.marks.val.card = k ∧ d.supports.card ≤ m ∧ W.card % 2 = 0))

theorem of_numbers {a : ℝ} (ha : a ∈ numbers u v k m) :
    ∃ (r : Trial L) (W : Finset L), r.Valid u ∧ r.k = k ∧ r.s.card ≤ m ∧
      W.card % 2 = 0 ∧ defect u v W r = a := by
  obtain ⟨W,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨d,ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨y,⟨⟨_,hy⟩,hk,hm,hW⟩,rfl⟩ := ha
  exact ⟨d.make y,W,hy,hk,hm,hW,rfl⟩

theorem represent_numbers (h : r.Valid u) (hk : r.k = k) (hm : r.s.card ≤ m)
    (hw : W.card % 2 = 0) (hd : 0 ≤ defect u v W r) :
    ∃ a ∈ numbers u v k m, defect u v W r ≤ a := by
  obtain ⟨V,E,hV,t,ht,_,hir⟩ := reduce_rods h.marked h.sub h.ends h.link r.z
  let b : Trial L := {r with V := V, E := E}
  have hb : b.Valid u := h.regraph hV t.rodEnds t.connected.linked
  have hbl : b.V.card ≤ 2*k := by rw [← hk]; exact hir.bound t h.marked hV
  obtain ⟨w,hwv,hvn,hwk,hT,hR,_,hs,_,_⟩ := numbered hb v W
  have hle : defect u v W r ≤ defect u v W w := by
    rw [defect,defect,hT,hR]
    exact sub_le_sub_left ht _
  have hn : w.V ⊆ range (2*k) := by rw [hvn]; exact range_mono hbl
  obtain ⟨c,hc⟩ := hwv.marked
  refine ⟨defect u v W w, ?_, hle⟩
  apply Set.mem_iUnion.mpr
  refine ⟨W, Set.mem_iUnion.mpr ⟨hwv.scheme hn,w.shifted c,
    ⟨⟨shifted_box hwv (hd.trans hle) (hwv.sub hc),hwv.record_valid hn c⟩,
      hwk.trans hk,?_,hw⟩,record_defect hwv hn c v W⟩⟩
  change w.usedEnds.card ≤ m
  exact (card_le_card hwv.used_sub).trans (by rw [hs]; exact hm)

def failed (u v : Ultra L) (k m : ℕ) (W : Finset L) (r : Trial L) : Prop :=
  r.Valid u ∧ W.card % 2 = 0 ∧ Bad u v W r ∧ r.k = k ∧ r.s.card = m

theorem max_defect (h : failed u v k m W r)
    (leastM : ∀ w : Trial L, w.Valid u → w.k = k → ∀ B : Finset L, B.card % 2 = 0 →
      Bad u v B w → m ≤ w.s.card) :
    ∃ (A : Finset L) (a : Trial L), failed u v k m A a ∧
      ∀ w : Trial L, w.Valid u → w.k = k → w.s.card = m → ∀ B : Finset L, B.card % 2 = 0 →
        defect u v B w ≤ defect u v A a := by
  by_cases hp : ∃ y ∈ numbers u v k m, 0 < y
  · obtain ⟨y,hy,hy0⟩ := hp
    obtain ⟨a,ha,hmax⟩ := (compact_numbers u v k m).exists_isMaxOn ⟨y,hy⟩
      continuous_id.continuousOn
    have hpos : 0 < a := hy0.trans_le (hmax hy)
    obtain ⟨b,B,hb,hk,hm,hw,hd⟩ := of_numbers ha
    have hbad : Bad u v B b := Or.inl (hd.symm ▸ hpos)
    refine ⟨B,b,⟨hb,hw,hbad,hk,le_antisymm hm (leastM b hb hk B hw hbad)⟩,?_⟩
    intro w hvalid hkw hmw C hC
    rw [hd]
    by_cases hh : 0 ≤ defect u v C w
    · obtain ⟨z,hz,hle⟩ := represent_numbers hvalid hkw hmw.le hC hh
      exact hle.trans (hmax hz)
    exact (le_of_not_ge hh).trans hpos.le
  refine ⟨W,r,h,?_⟩
  intro w hw hk hm B hB
  refine le_trans ?_ h.2.2.1.nonneg
  by_contra! hh
  obtain ⟨z,hz,hle⟩ := represent_numbers hw hk hm.le hB hh.le
  exact hp ⟨z,hz,hh.trans_le hle⟩

theorem exists_top (hr : r.Valid u) (hw : W.card % 2 = 0) (hd : Bad u v W r) :
    ∃ (B : Finset L) (w : Trial L), Top u v B w := by
  classical
  have hk : ∃ k, ∃ m A a, failed u v k m A a := ⟨_,_,W,r,hr,hw,hd,rfl,rfl⟩
  let k := Nat.find hk
  have hm : ∃ m, ∃ A a, failed u v k m A a := Nat.find_spec hk
  let m := Nat.find hm
  have leastM : ∀ w : Trial L, w.Valid u → w.k = k → ∀ B : Finset L, B.card % 2 = 0 →
      Bad u v B w → m ≤ w.s.card :=
    fun w h hkw B hB hh => Nat.find_min' hm ⟨B,w,h,hB,hh,hkw,rfl⟩
  obtain ⟨_,_,ht⟩ := Nat.find_spec hm
  obtain ⟨A,a,ha,hmax⟩ := max_defect ht leastM
  have he : ∃ n, ∃ B w, failed u v k m B w ∧ defect u v B w = defect u v A a ∧
      (tied u w.s w.x).card = n := ⟨_,A,a,ha,rfl,rfl⟩
  obtain ⟨B,b,⟨hb,hB,hbb,hkb,hmb⟩,heq,htie⟩ := Nat.find_spec he
  refine ⟨B,b,hb,hB,hbb,?_,?_,?_,?_⟩
  · intro w h C hC hbad
    rw [hkb]
    exact Nat.find_min' hk ⟨_,C,w,h,hC,hbad,rfl,rfl⟩
  · intro w h hkw
    rw [hmb]
    exact leastM w h (hkw.trans hkb)
  · intro w h hkw hmw C hC
    rw [heq]
    exact hmax w h (hkw.trans hkb) (hmw.trans hmb) C hC
  · intro w h hkw hmw C hC hdw hbad
    rw [htie]
    exact Nat.find_min' he ⟨C,w,⟨h,hC,hbad,hkw.trans hkb,hmw.trans hmb⟩,hdw.trans heq,rfl⟩

end GP.Even
