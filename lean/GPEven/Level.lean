import GPEven.Junction
import GPEven.EdgeStrictDef

/-! The zero-defect comparison, before or after the final theorem.
All smaller partitions and ties at the fixed support are tested. -/
noncomputable section
namespace GP.Even
open GP135 Finset MST Cut

variable {L : Type} [Fintype L] [DecidableEq L]
  {u v : Ultra L} {W B : Finset L} {r w : Trial L} {P Q : Pin L} {i j : ℕ}

structure AtBound (u v : Ultra L) (W : Finset L) (r : Trial L) : Prop extends r.Valid u where
  parity : W.card % 2 = 0
  eq : R u v W r = r.T
  cap : ∀ w : Trial L, w.Valid u → w.k ≤ r.k → w.s = r.s → w.x = r.x →
    R u v W w ≤ w.T

theorem Top.atBound (h : Top u v W r) (hz : defect u v W r = 0) (hw : w.Valid u)
    (hk : w.k = r.k) (hs : w.s = r.s) (_hx : w.x = r.x)
    (hb : B.card % 2 = 0) (hd : defect u v B w = defect u v W r) : AtBound u v B w := by
  refine ⟨hw,hb,sub_eq_zero.mp (hd.trans hz),?_⟩
  intro a ha hk' hs' _
  rcases (hk'.trans_eq hk).lt_or_eq with hlt|he
  · by_contra! hgt
    exact not_le.mpr hlt (h.least a ha B hb (Or.inl (sub_pos.mpr hgt)))
  exact sub_nonpos.mp ((h.maxD a ha he (by rw [hs',hs]) B hb).trans_eq hz)

theorem AtBound.short (h : AtBound u v W r) : Short r.K r.z r.T := by
  intro V E y hk he hl hy
  let w : Trial L := {r with V := V,E := E,z := y}
  have hw : w.Valid u := ⟨he,hl,hk,h.marked,h.groups,h.disj,h.cover,h.spaced,h.pin,
    fun i hi => (hy _ hi).trans (h.placed _ hi)⟩
  exact h.eq.symm.trans_le (h.cap w hw le_rfl rfl rfl)

theorem AtBound.tree (h : AtBound u v W r) :
    ∃ w, AtBound u v W w ∧ GTree w.V w.E ∧ w.s = r.s ∧ w.x = r.x ∧ trace w = trace r ∧ w.T = r.T := by
  obtain ⟨F,t,hf⟩ := extract (h.marked.mono h.sub) h.ends.subset h.link.connected
  have hm := h.short _ _ r.z h.sub t.rodEnds t.connected.linked (fun _ _ => rfl)
  have hl := le_antisymm (t.total_le hf r.z) hm
  exact ⟨{r with E := F},⟨h.toValid.regraph h.sub t.rodEnds t.connected.linked,h.parity,
    h.eq.trans hl.symm,h.cap⟩,t,rfl,rfl,plot_of_tree h.ends t hf hm,hl⟩

/-- Both sides of a positive rod of an optimal graph have marks, even
without a degree condition or injectivity of the marked locations. -/
theorem AtBound.has_far (h : AtBound u v W r) (t : Spanning r.V r.E)
    (ha : Adj r.E i j) (hp : r.z i ≠ r.z j) : (far r j i).Nonempty := by
  by_contra hn
  have hs : r.K ⊆ side r.V r.E i j := by
    intro k hk
    exact (mem_side_opp t ha (h.sub hk)).mpr fun hv => hn ⟨k,mem_inter.mpr ⟨hk,hv⟩⟩
  have he := h.short _ _ (Function.update r.z i (r.z j))
    (hs.trans (subset_insert _ _)) (limb_ends t ha) (limb_link t ha)
      (fun _ hk => Function.update_of_ne (ne_of_mem_of_not_mem (hs hk) (side_excl t ha)) _ _)
  rw [limb_total_update t ha,dist_self,zero_add] at he
  have hb : total (limb r.V r.E i j) r.z ≤ r.T :=
    sum_le_sum_of_subset_of_nonneg (limb_subset r.V r.E i j) (fun _ _ _ => dist_nonneg)
  rw [limb_total t ha] at hb
  linarith only [hb,he,dist_pos.mpr hp]

theorem AtBound.part_le (h : AtBound u v W r) (t : Spanning r.V r.E)
    (ha : Adj r.E i j) (hp : r.z i ≠ r.z j) (hv : P.Valid u r.s r.x) :
    R u v W (part r i j P) ≤ (part r i j P).T := by
  have hk : (far r i j).card + 1 ≤ r.k := by
    have hs := marks_card t ha h.sub
    have hn := card_pos.mpr (h.has_far t ha hp)
    unfold Trial.k far at *
    omega
  apply h.cap _ _ ((part_k t ha P).trans_le hk) rfl rfl
  exact h.toValid.piece (limb_ends t ha) (limb_link t ha) (marks_sub _ _ _ _ _)
    (inter_subset_right.trans (subset_insert _ _)) (mem_insert_self _ _) (not_far t ha) hk hv

theorem AtBound.part_equation (h : AtBound u v W r) (g : Geom u v)
    (t : Spanning r.V r.E) (ha : Adj r.E i j) (hp : r.z i ≠ r.z j)
    (hv : P.Valid u r.s r.x) (hx : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) :
    due u v W r P (far r i j) = dist (P.pt r.x) (r.z j) +
      total ((limb r.V r.E i j).erase (rod r.E i j)) r.z := by
  rw [← part_R g h.parity t ha hv,← part_T t ha P]
  linarith only [required_parts h.toValid g h.parity t ha hv,h.eq,
    total_parts t ha hx,h.part_le t ha hp hv,h.part_le t ha.symm hp.symm hv]

theorem AtBound.cut_secant (h : AtBound u v W r) (g : Geom u v)
    (t : Spanning r.V r.E) (ha : Adj r.E i j) (hp : r.z i ≠ r.z j)
    (hv : P.Valid u r.s r.x) (hw : Q.Valid u r.s r.x)
    (hx : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) (hy : Q.pt r.x ∈ segment ℝ (r.z i) (r.z j)) :
    |edgeF u v W P ((far r i j).biUnion r.B) - edgeF u v W Q ((far r i j).biUnion r.B)| =
      dist (P.pt r.x) (Q.pt r.x) := by
  have hp' := h.part_equation g t ha hp hv hx
  have hq' := h.part_equation g t ha hp hw hy
  unfold due at hp' hq'
  rw [segment_symm] at hx hy
  rw [Geometric.along hx hy,abs_sub_comm (dist _ _) (dist _ _)]
  exact congrArg abs (by linarith only [hp',hq'])

theorem AtBound.inter_subsingleton (h : AtBound u v W r) (g : Geom u v)
    (hs : EdgeStrict u v) (t : Spanning r.V r.E) (ha : Adj r.E i j)
    {a b : L} (hm : a ∈ r.s) (hn : b ∈ r.s) (he : dist (r.x a) (r.x b) = u.d a b) :
    (segment ℝ (r.z i) (r.z j) ∩ segment ℝ (r.x a) (r.x b)).Subsingleton := by
  rintro p ⟨hp,hpa⟩ q ⟨hq,hqa⟩
  by_cases hz : r.z i = r.z j
  · rw [hz,segment_same,Set.mem_singleton_iff] at hp hq
    exact hp.trans hq.symm
  rw [segment_eq_image_lineMap] at hpa hqa
  obtain ⟨s,h₁,rfl⟩ := hpa
  obtain ⟨t',h₂,rfl⟩ := hqa
  have hv : (⟨a,b,s⟩ : Pin L).Valid u r.s r.x := ⟨hm,hn,he,h₁⟩
  have hw : (⟨a,b,t'⟩ : Pin L).Valid u r.s r.x := ⟨hm,hn,he,h₂⟩
  by_contra heq
  have hh := hs.carrier h.parity h.spaced hv hw hm hn he
    (by rw [segment_eq_image_lineMap]; exact ⟨s,h₁,rfl⟩)
    (by rw [segment_eq_image_lineMap]; exact ⟨t',h₂,rfl⟩) heq ((far r i j).biUnion r.B)
  exact hh.ne (h.cut_secant g t ha hz hv hw hp hq)

theorem AtBound.rod_finite (h : AtBound u v W r) (g : Geom u v) (hs : EdgeStrict u v)
    (t : Spanning r.V r.E) (ha : Adj r.E i j) :
    (segment ℝ (r.z i) (r.z j) ∩ {p | OnGraph u r.s r.x p}).Finite := by
  let D := {e : L × L // e.1 ∈ r.s ∧ e.2 ∈ r.s ∧ dist (r.x e.1) (r.x e.2) = u.d e.1 e.2}
  have hf (d : D) : (segment ℝ (r.z i) (r.z j) ∩
      segment ℝ (r.x d.val.1) (r.x d.val.2)).Finite :=
    (h.inter_subsingleton g hs t ha d.property.1 d.property.2.1 d.property.2.2).finite
  apply (Set.finite_iUnion hf).subset
  rintro p ⟨hp,P,hv,rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨(P.a,P.b),hv.1,hv.2.1,hv.2.2.1⟩,hp,by
    rw [segment_eq_image_lineMap]; exact ⟨P.t,hv.2.2.2,rfl⟩⟩

theorem AtBound.finite (h : AtBound u v W r) (g : Geom u v) (hs : EdgeStrict u v) :
    (trace r ∩ {p | OnGraph u r.s r.x p}).Finite := by
  obtain ⟨w,hw,t,hws,hwx,hN,_⟩ := h.tree
  rw [← hws,← hwx,← hN]
  have hi := w.V.finite_toSet.image w.z
  have he (e : ℕ × ℕ) (hh : e ∈ (↑w.E : Set (ℕ × ℕ))) :
      (segment ℝ (w.z e.1) (w.z e.2) ∩ {p | OnGraph u w.s w.x p}).Finite :=
    hw.rod_finite g hs t.spanning (Or.inl hh)
  apply (hi.union (w.E.finite_toSet.biUnion he)).subset
  rintro p ⟨hp,hg⟩
  rcases mem_trace.mp hp with h|⟨e,he,hp⟩
  · exact Or.inl h
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨e,he,hp,hg⟩)

end GP.Even
