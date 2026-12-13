import GP.Rod
import GP.InteriorGraph

/-! §§3.5 and 5.1. The image of the tree with just the marked endpoints
removed. Only abstract adjacency is used. Intersections of geometric rods
cause no difficulty. -/

noncomputable section
namespace GP.Trial
open GP135 MST Finset

variable {L : Type} {r : Trial L} {i j : ℕ} {t : ℝ}

def body (r : Trial L) : Set Plane :=
  {w | (∃ i ∈ r.I, r.z i = w) ∨
    ∃ i j, Adj r.E i j ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap (r.z i) (r.z j) t = w}

theorem Full.inner_exists (hf : r.Full) : r.I.Nonempty := by
  have h := hf.count
  have h' := hf.many
  exact card_pos.mp (by omega)

theorem inner_in_body (r : Trial L) (i : ℕ) (hi : i ∈ r.I) : r.z i ∈ r.body :=
  .inl ⟨i,hi,rfl⟩

theorem open_in_body (ha : Adj r.E i j) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    AffineMap.lineMap (r.z i) (r.z j) t ∈ r.body :=
  .inr ⟨i,j,ha,t,ht,rfl⟩

private theorem line_cont (a b : Plane) : Continuous (fun t : ℝ => AffineMap.lineMap a b t) := by
  simp only [AffineMap.lineMap_apply_module']
  exact (continuous_id.smul continuous_const).add continuous_const

theorem Full.leaf_closure (hf : r.Full) (i : ℕ) (hi : i ∈ r.K) :
    r.z i ∈ closure r.body := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (neighbors r.E i).card from by rw [hf.leaf i hi]; decide)
  let g := fun t : ℝ => AffineMap.lineMap (r.z i) (r.z j) t
  have hsub : g '' Set.Ioo 0 1 ⊆ r.body := by
    rintro _ ⟨t,ht,rfl⟩
    exact open_in_body (mem_neighbors.mp hj) ht
  apply closure_mono hsub
  apply image_closure_subset_closure_image (show Continuous g from line_cont _ _)
  rw [closure_Ioo zero_ne_one]
  exact ⟨0,⟨le_rfl,zero_le_one⟩,AffineMap.lineMap_apply_zero ..⟩

variable [Fintype L] [DecidableEq L] {u : Ultra L}

/-- In a tree with three or more leaves, a rod has an unmarked endpoint. -/
theorem Full.inner_end (hf : r.Full) (hr : r.Valid u) (ha : Adj r.E i j) :
    i ∈ r.I ∨ j ∈ r.I := by
  have hend := ha.ends hr.ends.subset
  by_cases hi : i ∈ r.K
  · by_cases hj : j ∈ r.K
    · obtain ⟨k,hk⟩ := hf.inner_exists
      obtain ⟨hkv,hkn⟩ := mem_sdiff.mp hk
      let c (a : ℕ) := a = i ∨ a = j
      have step (a b : ℕ) (hab : Adj r.E a b) : c a → c b := by
        rintro (rfl|rfl)
        · obtain ⟨v,hv⟩ := card_eq_one.mp (hf.leaf _ hi)
          have h1 := mem_neighbors.mpr ha
          have h2 := mem_neighbors.mpr hab
          rw [hv,mem_singleton] at h1 h2
          exact .inr (h2.trans h1.symm)
        · obtain ⟨v,hv⟩ := card_eq_one.mp (hf.leaf _ hj)
          have h1 := mem_neighbors.mpr ha.symm
          have h2 := mem_neighbors.mpr hab
          rw [hv,mem_singleton] at h1 h2
          exact .inl (h2.trans h1.symm)
      have hck := (hr.link c (fun e he => ⟨step _ _ (.inl he),step _ _ (.inr he)⟩)
        i hend.1 k hkv).mp (.inl rfl)
      rcases hck with rfl|rfl <;> contradiction
    · exact .inr (mem_sdiff.mpr ⟨hend.2,hj⟩)
  · exact .inl (mem_sdiff.mpr ⟨hend.1,hi⟩)

omit [Fintype L] [DecidableEq L] in
theorem body_avoid (hi : ∀ i ∈ r.I, ¬ OnGraph u r.s r.x (r.z i))
    (ho : ∀ e ∈ r.E, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ¬ OnGraph u r.s r.x (AffineMap.lineMap (r.z e.1) (r.z e.2) t)) :
    ∀ z ∈ r.body, ¬ OnGraph u r.s r.x z := by
  rintro z (⟨i,hm,rfl⟩ | ⟨i,j,h,t,ht,rfl⟩)
  · exact hi i hm
  rcases h with h|h
  · exact ho _ h t ht
  · have hy := ho _ h (1-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    rw [AffineMap.lineMap_apply_one_sub] at hy
    exact hy

/-- An open cover separating the image would color each open rod
monochromatically. At an internal vertex the incident colors agree,
whereas at a leaf the single rod supplies its color. -/
theorem body_connected (hr : r.Valid u) (hf : r.Full) : IsConnected r.body := by
  obtain ⟨i₀,h₀⟩ := hf.inner_exists
  refine ⟨⟨_,inner_in_body r i₀ h₀⟩,?_⟩
  intro U V hu hv hh hU hV
  by_contra hd
  have propagate {S : Set Plane} (hp : IsPreconnected S) (hs : S ⊆ r.body)
      {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∈ U) : y ∈ U := by
    rcases hh (hs hy) with hy'|hy'
    · exact hy'
    obtain ⟨w,hw,hwu,hwv⟩ := hp U V hu hv (hs.trans hh) ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact (hd ⟨w,hs hw,hwu,hwv⟩).elim
  have half (i j : ℕ) (hi : i ∈ r.I) (ha : Adj r.E i j) (t : ℝ)
      (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      r.z i ∈ U ↔ AffineMap.lineMap (r.z i) (r.z j) t ∈ U := by
    let g := fun s : ℝ => AffineMap.lineMap (r.z i) (r.z j) s
    have hs : g '' Set.Ico 0 1 ⊆ r.body := by
      rintro _ ⟨s,hs,rfl⟩
      rcases hs.1.eq_or_lt with h|h
      · subst s
        simpa only [g,AffineMap.lineMap_apply_zero] using inner_in_body r i hi
      · exact open_in_body ha ⟨h,hs.2⟩
    have h0 : r.z i ∈ g '' Set.Ico 0 1 :=
      ⟨0,⟨le_rfl,zero_lt_one⟩,AffineMap.lineMap_apply_zero ..⟩
    have ht' : g t ∈ g '' Set.Ico 0 1 := ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩
    have hp : IsPreconnected (g '' Set.Ico 0 1) := isPreconnected_Ico.image g (line_cont _ _).continuousOn
    exact ⟨propagate hp hs h0 ht',propagate hp hs ht' h0⟩
  let c (i : ℕ) := (i ∈ r.I ∧ r.z i ∈ U) ∨ ∃ j, Adj r.E i j ∧
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap (r.z i) (r.z j) t ∈ U
  have inner (i : ℕ) (hi : i ∈ r.I) (hc : c i) : r.z i ∈ U := by
    rcases hc with h|⟨j,ha,t,ht,hu'⟩
    · exact h.2
    · exact (half i j hi ha t ht).mpr hu'
  have rod (i j : ℕ) (ha : Adj r.E i j) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
      (hc : c i) : AffineMap.lineMap (r.z i) (r.z j) t ∈ U := by
    by_cases hi : i ∈ r.K
    · obtain ⟨a,he⟩ := card_eq_one.mp (hf.leaf i hi)
      rcases hc with h|⟨k,hk,s,hs,hs'⟩
      · exact ((mem_sdiff.mp h.1).2 hi).elim
      have h₁ := mem_neighbors.mpr ha
      have h₂ := mem_neighbors.mpr hk
      rw [he,mem_singleton] at h₁ h₂
      have hkj := h₂.trans h₁.symm
      rw [hkj] at hs'
      let g := fun s : ℝ => AffineMap.lineMap (r.z i) (r.z j) s
      have hsub : g '' Set.Ioo 0 1 ⊆ r.body := by
        rintro _ ⟨v,hv',rfl⟩
        exact open_in_body ha hv'
      exact propagate (isPreconnected_Ioo.image g (line_cont _ _).continuousOn) hsub
        ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩ hs'
    · have hi' : i ∈ r.I := mem_sdiff.mpr ⟨(ha.ends hr.ends.subset).1,hi⟩
      exact (half i j hi' ha t ht).mp (inner i hi' hc)
  have step (i j : ℕ) (ha : Adj r.E i j) (hc : c i) : c j := by
    let t := (1:ℝ)/2
    have ht : t ∈ Set.Ioo (0:ℝ) 1 := by norm_num [t]
    right
    refine ⟨i,ha.symm,1-t,⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,?_⟩
    rw [AffineMap.lineMap_apply_one_sub]
    exact rod i j ha _ ht hc
  have hsome : ∃ i ∈ r.V, c i := by
    obtain ⟨w,hw,hw'⟩ := hU
    rcases hw with ⟨i,hi,rfl⟩|⟨i,j,ha,t,ht,rfl⟩
    · exact ⟨i,(mem_sdiff.mp hi).1,.inl ⟨hi,hw'⟩⟩
    · exact ⟨i,(ha.ends hr.ends.subset).1,.inr ⟨j,ha,t,ht,hw'⟩⟩
  obtain ⟨k,hk,hck⟩ := hsome
  have hall (i : ℕ) (hi : i ∈ r.V) : c i :=
    (hr.link c (fun _ he => ⟨step _ _ (.inl he),step _ _ (.inr he)⟩) k hk i hi).mp hck
  obtain ⟨w,hw,hw'⟩ := hV
  apply hd
  refine ⟨w,hw,?_,hw'⟩
  rcases hw with ⟨i,hi,rfl⟩|⟨i,j,ha,t,ht,rfl⟩
  · exact inner i hi (hall _ (mem_sdiff.mp hi).1)
  · exact rod i j ha t ht (hall _ (ha.ends hr.ends.subset).1)

end GP.Trial
