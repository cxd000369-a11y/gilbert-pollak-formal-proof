import GPEven.Move
import GP.Interior

/-!
# Interior of the trial body, including a single rod, GP-199 §4.8

With a single rod a supporting line meeting its open part contains both
leaves. All supports occur with positive weight in at least one of the two
leaves. A connected drawing on that line must cross every intermediate
transverse level, contradicting avoidance.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Hull MST

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}
  {u : Ultra L} {r : Trial L} {p : Plane} {f g : Form}

theorem support_line_hits (he : TightSet u s x E) (hc : Linked s E)
    (hfg : ∀ y z, f y = f z → g y = g z → y = z) (hf : ∀ i ∈ s, f (x i) = f p)
    (hl : ∃ i ∈ s, g (x i) ≤ g p) (hr : ∃ i ∈ s, g p ≤ g (x i)) :
    OnGraph u s x p := by
  by_contra hn
  have hne (i : L) (hi : i ∈ s) : g (x i) ≠ g p := by
    intro h
    exact hn ⟨Pin.vertex i,Pin.vertex_valid hi,(Pin.vertex_pt _ _).trans (hfg _ _ (hf _ hi) h)⟩
  have step (i : L) (hi : i ∈ s) (j : L) (hj : j ∈ s) (ht : dist (x i) (x j) = u.d i j)
      (hl : g (x i) < g p) : g (x j) < g p := by
    by_contra! h
    obtain ⟨t,ht',hp⟩ := on_line hfg ((hf _ hj).trans (hf _ hi).symm)
      (hf _ hi).symm hl (lt_of_le_of_ne h (hne _ hj).symm)
    exact hn ⟨⟨i,j,t⟩,⟨hi,hj,ht,ht'.1.le,ht'.2.le⟩,hp⟩
  obtain ⟨a,ha,ha'⟩ := hl
  obtain ⟨b,hb,hb'⟩ := hr
  apply not_lt_of_ge hb'
  refine (hc (fun j => g (x j) < g p) ?_ a ha b hb).mp (lt_of_le_of_ne ha' (hne _ ha))
  intro e hmem
  obtain ⟨hi,hj⟩ := he.1 _ hmem
  have ht := (he.2.2 _ hi _ hj (he.2.1 _ hmem).1).mpr (.inl hmem)
  exact ⟨step _ hi _ hj ht,step _ hj _ hi (by rw [dist_comm,u.symm]; exact ht)⟩

theorem bracket_line {a b : Plane} {t : ℝ} (f : Form) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (f a ≤ f (AffineMap.lineMap a b t) ∨ f b ≤ f (AffineMap.lineMap a b t)) ∧
    (f (AffineMap.lineMap a b t) ≤ f a ∨ f (AffineMap.lineMap a b t) ≤ f b) := by
  rw [form_line]
  rcases le_total (f a) (f b) with hl|hl
  · exact ⟨.inl (by linarith only [mul_le_mul_of_nonneg_left hl ht.1]),
      .inr (by linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2)])⟩
  exact ⟨.inr (by linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2)]),
    .inl (by linarith only [mul_le_mul_of_nonneg_left hl ht.1])⟩

variable [Fintype L] [DecidableEq L]

private theorem pin_bracket (h : r.Valid u) (g : Form) (i : ℕ) (hi : i ∈ r.K) :
    (∃ a ∈ r.s, g (r.x a) ≤ g (r.z i)) ∧ (∃ b ∈ r.s, g (r.z i) ≤ g (r.x b)) := by
  obtain ⟨ha,hb,_,ht⟩ := h.pin _ hi
  rw [h.placed _ hi,Pin.pt]
  obtain ⟨hl,hr⟩ := bracket_line (a := r.x (r.P i).a) (b := r.x (r.P i).b) g ht
  exact ⟨hl.elim (fun h => ⟨_,ha,h⟩) (fun h => ⟨_,hb,h⟩),
    hr.elim (fun h => ⟨_,ha,h⟩) (fun h => ⟨_,hb,h⟩)⟩

private theorem pin_wall (h : r.Valid u) (hn : r.Trim) (hf : ∀ a ∈ r.s, f (r.x a) ≤ f p)
    (hz : ∀ i ∈ r.K, f (r.z i) = f p) : ∀ a ∈ r.s, f (r.x a) = f p := by
  intro a ha
  obtain ⟨i,hi,hie⟩ := hn.used _ ha
  have he := hz i hi
  rw [h.placed _ hi] at he
  rcases hn.norm _ hi with ⟨b,hb⟩|ho
  · rw [hb] at hie he
    have hba : b = a := hie.elim id id
    simpa [hba] using he
  obtain ⟨ha',hb',_⟩ := h.pin _ hi
  rw [Pin.pt,form_line] at he
  have hs := both_eq_max (hf _ ha') (hf _ hb') ho.2 he
  rcases hie with h'|h'
  · rw [← h']; exact hs.1
  rw [← h']; exact hs.2

theorem MildFull.body_inside (hm : MildFull r) (h : r.Valid u) (hn : r.Trim)
    (ht : GTree r.V r.E) (he : TightSet u r.s r.x E) (hc : Linked r.s E)
    (hoff : ∀ z ∈ r.body, ¬OnGraph u r.s r.x z)
    (hs : ∀ i ∈ r.I, ∀ l : Form, l ≠ 0 → ∃ j ∈ neighbors r.E i, l (r.z i) < l (r.z j)) :
    ∀ z ∈ r.body, InsideAll r.s r.x z := by
  by_cases hk : 3 ≤ r.k
  · exact Trial.body_inside h (hm.full hk) ht hs
  have hk' : r.K.card = 2 := by
    change r.k = 2
    have := hm.two_le
    omega
  have hI : r.I = ∅ := card_eq_zero.mp (by have := hm.count; omega)
  have hsub (i : ℕ) (hi : i ∈ r.V) : i ∈ r.K := by
    by_contra! h'
    have h'' : i ∈ r.I := mem_sdiff.mpr ⟨hi,h'⟩
    simp [hI] at h''
  intro z hz f hf
  by_contra! hf'
  have heq := hoff z hz
  rcases hz with ⟨i,hi,rfl⟩|⟨i,j,hij,t,ht',rfl⟩
  · simp [hI] at hi
  obtain ⟨hi,hj⟩ := hij.ends ht.ends
  have hki := hsub i hi
  have hkj := hsub j hj
  have hne : i ≠ j := by rintro rfl; exact ht.not_mem_neighbors i (mem_neighbors.mpr hij)
  have K : ({i,j} : Finset ℕ) = r.K := eq_of_subset_of_card_le
    (insert_subset hki (singleton_subset_iff.mpr hkj)) (by simp [hk',hne])
  let p := AffineMap.lineMap (r.z i) (r.z j) t
  have upper (k : ℕ) (h' : k ∈ r.K) : f (r.z k) ≤ f p := by
    obtain ⟨a,ha,ha'⟩ := (pin_bracket h f k h').2
    exact ha'.trans (hf' _ ha)
  have heqs := both_eq_max (upper i hki) (upper j hkj) ht' (form_line f _ _ _).symm
  have hall : ∀ k ∈ r.K, f (r.z k) = f p := by
    intro k hk''
    rw [← K,mem_insert,mem_singleton] at hk''
    rcases hk'' with rfl|rfl
    · exact heqs.1
    exact heqs.2
  have wall := pin_wall h hn hf' hall
  obtain ⟨g,hg⟩ := transverse hf
  obtain ⟨hl,hr⟩ := bracket_line (a := r.z i) (b := r.z j) g ⟨ht'.1.le,ht'.2.le⟩
  have lo (k : ℕ) (hk : k ∈ r.K) (hp : g (r.z k) ≤ g p) : ∃ a ∈ r.s, g (r.x a) ≤ g p := by
    obtain ⟨a,ha,ha'⟩ := (pin_bracket h g k hk).1
    exact ⟨_,ha,ha'.trans hp⟩
  have up (k : ℕ) (hk : k ∈ r.K) (hp : g p ≤ g (r.z k)) : ∃ a ∈ r.s, g p ≤ g (r.x a) := by
    obtain ⟨a,ha,ha'⟩ := (pin_bracket h g k hk).2
    exact ⟨_,ha,hp.trans ha'⟩
  exact heq (support_line_hits he hc hg wall (hl.elim (lo i hki) (lo j hkj))
    (hr.elim (up i hki) (up j hkj)))

end GP.Even
