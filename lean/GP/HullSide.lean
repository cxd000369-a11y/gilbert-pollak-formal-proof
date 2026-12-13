import GP.HullPlane

/-!
# Completing one missing boundary segment

If two consecutive support labels on a supporting line are not joined, the
new segment stays disjoint from the open edges and from the connected set C.
It therefore preserves the hypotheses of the first face bound. The bound on
this one-edge augmentation forces the original segment to be present.
-/
noncomputable section
namespace GP.Hull
open GP135 Finset

variable {L : Type} {s : Finset L} {x : L → Plane} {E : Finset (L × L)}
  {C : Set Plane} {f g : Form} {i j : L}

theorem form_line (f : Form) (a b : Plane) (t : ℝ) :
    f (AffineMap.lineMap a b t) = (1 - t) * f a + t * f b := by
  rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem on_line {a b z : Plane} (hi : ∀ y z, f y = f z → g y = g z → y = z)
    (hf : f b = f a) (hz : f z = f a) (ha : g a < g z) (hb : g z < g b) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap a b t = z := by
  have hp := sub_pos.mpr (ha.trans hb)
  let t := (g z - g a) / (g b - g a)
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr ha) hp,(div_lt_one hp).mpr (sub_lt_sub_right hb _)⟩
  refine ⟨t,ht,hi _ _ ?_ ?_⟩
  · rw [form_line,hf,hz]
    ring
  · rw [form_line]
    have hce : t * (g b - g a) = g z - g a := div_mul_cancel₀ _ hp.ne'
    linarith only [hce]

theorem both_eq_max {a b m t : ℝ} (ha : a ≤ m) (hb : b ≤ m) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (he : (1-t) * a + t * b = m) : a = m ∧ b = m := by
  have ht' := sub_pos.mpr ht.2
  constructor
  · refine ha.eq_or_lt.resolve_right (fun h => ?_)
    linarith only [he,mul_lt_mul_of_pos_left h ht',mul_le_mul_of_nonneg_left hb ht.1.le]
  · refine hb.eq_or_lt.resolve_right (fun h => ?_)
    linarith only [he,mul_le_mul_of_nonneg_left ha ht'.le,mul_lt_mul_of_pos_left h ht.1]

structure Side (s : Finset L) (x : L → Plane) (f g : Form) (i j : L) : Prop where
  left : i ∈ s
  right : j ∈ s
  fne : f ≠ 0
  coord : ∀ y z, f y = f z → g y = g z → y = z
  high : ∀ k ∈ s, f (x k) ≤ f (x i)
  same : f (x j) = f (x i)
  lt : g (x i) < g (x j)
  gap : ∀ k ∈ s, f (x k) = f (x i) → g (x k) ≤ g (x i) ∨ g (x j) ≤ g (x k)

def Saturated (s : Finset L) (E : Finset (L × L)) (x : L → Plane) : Prop :=
  ∀ ⦃f g i j⦄, Side s x f g i j → (i,j) ∈ E ∨ (j,i) ∈ E

namespace Side
variable (H : Side s x f g i j)
include H

theorem ne : i ≠ j := fun e => H.lt.ne (congrArg (fun k => g (x k)) e)

theorem height (t : ℝ) : f (AffineMap.lineMap (x i) (x j) t) = f (x i) := by
  rw [form_line,H.same]
  ring

theorem between {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    g (AffineMap.lineMap (x i) (x j) t) ∈ Set.Ioo (g (x i)) (g (x j)) := by
  rw [form_line]
  constructor
  · linarith only [mul_lt_mul_of_pos_left H.lt ht.1]
  · linarith only [mul_lt_mul_of_pos_left H.lt (sub_pos.mpr ht.2)]

theorem clear (k : L) (hk : k ∈ s) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    AffineMap.lineMap (x i) (x j) t ≠ x k := by
  intro he
  have hf := H.height t
  have hg := H.between ht
  rw [he] at hf hg
  exact (H.gap k hk hf).elim (not_le_of_gt hg.1) (not_le_of_gt hg.2)

theorem unique_segment (G : Drawing s E x) {p q : L}
    (hp : p ∈ s) (hq : q ∈ s)
    (hc : ∀ k ∈ s, ∀ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap (x p) (x q) t ≠ x k)
    (hfp : f (x p) = f (x i)) (hfq : f (x q) = f (x i))
    (hgp : g (x p) ≤ g (x i)) (hgq : g (x j) ≤ g (x q)) : p = i ∧ q = j := by
  constructor
  · rcases hgp.eq_or_lt with e|h
    · exact G.inj hp H.left (H.coord _ _ hfp e)
    · obtain ⟨t,ht,he⟩ := on_line H.coord (hfq.trans hfp.symm) hfp.symm h (H.lt.trans_le hgq)
      exact (hc i H.left t ht he).elim
  · rcases hgq.eq_or_lt with e|h
    · exact G.inj hq H.right (H.coord _ _ (hfq.trans H.same.symm) e.symm)
    · obtain ⟨t,ht,he⟩ := on_line H.coord (hfq.trans hfp.symm) (H.same.trans hfp.symm)
        (hgp.trans_lt H.lt) h
      exact (hc j H.right t ht he).elim

theorem crossing (G : Drawing s E x) {e : L × L} (he : e ∈ E)
    {t u : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (heq : AffineMap.lineMap (x i) (x j) t = AffineMap.lineMap (x e.1) (x e.2) u) :
    (i,j) ∈ E ∨ (j,i) ∈ E := by
  obtain ⟨p,q⟩ := e
  obtain ⟨hp,hq,_⟩ := G.ends (p,q) he
  have hft := H.height t
  have hgt := H.between ht
  rw [heq, form_line] at hft hgt
  obtain ⟨hfp,hfq⟩ := both_eq_max (H.high p hp) (H.high q hq) hu hft
  have hl : ¬(g (x p) ≤ g (x i) ∧ g (x q) ≤ g (x i)) := by
    rintro ⟨a,b⟩
    linarith only [hgt.1,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu.2.le),
      mul_le_mul_of_nonneg_left b hu.1.le]
  have hr : ¬(g (x j) ≤ g (x p) ∧ g (x j) ≤ g (x q)) := by
    rintro ⟨a,b⟩
    linarith only [hgt.2,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu.2.le),
      mul_le_mul_of_nonneg_left b hu.1.le]
  rcases H.gap p hp hfp with a|a
  · have b := (H.gap q hq hfq).resolve_left (fun b => hl ⟨a,b⟩)
    obtain ⟨rfl,rfl⟩ := H.unique_segment G hp hq (G.clear _ he) hfp hfq a b
    exact .inl he
  · have b := (H.gap q hq hfq).resolve_right (fun b => hr ⟨a,b⟩)
    have hc : ∀ k ∈ s, ∀ r ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap (x q) (x p) r ≠ x k := by
      intro k hk r hr
      rw [← AffineMap.lineMap_apply_one_sub]
      exact G.clear (p,q) he k hk (1-r) ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
    obtain ⟨rfl,rfl⟩ := H.unique_segment G hq hp hc hfq hfp b a
    exact .inr he

theorem insert_drawing [DecidableEq L] (G : Drawing s E x) (hmiss : ¬ ((i,j) ∈ E ∨ (j,i) ∈ E)) :
    Drawing s (insert (i,j) E) x := by
  constructor
  · exact G.inj
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨H.left,H.right,H.ne⟩
    · exact G.ends _ he
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact H.clear
    · exact G.clear _ he
  · intro e he d hd t ht u hu heq
    rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hd with rfl|hd
    · rfl
    · exact (hmiss (H.crossing G hd ht hu heq)).elim
    · exact (hmiss (H.crossing G he hu ht heq.symm)).elim
    · exact G.noCross _ he _ hd t ht u hu heq

theorem off_insert [DecidableEq L]
    (hoff : ∀ z ∈ C, ¬OnDrawing s E x z)
    (hinside : ∀ z ∈ C, InsideAll s x z) :
    ∀ z ∈ C, ¬OnDrawing s (insert (i,j) E) x z := by
  intro z hz hd
  rcases hd with hv|⟨e,he,t,ht,hz'⟩
  · exact hoff z hz (.inl hv)
  rcases mem_insert.mp he with rfl|he
  · obtain ⟨k,hk,hkz⟩ := hinside z hz f H.fne
    rw [← hz'] at hkz
    exact not_le_of_gt hkz ((H.high k hk).trans_eq (H.height t).symm)
  · exact hoff z hz (.inr ⟨e,he,t,ht,hz'⟩)

end Side

/-- One augmentation suffices for each missing segment. This avoids any
assumption that added edges were tight constraints in the velocity system. -/
theorem saturated_of_count (G : Drawing s E x)
    (hi : NoIsolates s E) (hoff : ∀ z ∈ C, ¬OnDrawing s E x z)
    (hsee : SeesAll s E x C) (hinside : ∀ z ∈ C, InsideAll s x z)
    (hsize : 2 * s.card ≤ E.card + 3)
    (hcount : ∀ E' : Finset (L × L), Drawing s E' x → NoIsolates s E' →
      (∀ z ∈ C, ¬OnDrawing s E' x z) → SeesAll s E' x C → E'.card + 3 ≤ 2 * s.card) :
    Saturated s E x := by
  classical
  intro f g i j H
  by_contra hmiss
  have hnew := H.insert_drawing G hmiss
  have hno : NoIsolates s (insert (i,j) E) := by
    intro k hk
    obtain ⟨e,he,he'⟩ := hi k hk
    exact ⟨e,mem_insert_of_mem he,he'⟩
  have hsee' : SeesAll s (insert (i,j) E) x C := by
    intro k hk
    rcases hsee k hk with a|⟨e,he,he'⟩
    · exact .inl a
    · exact .inr ⟨e,mem_insert_of_mem he,he'⟩
  have hh := hcount _ hnew hno (H.off_insert hoff hinside) hsee'
  rw [card_insert_of_not_mem (fun hm => hmiss (.inl hm))] at hh
  omega

end GP.Hull

