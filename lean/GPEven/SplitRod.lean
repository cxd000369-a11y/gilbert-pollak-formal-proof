import GPEven.CutPay

/-! §4.2. The two subtrees cut out by a point on a rod. A cut can be
at an endpoint, coincident with another mark or on a zero-length rod. -/
noncomputable section
namespace GP.Even
open GP135 Finset Cut MST
variable {L : Type}
  {r : Trial L} {P : Pin L} {i j : ℕ}

def far (r : Trial L) (i j : ℕ) := marks r.K r.V r.E i j

def proper (r : Trial L) : Prop :=
  ∀ {i j}, Adj r.E i j → (far r i j).Nonempty

theorem proper_of_degree (t : Spanning r.V r.E)
    (hd : ∀ i ∈ r.I, 2 ≤ (neighbors r.E i).card) : proper r := by
  suffices ∀ S : Finset ℕ, ∀ a b, Adj r.E a b → side r.V r.E a b = S →
      (far r a b).Nonempty from fun _ _ h => this _ _ _ h rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a b hab eq
    by_cases hm : b ∈ r.K
    · exact ⟨b,mem_inter.mpr ⟨hm,side_self t hab⟩⟩
    have hb := hd b (mem_sdiff.mpr ⟨(hab.ends t.valid).2, hm⟩)
    obtain ⟨c,hc,hca⟩ := exists_mem_ne hb a
    have hbc := mem_neighbors.mp hc
    have hs := side_strict t hab hbc hca
    obtain ⟨y,hy⟩ := ih _ (eq ▸ hs) b c hbc rfl
    exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,hs.1 (mem_inter.mp hy).2⟩⟩

variable [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}

def part (r : Trial L) (i j : ℕ) (P : Pin L) : Trial L :=
  r.piece (insert i (side r.V r.E i j)) (limb r.V r.E i j) (far r i j) i P

omit [Fintype L] [DecidableEq L] in
theorem not_far (t : Spanning r.V r.E) (h : Adj r.E i j) : i ∉ far r i j :=
  fun hm => side_excl t h (mem_inter.mp hm).2

theorem part_k (t : Spanning r.V r.E) (h : Adj r.E i j) (P : Pin L) :
    (part r i j P).k = (far r i j).card + 1 :=
  r.piece_k _ _ _ (not_far t h)

theorem part_le (hr : r.Valid u) (t : Spanning r.V r.E) (hp : proper r)
    (h : Adj r.E i j) (P : Pin L) : (part r i j P).k ≤ r.k := by
  rw [part_k t h]
  have hs := marks_card t h hr.sub
  have hn := card_pos.mpr (hp h.symm)
  unfold Trial.k far at *
  omega

theorem part_lt (hr : r.Valid u) (t : Spanning r.V r.E)
    (hd : ∀ a ∈ r.I, 3 ≤ (neighbors r.E a).card) (hi : 2 ≤ (neighbors r.E i).card)
    (h : Adj r.E i j) (P : Pin L) : (part r i j P).k < r.k := by
  rw [part_k t h]
  have hs := marks_card t h hr.sub
  have hn := marks_two t hd h.symm hi
  unfold Trial.k far
  omega

theorem part_valid (hr : r.Valid u) (t : Spanning r.V r.E) (hpr : proper r)
    (h : Adj r.E i j) (hp : P.Valid u r.s r.x) : (part r i j P).Valid u := by
  have hk := part_le hr t hpr h P
  rw [part_k t h] at hk
  exact hr.piece (limb_ends t h) (limb_link t h) (marks_sub _ _ _ _ _)
    (inter_subset_right.trans (subset_insert _ _)) (mem_insert_self _ _) (not_far t h) hk hp

theorem part_R (g : Geom u v) (hw : W.card % 2 = 0)
    (t : Spanning r.V r.E) (h : Adj r.E i j) (hp : P.Valid u r.s r.x) :
    R u v W (part r i j P) = due u v W r P (far r i j) :=
  piece_R g hw hp (not_far t h)

def strip (r : Trial L) (i j : ℕ) :=
  plot (side r.V r.E i j) ((limb r.V r.E i j).erase (rod r.E i j)) r.z

theorem part_T (t : Spanning r.V r.E) (h : Adj r.E i j) (P : Pin L) :
    (part r i j P).T = dist (P.pt r.x) (r.z j) +
      total ((limb r.V r.E i j).erase (rod r.E i j)) r.z :=
  limb_total_update t h r.z (P.pt r.x)

theorem part_trace (t : Spanning r.V r.E) (h : Adj r.E i j) (P : Pin L) :
    trace (part r i j P) = segment ℝ (P.pt r.x) (r.z j) ∪ strip r i j := by
  let y := Function.update r.z i (P.pt r.x)
  let H := (limb r.V r.E i j).erase (rod r.E i j)
  let S := side r.V r.E i j
  have he : Ends S H :=
    fun _ he => ((mem_strip t h).mp he).2
  have heq : plot S H y = plot S H r.z := plot_congr he fun k hk =>
    Function.update_of_ne (ne_of_mem_of_not_mem hk (side_excl t h)) _ _
  change plot (insert i S) (limb r.V r.E i j) y = _ ∪ plot S H r.z
  rw [← heq]
  have hi : insert (rod r.E i j) H = limb r.V r.E i j := insert_erase (rod_limb t h)
  have hyi : y i = P.pt r.x := Function.update_self _ _ _
  have hyj : y j = r.z j := Function.update_of_ne (adj_ne t h).symm _ _
  rw [← hi]
  rcases rod_cases r.E i j with hr|hr
  · unfold plot
    rw [hr,rodUnion_insert,coe_insert,Set.image_insert_eq]
    simp only [hyi,hyj]
    have hmem : P.pt r.x ∈ segment ℝ (P.pt r.x) (r.z j) := left_mem_segment _ _ _
    ext p
    simp only [Set.mem_union,Set.mem_insert_iff]
    constructor
    · rintro ((rfl|hp)|hp|hp) <;> tauto
    tauto
  rw [hr,plot_grow,hyj,hyi,segment_symm]

theorem segment_dist {a b p : Plane} (hp : p ∈ segment ℝ a b) :
    dist p b + dist p a = dist a b := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  rw [dist_lineMap_left,dist_lineMap_right,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  have := ht.2
  rw [abs_of_nonneg (sub_nonneg.mpr this)]
  ring

theorem total_parts (t : Spanning r.V r.E) (h : Adj r.E i j)
    (hp : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) :
    (part r i j P).T + (part r j i P).T = r.T :=
  split_total t h r.z (segment_dist hp)

theorem required_parts (hr : r.Valid u) (g : Geom u v) (hw : W.card % 2 = 0)
    (t : Spanning r.V r.E) (h : Adj r.E i j) (hp : P.Valid u r.s r.x) :
    R u v W (part r i j P) + R u v W (part r j i P) = R u v W r := by
  rw [part_R g hw t h hp,part_R g hw t h.symm hp]
  exact due_two hr g hw hp (marks_disjoint t h r.K) (marks_cover t h hr.sub)

omit [Fintype L] [DecidableEq L] in
theorem traces_rod (t : Spanning r.V r.E) (h : Adj r.E i j) :
    trace r = segment ℝ (r.z i) (r.z j) ∪ (strip r i j ∪ strip r j i) := by
  ext p
  rw [mem_trace]
  constructor
  · rintro (⟨a,ha,rfl⟩|⟨e,he,hp⟩)
    · rw [← side_cover t h] at ha
      exact Or.inr (Or.imp plot_point plot_point (mem_union.mp ha))
    rw [← limb_union_strip t h] at he
    rcases mem_union.mp he with he|he
    · by_cases hrod : e = rod r.E i j
      · left
        rw [hrod] at hp
        rcases rod_cases r.E i j with hr|hr
        · rw [hr] at hp; exact hp
        rw [hr,segment_symm] at hp
        exact hp
      exact .inr (.inl (plot_segment (mem_erase.mpr ⟨hrod,he⟩) hp))
    exact .inr (.inr (plot_segment he hp))
  have hh (a b : ℕ) : p ∈ strip r a b → p ∈ trace r := by
    intro hp
    rcases mem_plot.mp hp with ⟨k,hk,rfl⟩|⟨e,he,hp⟩
    · exact plot_point (side_subset _ _ _ _ hk)
    exact plot_segment (limb_subset _ _ _ _ (mem_of_mem_erase he)) hp
  rintro (hp|hp|hp)
  · exact mem_plot.mp (plot_adj h hp)
  · exact mem_trace.mp (hh _ _ hp)
  exact mem_trace.mp (hh _ _ hp)

theorem traces_parts (t : Spanning r.V r.E) (h : Adj r.E i j)
    (hp : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) :
    trace (part r i j P) ∪ trace (part r j i P) = trace r := by
  rw [part_trace t h,part_trace t h.symm,traces_rod t h,← split_segment hp,
    show segment ℝ (P.pt r.x) (r.z i) = segment ℝ (r.z i) (P.pt r.x) from by rw [segment_symm]]
  ext
  simp only [Set.mem_union]
  tauto

theorem good_join_parts (hr : r.Valid u) (g : Geom u v) (hw : W.card % 2 = 0)
    (t : Spanning r.V r.E) (h : Adj r.E i j) (hp : P.Valid u r.s r.x)
    (hq : P.pt r.x ∈ segment ℝ (r.z i) (r.z j)) (ha : Good u v W (part r i j P))
    (hb : Good u v W (part r j i P)) : Good u v W r := by
  have he := total_parts t h hq
  have hh := required_parts hr g hw t h hp
  refine ⟨by rw [← he,← hh]; exact add_le_add ha.bound hb.bound,fun hx => ?_⟩
  rw [← traces_parts t h hq]
  exact Set.union_subset (ha.eq (by linarith only [hx,he,hh,ha.bound,hb.bound]))
    (hb.eq (by linarith only [hx,he,hh,ha.bound,hb.bound]))

end GP.Even
