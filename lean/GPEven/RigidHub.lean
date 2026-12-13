import GPEven.RigidValence

/-! # Lemmas 35–36. The trivalent fork in the original graph

A reindexing from incident rods to corners is obtained from the actual
label partition. The resulting tags are indexed by the original neighbors.
No choice of the indexing is assumed in the input. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L I : Type} [Fintype L] {u : Ultra L} {x : L → Plane} {p : Plane}
  {a b c d A B C : L} {S : Finset I} {T : I → Plane} {R : I → Finset L}
  {f : I} {tag : I → L}

structure BetweenLabels (u : Ultra L) (x : L → Plane) (p : Plane) (a b : L) : Prop where
  graph : OnGraph u univ x p
  openPt : ∀ l, p ≠ x l
  ends : ∀ P : Pin L, P.Valid u univ x → P.pt x = p →
    (a = P.a ∧ b = P.b) ∨ (a = P.b ∧ b = P.a)

theorem BetweenLabels.same (h : BetweenLabels u x p a b) (g : BetweenLabels u x p c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨P,hv,he⟩ := h.graph
  rcases h.ends P hv he with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases g.ends P hv he with ⟨hc,hd⟩|⟨hc,hd⟩ <;>
    first
      | exact Or.inl ⟨ha.trans hc.symm,hb.trans hd.symm⟩
      | exact Or.inr ⟨ha.trans hd.symm,hb.trans hc.symm⟩

theorem Drawn.between (h : Drawn u univ x A B C) (hs : Spaced u univ x)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hg : OnGraph u univ x p)
    {i j : Fin 3} (he : EdgeAt (weights (h.frame hs) p) i j) :
    BetweenLabels u x p (corner A B C i) (corner A B C j) :=
  ⟨hg,h.edge_not_label hs hp he,fun _ hv hq => h.endpoints hs hp hv hq he⟩

/-- f is the incident neighbor on the fixed leaf. Every tag belongs to
the corresponding remote group. The other arms may also reach vertices. -/
structure TaggedFork (u : Ultra L) (x : L → Plane) (S : Finset I)
    (T : I → Plane) (R : I → Finset L) (f : I) (tag : I → L) : Prop where
  member : f ∈ S
  owns : ∀ i ∈ S, ∀ j ∈ S, tag j ∈ R i ↔ j = i
  tight : ∀ i ∈ S, ∀ j ∈ S, dist (x (tag i)) (x (tag j)) = u.d (tag i) (tag j)
  leaf : T f = x (tag f)
  port : ∀ i ∈ S, T i = x (tag i) ∨ BetweenLabels u x (T i) (tag i) (tag f)
  cuts : ∀ i ∈ S, 1 < u.d (tag i) (tag f) → Separates u (R i) (tag i) (tag f)

theorem TaggedFork.claim (h : TaggedFork u x S T R f tag) {i : I} (hi : i ∈ S) :
    tag i ∈ R i := (h.owns i hi i hi).mpr rfl

theorem TaggedFork.joins {J : Type} {S' : Finset J} {T' : J → Plane} {R' : J → Finset L}
    {f' : J} {tag' : J → L} {i : I} {j : J}
    (h : TaggedFork u x S T R f tag) (g : TaggedFork u x S' T' R' f' tag')
    (hi : i ∈ S) (hj : j ∈ S') (he : T i = T' j)
    (hn : ∀ a, T i ≠ x a) (hd : Disjoint (R i) (R' j)) :
    tag i = tag' f' ∧ tag f = tag' j := by
  have ha := (h.port i hi).resolve_left (hn _)
  have hb := (g.port j hj).resolve_left (fun eq => hn _ (he.trans eq))
  rw [← he] at hb
  refine (ha.same hb).resolve_left ?_
  rintro ⟨hh,_⟩
  exact disjoint_left.mp hd (h.claim hi) (hh.symm ▸ g.claim hj)

theorem TaggedFork.terminal (h : TaggedFork u x S T R f tag) (hs : Spaced u univ x)
    {i : I} (hi : i ∈ S) (he : T i = x a) : tag i = a := by
  rcases h.port i hi with h'|h'
  · exact hs.injOn (mem_univ _) (mem_univ _) (h'.symm.trans he)
  exact False.elim (h'.openPt a he)


omit [Fintype L] in
theorem index_neighbors (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (hc : ∀ l, ∃ i ∈ S, l ∈ R i) (ho : ∀ i ∈ S, ∃ k, OneAt A B C (R i) k) :
    ∃ (ind : I → Fin 3) (arm : Fin 3 → I),
      (∀ i ∈ S, OneAt A B C (R i) (ind i)) ∧
      (∀ k, arm k ∈ S) ∧ (∀ k, ind (arm k) = k) ∧ (∀ i ∈ S, arm (ind i) = i) := by
  classical
  have hh (i) : ∃ k, i ∈ S → OneAt A B C (R i) k := by
    by_cases hi : i ∈ S
    · obtain ⟨k,hk⟩ := ho i hi
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose ind hi using hh
  choose arm hm ha using fun k => hc (corner A B C k)
  refine ⟨ind,arm,hi,hm,fun k => ((hi _ (hm k) k).mp (ha k)).symm,?_⟩
  intro i h
  by_contra he
  exact disjoint_left.mp (hd _ (hm _) i h he) (ha _) ((hi i h _).mpr rfl)


variable [DecidableEq L] {v : Ultra L} {W : Finset L}

theorem Gain.of_chord {r : Plane} {U : Finset L}
    {h : Drawn u univ x A B C} {hs : Spaced u univ x}
    (he : SatChord u v W A B C (weights (h.frame hs) p) (weights (h.frame hs) r) U) :
    Gain v W h hs p r U := by
  refine ⟨(h.inside_iff hs).mpr (bary_nonneg (P:=weights (h.frame hs) p) he.start),
    (h.inside_iff hs).mpr (bary_nonneg (P:=weights (h.frame hs) r) he.finish),
    dist_pos.mp (he.pos.trans_eq (h.size hs p r)),he.gain.trans (h.size hs p r)⟩

theorem tagged_fork (g : FaceEstimates u v W) (hc : TwoCover u)
    (h : Drawn u univ x A B C) (hs : Spaced u univ x)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (hcov : ∀ l, ∃ i ∈ S, l ∈ R i)
    (hgain : ∀ i ∈ S, Gain v W h hs p (T i) (R i))
    (hgraph : ∀ i ∈ S, OnGraph u univ x (T i))
    (hacross : ∀ i ∈ S, (∀ a, T i ≠ x a) → Approach u x (T i) (R i)ᶜ)
    (hbal : ∑ i ∈ S, (dist p (T i))⁻¹ • (T i - p) = (0 : Plane))
    (hsum : ∑ i ∈ S, atB u v W A B C (weights (h.frame hs) p) (R i) = -bound v) :
    ∃ f tag, TaggedFork u x S T R f tag := by
  obtain ⟨ind,arm,hi,hm,ha,hb⟩ := index_neighbors hd hcov
    (fun i h' => (hgain i h').single g (hgraph _ h') (hacross _ h'))
  have hindex {M : Type} [AddCommMonoid M] (m : I → M) :
      ∑ i, m (arm i) = ∑ j ∈ S, m j :=
    sum_bij' (fun i _ => arm i) (fun j _ => ind j) (fun i _ => hm i)
      (fun _ _ => mem_univ _) (fun i _ => ha i) hb (fun _ _ => rfl)
  have ho (i : Fin 3) : OneAt A B C (R (arm i)) i := by
    have ht := hi _ (hm i)
    rwa [ha] at ht
  have hdis (i j : Fin 3) (hne : i ≠ j) : Disjoint (R (arm i)) (R (arm j)) :=
    hd _ (hm _) _ (hm _) (fun he => hne ((ha i).symm.trans ((congrArg ind he).trans (ha j))))
  have hp : Part3 (R (arm 0)) (R (arm 1)) (R (arm 2)) := by
    refine ⟨hdis _ _ (by decide),hdis _ _ (by decide),hdis _ _ (by decide),?_⟩
    apply eq_univ_iff_forall.mpr
    intro l
    obtain ⟨i,his,hi'⟩ := hcov l
    have hl : l ∈ R (arm (ind i)) := (hb i his).symm ▸ hi'
    rw [mem_union,mem_union]
    generalize ind i = k at hl
    fin_cases k
    · exact Or.inl (Or.inl hl)
    · exact Or.inl (Or.inr hl)
    exact Or.inr hl
  have hg (i) := hgraph _ (hm i)
  have ht (i) := (hgain _ (hm i)).target
  have hn := no_twice_of_across (T:=T ∘ arm) (R:=R ∘ arm) h hs ht hg ho hdis
    (fun i => hacross _ (hm i))
  have hx := hindex (fun i => (dist p (T i))⁻¹ • (T i - p))
  rw [hbal] at hx
  have hq := hindex (fun i => atB u v W A B C (weights (h.frame hs) p) (R i))
  rw [hsum,Fin.sum_univ_three] at hq
  have hz (i) := h.zero_onGraph hs (ht i) (hg i)
  obtain ⟨j,hh⟩ := fixed_fork_of_chords
    (T:=weights (h.frame hs) ∘ (T ∘ arm)) (R:=R ∘ arm) (P:=weights (h.frame hs) p)
    g.geom h.toFace g.even (g.directional h.toFace) (g.lip h.toFace) hc hp
    (fun i => (hgain _ (hm i)).chord) ho hq (h.balance hs hx) hz hn
  refine ⟨arm j,corner A B C ∘ ind,hm _,?_,?_,?_,?_,?_⟩
  · intro a h₁ b h₂
    rw [Function.comp_apply,hi a h₁]
    exact ⟨fun he => (hb b h₂).symm.trans ((congrArg arm he).trans (hb a h₁)),congrArg ind⟩
  · exact fun _ _ _ _ => h.tied_corners _ _
  · rw [Function.comp_apply,ha]
    exact (h.vertex_at hs (ht j) j).mp hh.vertex
  · intro l hl
    rw [Function.comp_apply,Function.comp_apply,ha]
    have hv : VertexAt (weights (h.frame hs) (T l)) (ind l) ∨
        EdgeAt (weights (h.frame hs) (T l)) (ind l) j := by
      by_cases he : ind l = j
      · left
        rw [he,← hb l hl,he]
        exact hh.vertex
      have hl' := hh.landing (ind l) he
      simp only [Function.comp_apply,hb l hl] at hl'
      exact hl'
    exact hv.imp (h.vertex_at hs (hgain _ hl).target _).mp
      (h.between hs (hgain _ hl).target (hgraph _ hl))
  intro l hl
  rw [Function.comp_apply,Function.comp_apply,ha]
  have hv := hh.cuts (ind l)
  simp only [Function.comp_apply,hb l hl] at hv
  exact hv

end GP.Even
