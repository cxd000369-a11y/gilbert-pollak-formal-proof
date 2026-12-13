import GPEven.RigidThird
import GPEven.EdgeFeeUnique

/-! # Lemma 35. Valence of cuts on the original graph

At a terminal the vertex potential sum and the parity contribution are
estimated separately. Only incoming, positively long rods are considered. -/
noncomputable section
namespace GP.Even
open GP135 Finset

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {x : L → Plane}
    {p r : Plane} {U W : Finset L} {a A B C : L}

/-- A convenient package of the interpolation estimates in a single
instance, prior to any network or choice of a terminal. -/
structure FaceEstimates (u v : Ultra L) (W : Finset L) : Prop where
  geom : Geom u v
  even : W.card % 2 = 0
  directional : ∀ {A B C}, Face u A B C → FaceLocalAll u v W A B C
  lip : ∀ {A B C}, Face u A B C → FaceLip u v W A B C

/-- A positive oriented rod in a known face with equality on its endpoints. -/
structure Gain (v : Ultra L) (W : Finset L) (h : Drawn u univ x A B C)
    (hs : Spaced u univ x) (p r : Plane) (U : Finset L) : Prop where
  source : p ∈ triangle (x A) (x B) (x C)
  target : r ∈ triangle (x A) (x B) (x C)
  ne : p ≠ r
  value : atB u v W A B C (weights (h.frame hs) r) U -
    atB u v W A B C (weights (h.frame hs) p) U = dist p r

variable {f : Drawn u univ x A B C} {hs : Spaced u univ x}

theorem Gain.chord (h : Gain v W f hs p r U) :
    SatChord u v W A B C (weights (f.frame hs) p) (weights (f.frame hs) r) U :=
  f.chord hs h.source h.target h.ne h.value

theorem Gain.claims (h : Gain v W f hs p r U) (g : FaceEstimates u v W) :
    Claims A B C (weights (f.frame hs) r) U :=
  h.chord.claims g.geom f.toFace (g.directional f.toFace) (g.lip f.toFace)

theorem Gain.reverse (h : Gain v W f hs p r U) (hw : W.card % 2 = 0) :
    Gain v W f hs r p Uᶜ := by
  refine ⟨h.target,h.source,h.ne.symm,?_⟩
  have ha := faceF_compl u v hw A B C h.chord.start U
  have hb := faceF_compl u v hw A B C h.chord.finish U
  rw [dist_comm]
  change _ - _ = _
  have he := h.value
  unfold atB at he ⊢
  rw [compl_eq_univ_sdiff]
  linarith only [ha,hb,he]

theorem Gain.approach (h : Gain v W f hs p r U) (g : FaceEstimates u v W) :
    Approach u x r U := ⟨A,B,C,f,hs,h.target,h.claims g⟩

theorem Gain.terminal (h : Gain v W f hs p (x a) U) (g : FaceEstimates u v W) :
    a ∈ U ∧ chi W U = 1 := by
  obtain ⟨i,hi,he⟩ := f.vertex_of_label hs (mem_univ a) h.target
  obtain ⟨ho,hp⟩ := h.chord.vertex g.geom f.toFace (g.directional f.toFace) (g.lip f.toFace) he
  exact ⟨hi ▸ (ho i).mpr rfl,hp⟩

theorem Gain.single (h : Gain v W f hs p r U) (g : FaceEstimates u v W)
    (hg : OnGraph u univ x r) (ha : (∀ a, r ≠ x a) → Approach u x r Uᶜ) :
    ∃ i, OneAt A B C U i := (h.claims g).unique_of_across h.target hg ha

theorem Gain.no_both (h : Gain v W f hs p r U) (g : FaceEstimates u v W)
    (hp : OnGraph u univ x p) (hr : OnGraph u univ x r)
    (hap : (∀ a, p ≠ x a) → Approach u x p U)
    (har : (∀ a, r ≠ x a) → Approach u x r Uᶜ) : False := by
  obtain ⟨i,hi⟩ := h.single g hr har
  obtain ⟨j,hj⟩ := (h.reverse g.even).single g hp (by rwa [compl_compl])
  exact hi.incompatible hj

/-- The face is not specified in this version, used at a graph vertex. -/
def Incoming (u v : Ultra L) (W : Finset L) (x : L → Plane)
    (p r : Plane) (U : Finset L) : Prop :=
  ∃ (A B C : L) (h : Drawn u univ x A B C) (hs : Spaced u univ x), Gain v W h hs p r U

theorem Incoming.approach (h : Incoming u v W x p r U) (g : FaceEstimates u v W) :
    Approach u x r U := by
  obtain ⟨_,_,_,_,_,ha⟩ := h
  exact ha.approach g

theorem Incoming.terminal (h : Incoming u v W x p (x a) Uᶜ) (g : FaceEstimates u v W) :
    a ∉ U ∧ chi W U = 1 := by
  obtain ⟨_,_,_,_,_,ha⟩ := h
  obtain ⟨hb,hc⟩ := ha.terminal g
  rw [compl_eq_univ_sdiff,chi_compl g.even] at hc
  exact ⟨mem_compl.mp hb,hc⟩


variable {I : Type} {S : Finset I} {R : I → Finset L} {T : I → Plane}

theorem terminal_valence_le_one (g : FaceEstimates u v univ)
    (ha : ∀ i ∈ S, Incoming u v univ x (T i) (x a) (R i)ᶜ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (hc : S.biUnion R ∪ {a} = univ)
    (he : ∑ i ∈ S, edgeF u v univ (Pin.vertex a) (R i) = -bound v) :
    S.card ≤ 1 := by
  have hi (i) (h : i ∈ S) := (ha i h).terminal g
  have hdis : Disjoint (S.biUnion R) ({a} : Finset L) := by
    apply disjoint_left.mpr
    intro l hl he
    rw [mem_singleton.mp he] at hl
    obtain ⟨i,hj,hi'⟩ := mem_biUnion.mp hl
    exact (hi _ hj).1 hi'
  have hp := (v.p_rules a).biUnion S R hd
  have hq := (v.p_rules a).union _ _ hdis
  rw [hc,(v.p_rules a).full,v.p_singleton,add_zero] at hq
  have ho := mul_le_mul_of_nonneg_left (hp.trans hq) (ell_nonneg v a)
  have hv (i) (h : i ∈ S) : vertexK univ (R i) a = 1 := by
    obtain ⟨hn,hχ⟩ := hi _ h
    simp [vertexK,bit,hn,hχ]
  simp only [edgeF_vertex] at he
  rw [← sum_div,sum_sub_distrib,← mul_sum,
    sum_congr rfl hv,sum_const,nsmul_eq_mul,mul_one,bound,← neg_div,
    div_left_inj' (denom_pos v).ne'] at he
  have ht : (S.card : ℝ) ≤ 1 := by linarith only [he,ho]
  exact_mod_cast ht

theorem open_valence (g : FaceEstimates u v W) (hs : Spaced u univ x)
    (hg : OnGraph u univ x p) (hn : ∀ a, p ≠ x a)
    (ha : ∀ i ∈ S, Incoming u v W x (T i) p (R i)ᶜ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (hS : 2 ≤ S.card) : S.card = 2 :=
  le_antisymm (open_valence_le_two hs hg hn hd (fun i h => (ha i h).approach g)) hS

end GP.Even
