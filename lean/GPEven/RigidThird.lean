import GPEven.RigidFrame

/-! # Lemma 35. Third corners at a boundary cut

For a tight pair there are at most two labels tied to both endpoints.
It follows that disjoint outward groups at a point of the open side can
supply at most two incident branches. -/
noncomputable section
namespace GP.Even
open GP135 Finset Motion

variable {L : Type} {u : Ultra L} {x : L → Plane} {a b c d e A B C : L}
    {p : Plane} {P : Pin L} {U V : Finset L} {i j k : Fin 3}

structure Third (u : Ultra L) (x : L → Plane) (a b c : L) : Prop where
  left : a ≠ c
  right : b ≠ c
  first : dist (x a) (x c) = u.d a c
  second : dist (x b) (x c) = u.d b c

theorem Third.swap (h : Third u x a b c) : Third u x b a c :=
  ⟨h.right,h.left,h.second,h.first⟩

variable [Fintype L]

theorem Third.opposite (h : Third u x a b c) (g : Third u x a b d)
    (hs : Spaced u univ x) (hab : a ≠ b) (hcd : c ≠ d) :
    cross (x b-x a) (x c-x a) * cross (x b-x a) (x d-x a) < 0 :=
  tight_opposite hs (mem_univ a) (mem_univ b) (mem_univ c) (mem_univ d)
    hab h.left h.right g.left g.right hcd h.first h.second g.first g.second

theorem Third.two (h : Third u x a b c) (g : Third u x a b d)
    (k : Third u x a b e) (hs : Spaced u univ x) (hab : a ≠ b)
    (hcd : c ≠ d) (hce : c ≠ e) : d = e := by
  by_contra hde
  have h₁ := h.opposite g hs hab hcd
  have h₂ := h.opposite k hs hab hce
  have h₃ := g.opposite k hs hab hde
  have hn := mul_pos_of_neg_of_neg h₁ h₂
  have he := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (cross (x b-x a) (x c-x a))) h₃.le
  linarith only [hn,he]

namespace Drawn

theorem third (h : Drawn u univ x A B C) (hs : Spaced u univ x)
    (hi : i ≠ k) (hj : j ≠ k) :
    Third u x (corner A B C i) (corner A B C j) (corner A B C k) :=
  ⟨(h.corner_inj hs).ne hi,(h.corner_inj hs).ne hj,h.tied_corners i k,h.tied_corners j k⟩

theorem endpoints (h : Drawn u univ x A B C) (hs : Spaced u univ x)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hv : P.Valid u univ x)
    (he : P.pt x = p) (hi : EdgeAt (weights (h.frame hs) p) i j) :
    (corner A B C i = P.a ∧ corner A B C j = P.b) ∨
    (corner A B C i = P.b ∧ corner A B C j = P.a) := by
  have ha := h.on_pin hs hp hv he ((hi.pos i).mpr (Or.inl rfl))
  have hb := h.on_pin hs hp hv he ((hi.pos j).mpr (Or.inr rfl))
  have hn := (h.corner_inj hs).ne hi.ne
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

theorem edge_not_label (h : Drawn u univ x A B C) (hs : Spaced u univ x)
    (hp : p ∈ triangle (x A) (x B) (x C))
    (hi : EdgeAt (weights (h.frame hs) p) i j) (a : L) : p ≠ x a := by
  rintro rfl
  obtain ⟨k,_,hv⟩ := h.vertex_of_label hs (mem_univ _) hp
  exact hi.ne (((hv i).mp ((hi.pos i).mpr (Or.inl rfl))).trans
    ((hv j).mp ((hi.pos j).mpr (Or.inr rfl))).symm)

end Drawn

/-- Just the corner condition visible at the endpoint of an incoming rod. -/
def Approach (u : Ultra L) (x : L → Plane) (p : Plane) (U : Finset L) : Prop :=
  ∃ (A B C : L) (h : Drawn u univ x A B C) (hs : Spaced u univ x),
    p ∈ triangle (x A) (x B) (x C) ∧ Claims A B C (weights (h.frame hs) p) U

theorem Approach.side (h : Approach u x p U) (hv : P.Valid u univ x)
    (he : P.pt x = p) (hn : ∀ a, p ≠ x a) :
    P.a ≠ P.b ∧ (P.a ∈ U ∨ P.b ∈ U) ∧ ∃ c, Third u x P.a P.b c ∧ c ∉ U := by
  obtain ⟨A,B,C,g,hs,hp,hu⟩ := h
  obtain ⟨i,j,hij⟩ := g.edge_of_nonlabel hs hp ⟨P,hv,he⟩ (fun a _ => hn a)
  obtain ⟨k,hki,hkj⟩ := third_exists i j
  have hk := g.third hs hki.symm hkj.symm
  obtain ⟨ht,ho⟩ := hu.edge hij
  have hn' := (g.corner_inj hs).ne hij.ne
  rcases g.endpoints hs hp hv he hij with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [← ha,← hb]
    exact ⟨hn',ht,_,hk,ho k hki hkj⟩
  rw [← ha,← hb]
  exact ⟨hn'.symm,ht.symm,_,hk.swap,ho k hki hkj⟩


theorem Approach.pair (h : Approach u x p U)
    (f : Drawn u univ x A B C) (hs : Spaced u univ x)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hg : OnGraph u univ x p)
    (he : EdgeAt (weights (f.frame hs) p) i j) :
    (corner A B C i ∈ U ∨ corner A B C j ∈ U) ∧
    ∃ d, Third u x (corner A B C i) (corner A B C j) d ∧ d ∉ U := by
  obtain ⟨P,hv,ha⟩ := hg
  obtain ⟨_,hm,d,hd,hn⟩ := h.side hv ha (f.edge_not_label hs hp he)
  rcases f.endpoints hs hp hv ha he with ⟨hb,hc⟩|⟨hb,hc⟩
  · rw [hb,hc]
    exact ⟨hm,d,hd,hn⟩
  rw [hb,hc]
  exact ⟨hm.symm,d,hd.swap,hn⟩

variable [DecidableEq L]

theorem open_valence_le_two {I : Type} {S : Finset I} {R : I → Finset L}
    (hs : Spaced u univ x) (hg : OnGraph u univ x p) (hn : ∀ a, p ≠ x a)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (ha : ∀ i ∈ S, Approach u x p (R i)ᶜ) : S.card ≤ 2 := by
  obtain ⟨P,hv,he⟩ := hg
  by_contra! hh
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hh
  obtain ⟨hab,_,c,hc,hc'⟩ := (ha i hi).side hv he hn
  obtain ⟨_,_,d,hd',hd''⟩ := (ha j hj).side hv he hn
  obtain ⟨_,_,e,he',he''⟩ := (ha k hk).side hv he hn
  simp only [mem_compl,not_not] at hc' hd'' he''
  have hcd : c ≠ d := fun eq => disjoint_left.mp (hd i hi j hj hij) hc' (eq.symm ▸ hd'')
  have hce : c ≠ e := fun eq => disjoint_left.mp (hd i hi k hk hik) hc' (eq.symm ▸ he'')
  have hde := hc.two hd' he' hs hab hcd hce
  exact disjoint_left.mp (hd j hj k hk hjk) hd'' (hde.symm ▸ he'')

theorem Claims.unique_of_across {f : Drawn u univ x A B C} {hs : Spaced u univ x}
    (h : Claims A B C (weights (f.frame hs) p) U)
    (hp : p ∈ triangle (x A) (x B) (x C)) (hg : OnGraph u univ x p)
    (ha : (∀ a, p ≠ x a) → Approach u x p Uᶜ) :
    ∃ i, OneAt A B C U i := by
  by_cases hn : ∀ a, p ≠ x a
  · obtain ⟨i,j,he⟩ := f.edge_of_nonlabel hs hp hg (fun a _ => hn a)
    rcases ((ha hn).pair f hs hp hg he).1 with hi|hj
    · exact ⟨j,h.at_one he.symm (mem_compl.mp hi)⟩
    exact ⟨i,h.at_one he (mem_compl.mp hj)⟩
  push_neg at hn
  obtain ⟨a,rfl⟩ := hn
  obtain ⟨i,_,hi⟩ := f.vertex_of_label hs (mem_univ a) hp
  exact ⟨i,h.vertex hi⟩

theorem no_twice_of_across {T : Fin 3 → Plane} {R : Fin 3 → Finset L}
    (f : Drawn u univ x A B C) (hs : Spaced u univ x)
    (hp : ∀ i, T i ∈ triangle (x A) (x B) (x C)) (hg : ∀ i, OnGraph u univ x (T i))
    (ho : ∀ i, OneAt A B C (R i) i)
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (ha : ∀ i, (∀ a, T i ≠ x a) → Approach u x (T i) (R i)ᶜ) :
    NoTwice (weights (f.frame hs) ∘ T) := by
  intro i j hi hj
  have ni := f.edge_not_label hs (hp i) hi
  have nj := f.edge_not_label hs (hp j) hj
  obtain ⟨_,c,hc,hci⟩ := (ha i ni).pair f hs (hp i) (hg i) hi
  obtain ⟨_,d,hd',hdj⟩ := (ha j nj).pair f hs (hp j) (hg j) hj.symm
  simp only [mem_compl,not_not] at hci hdj
  obtain ⟨k,hki,hkj⟩ := third_exists i j
  have hk := f.third hs hki.symm hkj.symm
  have hkc : corner A B C k ≠ c := fun e => hki ((ho i _).mp (e.symm ▸ hci))
  have hkd : corner A B C k ≠ d := fun e => hkj ((ho j _).mp (e.symm ▸ hdj))
  have hcd := hk.two hc hd' hs ((f.corner_inj hs).ne hi.ne) hkc hkd
  exact disjoint_left.mp (hd i j hi.ne) hci (hcd.symm ▸ hdj)

end GP.Even
