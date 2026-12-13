import GP.FacesVertex

/-!
Incidence and side counts. Only labels having at least three sides
need to be retained for the linear rank argument. An edge joining
different labels contributes to two retained labels. The two sides
of a bridge are still counted separately whenever its label is used.
-/

noncomputable section
namespace GP.Wind
open GP135 Finset
open scoped Classical

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}

theorem two_ends (G : Drawing s E x) {e d : ↥E}
    (h₁ : Touch e.val.1 d) (h₂ : Touch e.val.2 d) : d = e := by
  have hn := (G.ends _ e.property).2.2
  have ht : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  apply Subtype.ext
  apply G.noCross _ d.property _ e.property _ ht _ ht
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact False.elim (hn (h₁.symm.trans h₂))
  · rw [h₁,h₂]
  · simp only [h₁,h₂,AffineMap.lineMap_apply_module,show (1:ℝ)-1/2=1/2 by norm_num,add_comm]
  · exact False.elim (hn (h₁.symm.trans h₂))

namespace Chart
variable (D : Chart s E x)

def degree (A : Tag s E) : ℕ := (univ.filter fun p => D.side p = A).card

def localDegree (A : Tag s E) (i : L) : ℕ := (univ.filter (D.Hit A i)).card

def significant : Finset (Tag s E) :=
  (univ.image D.side).filter fun A => 3 ≤ D.degree A

theorem significant_iff {A : Tag s E} : A ∈ D.significant ↔ 3 ≤ D.degree A := by
  rw [significant,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  unfold degree at h
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) h)
  exact mem_image.mpr ⟨p,mem_univ _,(mem_filter.mp hp).2⟩

theorem total_degree (T : Finset (Tag s E)) :
    ∑ A ∈ T, D.degree A ≤ 2 * E.card := by
  unfold degree
  rw [sum_card_fiberwise_eq_card_filter]
  apply le_trans (card_filter_le _ _)
  simp [Fintype.card_prod,mul_comm]

theorem incidence (p : ↥E × Bool) (A : Tag s E) :
    (∑ i ∈ s, if D.Hit A i p then 1 else 0) = if D.side p = A then 2 else (0:ℕ) := by
  by_cases h : D.side p = A
  · obtain ⟨ha,hb,hn⟩ := D.G.ends _ p.1.property
    have hsum (i : L) :
        (if D.Hit A i p then 1 else 0) =
          (if p.1.val.1 = i then 1 else 0) + (if p.1.val.2 = i then 1 else (0:ℕ)) := by
      by_cases hi : p.1.val.1 = i
      · have hj : p.1.val.2 ≠ i := fun heq => hn (hi.trans heq.symm)
        simp [Hit,Touch,h,hi,hj]
      · simp [Hit,Touch,h,hi]
    simp_rw [hsum]
    simp [sum_add_distrib,ha,hb,h]
  · simp [Hit,h]

theorem incidence_count (A : Tag s E) :
    ∑ i ∈ s, D.localDegree A i = 2 * D.degree A := by
  simp only [localDegree,degree,card_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [D.incidence]
  split <;> simp

theorem degree_of_closure (iso : NoIsolates s E)
    {w : Finset L} (hw : w ⊆ s) {A : Tag s E}
    (hA : ∀ i ∈ w, x i ∈ closure (D.carrier A)) :
    w.card ≤ D.degree A := by
  have key (i : L) (hi : i ∈ w) : 2 ≤ D.localDegree A i := by
    obtain ⟨e,he,hie⟩ := iso i (hw hi)
    obtain ⟨p,q,hpq,hp,hq⟩ := D.two_at (hw hi) ⟨⟨e,he⟩,hie⟩ (hA i hi)
    exact one_lt_card.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,q,
      mem_filter.mpr ⟨mem_univ _,hq⟩,hpq⟩
  have hcount := (sum_le_sum key).trans
    (sum_le_sum_of_subset (f := D.localDegree A) hw)
  rw [D.incidence_count,sum_const,smul_eq_mul] at hcount
  omega

theorem other_side (e : ↥E) (b : Bool)
    (hd : D.side (e,true) ≠ D.side (e,false))
    {i : L} (hi : i ∈ s) (hie : Touch i e) :
    ∃ p : ↥E × Bool, p.1 ≠ e ∧ D.Hit (D.side (e,b)) i p := by
  obtain ⟨p,q,hpq,hp,hq⟩ := D.two_at hi ⟨e,hie⟩ (D.carrier_end e b hie)
  by_cases he : p.1 = e
  · refine ⟨q,fun he' => hpq ?_,hq⟩
    apply Prod.ext (he.trans he'.symm)
    have heq : D.side (e,p.2) = D.side (e,q.2) := by
      rw [show (e,p.2) = p from Prod.ext he.symm rfl,
        show (e,q.2) = q from Prod.ext he'.symm rfl,hp.1,hq.1]
    cases hp' : p.2 <;> cases hq' : q.2
    · rfl
    · exact False.elim (hd (by rw [hp',hq'] at heq; exact heq.symm))
    · exact False.elim (hd (by rw [hp',hq'] at heq; exact heq))
    · rfl
  exact ⟨p,he,hp⟩

theorem active_significant (e : ↥E) (b : Bool)
    (hd : D.side (e,true) ≠ D.side (e,false)) :
    D.side (e,b) ∈ D.significant := by
  obtain ⟨hi,hj,_⟩ := D.G.ends _ e.property
  obtain ⟨p,hp,hpi⟩ := D.other_side e b hd hi (.inl rfl)
  obtain ⟨q,hq,hqj⟩ := D.other_side e b hd hj (.inr rfl)
  have hpq : p ≠ q := by
    rintro rfl
    exact hp (two_ends D.G hpi.2 hqj.2)
  have hep : (e,b) ≠ p := fun he => hp (congrArg Prod.fst he.symm)
  have heq : (e,b) ≠ q := fun he => hq (congrArg Prod.fst he.symm)
  apply D.significant_iff.mpr
  apply le_trans _ (card_le_card (s := {(e,b),p,q}) ?_)
  · simp [hep,heq,hpq]
  intro r hr
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · rfl
  · exact hpi.1
  · exact hqj.1

end Chart
end GP.Wind
