import GP.FacesCount

/-!
A direct Euler lower bound using linear algebra. A flow is recovered
from the divergences at all vertices except one and differences of its
ray counts against a reference label. If all measurements vanish, the
flow is a circulation and the jump at each edge forces its value to
vanish. The codomain dimension is m - 1 plus the number of retained
labels minus one.
-/

noncomputable section
namespace GP.Wind.Chart
open GP135 Finset
open scoped Classical

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {x : L → Plane}
variable (D : Chart s E x)

def sample (A : Tag s E) : Plane :=
  if h : (D.carrier A).Nonempty then h.choose else 0

theorem sample_tag {A : Tag s E} (ha : A ∈ D.significant) :
    D.tag (D.sample A) = A := by
  obtain ⟨⟨e,b⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have h := D.carrier_end e b (.inl rfl)
  obtain ⟨z,_,hz⟩ := mem_closure_iff_nhds.mp h Set.univ Filter.univ_mem
  have hn : (D.carrier (D.side (e,b))).Nonempty := ⟨z,hz⟩
  rw [sample,dif_pos hn]
  exact hn.choose_spec.2

def measurements (i : L) (A : Tag s E) :
    (↥E → ℝ) →ₗ[ℝ] ((↥(s.erase i) → ℝ) × (↥(D.significant.erase A) → ℝ)) where
  toFun f := (fun j => div E f j.val, fun B =>
    weight E x D.c (D.sample B.val) f - weight E x D.c (D.sample A) f)
  map_add' f g := by
    apply Prod.ext <;> funext j
    · exact div_add f g j.val
    · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,weight_add]
      ring
  map_smul' r f := by
    apply Prod.ext <;> funext j
    · exact div_smul f r j.val
    · simp only [RingHom.id_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,weight_smul]
      ring

theorem measurements_injective {i : L} {A : Tag s E} (hi : i ∈ s)
    (ha : A ∈ D.significant) : Function.Injective (D.measurements i A) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hd (j : L) (hj : j ∈ s.erase i) : div E f j = 0 :=
    congrFun (congrArg Prod.fst hf) ⟨j,hj⟩
  have hb (j : L) (hj : j ∈ s) : div E f j = 0 := by
    by_cases hji : j = i
    · subst j
      have hsum := div_total D.G f
      rw [← sum_erase_add _ _ hi,sum_eq_zero hd,zero_add] at hsum
      exact hsum
    exact hd j (mem_erase.mpr ⟨hji,hj⟩)
  let g : Flow s E := ⟨f,hb⟩
  have key (B : Tag s E) (hB : B ∈ D.significant) : B.1 g = A.1 g := by
    by_cases heq : B = A
    · rw [heq]
    have hzero : weight E x D.c (D.sample B) f - weight E x D.c (D.sample A) f = 0 :=
      congrFun (congrArg Prod.snd hf) ⟨B,mem_erase.mpr ⟨heq,hB⟩⟩
    have he : (D.tag (D.sample B)).1 g = (D.tag (D.sample A)).1 g := sub_eq_zero.mp hzero
    rwa [D.sample_tag hB,D.sample_tag ha] at he
  funext e
  apply D.jump_zero e g
  by_cases heq : D.side (e,true) = D.side (e,false)
  · rw [heq]
  exact (key _ (D.active_significant e true heq)).trans
    (key _ (D.active_significant e false heq)).symm

theorem euler_lower {i : L} {A : Tag s E} (hi : i ∈ s)
    (ha : A ∈ D.significant) : E.card + 2 ≤ s.card + D.significant.card := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := D.measurements i A) (D.measurements_injective hi ha)
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
  have hs := card_erase_add_one hi
  have ht := card_erase_add_one ha
  omega

/-- Sum the minimum contributions of all labels except one. -/
theorem count_except {A : Tag s E} (ha : A ∈ D.significant) :
    3 * D.significant.card + D.degree A ≤ 2 * E.card + 3 := by
  have htot := D.total_degree D.significant
  have hsum : ∑ _B ∈ D.significant.erase A, 3 ≤
      ∑ B ∈ D.significant.erase A, D.degree B := by
    refine sum_le_sum fun B hB => ?_
    exact D.significant_iff.mp (mem_of_mem_erase hB)
  rw [sum_const,smul_eq_mul] at hsum
  rw [← sum_erase_add _ _ ha] at htot
  have ht := card_erase_add_one ha
  omega

theorem count_except_two {A B : Tag s E} (ha : A ∈ D.significant)
    (hb : B ∈ D.significant) (hne : A ≠ B) :
    3 * D.significant.card + D.degree A + D.degree B ≤ 2 * E.card + 6 := by
  have hb' : B ∈ D.significant.erase A := mem_erase.mpr ⟨hne.symm,hb⟩
  have htot := D.total_degree D.significant
  have hsum : ∑ _C ∈ (D.significant.erase A).erase B, 3 ≤
      ∑ C ∈ (D.significant.erase A).erase B, D.degree C := by
    refine sum_le_sum fun C hC => ?_
    exact D.significant_iff.mp (mem_of_mem_erase (mem_of_mem_erase hC))
  rw [sum_const,smul_eq_mul] at hsum
  rw [← sum_erase_add _ _ ha,← sum_erase_add _ _ hb'] at htot
  have ht := card_erase_add_one ha
  have hu := card_erase_add_one hb'
  omega

theorem one_face (hm : 3 ≤ s.card) (hi : NoIsolates s E)
    {A : Tag s E} (hA : ∀ i ∈ s, x i ∈ closure (D.carrier A)) :
    E.card + 3 ≤ 2 * s.card := by
  obtain ⟨i,h⟩ := card_pos.mp ((by decide : 0 < 3).trans_le hm)
  have hdeg := D.degree_of_closure hi (Subset.refl s) hA
  have ha := D.significant_iff.mpr (hm.trans hdeg)
  have hr := D.euler_lower h ha
  have hc := D.count_except ha
  omega

theorem two_faces (hm : 3 ≤ s.card) (hi : NoIsolates s E)
    {A B : Tag s E} (hA : ∀ i ∈ s, x i ∈ closure (D.carrier A))
    {w : Finset L} (hw : w ⊆ s) (hB : ∀ i ∈ w, x i ∈ closure (D.carrier B))
    (hne : A ≠ B) : E.card + w.card ≤ 2 * s.card := by
  by_cases hsmall : w.card ≤ 3
  · have hc := D.one_face hm hi hA
    omega
  obtain ⟨i,h⟩ := card_pos.mp ((by decide : 0 < 3).trans_le hm)
  have hdeg := D.degree_of_closure hi (Subset.refl s) hA
  have hdeg' := D.degree_of_closure hi hw hB
  have ha := D.significant_iff.mpr (hm.trans hdeg)
  have hb := D.significant_iff.mpr ((le_of_not_ge hsmall).trans hdeg')
  have hr := D.euler_lower h ha
  have hc := D.count_except_two ha hb hne
  omega

end GP.Wind.Chart
