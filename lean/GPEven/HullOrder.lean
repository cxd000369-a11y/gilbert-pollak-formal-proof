import GPEven.HullLine

/-!
# Choosing the order of four wall labels

For a nonflat quadruple one can arrange that the three signed areas
containing the first point are positive. First find a line through two
labels with both others strictly on one side. Then distinguish its
endpoints by the line through the remaining pair. No strict convexity is
assumed in this ordering step.
-/
noncomputable section
namespace GP.Even.Rim
open GP135 Motion Hull Finset

theorem area_sum (a b c d : Plane) :
    area a b c = area b c d - area a c d + area a b d := by
  simp only [area,cross,PiLp.sub_apply]
  ring

theorem area_vector (a b c d : Plane) :
    area a c d • (b-c) + area a b c • (d-c) = area b c d • (a-c) := by
  ext i
  simp only [area,cross,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> ring

variable {L : Type} [DecidableEq L] {s Q : Finset L} {x : L → Plane}
  {a b c d : L} {z : Plane}

theorem four_distinct (hc : Q.card = 4) (he : Q = {a,b,c,d}) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rw [he] at hc
  have h2 : ({c,d} : Finset L).card ≤ 2 := (card_insert_le c {d}).trans (by simp)
  have h3 := (card_insert_le b ({c,d} : Finset L))
  have h4 := (card_insert_le a ({b,c,d} : Finset L))
  have h3' : ({b,c,d} : Finset L).card = 3 := by omega
  have h2' : ({c,d} : Finset L).card = 2 := by omega
  have ha : a ∉ ({b,c,d} : Finset L) := by
    intro h
    rw [insert_eq_of_mem h] at hc
    omega
  have hb : b ∉ ({c,d} : Finset L) := by
    intro h
    rw [insert_eq_of_mem h] at h3'
    omega
  have hh : c ≠ d := by rintro rfl; simp at h2'
  simp only [mem_insert,mem_singleton,not_or] at ha hb
  exact ⟨ha.1,ha.2.1,ha.2.2,hb.1,hb.2,hh⟩

theorem four_labels (hc : Q.card = 4) : ∃ a b c d, Q = {a,b,c,d} := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
  have h3 := card_erase_add_one ha
  obtain ⟨b,c,d,_,_,_,he⟩ := card_eq_three.mp (show (Q.erase a).card = 3 by omega)
  exact ⟨a,b,c,d,by rw [← he,insert_erase ha]⟩

def Wedge (Q : Finset L) (x : L → Plane) : Prop :=
  ∃ a b c d, Q = {a,b,c,d} ∧ 0 < area (x a) (x b) (x c) ∧
    0 < area (x a) (x b) (x d) ∧ 0 < area (x a) (x c) (x d)

theorem wedge_of_pair (hc : Q.card = 4) (hx : Set.InjOn x Q) (he : Q = {a,b,c,d})
    (h₁ : 0 < area (x a) (x b) (x c)) (h₂ : 0 < area (x a) (x b) (x d)) :
    Wedge Q x := by
  rcases lt_trichotomy (area (x a) (x c) (x d)) 0 with hn|hn|hn
  · exact ⟨a,b,d,c,by rw [he,pair_comm c d],h₂,h₁,by rw [swap]; exact neg_pos.mpr hn⟩
  · rcases lt_trichotomy (area (x b) (x c) (x d)) 0 with hh|hh|hh
    · refine ⟨b,d,c,a,?_,?_,?_,?_⟩
      · ext i; simp only [he,mem_insert,mem_singleton]; tauto
      · rw [swap]; exact neg_pos.mpr hh
      · rwa [← cycle]
      rwa [← cycle]
    · have h := area_vector (x a) (x b) (x c) (x d)
      rw [hn,hh,zero_smul,zero_smul,zero_add] at h
      have hne := (four_distinct hc he).2.2.2.2.2
      have heq := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left h₁.ne')
      exact (hne (hx (by simp [he]) (by simp [he]) heq.symm)).elim
    refine ⟨b,c,d,a,?_,hh,?_,?_⟩
    · ext i; simp only [he,mem_insert,mem_singleton]; tauto
    · rwa [← cycle]
    rwa [← cycle]
  exact ⟨a,b,c,d,he,h₁,h₂,hn⟩

theorem wedge_of_tri (hc : Q.card = 4) (hx : Set.InjOn x Q) (he : Q = {a,b,c,d})
    (h : 0 < area (x a) (x b) (x c)) : Wedge Q x := by
  by_cases h₁ : 0 < area (x a) (x b) (x d)
  · exact wedge_of_pair hc hx he h h₁
  by_cases h₂ : 0 < area (x b) (x c) (x d)
  · apply wedge_of_pair hc hx (a := b) (b := c) (c := a) (d := d) _ _ h₂
    · ext i; simp only [he,mem_insert,mem_singleton]; tauto
    rwa [← cycle]
  have h₃ : 0 < area (x c) (x a) (x d) := by
    rw [cycle,swap]
    linarith only [area_sum (x a) (x b) (x c) (x d),h,h₁,h₂]
  apply wedge_of_pair hc hx (a := c) (b := a) (c := b) (d := d) _ _ h₃
  · ext i; simp only [he,mem_insert,mem_singleton]; tauto
  rwa [cycle]

theorem wedge_of_nonzero (hc : Q.card = 4) (hx : Set.InjOn x Q) (he : Q = {a,b,c,d})
    (h : area (x a) (x b) (x c) ≠ 0) : Wedge Q x := by
  rcases lt_or_gt_of_ne h with hn|hp
  · exact wedge_of_tri hc hx (a := a) (b := c) (c := b) (d := d)
      (by rw [he,insert_comm b c]) (by rw [swap]; exact neg_pos.mpr hn)
  exact wedge_of_tri hc hx he hp

theorem wedge (hc : (wall s x).card = 4) (hx : Set.InjOn x s) (hz : InsideAll s x z) :
    Wedge (wall s x) x := by
  obtain ⟨a,b,c,d,he⟩ := four_labels hc
  have h : Set.InjOn x (wall s x) := fun _ h _ h' => hx (wall_subset _ _ h) (wall_subset _ _ h')
  by_cases h₁ : area (x a) (x b) (x c) = 0
  · by_cases h₂ : area (x a) (x b) (x d) = 0
    · have hn := (four_distinct hc he).1
      have hne : x a ≠ x b := fun heq => hn (h (by simp [he]) (by simp [he]) heq)
      exfalso
      apply line_not_flat hz hne
      intro k hk
      simp only [he,mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> simp [h₁,h₂]
    exact wedge_of_nonzero hc h (d := c) (by rw [he,pair_comm c d]) h₂
  exact wedge_of_nonzero hc h he h₁

end GP.Even.Rim
