import GPEven.Interfaces
import GPEven.Attainment

/-! # What is counted as one shortest network?

For each fixed terminal set, the geometric images attaining the infimum
are exactly the drawings of ordinary minimizing trees on optimal finite
supersets. Both representations give the same subsets of the plane, even
if the original list of rods has interior terminals or redundant vertices.
-/
noncomputable section
namespace GP199
open GP.Even Finset
open scoped Classical

variable {X Y : Finset Plane} {N : Set Plane}

def drawing (G : SimpleGraph ↥Y) : Set Plane :=
  {p | ∃ i j : Y, G.Adj i j ∧ p ∈ segment ℝ i.val j.val}

private theorem drawing_eq {E : Finset (Plane × Plane)} (h : GP.MST.Spanning Y E) :
    drawing (GP.Standard.graph h) = GP.rodUnion E Prod.fst Prod.snd := by
  ext p
  rw [GP.mem_rodUnion]
  constructor
  · rintro ⟨i,j,had,hp⟩
    rcases had with had | had
    · exact ⟨_,had,hp⟩
    exact ⟨_,had,by rw [segment_symm]; exact hp⟩
  rintro ⟨e,he,hp⟩
  obtain ⟨ha,hb⟩ := mem_product.mp (h.valid he)
  exact ⟨⟨_,ha⟩,⟨_,hb⟩,Or.inl he,hp⟩

theorem optimal_iff_tree (hn : 2 ≤ X.card) :
    N ∈ optima X ↔ ∃ (Y : Finset Plane) (G : SimpleGraph ↥Y),
      X ⊆ Y ∧ G.IsTree ∧
      (∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun i j : Y => dist i.val j.val, fun _ _ => dist_comm _ _⟩ e) = M Y ∧
      M Y = S X ∧ N = drawing G := by
  have hx : X.Nonempty := card_pos.mp (by omega)
  constructor
  · rintro ⟨ι,F,a,b,rfl,hc,hs,hr⟩
    obtain ⟨Y,E,hY,he,hl,hp,hw⟩ := actual_plot F a b hc X (fun _ hi => hs hi)
    have hy := hx.mono hY
    obtain ⟨D,t,hD⟩ := GP.MST.extract hy he.subset hl.connected
    have h₁ : S X ≤ M Y := by rw [library_S hx,library_M hy]; exact GP.S_le hY
    have h₂ : M Y ≤ GP.total D id := by rw [library_M hy]; exact GP.M_le t.spanning
    have h₃ := t.total_le hD id
    have h₄ : GP.total E id ≤ S X := hw.trans_eq hr
    have hh := h₄.trans (h₁.trans h₂)
    refine ⟨Y,_,hY,GP.Standard.graph_isTree hy t.spanning,?_,
      le_antisymm (h₂.trans (h₃.trans h₄)) h₁,?_⟩
    · change GP.Standard.length (GP.Standard.graph t.spanning) = M Y
      rw [GP.Standard.graph_length]
      exact le_antisymm (h₃.trans (h₄.trans h₁)) h₂
    rw [drawing_eq]
    exact hp.symm.trans ((plot_of_tree he t hD hh).symm.trans
      (plot_eq_rodUnion t (hn.trans (card_le_card hY)) id))
  rintro ⟨Y,G,hY,ht,hw,hS,rfl⟩
  obtain ⟨E,h,rfl⟩ := GP.Standard.represent ht
  change GP.Standard.length (GP.Standard.graph h) = M Y at hw
  rw [GP.Standard.graph_length] at hw
  have hy := hx.mono hY
  obtain ⟨D,t,hD⟩ := GP.MST.extract hy h.valid h.conn
  have h₁ : GP.total E id ≤ GP.total D id := by
    have h₁ := GP.M_le t.spanning
    rw [library_M hy] at hw
    exact hw.le.trans h₁
  have he : GP.Ends Y E := fun _ hi => mem_product.mp (h.valid hi)
  have htr := plot_of_tree he t hD h₁
  have ha : plot Y D id = GP.rodUnion E Prod.fst Prod.snd := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [plot_eq_rodUnion t (hn.trans (card_le_card hY))]
      intro p hp
      obtain ⟨e,he,hp⟩ := GP.mem_rodUnion.mp hp
      rcases hD e he with h'|h'
      · exact GP.mem_rodUnion.mpr ⟨_,h',hp⟩
      exact GP.mem_rodUnion.mpr ⟨_,h',by rw [segment_symm]; exact hp⟩
    rw [htr]
    exact fun _ hp => Or.inr hp
  rw [drawing_eq,← ha]
  exact ⟨_,D,Prod.fst,Prod.snd,(plot_eq_rodUnion t (hn.trans (card_le_card hY)) id).symm,
    plot_connected t id,fun _ hi => plot_point (hY hi),
    (le_antisymm (t.total_le hD id) h₁).trans (hw.trans hS)⟩

theorem costs_minimum (hn : 2 ≤ X.card) : IsLeast (costs X) (S X) := by
  have hx : X.Nonempty := card_pos.mp (by omega)
  have h : (optima X).Nonempty := by rw [library_optima hx]; exact S_attained hn
  obtain ⟨N,hN⟩ := h
  obtain ⟨Y,_,hy,_,_,hS,_⟩ := (optimal_iff_tree hn).mp hN
  refine ⟨⟨Y,hy,hS⟩,?_⟩
  rintro _ ⟨Z,hZ,rfl⟩
  rw [library_S hx,library_M (hx.mono hZ)]
  exact GP.S_le hZ

end GP199
