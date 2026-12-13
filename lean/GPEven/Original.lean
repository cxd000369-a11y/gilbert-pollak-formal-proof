import GPEven.Actual
import GPEven.Sample

/-! Original terminals are exactly the marks, with multiplicity one.
The support cardinality and trial labels are unrelated to the number of
auxiliary points in the network. -/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {x : L → Plane} {r : Trial L}

structure Original (u : Ultra L) (x : L → Plane) (r : Trial L) : Prop extends r.Valid u where
  full : r.s = univ
  placement : r.x = x
  singleton : ∀ i ∈ r.K, ∃ a, r.P i = Pin.vertex a ∧ r.B i = {a}

theorem Original.fees (h : Original u x r) (v : Ultra L) : R u v univ r = bound v := by
  unfold R
  rw [add_eq_left]
  apply sum_eq_zero
  intro i hi
  obtain ⟨a,hp,hb⟩ := h.singleton _ hi
  rw [hp,hb,edgeF_vertex_singleton]

theorem Original.mark (h : Original u x r) (a : L) :
    ∃ i ∈ r.K, r.P i = Pin.vertex a ∧ r.B i = {a} ∧ r.z i = x a := by
  have ha : a ∈ r.K.biUnion r.B := h.cover.symm ▸ mem_univ _
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp ha
  obtain ⟨b,hb,hg⟩ := h.singleton i hi
  rw [hg,mem_singleton] at hh
  subst b
  exact ⟨_,hi,hb,hg,by rw [h.placed _ hi,hb,Pin.vertex_pt,h.placement]⟩

theorem Original.nodes (h : Original u x r) : univ.image x ⊆ r.V.image r.z := by
  intro p hp
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,_,_,hz⟩ := h.mark a
  exact mem_image.mpr ⟨_,h.sub hi,hz⟩

theorem graph_S_le {ι : Type} {V : Finset ι} {E : Finset (ι × ι)} {z : ι → Plane}
    {X : Finset Plane} (hn : V.Nonempty) (he : Ends V E) (hl : Linked V E)
    (hx : X ⊆ V.image z) : S X ≤ total E z := by
  obtain ⟨T,t,hs⟩ := extract (hn.image z) (he.remap z).subset (hl.remap z).connected
  exact (S_le hx).trans ((M_le t.spanning).trans
    ((t.total_le hs id).trans (total_remap_le _ _ _)))

theorem Original.S_le (h : Original u x r) : S (univ.image x) ≤ r.T :=
  graph_S_le (h.marked.mono h.sub) h.ends h.link h.nodes

theorem Original.inj (h : Original u x r) : Set.InjOn r.z (↑r.K : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨a,ha,ha'⟩ := h.singleton i hi
  obtain ⟨b,hb,hb'⟩ := h.singleton j hj
  rw [h.placed _ hi,h.placed _ hj,ha,hb,Pin.vertex_pt,Pin.vertex_pt] at he
  have hh := h.spaced.injOn (h.pin _ hi).1 (h.pin _ hj).1
  rw [ha,hb] at hh
  have hab : a = b := hh he
  by_contra hij
  have hd := h.disj i hi j hj hij
  rw [ha',hb',disjoint_singleton] at hd
  exact hd hab

theorem Original.card (h : Original u x r) : r.k = Fintype.card L := by
  have hc := card_biUnion h.disj
  rw [h.cover,card_univ] at hc
  rw [sum_congr (g := fun _ => 1) rfl (fun i hi => by
    obtain ⟨a,_,hb⟩ := h.singleton _ hi
    rw [hb,card_singleton])] at hc
  simpa [Trial.k] using hc.symm

theorem original_of_graph [Nonempty L] (hx : Spaced u univ x) {V : Finset Plane}
    {E : Finset (Plane × Plane)} (hs : univ.image x ⊆ V) (he : Ends V E) (hl : Linked V E) :
    ∃ r, Original u x r ∧ trace r = plot V E id ∧ r.T = total E id ∧
      r.V = range V.card ∧ Set.InjOn r.z (↑r.V : Set ℕ) := by
  classical
  obtain ⟨φ,z,hz,hφ,hn⟩ := finite_numbering V
  let m := φ ∘ x
  have hv (a : L) : x a ∈ V := hs (mem_image_of_mem x (mem_univ a))
  have hm : Function.Injective m :=
    fun a b h => hx.injOn (mem_univ a) (mem_univ b) (hφ (hv a) (hv b) h)
  let l := Function.invFun m
  have hleft : Function.LeftInverse l m := Function.leftInverse_invFun hm
  let r : Trial L := ⟨V.image φ,remap φ E,univ.image m,fun i => {l i},
    fun i => Pin.vertex (l i),univ,x,z⟩
  refine ⟨r,⟨?_,rfl,rfl,fun i _ => ⟨l i,rfl,rfl⟩⟩,?_,?_,hn,?_⟩
  · refine ⟨he.remap _,hl.remap _,image_subset_iff.mpr (fun a _ =>
      mem_image_of_mem φ (hv a)),univ_nonempty.image _,fun _ _ => singleton_nonempty _,
      ?_,?_,hx,fun _ _ => Pin.vertex_valid (mem_univ _),?_⟩
    · intro i hi j hj hij
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      change Disjoint ({l (m a)} : Finset L) {l (m b)}
      rw [hleft a,hleft b,disjoint_singleton]
      exact mt (congrArg m) hij
    · apply eq_univ_of_forall
      intro a
      refine mem_biUnion.mpr ⟨m a,mem_image_of_mem _ (mem_univ _),?_⟩
      change a ∈ ({l (m a)} : Finset L)
      rw [hleft a]
      exact mem_singleton_self _
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      change z (m a) = (Pin.vertex (l (m a))).pt x
      rw [hleft a,Pin.vertex_pt]
      exact hz _ (hv a)
  · change plot (V.image φ) (remap φ E) z = _
    rw [plot_image]
    exact plot_congr he hz
  · change total (remap φ E) z = _
    rw [total_remap he hφ]
    exact sum_congr rfl fun e he' => congrArg₂ dist (hz _ (he e he').1) (hz _ (he e he').2)
  · intro i hi j hj heq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact congrArg φ ((hz _ ha).symm.trans (heq.trans (hz _ hb)))

theorem original_of_union [Nonempty L] (hx : Spaced u univ x)
    {ι : Type} (F : Finset ι) (a b : ι → Plane) (hc : IsConnected (rodUnion F a b))
    (hs : ∀ p ∈ univ.image x, p ∈ rodUnion F a b) :
    ∃ r, Original u x r ∧ trace r = rodUnion F a b ∧ r.T ≤ ∑ i ∈ F, dist (a i) (b i) ∧
      Set.InjOn r.z (↑r.V : Set ℕ) := by
  obtain ⟨V,E,hV,he,hl,hN,ht⟩ := actual_plot F a b hc _ hs
  obtain ⟨r,h,hp,ht',_,hinj⟩ := original_of_graph hx hV he hl
  exact ⟨r,h,hp.trans hN,ht'.trans_le ht,hinj⟩

theorem original_of_optimum [Nonempty L] (hx : Spaced u univ x)
    {N : Set Plane} (h : OptNetwork (univ.image x) N) :
    ∃ r, Original u x r ∧ trace r = N ∧ r.T = S (univ.image x) ∧
      Set.InjOn r.z (↑r.V : Set ℕ) := by
  obtain ⟨ι,F,a,b,rfl,hc,hs,ht⟩ := h
  obtain ⟨r,h,hp,hl,hi⟩ := original_of_union hx F a b hc (fun _ h => hs h)
  exact ⟨r,h,hp,le_antisymm (hl.trans_eq ht) h.S_le,hi⟩

end GP.Even
