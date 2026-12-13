import GPEven.SubdivideGraph
import GP.MotionReady

/-! Returning from the auxiliary subdivision set to the original marks. -/

noncomputable section
namespace GP.Even
open GP135 Finset MST

variable {L : Type} [Fintype L] [DecidableEq L] {u : Ultra L}
    {x : L → Plane} {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {z : ℕ → Plane} {r : Trial L}

theorem original_on [Nonempty L] (hx : Spaced u univ x)
    (ht : GTree V E) (hs : univ.image x ⊆ V.image z) :
    ∃ r, Original u x r ∧ r.V = V ∧ r.E = E ∧ r.z = z := by
  have hh (a : L) : ∃ i ∈ V, z i = x a := mem_image.mp (hs (mem_image_of_mem x (mem_univ a)))
  choose m hm hz using hh
  have hmi : Function.Injective m := by
    intro a b he
    apply hx.injOn (mem_univ a) (mem_univ b)
    rw [← hz a,← hz b,he]
  let l := Function.invFun m
  have hl : Function.LeftInverse l m := Function.leftInverse_invFun hmi
  let r : Trial L := ⟨V,E,univ.image m,fun i => {l i},fun i => Pin.vertex (l i),univ,x,z⟩
  refine ⟨r,⟨?_,rfl,rfl,fun i _ => ⟨l i,rfl,rfl⟩⟩,rfl,rfl,rfl⟩
  refine ⟨ht.rodEnds,ht.connected.linked,image_subset_iff.mpr (fun a _ => hm a),
    univ_nonempty.image m,fun _ _ => singleton_nonempty _,?_,?_,hx,fun _ _ =>
      Pin.vertex_valid (mem_univ _),?_⟩
  · intro i hi j hj hij
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    change Disjoint ({l (m a)} : Finset L) {l (m b)}
    rw [hl a,hl b,disjoint_singleton]
    exact mt (congrArg m) hij
  · apply eq_univ_of_forall
    intro a
    exact mem_biUnion.mpr ⟨m a,mem_image_of_mem _ (mem_univ _),
      mem_singleton.mpr (hl a).symm⟩
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  change z (m a) = (Pin.vertex (l (m a))).pt x
  rw [hl a,Pin.vertex_pt,hz a]

/-- All comparisons may forget auxiliary graph contacts. -/
theorem Original.short (h : Original u x r) (hl : r.T = S (univ.image x)) :
    Short r.K r.z r.T := by
  have hn : (univ.image x).Nonempty := by
    obtain ⟨i,hi⟩ := h.marked
    obtain ⟨a,_⟩ := h.singleton i hi
    exact ⟨_,mem_image_of_mem x (mem_univ a)⟩
  rw [hl]
  apply short_of_covered hn
  intro p hp
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,_,_,hz⟩ := h.mark a
  exact mem_image.mpr ⟨_,hi,hz⟩

theorem Original.no_leaf (h : Original u x r) (hl : r.T = S (univ.image x))
    (ht : GTree r.V r.E) (hz : Set.InjOn r.z r.V) :
    ∀ i ∈ r.I, 2 ≤ (neighbors r.E i).card := by
  intro i hi
  obtain ⟨hvi,hki⟩ := mem_sdiff.mp hi
  have hcv : 2 ≤ r.V.card := by
    have hh := card_pos.mpr (h.marked.mono (subset_erase.mpr ⟨h.sub,hki⟩))
    have := card_erase_add_one hvi
    omega
  have hp := ht.degree_pos hcv hvi
  by_contra! hn
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (neighbors r.E i).card = 1 by omega)
  have hjm : j ∈ neighbors r.E i := by simp [hj]
  have hji := ne_of_mem_of_not_mem hjm (ht.not_mem_neighbors i)
  let y := Function.update r.z i (r.z j)
  have he (k : ℕ) (hk : k ≠ i) : y k = r.z k := Function.update_of_ne hk _ _
  have hi' : y i = r.z j := Function.update_self _ _ _
  have hd : dist (y i) (y j) < dist (r.z i) (r.z j) := by
    rw [hi',he _ hji,dist_self]
    exact dist_pos.mpr fun e => hji (hz (ht.neighbor_mem hjm) hvi e.symm)
  have hle := h.short hl _ _ y h.sub h.ends h.link
    (fun k hk => he k (ne_of_mem_of_not_mem hk hki))
  exact (not_lt_of_ge hle) (Trial.shorter_leaf hj he hd)

end GP.Even
