import GP.Trial
import GP.Planar
import GP.FacesBase

/-! §5. The straight-line drawing defined by one orientation per true
tight edge. Only the selected support coordinates enter this drawing. -/

noncomputable section
namespace GP
open GP135 Finset

variable {L : Type} {s : Finset L} {E : Finset (L × L)} {u : Ultra L} {x : L → Plane}

theorem Linked.noIsolates (hc : Linked s E) (hm : 2 ≤ s.card) : NoIsolates s E := by
  intro i hi
  by_contra! hn
  obtain ⟨j,hj,hji⟩ := exists_mem_ne (show 1 < s.card from hm) i
  exact hji ((hc (fun a => a = i) (fun e he => iff_of_false (hn e he).1 (hn e he).2)
    i hi j hj).mp rfl)

namespace TightSet

theorem pin (he : TightSet u s x E) {e : L × L} (h : e ∈ E)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (Pin.mk e.1 e.2 t).Valid u s x ∧ (Pin.mk e.1 e.2 t).Open := by
  obtain ⟨ha,hb⟩ := he.1 e h
  have hne := (he.2.1 e h).1
  exact ⟨⟨ha,hb,(he.2.2 _ ha _ hb hne).mpr (.inl h),ht.1.le,ht.2.le⟩,hne,ht⟩

theorem drawing (he : TightSet u s x E) (hx : Spaced u s x) : Drawing s E x := by
  refine ⟨hx.injOn,?_,?_,?_⟩
  · intro e h
    exact ⟨(he.1 _ h).1,(he.1 _ h).2,(he.2.1 _ h).1⟩
  · intro e h i hi t ht
    exact noVertex hx (he.pin h ht).1 (he.pin h ht).2 hi
  · intro e h d hd t ht r hr hu
    rcases planar hx (he.pin h ht).1 (he.pin hd hr).1 (he.pin h ht).2 hu with hp|hp
    · exact congrArg (fun P => (P.a,P.b)) hp
    · have hswap : e = d.swap := congrArg (fun P => (P.a,P.b)) hp
      exact ((he.2.1 d hd).2 (hswap ▸ h)).elim

theorem onGraph (he : TightSet u s x E) {w : Plane} (hw : OnDrawing s E x w) :
    OnGraph u s x w := by
  rcases hw with ⟨i,hi,rfl⟩ | ⟨e,h,t,ht,hp⟩
  · exact ⟨Pin.vertex i,Pin.vertex_valid hi,Pin.vertex_pt _ _⟩
  · exact ⟨_,(he.pin h ht).1,hp⟩

end TightSet

namespace Trial

variable [Fintype L] [DecidableEq L] {r : Trial L}

/-- A sliding leaf witnesses both endpoints of its entire edge.
The hypothesis on C concerns only the marked positions. -/
theorem seesAll (hr : r.Valid u) (hn : r.Trim) (he : TightSet u r.s r.x E)
    {C : Set Plane} (hc : ∀ i ∈ r.K, r.z i ∈ closure C) :
    SeesAll r.s E r.x C := by
  intro a ha
  obtain ⟨i,hi,hie⟩ := hn.used a ha
  have hz : (r.P i).pt r.x ∈ closure C := (hr.placed i hi) ▸ hc i hi
  rcases hn.norm i hi with ⟨b,hb⟩|ho
  · rw [hb] at hie hz
    have hba : b = a := hie.elim id id
    left
    simpa only [Pin.vertex_pt,hba] using hz
  · right
    have hp := hr.pin i hi
    rcases (he.2.2 _ hp.1 _ hp.2.1 ho.1).mp hp.2.2.1 with h|h
    · exact ⟨_,h,hie,_,ho.2,hz⟩
    · refine ⟨_,h,hie.symm,_,ho.rev.2,?_⟩
      change (r.P i).rev.pt r.x ∈ closure C
      rwa [Pin.rev_pt]

end Trial
end GP
