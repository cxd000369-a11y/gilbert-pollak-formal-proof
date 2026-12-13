import GPEven.ContactProblem
import GPEven.EveryNetwork
import GPEven.PassageOptimization

/-! Translation of the geometric comparison into the independent statement P. -/

noncomputable section
namespace GP199
open Finset GP.Even

theorem theoremP : P := by
  intro I ι κ _ _ d τ s W x hn hd hr hτ _hs hx hw K U a b t hg hj hc hp F y z N hl hv
  let u := ofPositive d hd
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have h : u.Feasible τ := (library_admissible u τ).mp hτ
  have he : 1 ≤ u.rho := by
    rw [← library_rho u (by omega)]
    exact hr.ge
  let pin : ι → GP.Pin I := fun i => ⟨a i,b i,t i⟩
  have hnet := every_network (s := s) (x := x) (W := W) hn he h hx hw K U pin hg hj hc hp
    F y z hl hv
  have hrule : bound h.priced + (∑ i ∈ K, edgeF u h.priced W (pin i) (U i)) =
      Contact.demand d τ W K U a b t := by
    unfold bound edgeF ell
    rw [h.priced_H]
    rfl
  rw [hrule] at hnet
  have hgraph : Contact.graph d s x = {p | GP.OnGraph u s x p} := by
    ext p
    constructor
    · rintro ⟨i,hi,j,hj,hij,hm⟩
      rw [segment_eq_image_lineMap] at hm
      obtain ⟨r,hr,heq⟩ := hm
      exact ⟨⟨i,j,r⟩,⟨hi,hj,hij,hr⟩,heq⟩
    · rintro ⟨p,⟨ha,hb,hab,ht⟩,rfl⟩
      exact ⟨p.a,ha,p.b,hb,hab,by rw [segment_eq_image_lineMap]; exact ⟨p.t,ht,rfl⟩⟩
  refine ⟨hnet.1,fun ht => ?_⟩
  obtain ⟨hsub,hfin⟩ := hnet.2 ht
  refine ⟨?_,by rw [hgraph]; exact hfin⟩
  intro p hm
  rcases hsub hm with hG | ⟨i,j,k,hf,hcrit,ht⟩
  · left
    rw [hgraph]
    exact hG
  · exact Or.inr ⟨i,hf.ma,j,hf.mb,k,hf.mc,hf.ne,hf.short,hf.legs,hf.ab,hf.ac,hf.bc,
      hcrit.1,hcrit.2,ht⟩

end GP199
