import GPEven.ExtMergeCols

/-! # Total three-way merge bound, including the pair blocks (Lemma 8) -/

noncomputable section
namespace GP.Even.Frame
open Finset

variable {L : Type} [DecidableEq L] [Fintype L]
variable {A B C : L} {X Y Z W : Finset L} {R : Frame L}

omit [Fintype L] in
theorem Valid.all_le (h : R.Valid A B C) (s : Disjoint X Y)
    (ha : A ∈ X) (hb : B ∈ X) (hc : C ∈ X) (hw : chi W Y = 1) :
    R.noHit W X ≤ R.noHit W Y := by
  have da := h.ja.dom ha s
  have db := h.jb.dom hb s
  have dc := h.jc.dom hc s
  have dp := h.pa.dom ha s
  have dq := h.pb.dom hb s
  unfold noHit noAngle
  rw [hw,if_neg one_ne_zero]
  split
  · exact le_max_left _ _
  · exact max_le_max le_rfl (max_le_max (R.colA.M_anti da (add_le_add db dc))
      (max_le_max (R.colB.M_anti db (add_le_add da dc))
      (R.colC.M_anti dc (add_le_add (add_le_add (add_le_add da db) dp) dq))))

theorem Valid.one (h : R.Valid A B C) (hw : W.card % 2 = 0) (s : Part3 X Y Z)
    (ha : A ∈ X) (hb : B ∈ X) (hc : C ∈ X) :
    1 ≤ R.K A B C W X + R.K A B C W Y + R.K A B C W Z + R.loss X Y Z := by
  simp only [K,byCorners,ha,hb,hc,s.cross ha,s.cross hb,s.cross hc,
    s.flip.cross ha,s.flip.cross hb,s.flip.cross hc,if_true,if_false]
  have hn := h.loss_nonneg X Y Z
  have ny := R.noHit_nonneg W Y
  have nz := R.noHit_nonneg W Z
  rcases s.parity hw with ⟨hx,_,_⟩|⟨_,hy,_⟩|⟨_,_,hz⟩|⟨hx,_,_⟩
  · have he : R.noHit W X = 0 := by simp [noHit,noAngle,hx]
    linarith only [he,hn,ny,nz]
  · linarith only [h.all_le s.xy ha hb hc hy,hn,nz]
  · linarith only [h.all_le s.xz ha hb hc hz,hn,ny]
  · have he : R.noHit W X = 0 := by simp [noHit,noAngle,hx]
    linarith only [he,hn,ny,nz]

theorem Valid.three (h : R.Valid A B C) (hw : W.card % 2 = 0) (s : Part3 X Y Z)
    (ha : A ∈ X) (hb : B ∈ Y) (hc : C ∈ Z) :
    1 ≤ R.K A B C W X + R.K A B C W Y + R.K A B C W Z + R.loss X Y Z := by
  have px := h.full (U:=X) (by simp [bit,ha,s.swap.cross hb])
  have py := h.full (U:=Y) (by simp [bit,hb,s.cross ha])
  have pz := R.pa.loss_eq px.1 py.1 (h.pa.hi Z)
  have qz := R.pb.loss_eq px.2 py.2 (h.pb.hi Z)
  have hp : R.pa.val Z + R.pb.val Z ≤ R.loss X Y Z := by
    unfold loss
    linarith only [pz,qz,h.ja.loss_nonneg X Y Z,h.jb.loss_nonneg X Y Z,h.jc.loss_nonneg X Y Z]
  have hn := h.loss_nonneg X Y Z
  simp only [K,byCorners,ha,hb,hc,s.cross ha,s.swap.cross hb,s.rot.rot.cross hc,
    s.flip.cross ha,s.rot.cross hb,s.rot.swap.cross hc,if_true,if_false]
  rcases s.parity hw with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩ <;>
    simp only [hx,hy,hz,Col.value,spA,spB,spC,colA,colB,colC,one_ne_zero,if_true,if_false]
  · linarith only [h.all,hn]
  · linarith only [h.baseC,h.ja.dom ha s.xy,h.jb.dom hb s.xy.symm,h.jc.hi X,h.jc.hi Y,hn]
  · linarith only [h.baseB,h.ja.dom ha s.xz,h.jc.dom hc s.xz.symm,h.jb.hi X,h.jb.hi Z,hp]
  · linarith only [h.baseA,h.jb.dom hb s.yz,h.jc.dom hc s.yz.symm,h.ja.hi Y,h.ja.hi Z,hp]

def Paid (R : Frame L) (A B C : L) (W X Y Z : Finset L) : Prop :=
  1 ≤ R.K A B C W X + R.K A B C W Y + R.K A B C W Z + R.loss X Y Z

omit [Fintype L] in
theorem Paid.swap (h : R.Paid A B C W X Y Z) : R.Paid A B C W Y X Z := by
  unfold Paid
  rw [add_comm (R.K _ _ _ _ Y) (R.K _ _ _ _ X),R.loss_swap Y X Z]
  exact h

omit [Fintype L] in
theorem Paid.flip (h : R.Paid A B C W X Y Z) : R.Paid A B C W X Z Y := by
  unfold Paid
  rw [add_right_comm _ (R.K _ _ _ _ Z) (R.K _ _ _ _ Y),R.loss_flip X Z Y]
  exact h

theorem Valid.with_A (h : R.Valid A B C) (hw : W.card % 2 = 0) (s : Part3 X Y Z)
    (ha : A ∈ X) : R.Paid A B C W X Y Z := by
  rcases s.mem B with hb|hb|hb <;> rcases s.mem C with hc|hc|hc
  · exact h.one hw s ha hb hc
  · apply Paid.swap
    exact h.twoC hw s.swap ha hb hc
  · apply Paid.flip
    apply Paid.swap
    exact h.twoC hw s.flip.swap ha hb hc
  · apply Paid.swap
    exact h.twoB hw s.swap ha hb hc
  · exact h.twoA hw s ha hb hc
  · exact h.three hw s ha hb hc
  · apply Paid.flip
    apply Paid.swap
    exact h.twoB hw s.flip.swap ha hb hc
  · apply Paid.flip
    exact h.three hw s.flip ha hb hc
  · apply Paid.flip
    exact h.twoA hw s.flip ha hb hc

theorem Valid.partition (h : R.Valid A B C) (hw : W.card % 2 = 0) (s : Part3 X Y Z) :
    1 ≤ R.K A B C W X + R.K A B C W Y + R.K A B C W Z + R.loss X Y Z := by
  rcases s.mem A with ha|ha|ha
  · exact h.with_A hw s ha
  · exact (h.with_A hw s.swap ha).swap
  · exact (h.with_A hw s.flip.swap ha).swap.flip

end GP.Even.Frame
