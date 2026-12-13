import GPEven.ExtFrame

/-! # Comparing columns when a group contains no corner (Lemma 8) -/

noncomputable section
namespace GP.Even
open Finset

theorem Col.M_anti (k : Col) {i j : Split} (h₁ : i.pos ≤ j.pos) (h₂ : i.neg ≤ j.neg) :
    k.M j ≤ k.M i :=
  max_le_max (sub_le_sub_left (add_le_add h₁ h₂) _) (sub_le_sub_left (add_le_add h₁ h₂) _)

namespace Frame
variable {L : Type} {A B C : L} {X Y Z W : Finset L}

theorem noHit_nonneg [DecidableEq L] (R : Frame L) (W U : Finset L) : 0 ≤ R.noHit W U := by
  unfold noHit noAngle
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem noHit_A [DecidableEq L] (R : Frame L) (h : chi W Z = 1) :
    R.colA.M (R.spA Z) ≤ R.noHit W Z := by
  rw [noHit,noAngle,h,if_neg one_ne_zero]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem noHit_B [DecidableEq L] (R : Frame L) (h : chi W Z = 1) :
    R.colB.M (R.spB Z) ≤ R.noHit W Z := by
  rw [noHit,noAngle,h,if_neg one_ne_zero]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem noHit_C [DecidableEq L] (R : Frame L) (h : chi W Z = 1) :
    R.colC.M (R.spC Z) ≤ R.noHit W Z := by
  rw [noHit,noAngle,h,if_neg one_ne_zero]
  exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

variable [DecidableEq L] [Fintype L] {R : Frame L}

theorem column_cover (hw : W.card % 2 = 0) (s : Part3 X Y Z)
    (k : Col) (i j l : Split)
    (hpm : j.pos ≤ i.pos) (hnm : i.neg ≤ j.neg)
    (hpz : l.pos ≤ i.pos) (hnz : l.neg ≤ j.neg)
    (hp : j.pos + l.pos ≤ k.pos + R.loss X Y Z)
    (hn : i.neg + l.neg ≤ k.neg + R.loss X Y Z)
    (h₀ : 0 ≤ R.loss X Y Z) (h : chi W Z = 1 → k.M l ≤ R.noHit W Z) :
    1 ≤ k.value i (chi W X) + (1-k.value j (chi W Y)) + R.noHit W Z + R.loss X Y Z := by
  rcases s.parity hw with ⟨hx,hy,_⟩|⟨hx,hy,_⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩
  · simp only [hx,hy,Col.value,if_true]
    linarith only [h₀,R.noHit_nonneg W Z]
  · simp only [hx,hy,Col.value,one_ne_zero,if_false]
    linarith only [h₀,hpm,hnm,R.noHit_nonneg W Z]
  · simp only [hx,hy,Col.value,one_ne_zero,if_false,if_true]
    have he := h hz
    rw [Col.M,max_le_iff] at he
    linarith only [hpz,hn,he.1]
  · simp only [hx,hy,Col.value,one_ne_zero,if_false,if_true]
    have he := h hz
    rw [Col.M,max_le_iff] at he
    linarith only [hnz,hp,he.2]

theorem _root_.GP.Even.Block.Follows.loss_cover_y {J : Block L} (h : J.Follows A)
    (s : Part3 X Y Z) (hy : A ∈ Y) :
    J.val X + J.val Z ≤ J.total + J.loss X Y Z := by
  rw [J.loss_swap]
  exact h.loss_cover s.swap hy

theorem Valid.twoA (h : R.Valid A B C) (hw : W.card % 2 = 0) (s : Part3 X Y Z)
    (ha : A ∈ X) (hb : B ∈ Y) (hc : C ∈ Y) :
    1 ≤ R.K A B C W X + R.K A B C W Y + R.K A B C W Z + R.loss X Y Z := by
  simp only [K,byCorners,ha,hb,hc,s.cross ha,s.flip.cross ha,
    s.swap.cross hb,s.rot.cross hb,s.swap.cross hc,s.rot.cross hc,if_true,if_false]
  refine column_cover hw s R.colA (R.spA X) (R.spA Y) (R.spA Z)
    (h.ja.dom ha s.xy)
    (add_le_add (h.jb.dom hb s.xy.symm) (h.jc.dom hc s.xy.symm))
    (h.ja.dom ha s.xz)
    (add_le_add (h.jb.dom hb s.yz) (h.jc.dom hc s.yz))
    ?_ ?_ (h.loss_nonneg X Y Z) (fun he => R.noHit_A he)
  · simp only [spA,colA,loss]
    linarith only [h.ja.loss_cover s ha,
      h.jb.loss_nonneg X Y Z,
      h.jc.loss_nonneg X Y Z,
      h.pa.loss_nonneg X Y Z,
      h.pb.loss_nonneg X Y Z]
  · simp only [spA,colA,loss]
    linarith only [h.ja.loss_nonneg X Y Z,
      h.jb.loss_cover_y s hb,
      h.jc.loss_cover_y s hc,
      h.pa.loss_nonneg X Y Z,
      h.pb.loss_nonneg X Y Z]

theorem Valid.twoB (h : R.Valid A B C) (hw : W.card % 2 = 0) (s : Part3 X Y Z)
    (ha : A ∈ Y) (hb : B ∈ X) (hc : C ∈ Y) :
    1 ≤ R.K A B C W X + R.K A B C W Y + R.K A B C W Z + R.loss X Y Z := by
  simp only [K,byCorners,ha,hb,hc,s.cross hb,s.flip.cross hb,
    s.swap.cross ha,s.rot.cross ha,s.swap.cross hc,s.rot.cross hc,if_true,if_false]
  refine column_cover hw s R.colB (R.spB X) (R.spB Y) (R.spB Z)
    (h.jb.dom hb s.xy)
    (add_le_add (h.ja.dom ha s.xy.symm) (h.jc.dom hc s.xy.symm))
    (h.jb.dom hb s.xz)
    (add_le_add (h.ja.dom ha s.yz) (h.jc.dom hc s.yz))
    ?_ ?_ (h.loss_nonneg X Y Z) (fun he => R.noHit_B he)
  · simp only [spB,colB,loss]
    linarith only [h.ja.loss_nonneg X Y Z,
      h.jb.loss_cover s hb,
      h.jc.loss_nonneg X Y Z,
      h.pa.loss_nonneg X Y Z,
      h.pb.loss_nonneg X Y Z]
  · simp only [spB,colB,loss]
    linarith only [h.ja.loss_cover_y s ha,
      h.jb.loss_nonneg X Y Z,
      h.jc.loss_cover_y s hc,
      h.pa.loss_nonneg X Y Z,
      h.pb.loss_nonneg X Y Z]

theorem Valid.twoC (h : R.Valid A B C) (hw : W.card % 2 = 0) (s : Part3 X Y Z)
    (ha : A ∈ Y) (hb : B ∈ Y) (hc : C ∈ X) :
    1 ≤ R.K A B C W X + R.K A B C W Y + R.K A B C W Z + R.loss X Y Z := by
  simp only [K,byCorners,ha,hb,hc,s.cross hc,s.flip.cross hc,
    s.swap.cross ha,s.rot.cross ha,s.swap.cross hb,s.rot.cross hb,if_true,if_false]
  refine column_cover hw s R.colC (R.spC X) (R.spC Y) (R.spC Z)
    (h.jc.dom hc s.xy)
    (add_le_add (add_le_add (add_le_add (h.ja.dom ha s.xy.symm) (h.jb.dom hb s.xy.symm)) (h.pa.dom ha s.xy.symm)) (h.pb.dom hb s.xy.symm))
    (h.jc.dom hc s.xz)
    (add_le_add (add_le_add (add_le_add (h.ja.dom ha s.yz) (h.jb.dom hb s.yz)) (h.pa.dom ha s.yz)) (h.pb.dom hb s.yz))
    ?_ ?_ (h.loss_nonneg X Y Z) (fun he => R.noHit_C he)
  · simp only [spC,colC,loss]
    linarith only [h.ja.loss_nonneg X Y Z,
      h.jb.loss_nonneg X Y Z,
      h.jc.loss_cover s hc,
      h.pa.loss_nonneg X Y Z,
      h.pb.loss_nonneg X Y Z]
  · simp only [spC,colC,loss]
    linarith only [h.ja.loss_cover_y s ha,
      h.jb.loss_cover_y s hb,
      h.jc.loss_nonneg X Y Z,
      h.pa.loss_cover_y s ha,
      h.pb.loss_cover_y s hb]

end Frame
end GP.Even
