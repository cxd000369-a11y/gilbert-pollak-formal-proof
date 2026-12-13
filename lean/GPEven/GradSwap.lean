import GPEven.GradDef
import GPEven.RigidLocal
import GPEven.ExtSymm

/-! # Reflection and complementation of the local estimate -/
noncomputable section
namespace GP.Even
open Finset GP135

theorem Turn.reflected {l p ex ey r gx gy σ : ℝ} (h : Turn l p ex ey r gx gy σ) :
    Turn l p (-ex) ey (-r) (-gx) gy (-σ) := by
  obtain ⟨he,hx,hy,h₀,h₁⟩ := h
  refine ⟨?_,by linarith only [hx],by linarith only [hy],?_,?_⟩
  · rcases he with rfl|rfl <;> norm_num
  · simpa only [neg_mul_neg] using h₀
  · simpa only [neg_mul_neg] using h₁

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W U : Finset L}
  {A B C : L} {x y z X Y Z gx gy : ℝ}

theorem SingleTurn.flipAB (h : SingleTurn u v W B A C y x z U gx gy) (f : Face u A B C) :
    SingleTurn u v W A B C x y z U (-gx) gy := by
  simp only [SingleTurn,u.symm B A,← f.legs] at h ⊢
  obtain ⟨hc,σ,ht⟩ := h
  refine ⟨hc,-σ,?_⟩
  rcases ht with ⟨hb,ha,hc,h,hg⟩|⟨ha,hb,hc,h,hg⟩|⟨hc,ha,hb,h,hg⟩
  · exact Or.inr (Or.inl ⟨hb,ha,hc,by simpa only [neg_neg,neg_sub] using h.reflected,
      fun a b => by rw [hg a b]⟩)
  · exact Or.inl ⟨ha,hb,hc,by simpa only [neg_sub] using h.reflected,
      fun a b => by rw [hg a b,neg_neg]⟩
  · exact Or.inr (Or.inr ⟨hc,hb,ha,by simpa only [neg_zero,neg_sub] using h.reflected,
      (max_delta_eq u U A B _).trans hg⟩)


theorem FaceLocal.flipAB (h : FaceLocal u v W B A C y x z Y X Z U) (g : Geom u v)
    (f : Face u A B C) : FaceLocal u v W A B C x y z X Y Z U := by
  obtain ⟨a,b,ε,hε,he,hi,ht⟩ := h
  refine ⟨-a,b,ε,hε,?_,by rwa [neg_sq],?_⟩
  · intro t h
    have e := he t h
    rw [u.symm B A,← f.legs] at e
    rw [faceF_swap g f,faceF_swap g f W U x y z,e]
    unfold faceDX
    ring
  · intro e
    rw [neg_sq] at e
    obtain ⟨hc,hr⟩ := ht e
    refine ⟨?_,Or.imp (fun h₁ => h₁.flipAB f) (fun h₁ => h₁.flipAB f) hr⟩
    simpa only [Critical,u.symm B A,v.symm B A,← f.legs,← (f.priced g).legs] using hc

theorem FaceLocal.complement (h : FaceLocal u v W A B C x y z X Y Z Uᶜ)
    (hw : W.card % 2 = 0) (h₀ : Bary x y z) (h₁ : Bary X Y Z) :
    FaceLocal u v W A B C x y z X Y Z U := by
  obtain ⟨a,b,ε,hε,he,hi,ht⟩ := h
  refine ⟨-a,-b,min ε 1,lt_min hε zero_lt_one,?_,by rwa [neg_sq,neg_sq],?_⟩
  · intro t h
    have he' := he t ⟨h.1,h.2.trans (min_le_left _ _)⟩
    have e := faceF_compl u v hw A B C (h₀.mixed h₁ ⟨h.1,h.2.trans (min_le_right _ _)⟩) U
    have f := faceF_compl u v hw A B C h₀ U
    change faceF u v W A B C (mixR x X t) (mixR y Y t) (mixR z Z t) (univ \ U) -
      faceF u v W A B C x y z (univ \ U) = _ at he'
    linarith only [he',e,f]
  · intro e
    rw [neg_sq,neg_sq] at e
    obtain ⟨hc,hr⟩ := ht e
    rw [compl_compl] at hr
    rw [neg_neg,neg_neg]
    exact ⟨hc,hr.symm⟩

end GP.Even
