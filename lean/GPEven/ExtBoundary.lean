import GPEven.ExtEdgeCalc

/-! # Boundary consistency for every group of the full label set (Lemma 7) -/

noncomputable section
namespace GP.Even

variable {L : Type} [Fintype L] [DecidableEq L]
variable {u v : Ultra L} {A B C : L} {t x y z : ℝ}

theorem edgeK_near (u v : Ultra L) (W U : Finset L) (hne : A ≠ B)
    (h : x+y=1) (hy : y ≤ x) :
    edgeK u v W ⟨A,B,y⟩ U = x*bit U A + y*bit U B +
      chi W U * ((1-2*bit U A)*max 0 (x-D (delta u U A (u.d A B)) (u.d A B) (v.d A B)*y)) := by
  have hx : 0 ≤ x := by linarith only [h,hy]
  have hz : max 0 (1 - slopeB u v U B A*x) = 0 :=
    max_eq_left (by linarith only [h,hy,mul_le_mul_of_nonneg_right (slopeB_lower u v U hne.symm) hx])
  have hm : 1 - slopeB u v U A B*y = x-D (delta u U A (u.d A B)) (u.d A B) (v.d A B)*y := by
    unfold slopeB
    linarith only [h]
  simp only [edgeK,if_neg hne,show 1-y=x by linarith only [h],hz,hm,mul_zero,add_zero]

theorem faceK_AB_left (g : Geom u v) (f : Face u A B C) (W U : Finset L)
    (w : Bary x y 0) (hx : y ≤ x) :
    faceK u v W A B C x y 0 U = edgeK u v W ⟨A,B,y⟩ U := by
  have p := g.pairData f
  have hm (i : L) := g.delta_mem U i p.long_one
  rw [edgeK_near u v W U f.ne (by linarith only [w.add]) hx,faceK]
  simpa only [delta_min u U A f.short] using p.column_base A B C W U (hm A) (hm B) (hm C) w hx

theorem faceK_AB (g : Geom u v) (f : Face u A B C) (W : Finset L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    faceK u v W A B C (1-t) t 0 U = edgeK u v W ⟨A,B,t⟩ U := by
  have w : Bary (1-t) t 0 := ⟨sub_nonneg.mpr ht.2,ht.1,le_rfl,by ring⟩
  rcases le_total t (1-t) with h|h
  · exact faceK_AB_left g f W U w h
  · rw [faceK_swap g f,faceK_AB_left g f.swap W U w.swap h]
    exact edgeK_rev u v W ⟨A,B,t⟩ U

theorem faceK_AC (g : Geom u v) (f : Face u A B C) (W : Finset L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    faceK u v W A B C (1-t) 0 t U = edgeK u v W ⟨A,C,t⟩ U := by
  have p := g.pairData f
  have hm (i : L) := g.delta_mem U i p.long_one
  have w : Bary (1-t) 0 t := ⟨sub_nonneg.mpr ht.2,le_rfl,ht.1,by ring⟩
  rcases le_total t (1-t) with h|h
  · rw [edgeK_near u v W U f.neAC (by ring) h]
    exact p.column_legA A B C W U (hm A) (hm B) (hm C) (fun he => delta_le_d u he _) w h
  · rw [← edgeK_rev u v W ⟨A,C,t⟩ U]
    change _ = edgeK u v W ⟨C,A,1-t⟩ U
    rw [edgeK_near u v W U f.neAC.symm (by ring) h,u.symm C A,v.symm C A]
    exact p.column_legC A B C W U (hm A) (hm B) (hm C) w h

theorem faceK_BC (g : Geom u v) (f : Face u A B C) (W : Finset L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    faceK u v W A B C 0 (1-t) t U = edgeK u v W ⟨B,C,t⟩ U := by
  rw [faceK_swap g f,faceK_AC g f.swap W ht]

theorem faceF_AB (g : Geom u v) (f : Face u A B C) (W : Finset L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    faceF u v W A B C (1-t) t 0 U = edgeF u v W ⟨A,B,t⟩ U := by
  simp only [faceF,faceP,edgeF,Pin.cost,Ultra.fees,faceK_AB g f W ht,zero_mul,add_zero]

theorem faceF_AC (g : Geom u v) (f : Face u A B C) (W : Finset L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    faceF u v W A B C (1-t) 0 t U = edgeF u v W ⟨A,C,t⟩ U := by
  simp only [faceF,faceP,edgeF,Pin.cost,Ultra.fees,faceK_AC g f W ht,zero_mul,add_zero]

theorem faceF_BC (g : Geom u v) (f : Face u A B C) (W : Finset L)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : Finset L) :
    faceF u v W A B C 0 (1-t) t U = edgeF u v W ⟨B,C,t⟩ U := by
  rw [faceF_swap g f,faceF_AC g f.swap W ht]

end GP.Even
