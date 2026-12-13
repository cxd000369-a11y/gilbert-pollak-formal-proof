import GPEven.FlexPin
import GPEven.Energy

/-!
# The final two-direction exclusion, §4.10

The actual trial of equal length is used only in the comparison of the
two slopes. It inherits no minimality or avoidance property.
-/
noncomputable section
namespace GP.Even
open GP135 Motion Finset Flex
open scoped RealInnerProductSpace

variable {L : Type} [Fintype L] [DecidableEq L] {u v : Ultra L} {W : Finset L}
  {r : Trial L} {a b c d : L} {F : Finset ℕ} {f : Axes}

theorem no_box (h : Top u v W r) (hn : r.Trim) (hm : MildFull r) (ht : GTree r.V r.E)
    (hb : r.Balanced) (hf : FreeSet u v W r F) (hx : Box u r f) : False := by
  obtain ⟨t,ht₀,hs,hw,he,hr⟩ := hx.axis_optimum h
  obtain ⟨i,hi,hcross⟩ := hr.mixed hx h.toValid hn hm ht hb hf
  obtain ⟨j,hj⟩ := card_eq_one.mp (hm.leaf i (Trial.mem_sliders.mp (hf.sub hi)).1)
  have hj' : j ∈ neighbors r.E i := by simp [hj]
  have h₀ := h.stationary_pair hn hm ht hf hi (y:=f.deform t ∘ r.x)
    (z:=f.deform t ∘ r.z) hw he (hr.two hm hb).1
  change ⟪(redraw r f t).tip i,(redraw r f t).baseVec i⟫ = ⟪r.tip i,r.baseVec i⟫ at h₀
  rw [Trial.tip_eq (r:=redraw r f t) (i:=i) (j:=j) hj,Trial.tip_eq hj] at h₀
  have hbase : (redraw r f t).baseVec i = f.deform t (r.baseVec i) := by
    rw [Trial.baseVec,Trial.baseVec,map_sub]
    rfl
  rw [hbase] at h₀
  change ⟪arm (f.deform t (r.z j)) (f.deform t (r.z i)), f.deform t (r.baseVec i)⟫ = _ at h₀
  have hdist : dist (f.deform t (r.z j)) (f.deform t (r.z i)) = dist (r.z j) (r.z i) :=
    (dist_comm _ _).trans ((Axes.fixed hs (hr.neighbor hj')).trans (dist_comm _ _))
  have hpos : 0 < dist (r.z j) (r.z i) := dist_pos.mpr (hm.pos_adj hj').symm
  rw [arm,arm,hdist,←map_sub,real_inner_smul_left,real_inner_smul_left,
    mul_right_inj' (inv_ne_zero hpos.ne'),f.inner_deform hs,add_eq_left] at h₀
  exact hcross j hj' ((mul_eq_zero.mp h₀).resolve_left ht₀.ne')

theorem no_tri_flex (h : Top u v W r) (hn : r.Trim) (hm : MildFull r) (ht : GTree r.V r.E)
    (hb : r.Balanced) (hf : FreeSet u v W r F) (hx : FlexTri u r a b c) : False := by
  obtain ⟨_,hbox⟩ := hx.box
  exact no_box h hn hm ht hb hf hbox

theorem no_quad (h : Top u v W r) (hn : r.Trim) (hm : MildFull r) (ht : GTree r.V r.E)
    (hb : r.Balanced) (hf : FreeSet u v W r F) (hq : FlexQuad u r a b c d)
    (he : EnergyComparison u r a b c d) : False := by
  obtain ⟨_,hbox⟩ := hq.box (hq.parallelogram he)
  exact no_box h hn hm ht hb hf hbox

theorem no_quad_flex (h : Top u v W r) (hn : r.Trim) (hm : MildFull r) (ht : GTree r.V r.E)
    (hb : r.Balanced) (hf : FreeSet u v W r F) (hq : FlexQuad u r a b c d) : False :=
  no_quad h hn hm ht hb hf hq (energyComparison h hn hm ht hb hq)

end GP.Even
