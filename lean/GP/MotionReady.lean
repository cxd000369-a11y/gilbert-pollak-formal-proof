import GP.MotionTrial
import GP.Rod

/-! §4.3. The class of records used for *both* connectivity arguments.
The definition contains no assertion about avoiding the support graph. -/

noncomputable section
namespace GP.Trial
open GP135 Motion Finset Filter Topology
open scoped RealInnerProductSpace
variable {L : Type} {r : Trial L}

theorem shorter_leaf {i j : ℕ} (hn : neighbors r.E i = {j})
    {z' : ℕ → Plane} (he : ∀ b, b ≠ i → z' b = r.z b)
    (hd : dist (z' i) (z' j) < dist (r.z i) (r.z j)) :
    total r.E z' < r.T := by
  have ht (a b : ℕ) (hab : (a,b) ∈ r.E) :
      dist (z' a) (z' b) ≤ dist (r.z a) (r.z b) := by
    by_cases ha : a = i
    · subst a
      have hb : b ∈ neighbors r.E i := mem_neighbors.mpr (.inl hab)
      rw [hn,mem_singleton] at hb
      rw [hb]
      exact hd.le
    by_cases hb : b = i
    · subst b
      have hi : a ∈ neighbors r.E i := mem_neighbors.mpr (.inr hab)
      rw [hn,mem_singleton] at hi
      rw [hi,dist_comm,dist_comm (r.z j)]
      exact hd.le
    rw [he a ha,he b hb]
  refine sum_lt_sum (fun e he' => ht e.1 e.2 he') ?_
  have hm : j ∈ neighbors r.E i := by simp [hn]
  rcases mem_neighbors.mp hm with h₁|h₂
  · exact ⟨(i,j),h₁,hd⟩
  · exact ⟨(j,i),h₂,by simpa only [dist_comm] using hd⟩

variable [Fintype L] [DecidableEq L] {u : Ultra L} {f : Fees u}

/-- Conditions that actually persist under a two-sided parallel motion. -/
structure Ready (r : Trial L) (f : Fees u) : Prop where
  valid : r.Valid u
  full : r.Full
  trimmed : r.Trim
  distinct : Set.InjOn r.z r.K
  top : r.TopD f
  locked : r.Locked

namespace Ready

variable {W : L → Plane} {σ : ℕ → ℝ} {v : ℕ → Plane}

/-- A parallel motion gives another D-maximizer for all sufficiently small times.
An old tight edge survives precisely when its ends have equal velocity or t = 0. -/
theorem small (h : r.Ready f) (ht : Tangent u r.s r.x W) (hb : r.FixedBases W)
    (hs : r.SlideRate σ) (hv : r.Fit W σ v) (hp : Parallel r.z v r.E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (r.act W σ v t).Ready f ∧ Survives u r.s r.x W t ∧
      (r.act W σ v t).D f = r.D f := by
  have ha := (h.valid.small h.trimmed ht hb hs hv).and (hp.small h.full.pos)
  have hm := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) from by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto).eventually ha
  filter_upwards [ha,hm,move_inj h.distinct v] with t p m hz
  obtain ⟨⟨vp,tn,ho,hu⟩,ap⟩ := p
  obtain ⟨⟨vm,_⟩,am⟩ := m
  have hd := (h.top.mid h.full ap am vp vm).1
  refine ⟨⟨vp,?_,tn,hz,?_,h.locked.acted hb ho ap⟩,hu,hd⟩
  · exact ⟨h.full.many,ap.pos h.full.pos,h.full.edges,h.full.count,h.full.leaf,h.full.inner⟩
  · intro w hw hk
    rw [hd]
    exact h.top w hw hk

/-- An isolated support would allow its unique marked vertex to shorten its rod. -/
theorem neighbor (h : r.Ready f) (a : L) (ha : a ∈ r.s) :
    ∃ b ∈ r.s, a ≠ b ∧ dist (r.x a) (r.x b) = u.d a b := by
  by_contra hnone
  have isolate (b : L) (hb : b ∈ r.s) (he : dist (r.x a) (r.x b) = u.d a b) : a = b :=
    by_contra fun hn => hnone ⟨b,hb,hn,he⟩
  have exc (i : ℕ) (hi : i ∈ r.K) (ho : (r.P i).Open) : (r.P i).a ≠ a ∧ (r.P i).b ≠ a := by
    have hp := h.valid.pin i hi
    constructor
    · intro he
      exact ho.1 (he.trans (isolate _ hp.2.1 (by rw [← he]; exact hp.2.2.1)))
    · intro he
      exact ho.1 (he.trans (isolate _ hp.1 (by rw [← he,dist_comm,u.symm]; exact hp.2.2.1))).symm
  obtain ⟨i,hi,hpin⟩ := h.trimmed.used a ha
  have hei : r.P i = Pin.vertex a := by
    rcases h.trimmed.norm i hi with ⟨c,hc⟩|ho
    · rw [hc] at hpin
      have e : c = a := hpin.elim id id
      rw [hc,e]
    · exact False.elim (hpin.elim (exc _ hi ho).1 (exc _ hi ho).2)
  have hui (k : ℕ) (hk : k ∈ r.K) : (r.P k).a = a ↔ k = i := by
    constructor
    · intro he
      rcases h.trimmed.norm k hk with ⟨b,hb⟩|ho
      · rw [hb] at he
        change b = a at he
        apply h.distinct hk hi
        rw [h.valid.placed k hk,h.valid.placed i hi,hb,hei,he]
      exact False.elim ((exc k hk ho).1 he)
    · intro hki
      rw [hki,hei]
      rfl
  obtain ⟨j,hj⟩ := card_eq_one.mp (h.full.leaf i hi)
  have hjm : j ∈ neighbors r.E i := by simp [hj]
  have hij : r.z i ≠ r.z j := (mem_neighbors.mp hjm).elim
    (fun he => h.full.pos _ he) (fun he => (h.full.pos _ he).symm)
  have hji : j ≠ i := fun he => hij (congrArg r.z he.symm)
  let d := r.z j - r.z i
  let A : L → Plane := fun c => if c = a then d else 0
  let v' : ℕ → Plane := fun b => if b = i then d else 0
  have ht : Tangent u r.s r.x A := by
    intro b hb c hc he
    suffices A b = A c by simp [this]
    by_cases hb' : b = a
    · subst b
      rw [isolate c hc he]
    by_cases hc' : c = a
    · subst c
      exact False.elim (hb' (isolate b hb (by rw [dist_comm,u.symm]; exact he)).symm)
    simp [A,hb',hc']
  have hf : r.FixedBases A := by
    intro k hk ho
    obtain ⟨hna,hnb⟩ := exc k hk ho
    simp [A,hna,hnb]
  have hv : r.Fit A 0 v' := by
    intro k hk
    simp [v',rate,A,hui k hk]
  obtain ⟨t,ht0,ht1,⟨vp,_⟩,_⟩ :=
    positive_small (h.valid.small h.trimmed ht hf (zero_slide r) hv)
  have hstill (k : ℕ) (hk : k ≠ i) : move r.z v' t k = r.z k := by simp [move,v',hk]
  have hclose : dist (move r.z v' t i) (move r.z v' t j) < dist (r.z i) (r.z j) := by
    rw [hstill _ hji]
    have hid : move r.z v' t i = AffineMap.lineMap (r.z i) (r.z j) t := by
      simp only [move,v',if_true,d,AffineMap.lineMap_apply_module]
      module
    rw [hid,dist_lineMap_right,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht1)]
    exact mul_lt_of_lt_one_left (dist_pos.mpr hij) (sub_lt_self _ ht0)
  have hlt := shorter_leaf hj hstill hclose
  have hge : r.T ≤ total r.E (move r.z v' t) := by
    have he := h.top _ vp rfl
    rw [D,D,R_still] at he
    exact (sub_le_sub_iff_left _).mp he
  exact (not_lt_of_ge hge) hlt

/-- The first consequence of moving, before connectivity has been proved.
Every support keeps at least one neighbor with its own velocity. -/
theorem same_rate_neighbor (h : r.Ready f) (ht : Tangent u r.s r.x W) (hb : r.FixedBases W)
    (hs : r.SlideRate σ) (hv : r.Fit W σ v) (hp : Parallel r.z v r.E) (a : L) (ha : a ∈ r.s) :
    ∃ b ∈ r.s, a ≠ b ∧ dist (r.x a) (r.x b) = u.d a b ∧ W a = W b := by
  obtain ⟨t,ht0,_,⟨hh,hu,_⟩,_⟩ := positive_small (h.small ht hb hs hv hp)
  obtain ⟨b,hb',hne,he⟩ := hh.neighbor a ha
  obtain ⟨htight,hvel⟩ := (hu a ha b hb').mp he
  exact ⟨b,hb',hne,htight,hvel.resolve_left ht0.ne'⟩

end Ready
end GP.Trial

