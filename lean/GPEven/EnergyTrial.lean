import GPEven.EnergyMinimum
import GPEven.Contest

/-! Comparison with the original trial: the new drawing has the old leaves
in their original fractional edge parameters and arbitrary interior positions.
No balance, topology of faces, or minimizer selection is transferred to it. -/

noncomputable section
namespace GP.Even.RodEnergy
open GP135 Finset

variable {L : Type} {u v : Ultra L} {r : Trial L} {W : Finset L} {y : L → Plane}

def pins (r : Trial L) (y : L → Plane) (i : ℕ) : Plane := (r.P i).pt y

def Keeps (u : Ultra L) (r : Trial L) (y : L → Plane) : Prop :=
  ∀ i ∈ r.s, ∀ j ∈ r.s, dist (r.x i) (r.x j) = u.d i j → dist (y i) (y j) = u.d i j

theorem Keeps.pin [Fintype L] [DecidableEq L] (hy : Keeps u r y) (hv : r.Valid u) {i : ℕ} (hi : i ∈ r.K) :
    (r.P i).Valid u r.s y := by
  obtain ⟨ha,hb,he,ht⟩ := hv.pin i hi
  exact ⟨ha,hb,hy _ ha _ hb he,ht⟩

variable [Fintype L] [DecidableEq L]

theorem Keeps.length (hy : Keeps u r y) (hs : Spaced u r.s y) (ht : Top u v W r)
    {z : ℕ → Plane} (hp : ∀ i ∈ r.K, z i = pins r y i) :
    r.T ≤ total r.E z := by
  let w := {r with x := y, z := z}
  have hv : w.Valid u :=
    ⟨ht.ends,ht.link,ht.sub,ht.marked,ht.groups,ht.disj,ht.cover,hs,
      fun _ hi => hy.pin ht.toValid hi,hp⟩
  have he := ht.maxD w hv rfl rfl W ht.parity
  change R u v W r - total r.E z ≤ R u v W r - r.T at he
  linarith only [he]

theorem Measures.compare (m : Measures r) (h : Frame r) (ht : Top u v W r)
    (hb : r.Balanced) (hs : Spaced u r.s y) (hy : Keeps u r y) :
    m.pairEnergy (pins r r.x) ≤ m.pairEnergy (pins r y) := by
  obtain ⟨z,hz,he⟩ := (m.minimum h (pins r y)).1
  have ho : Solves r r.z := hb
  have h0 : m.pairEnergy (pins r r.x) = 2 * r.T := by
    rw [← m.pair_congr (Q := pins r r.x) ht.placed,m.pair_eq h ho,h.original]
  linarith only [h0,he,h.length z,hy.length hs ht hz]

end GP.Even.RodEnergy
