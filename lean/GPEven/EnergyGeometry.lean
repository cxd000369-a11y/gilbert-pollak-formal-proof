import GPEven.EnergyTrial
import GPEven.FlexCycle

/-! A pin is a convex combination with fixed coefficients. Its self-variance
term only uses the original tight side and is unchanged. Thus the displacement
of a squared leaf distance is linear in the displacements of the two squared
diagonals. -/

noncomputable section
namespace GP.Even.RodEnergy
open GP135 Finset

variable {L : Type} {u : Ultra L} {r : Trial L} {y : L → Plane} {P Q : Pin L}

def delta (x y : L → Plane) (i j : L) : ℝ := dist (y i) (y j)^2 - dist (x i) (x j)^2

def mix (P Q : Pin L) (f : L → L → ℝ) : ℝ :=
  (1 - P.t) * ((1 - Q.t) * f P.a Q.a + Q.t * f P.a Q.b) +
       P.t  * ((1 - Q.t) * f P.b Q.a + Q.t * f P.b Q.b)

theorem mix_delta (hy : Keeps u r y) (hp : P.Valid u r.s r.x) (hq : Q.Valid u r.s r.x) :
    dist (P.pt y) (Q.pt y)^2 - dist (P.pt r.x) (Q.pt r.x)^2 =
    mix P Q (delta r.x y) := by
  have ep := (hy _ hp.1 _ hp.2.1 hp.2.2.1).trans hp.2.2.1.symm
  have eq := (hy _ hq.1 _ hq.2.1 hq.2.2.1).trans hq.2.2.1.symm
  unfold Pin.pt
  rw [Flex.joint_sq,Flex.joint_sq,ep,eq]
  unfold mix delta
  ring

theorem mix_linear (P Q : Pin L) (f g : L → L → ℝ) (s t : ℝ) :
    mix P Q (fun i j => f i j * s + g i j * t) = mix P Q f * s + mix P Q g * t := by
  unfold mix
  ring

variable [DecidableEq L] {a b c d : L}

def indicator (i k : L) : ℝ := if i = k then 1 else 0

def weight (P : Pin L) (k : L) : ℝ :=
  (1-P.t) * indicator P.a k + P.t * indicator P.b k

def mass (P Q : Pin L) (k l : L) : ℝ :=
  weight P k * weight Q l + weight P l * weight Q k

def pair (k l i j : L) : ℝ :=
  indicator i k * indicator j l + indicator i l * indicator j k

theorem mix_pair (P Q : Pin L) (k l : L) : mix P Q (pair k l) = mass P Q k l := by
  unfold mix pair mass weight
  ring

theorem pair_comm (k l i j : L) : pair k l i j = pair k l j i := by unfold pair; ring

theorem delta_eq (hq : FlexQuad u r a b c d) (hy : Keeps u r y) :
    ∀ i ∈ r.s, ∀ j ∈ r.s, delta r.x y i j =
      pair a c i j * delta r.x y a c + pair b d i j * delta r.x y b d := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hq.corners
  have ma : a ∈ r.s := by simp [hq.support]
  have mb : b ∈ r.s := by simp [hq.support]
  have mc : c ∈ r.s := by simp [hq.support]
  have md : d ∈ r.s := by simp [hq.support]
  have fixed {i j : L} (hi : i ∈ r.s) (hj : j ∈ r.s) (he : dist (r.x i) (r.x j) = u.d i j) :
      delta r.x y i j = 0 := by rw [delta,hy i hi j hj he,he,sub_self]
  refine hq.all_pairs (P := fun i j => delta r.x y i j =
    pair a c i j * delta r.x y a c + pair b d i j * delta r.x y b d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hz {k l : L} (hne : k ≠ l) : pair k l i i = 0 := by
      by_cases hk : i = k
      · simp [pair,indicator,hk,hne]
      simp [pair,indicator,hk]
    rw [hz hac,hz hbd]
    simp [delta]
  · intro i j h
    rw [pair_comm _ _ j i,pair_comm _ _ j i,← h]
    unfold delta
    rw [dist_comm (y j),dist_comm (r.x j)]
  · simp [fixed ma mb hq.ab,pair,indicator,hac,hab,hbc,hbd,had]
  · simp [fixed mb mc hq.bc,pair,indicator,hab.symm,hac.symm,hbc.symm,hbd,hcd]
  · simp [fixed mc md hq.cd,pair,indicator,hac.symm,had.symm,hbc.symm,hbd.symm,hcd]
  · simp [fixed md ma hq.da,pair,indicator,had.symm,hcd.symm,hbd.symm,hab,had]
  · simp [pair,indicator,hac,hab,had]
  simp [pair,indicator,hbd,hab.symm,hbc]

theorem pin_delta (hq : FlexQuad u r a b c d) (hy : Keeps u r y)
    (hp : P.Valid u r.s r.x) (ht : Q.Valid u r.s r.x) :
    dist (P.pt y) (Q.pt y)^2 - dist (P.pt r.x) (Q.pt r.x)^2 =
    mass P Q a c * delta r.x y a c + mass P Q b d * delta r.x y b d := by
  rw [mix_delta hy hp ht,← mix_pair,← mix_pair,← mix_linear]
  rw [mix,mix,delta_eq hq hy _ hp.1 _ ht.1,delta_eq hq hy _ hp.1 _ ht.2.1,
    delta_eq hq hy _ hp.2.1 _ ht.1,delta_eq hq hy _ hp.2.1 _ ht.2.1]

end GP.Even.RodEnergy
