import GPEven.ExtBlocks

/-!
# Three-way partitions and split blocks

For any nested block the loss is its smallest split mass among the three
groups.  It is therefore enough to track an upper bound for the sum of the
two groups not containing the direction label.  This abstraction needs no
ordering between distinct directions.
-/

noncomputable section
namespace GP.Even
open Finset

variable {L : Type} [DecidableEq L] [Fintype L]
variable {A B C : L} {X Y Z W : Finset L}

structure Part3 (X Y Z : Finset L) : Prop where
  xy : Disjoint X Y
  xz : Disjoint X Z
  yz : Disjoint Y Z
  cover : X ∪ Y ∪ Z = univ

namespace Part3
variable (h : Part3 X Y Z)
include h

theorem swap : Part3 Y X Z := ⟨h.xy.symm,h.yz,h.xz,by rw [union_comm Y X,h.cover]⟩
theorem flip : Part3 X Z Y := ⟨h.xz,h.xy,h.yz.symm,by rw [union_right_comm,h.cover]⟩
theorem rot : Part3 Y Z X := h.swap.flip

theorem mem (i : L) : i ∈ X ∨ i ∈ Y ∨ i ∈ Z := by
  have hs : i ∈ X ∪ Y ∪ Z := h.cover.symm ▸ mem_univ _
  simpa only [mem_union,or_assoc] using hs

theorem cross (hi : A ∈ X) : A ∉ Y := fun hy => disjoint_left.mp h.xy hi hy

theorem parity (hw : W.card % 2 = 0) :
    (chi W X = 0 ∧ chi W Y = 0 ∧ chi W Z = 0) ∨
    (chi W X = 1 ∧ chi W Y = 1 ∧ chi W Z = 0) ∨
    (chi W X = 1 ∧ chi W Y = 0 ∧ chi W Z = 1) ∨
    (chi W X = 0 ∧ chi W Y = 1 ∧ chi W Z = 1) := by
  have hm := chi_partition hw h.xy h.xz h.yz h.cover
  rcases chi_cases W X with hx|hx <;> rcases chi_cases W Y with hy|hy <;>
    rcases chi_cases W Z with hz|hz <;> norm_num [hx,hy,hz] at hm ⊢

end Part3

structure Block (L : Type) where
  total : ℝ
  val : Finset L → ℝ

namespace Block

def loss (J : Block L) (X Y Z : Finset L) : ℝ :=
  min (J.val X) (min (J.val Y) (J.val Z))

/-- A label controls a nested block when a group containing that label
splits at least as much as every disjoint group. -/
structure Follows (J : Block L) (A : L) : Prop where
  lo : ∀ U, 0 ≤ J.val U
  hi : ∀ U, J.val U ≤ J.total
  dom : ∀ {X Y : Finset L}, A ∈ X → Disjoint X Y → J.val Y ≤ J.val X

variable {J : Block L}

section
omit [Fintype L] [DecidableEq L]
theorem loss_swap (J : Block L) (X Y Z : Finset L) : J.loss X Y Z = J.loss Y X Z := by
  unfold loss
  rw [min_left_comm]

theorem loss_flip (J : Block L) (X Y Z : Finset L) : J.loss X Y Z = J.loss X Z Y := by
  unfold loss
  rw [min_comm (J.val Y)]

theorem loss_eq (J : Block L) (h₁ : J.val X = J.total) (h₂ : J.val Y = J.total)
    (h₃ : J.val Z ≤ J.total) : J.loss X Y Z = J.val Z := by
  rw [loss,h₁,h₂,min_eq_right h₃,min_eq_right h₃]

theorem Follows.loss_nonneg (h : J.Follows A) (X Y Z : Finset L) : 0 ≤ J.loss X Y Z :=
  le_min (h.lo X) (le_min (h.lo Y) (h.lo Z))

end
theorem Follows.loss_cover (h : J.Follows A) (p : Part3 X Y Z) (hx : A ∈ X) :
    J.val Y + J.val Z ≤ J.total + J.loss X Y Z := by
  rw [loss,min_eq_right ((min_le_left _ _).trans (h.dom hx p.xy))]
  rcases le_total (J.val Y) (J.val Z) with he|he
  · rw [min_eq_left he]
    linarith only [h.hi Z]
  · rw [min_eq_right he]
    exact add_le_add_right (h.hi Y) _

end Block

/-- Six basic values and five blocks suffice for a fixed barycentric point. -/
structure Frame (L : Type) where
  fa : ℝ
  fb : ℝ
  fc : ℝ
  ga : ℝ
  gb : ℝ
  gc : ℝ
  ja : Block L
  jb : Block L
  jc : Block L
  pa : Block L
  pb : Block L

namespace Frame
variable (R : Frame L)

def colA : Col := ⟨R.fa,R.ga,R.ja.total,R.jb.total+R.jc.total⟩
def colB : Col := ⟨R.fb,R.gb,R.jb.total,R.ja.total+R.jc.total⟩
def colC : Col := ⟨R.fc,R.gc,R.jc.total,R.ja.total+R.jb.total+R.pa.total+R.pb.total⟩
def spA (U : Finset L) : Split := ⟨R.ja.val U,R.jb.val U+R.jc.val U⟩
def spB (U : Finset L) : Split := ⟨R.jb.val U,R.ja.val U+R.jc.val U⟩
def spC (U : Finset L) : Split :=
  ⟨R.jc.val U,R.ja.val U+R.jb.val U+R.pa.val U+R.pb.val U⟩
def noHit (W U : Finset L) : ℝ :=
  noAngle R.colA R.colB R.colC (R.spA U) (R.spB U) (R.spC U) (chi W U)
def K (A B C : L) (W U : Finset L) : ℝ :=
  byCorners A B C U (R.colA.value (R.spA U) (chi W U))
    (R.colB.value (R.spB U) (chi W U)) (R.colC.value (R.spC U) (chi W U)) (R.noHit W U)
def loss (X Y Z : Finset L) : ℝ :=
  R.ja.loss X Y Z + R.jb.loss X Y Z + R.jc.loss X Y Z +
  R.pa.loss X Y Z + R.pb.loss X Y Z

structure Valid (A B C : L) : Prop where
  ja : R.ja.Follows A
  jb : R.jb.Follows B
  jc : R.jc.Follows C
  pa : R.pa.Follows A
  pb : R.pb.Follows B
  full : ∀ {U : Finset L}, bit U A ≠ bit U B →
    R.pa.val U = R.pa.total ∧ R.pb.val U = R.pb.total
  all : 1 ≤ R.fa + R.fb + R.fc
  baseA : 1 + 2*R.ja.total ≤ R.fa + R.gb + R.gc
  baseB : 1 + 2*R.jb.total ≤ R.fb + R.ga + R.gc
  baseC : 1 + 2*R.jc.total ≤ R.fc + R.ga + R.gb

omit [Fintype L] [DecidableEq L] in
theorem loss_swap (X Y Z : Finset L) : R.loss X Y Z = R.loss Y X Z := by
  simp only [loss,Block.loss_swap _ X Y Z]

omit [Fintype L] [DecidableEq L] in
theorem loss_flip (X Y Z : Finset L) : R.loss X Y Z = R.loss X Z Y := by
  simp only [loss,Block.loss_flip _ X Y Z]

omit [Fintype L] in
theorem Valid.loss_nonneg {R : Frame L} (h : R.Valid A B C) (X Y Z : Finset L) :
    0 ≤ R.loss X Y Z := by
  unfold loss
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (h.ja.loss_nonneg X Y Z)
    (h.jb.loss_nonneg X Y Z)) (h.jc.loss_nonneg X Y Z)) (h.pa.loss_nonneg X Y Z))
      (h.pb.loss_nonneg X Y Z)

end Frame
end GP.Even
