import GPEven.TableGeom

/-!
# The common triangle table of GP-199 §2

A nested chain splits a group on a final interval of levels.  Instead of
storing the individual differences of truncations, we store their telescoped
values for each of the four possible blocks of the chain: just A, just B,
just C, and both A and B.  The total weight of each block is its value with
first split 1.  The formulas sum over directions rather than testing which
direction is active, so the formulas are continuous across the interfaces.
-/

noncomputable section
namespace GP.Even

def FA (d l x y z : ℝ) : ℝ :=
  min (1 - y + d * z) (min (1 - z + y / l) (3 * x))

def GA (d l e x y z : ℝ) : ℝ :=
  max 0 (max (y - l * z) (max (min (l * z - (1 + e) * y) x)
    (z - y + (1 - 1/d) * min x y)))

def FC (l e x y z : ℝ) : ℝ :=
  min (1 - |x-y| + e * min x y) ((2*l+1)*z)

def GC (d e x y z : ℝ) : ℝ :=
  |x-y| + e * min (d*z) (min x y)

/-- Single-corner blocks below the short-base merger (A, and by reflection B). -/
def JA (s h a b t x y z : ℝ) : ℝ :=
  max 0 (x - y - D s h b * z) -
    max 0 (x - D (min t s) s a * y - D (min t s) h b * z)

/-- Single-corner block for C. -/
def JC (h b t x y z : ℝ) : ℝ :=
  max 0 (z - (x + y)) - max 0 (z - D t h b * (x + y))

/-- The two-corner block for the A direction, and by reflection for B. -/
def JP (s h b t x y z : ℝ) : ℝ :=
  max 0 (x - y - z) - max 0 (x - y - D (max t s) h b * z)

/-- One column of (2.6). pos and neg store W⁺ and W⁻. -/
structure Col where
  F : ℝ
  G : ℝ
  pos : ℝ
  neg : ℝ

/-- The split weights in the same column. -/
structure Split where
  pos : ℝ
  neg : ℝ

def Col.M (k : Col) (j : Split) : ℝ :=
  max (k.F - k.G + k.neg - (j.pos + j.neg)) (k.G - k.F + k.pos - (j.pos + j.neg))

def Col.value (k : Col) (j : Split) (p : ℝ) : ℝ :=
  if p = 0 then k.F else k.G + (j.pos - j.neg)

def noAngle (ka kb kc : Col) (ja jb jc : Split) (p : ℝ) : ℝ :=
  if p = 0 then 0 else max 0 (max (ka.M ja) (max (kb.M jb) (kc.M jc)))

variable {L : Type} [Fintype L] [DecidableEq L]

def byCorners (A B C : L) (U : Finset L) (a b c m : ℝ) : ℝ :=
  if A ∈ U then
    if B ∈ U then (if C ∈ U then 1-m else 1-c) else
      if C ∈ U then 1-b else a
  else
    if B ∈ U then (if C ∈ U then 1-a else b) else
      if C ∈ U then c else m

def colA (s h a b x y z : ℝ) : Col :=
  let d := Real.sqrt 3 * (alt s h / s) - 1/2
  let l := D s h b
  let e := 2 * clipC s h b
  ⟨FA d l x y z, GA d l e x y z, JA s h a b 1 x y z,
   JA s h a b 1 y x z + JC h b 1 x y z⟩

def colC (s h a b x y z : ℝ) : Col :=
  let d := Real.sqrt 3 * (alt s h / s) - 1/2
  let l := D s h b
  let e := 2 * clipC s h b
  ⟨FC l e x y z, GC d e x y z, JC h b 1 x y z,
   JA s h a b 1 x y z + JA s h a b 1 y x z + JP s h b 1 x y z + JP s h b 1 y x z⟩

def splitA (s h a b tA tB tC x y z : ℝ) : Split :=
  ⟨JA s h a b tA x y z, JA s h a b tB y x z + JC h b tC x y z⟩

def splitC (s h a b tA tB tC x y z : ℝ) : Split :=
  ⟨JC h b tC x y z,
   JA s h a b tA x y z + JA s h a b tB y x z + JP s h b tA x y z + JP s h b tB y x z⟩

def tabulate (A B C : L) (U : Finset L) (ka kb kc : Col) (ja jb jc : Split)
    (p : ℝ) : ℝ :=
  byCorners A B C U (ka.value ja p) (kb.value jb p) (kc.value jc p)
    (noAngle ka kb kc ja jb jc p)

def faceK (u v : Ultra L) (W : Finset L) (A B C : L) (x y z : ℝ) (U : Finset L) : ℝ :=
  let s := u.d A B
  let h := u.d A C
  let a := v.d A B
  let b := v.d A C
  let tA := delta u U A h
  let tB := delta u U B h
  let tC := delta u U C h
  tabulate A B C U (colA s h a b x y z) (colA s h a b y x z) (colC s h a b x y z)
    (splitA s h a b tA tB tC x y z) (splitA s h a b tB tA tC y x z)
    (splitC s h a b tA tB tC x y z) (chi W U)

def faceP (v : Ultra L) (A B C : L) (x y z : ℝ) (U : Finset L) : ℝ :=
  x * v.p A U + y * v.p B U + z * v.p C U

def faceF (u v : Ultra L) (W : Finset L) (A B C : L) (x y z : ℝ) (U : Finset L) : ℝ :=
  (ell v * faceP v A B C x y z U - faceK u v W A B C x y z U) /
    Real.sqrt ((ell v)^2 + 4)

end GP.Even
