import GPEven.GradRect

/-! # The diameter estimate for two truncations in the same direction -/
noncomputable section
namespace GP.Even.Slope
open GP135

def Band (v : Speed) (l : ℝ) (f : ℝ → ℝ) : Prop :=
  Piece v (fun _ x y => x^2+y^2 ≤ l^2) f

namespace Band

variable {v : Speed} {l m : ℝ} {f g : ℝ → ℝ}

theorem zero (v : Speed) (l : ℝ) : Band v l (fun _ => 0) :=
  Piece.of_flat (Flat.const _ _) (by simpa using sq_nonneg l)

theorem congr (h : Band v l f) (e : Soon fun t => f t = g t) : Band v l g :=
  Piece.congr h e

theorem flip (h : Band v.flip l f) : Band v l f := by
  obtain ⟨x,y,hf,he⟩ := h
  exact ⟨-x,y,hf.flip,by simpa only [neg_sq] using he⟩

theorem neg (h : Band v l f) : Band v l (fun t => -f t) := by
  obtain ⟨x,y,hf,he⟩ := h
  exact ⟨-x,-y,hf.neg,by simpa only [neg_sq] using he⟩

theorem max (h : Band v l f) (k : Band v l g) :
    Band v l (fun t => Max.max (f t) (g t)) := Piece.max h k

theorem add (h : Band v l f) (k : Band v m g) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    Band v (l+m) (fun t => f t+g t) := by
  obtain ⟨x,y,hf,he⟩ := h
  obtain ⟨a,b,hg,hi⟩ := k
  exact ⟨x+a,y+b,hf.add hg,add_sq_bound hl hm he hi⟩

end Band

namespace Walk
variable {s h a b k r u : ℝ} {d : PairData s h a b k} (w : Walk d.params)

def thetaA (r t : ℝ) :=
  max 0 (w.x t-D (min r s) s a*w.y t-D r h b*w.z t)
def thetaC (r t : ℝ) :=
  max 0 (w.z t-D r h b*(w.x t+w.y t))

theorem thetaA_piece (hr : r ∈ Set.Icc (1:ℝ) h) :
    Piece w.v (fun _ => Rect s) (w.thetaA r) :=
  (Piece.of_flat (P := fun _ => Rect s) (Flat.const _ _) (Rect.zero d.short_pos)).max
    (Piece.of_flat ((w.dx.sub (w.dy.scale (D (min r s) s a))).sub (w.dz.scale (D r h b)))
      (CutBox.rect d hr))

theorem thetaC_piece (hr : r ∈ Set.Icc (1:ℝ) h) :
    Piece w.v (fun _ => Vertical s) (w.thetaC r) :=
  (Piece.of_flat (P := fun _ => Vertical s) (Flat.const _ _) (Vertical.zero d.short_pos)).max
    (Piece.of_flat (w.dz.sub ((w.dx.add w.dy).scale (D r h b))) (CutBox.vertical d hr))


theorem thetaA_diff (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) :
    Band w.v (3.8*s) (fun t => w.thetaA r t-w.thetaA u t) := by
  obtain ⟨x,y,hf,h₁⟩ := w.thetaA_piece hr
  obtain ⟨a,b,hg,h₂⟩ := w.thetaA_piece hu
  exact ⟨x-a,y-b,hf.sub hg,h₁.diff h₂⟩

theorem thetaC_diff (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) :
    Band w.v (3.8*s) (fun t => w.thetaC r t-w.thetaC u t) := by
  obtain ⟨x,y,hf,h₁⟩ := w.thetaC_piece hr
  obtain ⟨a,b,hg,h₂⟩ := w.thetaC_piece hu
  exact ⟨x-a,y-b,hf.sub hg,h₁.diff h₂⟩

theorem smallA (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) :
    Band w.v (3.8*s) (fun t => w.blockA r t-w.blockA u t) := by
  have e : min r s ∈ Set.Icc (1:ℝ) h :=
    ⟨le_min hr.1 d.s1,(min_le_left _ _).trans hr.2⟩
  have f : min u s ∈ Set.Icc (1:ℝ) h :=
    ⟨le_min hu.1 d.s1,(min_le_left _ _).trans hu.2⟩
  apply (w.thetaA_diff f e).congr
  apply Soon.all
  intro t
  simp only [thetaA,min_eq_left (min_le_right r s),min_eq_left (min_le_right u s),blockA,JA]
  ring

theorem smallAP (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) :
    Band w.v (3.8*s) (fun t => w.blockAP r t-w.blockAP u t) := by
  apply (w.thetaA_diff hu hr).congr
  apply Soon.all
  intro t
  simp only [blockAP,blockA,blockP,JA_add_JP d.short_pos d.aq,thetaA]
  ring

theorem smallC (hr : r ∈ Set.Icc (1:ℝ) h) (hu : u ∈ Set.Icc (1:ℝ) h) :
    Band w.v (3.8*s) (fun t => w.blockC r t-w.blockC u t) := by
  apply (w.thetaC_diff hu hr).congr
  apply Soon.all
  intro t
  simp only [blockC,JC,thetaC]
  ring

end Walk
end GP.Even.Slope
