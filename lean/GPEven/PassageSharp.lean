import GPEven.PassageEA

/-! Sharpness witnessed for every even cardinality ≥ 4 by translating
the suffix of the zigzag one unit after the first label. -/

noncomputable section
namespace GP.Even
open GP135 Finset

theorem translated_example (n : ℕ) (hn : 4 ≤ n) :
    ∃ X : Finset Plane, X.card = n ∧ GP199.shape X 1 := by
  let f : Fin n → Plane := fun i => Zig.point 0 1 i.val
  let X := univ.image f
  have hinj : Function.Injective f :=
    (Zig.point_inj 0 zero_le_one).comp Fin.val_injective
  have hx : X.card = n := by rw [show X = univ.image f from rfl,card_image_of_injective _ hinj,
    card_univ,Fintype.card_fin]
  have hn' : 2 ≤ X.card := by omega
  have hn'' : Fintype.card ↥X = n := by rw [Fintype.card_coe,hx]
  have hm (i : Fin n) : f i ∈ X := mem_image_of_mem _ (mem_univ i)
  have hl : 1 ≤ spacing X := by
    obtain ⟨a,ha,b,hb,hab,he⟩ := spacing_attained hn'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    have hne := mt (fun h : i.val = k.val => congrArg f (Fin.ext h)) hab
    exact (Zig.one_le_sep 0 zero_le_one hne).trans
      ((Zig.point_dist 0 zero_le_one _ _).trans_eq he)
  have hs : spacing X = 1 := by
    let i : Fin n := ⟨1,by omega⟩
    let k : Fin n := ⟨2,by omega⟩
    have hne : i ≠ k := fun h => (show (1:ℕ) ≠ 2 by decide) (congrArg Fin.val h)
    refine le_antisymm ((spacing_le (hm i) (hm k) (hinj.ne hne)).trans_eq ?_) hl
    change dist (Zig.point 0 1 1) (Zig.point 0 1 2) = 1
    rw [(Zig.point_tight zero_le_one (by norm_num : (1:ℕ) < 2)).mpr (by norm_num)]
    norm_num [Zig.sep]
  let g : Fin n → ↥X := fun i => ⟨f i, hm i⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hinj (congrArg Subtype.val h),?_⟩
    intro a
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    exact ⟨i,Subtype.ext hi⟩
  let e := (finCongr hn'').trans (Equiv.ofBijective g hg)
  refine ⟨X,hx,(library_shape hn').mpr ⟨e,0,by omega,?_⟩⟩
  intro i k
  rw [geoUltra_rho,hs,one_mul]
  rfl

theorem sharp_of_E (hE : GP199.E) : GP199.Sharp := by
  intro n hn he c hc
  obtain ⟨X,hx,hs⟩ := translated_example n hn
  have hn' : 2 ≤ X.card := by omega
  obtain ⟨_,_,_,_,_,_,h2,h1e,h2e,_⟩ := hE X hn' (hx.symm ▸ he)
  have h1 := h1e.mpr ⟨1,zero_le_one,hs⟩
  have hlt : 3 * (GP199.M X)^2 + (GP199.spacing X)^2 <
      4 * (GP199.Bstar (GP199.bottleneck X))^2 + (GP199.spacing X)^2 := by
    apply lt_of_le_of_ne h2
    intro e
    rcases h2e.mp e.symm with htwo|hnb
    · omega
    rw [library_bottleneck,library_binary] at hnb
    exact hnb (binary_of_translated hn' zero_lt_one hs)
  refine ⟨X,hx,?_⟩
  have hq : GP199.q^2 = 3/4 := q_sq
  rw [hq]
  linarith only [h1,mul_pos (sub_pos.mpr hc) (sub_pos.mpr hlt)]

theorem sharp_of (ha : StatementA) : GP199.Sharp := sharp_of_E (theoremE_of ha)

end GP.Even
