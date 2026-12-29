/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedImageCFC
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoarseCover
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlockGaussian
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCovariance

/-!
# The slice coordinate and the fluctuation form under finite torus covers

For `N ∣ P` the reduction `π ⟨x, μ⟩ = ⟨torusReduce x, μ⟩` of the links of the unit lattices
`(ℤ/L P)^ι → (ℤ/L N)^ι` lies over the reduction `(ℤ/P)^ι → (ℤ/N)^ι` of the coarse lattices, block
by block (blocks of odd side `L`). The block coordinate map `C` (`sliceCoordinate`, QED3.tex
31a47c5 eq:photon-central-bond-elimination l.5457–5463, as a matrix on all links), its transpose,
and the fluctuation form `Δ̃_k = Cᵀ Δ_k C` (`sliceForm`, l.5623–5625) commute with the pullback
along `π`: eq:photon-exact-cover-consistency (l.6349–6354) at `O = C, Δ̃_k`, and for the transposes
(l.6364–6366), in the carrier's cover form `Matrix.IsWeightedImage π 1`. So do the orthogonal
projection `P` onto the fluctuation coordinates `V_k` (`sliceProjection`, l.5444–5445), the
resolvents `(Δ̃_k + x)⁻¹`, `x ≥ 0` (on the carrier `(T + x)⁻¹ P`, `T = P Δ̃_k P + (1 - P)`), the
square root `C_k^{1/2} = Δ̃_k^{-1/2}` (`sliceCovarianceRoot`, l.5726) and `Sq_k = C C_k^{1/2}`
(`sliceSqrt`, l.5765) with its transpose: all of eq:photon-exact-cover-consistency except
`H_k^ph` (`lineLandauMinimizer_comp_torusReduce`) and `Δ_k` (`isWeightedImage_lineCoarseForm`).

* `torusReduce_centralLink`, `mem_centralLinks_iff_torusReduce`: central links reduce to central
  links, and a link is central iff its reduction is.
* `sum_filter_link_eq`: the links above a link are the links from the sites above its site.
* `centralProjection_mulVec_comp_torusReduce`, `centralLift_mulVec_comp_torusReduce`,
  `transpose_centralLift_mulVec_comp_torusReduce`,
  `toMatrix'_torusLineAverage_mulVec_comp_torusReduce`,
  `transpose_toMatrix'_torusLineAverage_mulVec_comp_torusReduce`: the pieces of `C`.
* `isWeightedImage_sliceCoordinate`, `isWeightedImage_transpose_sliceCoordinate`,
  `isWeightedImage_sliceForm`.
* `torusAxialAverage_comp_torusReduce`, `torusAxialAverage_fiberSum`: the axial gauge functional.
* `isWeightedImage_sliceProjection`, `isWeightedImage_compression_sliceForm`,
  `isUnit_compression_sliceForm_add`, `isWeightedImage_inv_compression_sliceForm_add_mul`,
  `isWeightedImage_compressionInvSqrt_sliceForm`, `isWeightedImage_sliceCovarianceRoot`,
  `isWeightedImage_sliceSqrt`, `isWeightedImage_transpose_sliceSqrt`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Links

variable {X X' : Type*} [Fintype X'] [DecidableEq X]

/-- **The links above a link are the links from the sites above its site**: for a map `φ` of
the sites, `∑_{⟨φ l'.site, l'.dir⟩ = l} f l' = ∑_{φ x' = l.site} f ⟨x', l.dir⟩`. -/
theorem sum_filter_link_eq {M : Type*} [AddCommMonoid M] (φ : X' → X)
    (f : LatticeLink X' ι → M) (l : LatticeLink X ι) :
    ∑ l' ∈ univ.filter (fun l' : LatticeLink X' ι ↦ (⟨φ l'.site, l'.dir⟩ : LatticeLink X ι) = l),
      f l' = ∑ x' ∈ univ.filter (fun x' ↦ φ x' = l.site), f ⟨x', l.dir⟩ := by
  refine sum_nbij' (fun l' ↦ l'.site) (fun x' ↦ ⟨x', l.dir⟩) (fun l' hl ↦ ?_) (fun x' hx ↦ ?_)
    (fun l' hl ↦ ?_) (fun _ _ ↦ rfl) (fun l' hl ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hl ⊢
    rw [← hl]
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact LatticeLink.ext hx rfl
  · obtain rfl := (mem_filter.1 hl).2
    rfl
  · obtain rfl := (mem_filter.1 hl).2
    rfl

end Links

variable {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]

section Central

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **A central link reduces to the central link of the reduced coarse link.** -/
theorem torusReduce_centralLink (h : N ∣ P) (c : LatticeLink (ι → ZMod P) ι) :
    (⟨torusReduce ι (mul_dvd_mul_left L h) (centralLink L P c).site, (centralLink L P c).dir⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) = centralLink L N ⟨torusReduce ι h c.site, c.dir⟩ := by
  refine LatticeLink.ext ?_ rfl
  simp only [centralLink, map_add, torusReduce_torusBlockCenter h]
  congr 1
  funext ν
  rw [torusReduce_apply, map_intCast]

/-- **A link is central iff its reduction is** (blocks of odd side `L`): the reduction keeps the
offsets of the sites in their blocks. -/
theorem mem_centralLinks_iff_torusReduce (hL : Odd L) (h : N ∣ P)
    (l : LatticeLink (ι → ZMod (L * P)) ι) :
    (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι) ∈
      centralLinks ι L N ↔ l ∈ centralLinks ι L P := by
  constructor
  · intro hl
    obtain ⟨c', -, hc'⟩ := mem_image.1 hl
    obtain ⟨t, ht⟩ := hL
    have hd : c'.dir = l.dir := congrArg LatticeLink.dir hc'
    have hs : (centralLink L N c').site = torusReduce ι (mul_dvd_mul_left L h) l.site :=
      congrArg LatticeLink.site hc'
    have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (Pi.single c'.dir ((L / 2 : ℕ) : ℤ) : ι → ℤ) ν ∧
        (Pi.single c'.dir ((L / 2 : ℕ) : ℤ) : ι → ℤ) ν < L - (L / 2 : ℕ) := by
      intro ν
      by_cases hν : ν = c'.dir
      · subst hν
        simp only [Pi.single_eq_same]
        omega
      · simp only [Pi.single_eq_of_ne hν]
        omega
    have hoff : torusBlockOffset L P l.site = Pi.single c'.dir ((L / 2 : ℕ) : ℤ) := by
      rw [← torusBlockOffset_torusReduce h, ← hs]
      exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add c'.site hbox).2
    refine mem_image.2 ⟨⟨torusBlockIndex L P l.site, l.dir⟩, mem_univ _, ?_⟩
    refine LatticeLink.ext ?_ rfl
    calc (centralLink L P ⟨torusBlockIndex L P l.site, l.dir⟩).site
        = torusBlockCenter L P (torusBlockIndex L P l.site) +
            fun μ ↦ ((Pi.single c'.dir ((L / 2 : ℕ) : ℤ) : ι → ℤ) μ : ZMod (L * P)) := by
          rw [← hd]
          rfl
      _ = torusBlockCenter L P (torusBlockIndex L P l.site) +
            fun μ ↦ (torusBlockOffset L P l.site μ : ZMod (L * P)) := by rw [hoff]
      _ = l.site := torusBlockCenter_torusBlockIndex_add_torusBlockOffset l.site
  · intro hl
    obtain ⟨c, -, rfl⟩ := mem_image.1 hl
    rw [torusReduce_centralLink h c]
    exact centralLink_mem_centralLinks _

/-- `(L_c g)(b_c) = g(c)`. -/
theorem centralLift_mulVec_centralLink (hL : Odd L) (g : LatticeLink (ι → ZMod N) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) : (centralLift ι L N *ᵥ g) (centralLink L N c) = g c := by
  simp only [mulVec, dotProduct, centralLift_apply_centralLink hL, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte]

omit [NeZero L] in
/-- `L_c g` vanishes off the central links. -/
theorem centralLift_mulVec_of_notMem {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∉ centralLinks ι L N) (g : LatticeLink (ι → ZMod N) ι → ℝ) :
    (centralLift ι L N *ᵥ g) l = 0 := by
  simp only [mulVec, dotProduct, centralLift_apply_of_notMem hl, zero_mul, sum_const_zero]

/-- `(L_cᵀ v)(c) = v(b_c)`. -/
theorem transpose_centralLift_mulVec (v : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) : ((centralLift ι L N)ᵀ *ᵥ v) c = v (centralLink L N c) := by
  simp only [mulVec, dotProduct, transpose_apply, centralLift, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte]

/-- **`Π_c` commutes with the pullback.** -/
theorem centralProjection_mulVec_comp_torusReduce (hL : Odd L) (h : N ∣ P)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    centralProjection ι L P *ᵥ (fun l ↦ f ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun l ↦ (centralProjection ι L N *ᵥ f)
        ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  funext l
  simp only [centralProjection, mulVec_diagonal, mem_centralLinks_iff_torusReduce hL h]

/-- **`L_c` commutes with the pullbacks**: `L_c (g ∘ π) = (L_c g) ∘ π`. -/
theorem centralLift_mulVec_comp_torusReduce (hL : Odd L) (h : N ∣ P)
    (g : LatticeLink (ι → ZMod N) ι → ℝ) :
    centralLift ι L P *ᵥ (fun c ↦ g ⟨torusReduce ι h c.site, c.dir⟩) =
      fun l ↦ (centralLift ι L N *ᵥ g) ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  funext l
  by_cases hl : l ∈ centralLinks ι L P
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hl
    simp only [centralLift_mulVec_centralLink hL, torusReduce_centralLink h c]
  · rw [centralLift_mulVec_of_notMem hl,
      centralLift_mulVec_of_notMem ((not_congr (mem_centralLinks_iff_torusReduce hL h l)).2 hl)]

/-- **`L_cᵀ` commutes with the pullbacks.** -/
theorem transpose_centralLift_mulVec_comp_torusReduce (h : N ∣ P)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (centralLift ι L P)ᵀ *ᵥ (fun l ↦ f ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun c ↦ ((centralLift ι L N)ᵀ *ᵥ f) ⟨torusReduce ι h c.site, c.dir⟩ := by
  funext c
  simp only [transpose_centralLift_mulVec]
  rw [torusReduce_centralLink h c]

/-- **The matrix of the straight-line average commutes with the pullbacks.** -/
theorem toMatrix'_torusLineAverage_mulVec_comp_torusReduce (h : N ∣ P)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    LinearMap.toMatrix' (torusLineAverage L P) *ᵥ
        (fun l ↦ f ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun c ↦ (LinearMap.toMatrix' (torusLineAverage L N) *ᵥ f)
        ⟨torusReduce ι h c.site, c.dir⟩ := by
  simp only [LinearMap.toMatrix'_mulVec]
  exact torusLineAverage_comp_torusReduce h f

/-- **The transpose of the straight-line average commutes with the pullbacks** (the print's
"`Q_jᵀ` commutes with pullback", l.6361–6362): the average commutes with the fibre sums
(`torusLineAverage_fiberSum`), the adjoints of the pullbacks. -/
theorem transpose_toMatrix'_torusLineAverage_mulVec_comp_torusReduce (h : N ∣ P)
    (g : LatticeLink (ι → ZMod N) ι → ℝ) :
    (LinearMap.toMatrix' (torusLineAverage L P))ᵀ *ᵥ (fun c ↦ g ⟨torusReduce ι h c.site, c.dir⟩) =
      fun l ↦ ((LinearMap.toMatrix' (torusLineAverage L N))ᵀ *ᵥ g)
        ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  refine transpose_mulVec_comp_of_fiberSum (π := fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
      (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
    (π' := fun c : LatticeLink (ι → ZMod P) ι ↦
      (⟨torusReduce ι h c.site, c.dir⟩ : LatticeLink (ι → ZMod N) ι)) (fun v ↦ ?_) g
  funext r
  simp only [sum_filter_link_eq (ι := ι) (torusReduce ι h),
    sum_filter_link_eq (ι := ι) (torusReduce ι (mul_dvd_mul_left L h)),
    LinearMap.toMatrix'_mulVec]
  exact (torusLineAverage_fiberSum h v r).symm

end Central

section Slice

/-- `Π_c` on a cover is the weighted image of weight `1` of `Π_c`. -/
theorem isWeightedImage_centralProjection (hL : Odd L) (h : N ∣ P) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (centralProjection ι L P) (centralProjection ι L N) :=
  IsWeightedImage.of_mulVec fun ψ ↦ by
    simp only [Pi.one_apply, one_mul]
    exact centralProjection_mulVec_comp_torusReduce hL h ψ

/-- `L_c Q` on a cover is the weighted image of weight `1` of `L_c Q`. -/
theorem isWeightedImage_centralLift_mul_toMatrix' (hL : Odd L) (h : N ∣ P) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (centralLift ι L P * LinearMap.toMatrix' (torusLineAverage L P))
      (centralLift ι L N * LinearMap.toMatrix' (torusLineAverage L N)) :=
  IsWeightedImage.of_mulVec fun ψ ↦ by
    simp only [Pi.one_apply, one_mul, ← mulVec_mulVec]
    rw [toMatrix'_torusLineAverage_mulVec_comp_torusReduce h ψ,
      centralLift_mulVec_comp_torusReduce hL h]

/-- `Qᵀ L_cᵀ` on a cover is the weighted image of weight `1` of `Qᵀ L_cᵀ`. -/
theorem isWeightedImage_transpose_toMatrix'_mul_transpose_centralLift (h : N ∣ P) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 ((LinearMap.toMatrix' (torusLineAverage L P))ᵀ * (centralLift ι L P)ᵀ)
      ((LinearMap.toMatrix' (torusLineAverage L N))ᵀ * (centralLift ι L N)ᵀ) :=
  IsWeightedImage.of_mulVec fun ψ ↦ by
    simp only [Pi.one_apply, one_mul, ← mulVec_mulVec]
    rw [transpose_centralLift_mulVec_comp_torusReduce h ψ,
      transpose_toMatrix'_torusLineAverage_mulVec_comp_torusReduce h]

/-- **The block coordinate map commutes with the cover pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = C`, `C` of
eq:photon-central-bond-elimination l.5457–5463): for `N ∣ P` and odd `L`, `sliceCoordinate` on
`(ℤ/L P)^ι` is the weighted image of weight `1` of `sliceCoordinate` on `(ℤ/L N)^ι`; by
`IsWeightedImage.mulVec`, `C^P (w ∘ π) = (C^N w) ∘ π`. WEAKER THAN THE PRINT: nothing; the
carrier's `C` is a matrix on all links whose restriction to `V_k` is the print's `C`, and the
identity is stated for the whole matrix. STRONGER: every `N ∣ P` (the print takes `P = J N`, `J`
odd). -/
theorem isWeightedImage_sliceCoordinate (hL : Odd L) (h : N ∣ P) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (sliceCoordinate ι L P) (sliceCoordinate ι L N) := by
  have hc := isWeightedImage_centralProjection (ι := ι) hL h
  simp only [sliceCoordinate]
  exact (IsWeightedImage.one.sub hc).sub
    (((isWeightedImage_centralLift_mul_toMatrix' hL h).mul (IsWeightedImage.one.sub hc)).smul _)

/-- **The transpose of the block coordinate map commutes with the cover pullback** (the
transposes of eq:photon-exact-cover-consistency, l.6364–6366, at `O = C`). WEAKER THAN THE PRINT:
nothing (as for `isWeightedImage_sliceCoordinate`). STRONGER: every `N ∣ P`. -/
theorem isWeightedImage_transpose_sliceCoordinate (hL : Odd L) (h : N ∣ P) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (sliceCoordinate ι L P)ᵀ (sliceCoordinate ι L N)ᵀ := by
  have hc := isWeightedImage_centralProjection (ι := ι) hL h
  simp only [sliceCoordinate, transpose_sub, transpose_one, transpose_smul, transpose_mul,
    transpose_centralProjection]
  exact (IsWeightedImage.one.sub hc).sub
    (((IsWeightedImage.one.sub hc).mul
      (isWeightedImage_transpose_toMatrix'_mul_transpose_centralLift h)).smul _)

/-- **The fluctuation form commutes with the cover pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = Δ̃_k`, `Δ̃_k = Cᵀ Δ_k C` of l.5623–5625, in
the carrier's normalisation `Cᵀ (L^{(4-d)k} Δ_k) C`): a product of images (l.6366–6367).
WEAKER THAN THE PRINT: nothing (the normalisation is a scalar factor). STRONGER: every `N ∣ P`.
`Δ̃_k` is symmetric (`transpose_sliceForm`), so this is also the statement for its transpose. -/
theorem isWeightedImage_sliceForm (hL : Odd L) (h : N ∣ P) (k : ℕ) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (sliceForm ι L P k) (sliceForm ι L N k) := by
  simp only [sliceForm]
  exact ((isWeightedImage_transpose_sliceCoordinate hL h).mul
    ((isWeightedImage_lineCoarseForm (L := L) (mul_dvd_mul_left L h) k).smul _)).mul
    (isWeightedImage_sliceCoordinate hL h)

end Slice

section Axial

omit [NeZero L] [NeZero N] in
/-- **The averaged axial gauge functional commutes with the pullback**:
`τ^P (A ∘ π) (z, n) = τ^N A (π z, n)`. -/
theorem torusAxialAverage_comp_torusReduce (h : N ∣ P)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (p : (ι → ZMod P) × (blockOffsets L : Finset (ι → ℤ))) :
    torusAxialAverage L P (fun l ↦ A ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) p =
      torusAxialAverage L N A (torusReduce ι h p.1, p.2) := by
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk,
    pathSum_comp_map (fun μ ↦ torusReduce_single (mul_dvd_mul_left L h) μ),
    torusReduce_torusBlockCenter h]

/-- **The averaged axial gauge functional commutes with the fibre sums**:
`τ^N (π_* w) (z, n) = ∑_{π z' = z} τ^P w (z', n)`. -/
theorem torusAxialAverage_fiberSum (h : N ∣ P) (w : LatticeLink (ι → ZMod (L * P)) ι → ℝ)
    (p : (ι → ZMod N) × (blockOffsets L : Finset (ι → ℤ))) :
    torusAxialAverage L N (fun l ↦ ∑ x' ∈ univ.filter
      (fun x' ↦ torusReduce ι (mul_dvd_mul_left L h) x' = l.site), w ⟨x', l.dir⟩) p =
      ∑ z' ∈ univ.filter (fun z' ↦ torusReduce ι h z' = p.1),
        torusAxialAverage L P w (z', p.2) := by
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_sum, pathSum_fiberSum (fun μ ↦ torusReduce_single (mul_dvd_mul_left L h) μ),
    sum_filter_torusReduce_eq_torusBlockCenter h]

end Axial

section Root

/-- **The orthogonal projection onto the fluctuation coordinates commutes with the cover
pullback**: `P = sliceProjection` projects onto `V_k = {τ z = 0, z(b_c) = 0}` (QED3.tex 31a47c5
l.5444–5445); the print pulls back fluctuation coordinates (l.6339–6342) and uses the periodic
subspaces (l.6364–6365). Not an operator of the printed list: the carrier's `Δ̃_k` on `V_k`, its
resolvents and `C_k^{1/2}` are built from `P`. Proof: the pullback maps `V_k^N` into `V_k^P` and
the fibre sum maps `V_k^P` into `V_k^N` (`τ` and `Π_c` commute with both), and orthogonal
projections onto such subspaces are images (`IsWeightedImage.of_orthogonalProjection`). -/
theorem isWeightedImage_sliceProjection (hL : Odd L) (h : N ∣ P) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (sliceProjection ι L P) (sliceProjection ι L N) := by
  refine IsWeightedImage.of_orthogonalProjection transpose_sliceProjection
    (sliceProjection_mul_self hL) transpose_sliceProjection (sliceProjection_mul_self hL)
    (fun w hw ↦ ?_) (fun u ↦ ?_)
  · obtain ⟨h1, h2⟩ := (sliceProjection_mulVec_eq_self_iff hL w).1 hw
    refine (sliceProjection_mulVec_eq_self_iff hL _).2 ⟨?_, ?_⟩
    · have e := centralProjection_mulVec_comp_torusReduce hL h w
      rw [h1] at e
      exact e
    · funext p
      simp only [torusAxialAverage_comp_torusReduce h w p, h2, Pi.zero_apply]
  · have hw := (sliceProjection_mulVec_eq_self_iff hL (sliceProjection ι L P *ᵥ u)).1
      (by rw [mulVec_mulVec, sliceProjection_mul_self hL])
    refine (sliceProjection_mulVec_eq_self_iff hL _).2 ⟨?_, ?_⟩
    · funext l
      simp only [centralProjection, mulVec_diagonal, Pi.zero_apply]
      by_cases hl : l ∈ centralLinks ι L N
      · simp only [hl, ↓reduceIte, one_mul]
        refine sum_eq_zero fun t ht ↦ ?_
        have ht' : (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι) = l := (mem_filter.1 ht).2
        have htc : t ∈ centralLinks ι L P :=
          (mem_centralLinks_iff_torusReduce hL h t).1 (by rw [ht']; exact hl)
        have := congrFun hw.1 t
        simpa only [centralProjection, mulVec_diagonal, htc, ↓reduceIte, one_mul,
          Pi.zero_apply] using this
      · simp only [hl, ↓reduceIte, zero_mul]
    · funext p
      simp only [sum_filter_link_eq (ι := ι) (torusReduce ι (mul_dvd_mul_left L h))]
      rw [torusAxialAverage_fiberSum h _ p]
      exact sum_eq_zero fun z _ ↦ congrFun hw.2 (z, p.2)

/-- The compression `P Δ̃_k P + (1 - P)` of the fluctuation form commutes with the pullback. -/
theorem isWeightedImage_compression_sliceForm (hL : Odd L) (h : N ∣ P) (k : ℕ) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (compression (sliceProjection ι L P) (sliceForm ι L P k))
      (compression (sliceProjection ι L N) (sliceForm ι L N k)) := by
  have hP := isWeightedImage_sliceProjection (ι := ι) hL h
  simp only [compression]
  exact ((hP.mul (isWeightedImage_sliceForm hL h k)).mul hP).add (IsWeightedImage.one.sub hP)

/-- **The shifted compression of the fluctuation form is invertible** for `x ≥ 0`: it is at least
`min t₀ 1 + x > 0`, `t₀` the coercivity constant of `Δ̃_k` on `V_k`. -/
theorem isUnit_compression_sliceForm_add (hL : Odd L) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IsUnit (compression (sliceProjection ι L N) (sliceForm ι L N k) + x • 1) := by
  have hc := sliceCurlConstant_nonneg (L := L) (Fintype.card ι)
  have hpsd : (compression (sliceProjection ι L N) (sliceForm ι L N k) -
      min (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹ 1 • 1).PosSemidef :=
    posSemidef_compression_sub transpose_sliceProjection (sliceProjection_mul_self hL)
      (transpose_sliceForm k) fun v hv ↦ inv_mul_dotProduct_le_dotProduct_sliceForm_mulVec hL k v hv
  have hm : 0 < min (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹ 1 + x :=
    add_pos_of_pos_of_nonneg (lt_min (inv_pos.2 (by linarith)) one_pos) hx
  have e : compression (sliceProjection ι L N) (sliceForm ι L N k) + x • 1 =
      (compression (sliceProjection ι L N) (sliceForm ι L N k) -
        min (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹ 1 • 1) +
      (min (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹ 1 + x) • 1 := by
    rw [add_smul]
    abel
  rw [e]
  exact (Matrix.PosDef.posSemidef_add hpsd (Matrix.PosDef.one.smul hm)).isUnit

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] [NeZero P] in
/-- The reduction of the tori is onto. -/
theorem torusReduce_surjective {m n : ℕ} [NeZero m] (h : m ∣ n) :
    Function.Surjective (torusReduce ι h) := fun y ↦
  ⟨fun μ ↦ ((y μ).val : ZMod n), funext fun μ ↦ by
    rw [torusReduce_apply, map_natCast, ZMod.natCast_zmod_val]⟩

/-- **The resolvents of the fluctuation form commute with the cover pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6355 at `O = (Δ̃_k + x)⁻¹`, `x ≥ 0`). READING: the print's
`(Δ̃_k + x)⁻¹` acts on `V_k`; on the carrier it is `(T + x)⁻¹ P`, `T = P Δ̃_k P + (1 - P)` the
compression (`Matrix.compression`), which is `(Δ̃_k|_{V_k} + x)⁻¹` on `V_k = ran P` and `0` on
`ker P`. WEAKER THAN THE PRINT: nothing beyond that reading. STRONGER: every `N ∣ P`. Proof:
inversion of an invertible image (l.6367; `IsWeightedImage.inv`, the reduction being onto).

Label RV133-ag. THE RESOLVENT OF THE FLUCTUATION FORM ON COVERS, READ ON V_k. QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6355 at O = (Δ̃_k + x)⁻¹, x ≥ 0. READING: the print's
resolvent acts on V_k; here it is (T + x)⁻¹P, with P the projection onto V_k and T = PΔ̃_kP + (1 −
P), which is (Δ̃_k|_{V_k} + x)⁻¹ on V_k and 0 on ker P. The statement: this matrix on (ℤ/LP)^ι is
the image of weight 1 of the one on (ℤ/LN)^ι along the reduction of the links, that is O^{(2)}pj^* =
pj^*O^{(1)}. GENERALISATION: every N ∣ P with odd L; the print's ℓ₂ = Jℓ₁ with J odd (l.6338) is the
case P = JN, and admissibility of the sides is not asked. -/
theorem isWeightedImage_inv_compression_sliceForm_add_mul (hL : Odd L) (h : N ∣ P) (k : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1
      ((compression (sliceProjection ι L P) (sliceForm ι L P k) + x • 1)⁻¹ * sliceProjection ι L P)
      ((compression (sliceProjection ι L N) (sliceForm ι L N k) + x • 1)⁻¹ *
        sliceProjection ι L N) := by
  have hsurj : Function.Surjective (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
      (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (L * N)) ι)) := fun l ↦
    (torusReduce_surjective (ι := ι) (mul_dvd_mul_left L h) l.site).elim fun y hy ↦
      ⟨⟨y, l.dir⟩, LatticeLink.ext hy rfl⟩
  exact (((isWeightedImage_compression_sliceForm hL h k).add (IsWeightedImage.one.smul x)).inv
    hsurj (fun _ ↦ one_ne_zero) (isUnit_compression_sliceForm_add hL k hx)).mul
    (isWeightedImage_sliceProjection hL h)

/-- The inverse square root `T^{-1/2}` of the compression commutes with the pullback. -/
theorem isWeightedImage_compressionInvSqrt_sliceForm (hL : Odd L) (h : N ∣ P) (k : ℕ) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (compressionInvSqrt (sliceProjection ι L P) (sliceForm ι L P k))
      (compressionInvSqrt (sliceProjection ι L N) (sliceForm ι L N k)) := by
  have hsa : ∀ (M : ℕ) [NeZero M],
      IsSelfAdjoint (compression (sliceProjection ι L M) (sliceForm ι L M k)) := fun M _ ↦ by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact transpose_compression transpose_sliceProjection (transpose_sliceForm k)
  simp only [compressionInvSqrt]
  exact (isWeightedImage_compression_sliceForm hL h k).cfc (hsa P) (hsa N) _

/-- **The square root of the fluctuation covariance commutes with the cover pullback** (QED3.tex
31a47c5 eq:photon-exact-cover-consistency l.6349–6354 at `O = C_k^{1/2}`, `C_k^{1/2} = Δ̃_k^{-1/2}`
of eq:photon-square-root-decay l.5726, carried by `sliceCovarianceRoot = T^{-1/2} P`). WEAKER THAN
THE PRINT: nothing. ALTERNATIVE PROOF: the print derives it from the resolvents through
eq:photon-root-integral (l.5693–5697, l.6368); here the functional calculus of an image is an
image (`IsWeightedImage.cfc`, Lagrange interpolation on the two finite spectra). STRONGER: every
`N ∣ P`. `C_k^{1/2}` is symmetric, so this is also the statement for its transpose. -/
theorem isWeightedImage_sliceCovarianceRoot (hL : Odd L) (h : N ∣ P) (k : ℕ) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (sliceCovarianceRoot ι L P k) (sliceCovarianceRoot ι L N k) := by
  simp only [sliceCovarianceRoot]
  exact (isWeightedImage_compressionInvSqrt_sliceForm hL h k).mul
    (isWeightedImage_sliceProjection hL h)

/-- **`Sq_k` commutes with the cover pullback** (QED3.tex 31a47c5 eq:photon-exact-cover-consistency
l.6349–6354 at `O = Sq_k`, `Sq_k = C C_k^{1/2}` of l.5765, in the carrier's normalisation
`√s C C_k^{1/2}`). WEAKER THAN THE PRINT: nothing (the normalisation is a scalar). STRONGER: every
`N ∣ P`. -/
theorem isWeightedImage_sliceSqrt (hL : Odd L) (h : N ∣ P) (k : ℕ) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (sliceSqrt ι L P k) (sliceSqrt ι L N k) := by
  simp only [sliceSqrt]
  exact ((isWeightedImage_sliceCoordinate hL h).mul
    (isWeightedImage_sliceCovarianceRoot hL h k)).smul _

/-- **The transpose of `Sq_k` commutes with the cover pullback** (the transposes of
eq:photon-exact-cover-consistency, l.6364–6366, at `O = Sq_k`): `Sq_kᵀ = √s P T^{-1/2} Cᵀ`. -/
theorem isWeightedImage_transpose_sliceSqrt (hL : Odd L) (h : N ∣ P) (k : ℕ) :
    IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      1 (sliceSqrt ι L P k)ᵀ (sliceSqrt ι L N k)ᵀ := by
  simp only [sliceSqrt, sliceCovarianceRoot, transpose_smul, transpose_mul,
    transpose_sliceProjection, transpose_compressionInvSqrt]
  exact (((isWeightedImage_sliceProjection hL h).mul
    (isWeightedImage_compressionInvSqrt_sliceForm hL h k)).mul
    (isWeightedImage_transpose_sliceCoordinate hL h)).smul _

end Root

end LatticeGauge.Abelian
