/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCoordinates
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The orthonormal basis of the photon fluctuation space

[MB1, §3.2] (`MBM1.tex`, subsec:photon-fluctuation-root) chooses the coordinates of the
fluctuations of one block integration as follows:

> For an `L`-block `B(y)`, let `Bd(y)` denote its interior bond functions, with the counting inner
> product. [...] Choose an orthonormal basis `e_i^0` of simultaneous eigenvectors and translate it
> to `e_i^y`. This choice depends only on `L`. Each face between neighboring blocks has a central
> bond, on the line joining their centers. Let
> `V_k = ⊕_y ker τ_y ⊕ ⊕_{b noncentral face bond} ℝ δ_b`, `{Υ} = {e_i^y} ∪ {δ_b}`.

This file builds that basis on the torus `(ℤ/L N)^ι` blocked into `L`-blocks of odd side.

* **The block model** (independent of `N`): the interior bonds of a block (`BlockBond`, offsets `m`
  from the centre with `m` and `m + e_μ` in the box), the averaged axial gauge of one block
  `τ_0` (`blockAxialAverage`), and its kernel `ker τ_0` (`blockAxialKernel`) in the Euclidean
  space of the block bond functions.
* **Transfer to the torus** (`torusAxialAverage_apply_eq_blockAxialAverage`): the averaged axial
  gauge of the torus at the block `y` is `τ_0` of the restriction of the field to the interior
  bonds of the block (`blockLink`), the axial paths staying inside the block
  (`pathSum_comp_of_map_add`: path sums along an affine map of lattices; with sign-reversing
  steps, `pathSum_comp_of_map_add_units_smul`).
* **The links of the torus** are the interior bonds of the blocks (`blockLink`, injective) and the
  face links (`IsFaceLink`: the base site has offset `⌊L/2⌋` along the link), which contain the
  central links (`isFaceLink_centralLink`, `not_isFaceLink_blockLink`,
  `exists_blockLink_eq_or_isFaceLink`).
* **The basis** `sliceBasis b` (the columns `e_i^y = blockLink`-translate of `b i`, and `δ_b` for
  the noncentral face links `NoncentralFace`), for any orthonormal basis `b` of `ker τ_0`:
  it is orthonormal (`transpose_sliceBasis_mul_self`, `Eᵀ E = 1`), it lies in
  `W = {Π_c w = 0, τ w = 0}` (`sliceProjection_mul_sliceBasis`, `P E = E`), and it spans `W`, so
  that `E Eᵀ = P` (`sliceBasis_mul_transpose`): the coordinates `Eᵀ ζ` are the coordinates of the
  projected fluctuation `P ζ` in the basis. It has at most one coordinate per link
  (`card_sliceBasisIndex_le`), and a box `|z(Υ)| ≤ p₀` of the coordinates bounds the fluctuation
  by `(#κ + 1) p₀` on every link (`abs_sliceBasis_mulVec_le`).

The basis of `ker τ_0` is a parameter `b`; [MB1] takes it of simultaneous eigenvectors of the
coordinate reflections of the block. Every statement here holds for every orthonormal basis.

## References

* [MB1] *Maxwell block analysis* (`MBM1.tex` of the paper host), §3.2,
  eq:photon-fluctuation-dimension, eq:photon-coordinate-bijection.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix
open scoped RealInnerProductSpace

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Path sums along affine maps -/

section Affine

variable {X X' : Type*} [AddGroup X] [AddGroup X'] {e : ι → X} {e' : ι → X'}

omit [Fintype ι] [LinearOrder ι] in
/-- **Path sums along a signed cubical map of lattices**: if `φ` sends the step `e μ` to the step
`s_μ e' (σ μ)`, `s_μ = ±1`, the path sum of the pulled-back field (a reversed step reads the
reversed link with a sign) is the path sum of `A` along the image word, each step reversed where
`φ` reverses its direction (the coordinate reflections of MBM1.tex:678–679, 1322–1331). -/
theorem pathSum_comp_of_map_add_units_smul (φ : X → X') (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (hφ : ∀ x μ, φ (x + e μ) = φ x + (s μ : ℤ) • e' (σ μ)) (A : LatticeLink X' ι → ℝ) (x : X)
    (w : List (ι × Bool)) :
    pathSum e (fun l ↦ if s l.dir = 1 then A ⟨φ l.site, σ l.dir⟩
        else -A ⟨φ l.site - e' (σ l.dir), σ l.dir⟩) x w =
      pathSum e' A (φ x) (w.map fun p ↦ (σ p.1, if s p.1 = 1 then p.2 else !p.2)) := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨μ, b⟩ := p
    have hsub : φ (x - e μ) = φ x - (s μ : ℤ) • e' (σ μ) := by
      rw [eq_sub_iff_add_eq, ← hφ, sub_add_cancel]
    rw [List.map_cons, pathSum_cons, pathSum_cons, ih]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (s μ) with h | h
    · have h1 : φ (x + e μ) = φ x + e' (σ μ) := by rw [hφ, h]; simp
      have h2 : φ (x - e μ) = φ x - e' (σ μ) := by rw [hsub, h]; simp
      cases b <;> simp only [stepTarget, h, ↓reduceIte, h1, h2, Bool.false_eq_true]
    · have h1 : φ (x + e μ) = φ x - e' (σ μ) := by rw [hφ, h]; simp [sub_eq_add_neg]
      have h2 : φ (x - e μ) = φ x + e' (σ μ) := by rw [hsub, h]; simp
      cases b <;> simp only [stepTarget, h, hne, ↓reduceIte, h1, h2, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, add_sub_cancel_right, neg_neg]

omit [Fintype ι] [LinearOrder ι] in
/-- **Path sums along an affine map of lattices** sending the steps to the steps:
`∑_w A(φ ·) = ∑_{φ w} A`. -/
theorem pathSum_comp_of_map_add (φ : X → X') (hφ : ∀ x μ, φ (x + e μ) = φ x + e' μ)
    (A : LatticeLink X' ι → ℝ) (x : X) (w : List (ι × Bool)) :
    pathSum e (fun l ↦ A ⟨φ l.site, l.dir⟩) x w = pathSum e' A (φ x) w := by
  simpa using pathSum_comp_of_map_add_units_smul φ (Equiv.refl ι) (fun _ ↦ 1)
    (fun x μ ↦ by simpa using hφ x μ) A x w

end Affine

/-! ### The block model -/

section BlockModel

variable (ι) in
/-- **The interior bonds of an `L`-block**: the offsets `m` of the base site from the centre and
the directions `μ` with `m` in the box and `m_μ + 1 ≤ ⌊L/2⌋`. -/
def blockBonds (L : ℕ) : Finset ((ι → ℤ) × ι) :=
  (blockOffsets L ×ˢ univ).filter fun p ↦ p.1 p.2 + 1 ≤ (L / 2 : ℕ)

variable (ι) in
/-- The interior bonds of an `L`-block, as a type. -/
abbrev BlockBond (L : ℕ) : Type _ := {p // p ∈ blockBonds ι L}

variable {L : ℕ}

theorem mem_blockBonds {p : (ι → ℤ) × ι} :
    p ∈ blockBonds ι L ↔ p.1 ∈ blockOffsets L ∧ p.1 p.2 + 1 ≤ (L / 2 : ℕ) := by
  simp [blockBonds]

variable (ι) in
/-- A bond function of an `L`-block, extended by zero to the links of `ℤ^ι`. -/
def blockExtend (f : BlockBond ι L → ℝ) : LatticeLink (ι → ℤ) ι → ℝ :=
  fun l ↦ if h : (l.site, l.dir) ∈ blockBonds ι L then f ⟨_, h⟩ else 0

theorem blockExtend_add (f g : BlockBond ι L → ℝ) :
    blockExtend ι (f + g) = blockExtend ι f + blockExtend ι g := by
  funext l
  simp only [blockExtend, Pi.add_apply]
  split_ifs <;> simp

theorem blockExtend_smul (c : ℝ) (f : BlockBond ι L → ℝ) :
    blockExtend ι (c • f) = c • blockExtend ι f := by
  funext l
  simp only [blockExtend, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

variable (ι L) in
/-- **The averaged axial gauge of one block** `τ_0`: at the offset `n`, the average over the orders
of the directions of the sum of the bond function along the axial path from the centre to `n`. -/
def blockAxialAverage : (BlockBond ι L → ℝ) →ₗ[ℝ] ↥(blockOffsets L : Finset (ι → ℤ)) → ℝ where
  toFun f n := ∑ π : Equiv.Perm ι, ((Fintype.card (Equiv.Perm ι) : ℝ))⁻¹ *
    pathSum (Pi.single · 1) (blockExtend ι f) 0 (axialWord ((univ : Finset ι).toList.map π) n)
  map_add' f g := by
    ext n
    simp only [blockExtend_add, pathSum_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    ext n
    simp only [blockExtend_smul, pathSum_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sum]
    exact sum_congr rfl fun π _ ↦ by ring

variable (ι L) in
/-- **The block kernel** `ker τ_0`, in the Euclidean space of the bond functions of a block. -/
def blockAxialKernel : Submodule ℝ (EuclideanSpace ℝ (BlockBond ι L)) :=
  LinearMap.ker (blockAxialAverage ι L ∘ₗ
    (WithLp.linearEquiv 2 ℝ (BlockBond ι L → ℝ)).toLinearMap)

theorem mem_blockAxialKernel {f : EuclideanSpace ℝ (BlockBond ι L)} :
    f ∈ blockAxialKernel ι L ↔ blockAxialAverage ι L (WithLp.ofLp f) = 0 :=
  Iff.rfl

/-- The links of an axial path from the centre of a block to an offset of the block are interior
bonds of the block. -/
theorem mem_blockBonds_of_mem_pathLinks (hL : Odd L) (π : Equiv.Perm ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {l : LatticeLink (ι → ℤ) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) 0 (axialWord ((univ : Finset ι).toList.map π) n)) :
    (l.site, l.dir) ∈ blockBonds ι L := by
  have hn' := (mem_blockOffsets_iff_of_odd hL).1 hn
  have hl' : l ∈ pathLinks (Pi.single · 1) ((0 : ι → ℤ) + ∑ κ, (0 : ι → ℤ) κ • Pi.single κ 1)
      (axialWord ((univ : Finset ι).toList.map π) n) := by
    simpa using hl
  obtain ⟨q, hq, hqd, hqs⟩ := exists_eq_of_mem_pathLinks_axialWord (nodup_map_toList π)
    (n := n) (p := 0) (fun κ ↦ ⟨by simp, by simp⟩) (fun κ _ ↦ rfl) hl'
  have hqs' : l.site = q := by
    rw [hqs, zero_add]
    funext ν
    simp [Finset.sum_apply, Pi.single_apply]
  rw [mem_blockBonds, hqs']
  dsimp only
  refine ⟨(mem_blockOffsets_iff_of_odd hL).2 fun ν ↦ ?_, ?_⟩
  · have h1 := hq ν
    have h2 := hn' ν
    constructor <;> omega
  · have h2 := hn' l.dir
    omega

end BlockModel

/-! ### The blocks of the torus -/

section Torus

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The link of the block `y` at the interior bond `p`**: `⟨c(y) + m, μ⟩`. -/
def blockLink (y : ι → ZMod N) (p : BlockBond ι L) : LatticeLink (ι → ZMod (L * N)) ι :=
  ⟨torusBlockCenter L N y + fun ν ↦ (p.1.1 ν : ZMod (L * N)), p.1.2⟩

theorem blockLink_inj {y y' : ι → ZMod N} {p p' : BlockBond ι L}
    (h : blockLink L N y p = blockLink L N y' p') : y = y' ∧ p = p' := by
  have hm := (mem_blockBonds.1 p.2).1
  have hm' := (mem_blockBonds.1 p'.2).1
  have hd : p.1.2 = p'.1.2 := congrArg LatticeLink.dir h
  obtain ⟨hy, hmm⟩ := eq_and_eq_of_torusBlockCenter_add_eq hm hm' (congrArg LatticeLink.site h)
  exact ⟨hy, Subtype.ext (Prod.ext hmm hd)⟩

/-- The block offset of the base site of `blockLink y p` is `m`. -/
theorem torusBlockOffset_blockLink_site (y : ι → ZMod N) (p : BlockBond ι L) :
    torusBlockOffset L N (blockLink L N y p).site = p.1.1 :=
  (torusBlockIndex_torusBlockOffset_torusBlockCenter_add y
    (mem_blockOffsets.1 (mem_blockBonds.1 p.2).1)).2

theorem torusBlockIndex_blockLink_site (y : ι → ZMod N) (p : BlockBond ι L) :
    torusBlockIndex L N (blockLink L N y p).site = y :=
  (torusBlockIndex_torusBlockOffset_torusBlockCenter_add y
    (mem_blockOffsets.1 (mem_blockBonds.1 p.2).1)).1

omit [NeZero L] [NeZero N] in
/-- **The averaged axial gauge of the torus at a block is `τ_0` of the block restriction**: the
axial paths from the centre of the block `y` traverse only interior bonds of the block. -/
theorem torusAxialAverage_apply_eq_blockAxialAverage (hL : Odd L)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) (y : ι → ZMod N)
    (n : (blockOffsets L : Finset (ι → ℤ))) :
    torusAxialAverage L N A (y, n) =
      blockAxialAverage ι L (fun p ↦ A (blockLink L N y p)) n := by
  simp only [torusAxialAverage, blockAxialAverage, LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_congr rfl fun π _ ↦ ?_
  congr 1
  set φ : (ι → ℤ) → ι → ZMod (L * N) :=
    fun m ↦ torusBlockCenter L N y + fun ν ↦ (m ν : ZMod (L * N))
  have hφ : ∀ (m : ι → ℤ) (μ : ι), φ (m + Pi.single μ 1) = φ m + Pi.single μ 1 := by
    intro m μ
    funext ν
    simp only [φ, Pi.add_apply]
    rw [add_assoc]
    congr 1
    by_cases hν : ν = μ
    · subst hν; simp
    · simp [Pi.single_eq_of_ne hν]
  have hφ0 : φ 0 = torusBlockCenter L N y := by
    funext ν
    simp [φ]
  rw [← hφ0, ← pathSum_comp_of_map_add φ hφ]
  refine pathSum_congr fun l hl ↦ ?_
  have hmem := mem_blockBonds_of_mem_pathLinks hL π n.2 hl
  simp only [blockExtend, blockLink, φ, hmem, ↓reduceDIte]

variable (L N) in
/-- **A face link**: its base site has the offset `⌊L/2⌋` along the link, so that the link joins
two neighbouring blocks. -/
def IsFaceLink (l : LatticeLink (ι → ZMod (L * N)) ι) : Prop :=
  torusBlockOffset L N l.site l.dir = (L / 2 : ℕ)

instance (l : LatticeLink (ι → ZMod (L * N)) ι) : Decidable (IsFaceLink L N l) := by
  unfold IsFaceLink
  infer_instance

/-- The interior bonds of the blocks are not face links. -/
theorem not_isFaceLink_blockLink (y : ι → ZMod N) (p : BlockBond ι L) :
    ¬ IsFaceLink L N (blockLink L N y p) := by
  intro h
  have hp := (mem_blockBonds.1 p.2).2
  rw [IsFaceLink, torusBlockOffset_blockLink_site] at h
  change p.1.1 p.1.2 = _ at h
  omega

omit [Fintype ι] in
/-- **The central links are face links.** -/
theorem isFaceLink_centralLink [Finite ι] (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι) :
    IsFaceLink L N (centralLink L N c) := by
  have := Fintype.ofFinite ι
  have hmem := single_mem_blockOffsets (ι := ι) hL c.dir (t := ((L / 2 : ℕ) : ℤ))
    ⟨by omega, le_rfl⟩
  have h := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add c.site
    (mem_blockOffsets.1 hmem)).2
  rw [IsFaceLink]
  simp only [centralLink]
  rw [h, Pi.single_eq_same]

/-- **Every link is an interior bond of a block or a face link.** -/
theorem exists_blockLink_eq_or_isFaceLink (hL : Odd L) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    (∃ y p, blockLink L N y p = l) ∨ IsFaceLink L N l := by
  set m := torusBlockOffset L N l.site
  have hm : m ∈ blockOffsets L := mem_blockOffsets.2 (torusBlockOffset_mem_box l.site)
  have hm' := (mem_blockOffsets_iff_of_odd hL).1 hm l.dir
  by_cases hf : m l.dir = (L / 2 : ℕ)
  · exact Or.inr hf
  · have hp : (m, l.dir) ∈ blockBonds ι L :=
      mem_blockBonds.2 ⟨hm, show m l.dir + 1 ≤ (L / 2 : ℕ) by omega⟩
    refine Or.inl ⟨torusBlockIndex L N l.site, ⟨_, hp⟩, LatticeLink.ext ?_ rfl⟩
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset l.site

variable (ι L N) in
/-- **The noncentral face links**, the support of the coordinates `δ_b` of [MB1]. -/
abbrev NoncentralFace : Type _ :=
  {l : LatticeLink (ι → ZMod (L * N)) ι // IsFaceLink L N l ∧ l ∉ centralLinks ι L N}

/-! ### The basis -/

variable (L N) in
/-- **The interior bonds of the blocks**, a partial permutation matrix: the column `(y, p)` is
`δ_{blockLink y p}`. -/
def blockLinkMatrix :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) ((ι → ZMod N) × BlockBond ι L) ℝ :=
  fun l q ↦ if blockLink L N q.1 q.2 = l then 1 else 0

variable (N) in
/-- **The block basis on every block**: the column `(y, i)` is the basis vector `b i` of
`ker τ_0` on the block `y`. -/
def blockBasisMatrix {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    Matrix ((ι → ZMod N) × BlockBond ι L) ((ι → ZMod N) × κ) ℝ :=
  fun q c ↦ if q.1 = c.1 then (b c.2 : EuclideanSpace ℝ (BlockBond ι L)) q.2 else 0

variable (ι L N) in
/-- **The noncentral face links**, the columns `δ_b`. -/
def faceMatrix : Matrix (LatticeLink (ι → ZMod (L * N)) ι) (NoncentralFace ι L N) ℝ :=
  fun l f ↦ if f.1 = l then 1 else 0

variable (N) in
/-- **The orthonormal basis of the fluctuation space** `{Υ} = {e_i^y} ∪ {δ_b}` of [MB1, §3.2], as
the columns of a matrix: `e_i^y` is the basis vector `b i` of `ker τ_0` on the block `y`, `δ_b` the
point mass of a noncentral face link `b`. -/
def sliceBasis {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ℝ :=
  fromCols (blockLinkMatrix L N * blockBasisMatrix N b) (faceMatrix ι L N)

theorem transpose_blockLinkMatrix_mul_self :
    (blockLinkMatrix (ι := ι) L N)ᵀ * blockLinkMatrix (ι := ι) L N = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, transpose_apply, blockLinkMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single (blockLink L N q.1 q.2) (fun l _ hl ↦ by rw [ite_eq_right (Ne.symm hl),
    zero_mul]) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, one_mul]
  by_cases h : q = q'
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right fun e ↦
      h (Prod.ext (blockLink_inj e).1.symm (blockLink_inj e).2.symm)]

theorem transpose_blockLinkMatrix_mul_faceMatrix :
    (blockLinkMatrix (ι := ι) L N)ᵀ * faceMatrix ι L N = 0 := by
  ext q f
  simp only [Matrix.mul_apply, transpose_apply, blockLinkMatrix, faceMatrix, Matrix.zero_apply]
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases h : blockLink L N q.1 q.2 = l
  · subst h
    rw [ite_eq_right (show ¬ (f.1 = blockLink L N q.1 q.2) from
      fun e ↦ not_isFaceLink_blockLink q.1 q.2 (e ▸ f.2.1)), mul_zero]
  · rw [ite_eq_right h, zero_mul]

theorem transpose_faceMatrix_mul_self : (faceMatrix ι L N)ᵀ * faceMatrix ι L N = 1 := by
  ext f f'
  simp only [Matrix.mul_apply, transpose_apply, faceMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single f.1 (fun l _ hl ↦ by rw [ite_eq_right (Ne.symm hl), zero_mul])
    (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, one_mul]
  by_cases h : f = f'
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right fun e ↦ h (Subtype.ext e.symm)]

omit [NeZero L] in
theorem transpose_blockBasisMatrix_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    (blockBasisMatrix N b)ᵀ * blockBasisMatrix N b = 1 := by
  ext c c'
  simp only [Matrix.mul_apply, transpose_apply, blockBasisMatrix, Matrix.one_apply,
      Fintype.sum_prod_type]
  have hinner : ∀ i j : κ, ∑ p : BlockBond ι L,
      (b i : EuclideanSpace ℝ (BlockBond ι L)) p * (b j : EuclideanSpace ℝ (BlockBond ι L)) p =
        if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.1 b.orthonormal i j
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [← h]
    exact sum_congr rfl fun p _ ↦ by simp [mul_comm]
  by_cases h1 : c.1 = c'.1
  · rw [Finset.sum_eq_single c.1 (fun y _ hy ↦ sum_eq_zero fun p _ ↦ by
      rw [ite_eq_right hy, zero_mul]) (fun h ↦ absurd (mem_univ _) h)]
    simp only [↓reduceIte, h1]
    rw [hinner]
    by_cases h2 : c.2 = c'.2
    · rw [ite_eq_left h2, ite_eq_left (Prod.ext h1 h2)]
    · rw [ite_eq_right h2, ite_eq_right fun e ↦ h2 (congrArg Prod.snd e)]
  · rw [ite_eq_right fun e ↦ h1 (congrArg Prod.fst e)]
    refine sum_eq_zero fun y _ ↦ sum_eq_zero fun p _ ↦ ?_
    by_cases hy : y = c.1
    · rw [ite_eq_right (fun e ↦ h1 (hy.symm.trans e)), mul_zero]
    · rw [ite_eq_right hy, zero_mul]

/-- **The basis is orthonormal**: `Eᵀ E = 1`. -/
theorem transpose_sliceBasis_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    (sliceBasis (ι := ι) N b)ᵀ * sliceBasis N b = 1 := by
  have hGF := transpose_blockLinkMatrix_mul_faceMatrix (ι := ι) (L := L) (N := N)
  have hFG : (faceMatrix ι L N)ᵀ * blockLinkMatrix (ι := ι) L N = 0 := by
    rw [← transpose_transpose (blockLinkMatrix L N), ← transpose_mul, hGF, transpose_zero]
  rw [sliceBasis, transpose_fromCols, fromRows_mul_fromCols, transpose_mul, ← fromBlocks_one]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockLinkMatrix L N)ᵀ,
      transpose_blockLinkMatrix_mul_self, Matrix.one_mul, transpose_blockBasisMatrix_mul_self]
  · rw [Matrix.mul_assoc, hGF, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, hFG, Matrix.zero_mul]
  · exact transpose_faceMatrix_mul_self

/-! ### The basis spans the fluctuation space -/

theorem blockLinkMatrix_mulVec_blockLink (u : (ι → ZMod N) × BlockBond ι L → ℝ)
    (y : ι → ZMod N) (p : BlockBond ι L) :
    (blockLinkMatrix L N *ᵥ u) (blockLink L N y p) = u (y, p) := by
  simp only [mulVec, dotProduct, blockLinkMatrix]
  rw [Finset.sum_eq_single (y, p) (fun q _ hq ↦ by
    rw [ite_eq_right fun e ↦ hq (Prod.ext (blockLink_inj e).1 (blockLink_inj e).2), zero_mul])
    (fun h ↦ absurd (mem_univ _) h)]
  simp

theorem blockLinkMatrix_mulVec_of_isFaceLink (u : (ι → ZMod N) × BlockBond ι L → ℝ)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : IsFaceLink L N l) :
    (blockLinkMatrix L N *ᵥ u) l = 0 := by
  simp only [mulVec, dotProduct, blockLinkMatrix]
  refine sum_eq_zero fun q _ ↦ ?_
  rw [ite_eq_right fun (e : blockLink L N q.1 q.2 = l) ↦
    not_isFaceLink_blockLink q.1 q.2 (e ▸ hl), zero_mul]

theorem transpose_blockLinkMatrix_mulVec (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (q : (ι → ZMod N) × BlockBond ι L) :
    ((blockLinkMatrix L N)ᵀ *ᵥ w) q = w (blockLink L N q.1 q.2) := by
  simp only [mulVec, dotProduct, transpose_apply, blockLinkMatrix]
  rw [Finset.sum_eq_single (blockLink L N q.1 q.2) (fun l _ hl ↦ by
    rw [ite_eq_right (Ne.symm hl), zero_mul]) (fun h ↦ absurd (mem_univ _) h)]
  simp

theorem faceMatrix_mulVec (u : NoncentralFace ι L N → ℝ) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    (faceMatrix ι L N *ᵥ u) l =
      if h : IsFaceLink L N l ∧ l ∉ centralLinks ι L N then u ⟨l, h⟩ else 0 := by
  simp only [mulVec, dotProduct, faceMatrix]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l, h⟩ (fun f _ hf ↦ by
      rw [ite_eq_right fun e ↦ hf (Subtype.ext e), zero_mul]) (fun h ↦ absurd (mem_univ _) h)]
    simp
  · refine sum_eq_zero fun f _ ↦ ?_
    rw [ite_eq_right fun (e : f.1 = l) ↦ h (e ▸ f.2), zero_mul]

theorem transpose_faceMatrix_mulVec (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (f : NoncentralFace ι L N) : ((faceMatrix ι L N)ᵀ *ᵥ w) f = w f.1 := by
  simp only [mulVec, dotProduct, transpose_apply, faceMatrix]
  rw [Finset.sum_eq_single f.1 (fun l _ hl ↦ by rw [ite_eq_right (Ne.symm hl), zero_mul])
    (fun h ↦ absurd (mem_univ _) h)]
  simp

omit [NeZero L] in
/-- **The block basis expands the block fields of `ker τ_0`**: `B̃ B̃ᵀ u = u` when the field of
every block lies in `ker τ_0`. -/
theorem blockBasisMatrix_mulVec_transpose_mulVec {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (u : (ι → ZMod N) × BlockBond ι L → ℝ)
    (hu : ∀ y, WithLp.toLp 2 (fun p ↦ u (y, p)) ∈ blockAxialKernel ι L) :
    blockBasisMatrix N b *ᵥ ((blockBasisMatrix N b)ᵀ *ᵥ u) = u := by
  funext q
  obtain ⟨y, p⟩ := q
  have hexp := congrArg (fun x : blockAxialKernel ι L ↦ (x : EuclideanSpace ℝ (BlockBond ι L)) p)
    (b.sum_repr' ⟨_, hu y⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hexp
  simp only [mulVec, dotProduct, transpose_apply, blockBasisMatrix, Fintype.sum_prod_type,
    ite_zero_mul]
  rw [Finset.sum_eq_single y (fun x _ hx ↦ sum_eq_zero fun i _ ↦ ite_eq_right (Ne.symm hx))
    (fun h ↦ absurd (mem_univ _) h), ← hexp]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_left rfl, mul_comm]
  congr 1
  rw [Finset.sum_eq_single y (fun x _ hx ↦ sum_eq_zero fun p' _ ↦ ite_eq_right hx)
    (fun h ↦ absurd (mem_univ _) h)]
  refine sum_congr rfl fun p' _ ↦ ?_
  rw [ite_eq_left rfl, mul_comm]

omit [NeZero L] in
theorem sliceBasis_apply_inl {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (l : LatticeLink (ι → ZMod (L * N)) ι) (c : (ι → ZMod N) × κ) :
    sliceBasis N b l (.inl c) = (blockLinkMatrix L N *ᵥ fun q ↦ blockBasisMatrix N b q c) l := by
  simp only [sliceBasis, fromCols_apply_inl, Matrix.mul_apply, mulVec, dotProduct]

omit [NeZero L] in
theorem sliceBasis_apply_inr {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (l : LatticeLink (ι → ZMod (L * N)) ι) (f : NoncentralFace ι L N) :
    sliceBasis N b l (.inr f) = if f.1 = l then 1 else 0 := by
  simp only [sliceBasis, fromCols_apply_inr, faceMatrix]

/-- **The basis vectors lie in the fluctuation space**: `P E = E`, `W` being the range of the
slice projection `P`. -/
theorem sliceProjection_mul_sliceBasis (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    sliceProjection ι L N * sliceBasis N b = sliceBasis N b := by
  ext l c
  set v : LatticeLink (ι → ZMod (L * N)) ι → ℝ := fun l' ↦ sliceBasis N b l' c with hv
  have hface : ∀ (z : ι → ZMod N) (p : BlockBond ι L), v (blockLink L N z p) =
      match c with
      | .inl c => blockBasisMatrix N b (z, p) c
      | .inr _ => 0 := by
    intro z p
    rcases c with c | f
    · simp only [hv, sliceBasis_apply_inl, blockLinkMatrix_mulVec_blockLink]
    · simp only [hv, sliceBasis_apply_inr]
      exact ite_eq_right fun (e : f.1 = blockLink L N z p) ↦
        not_isFaceLink_blockLink z p (e ▸ f.2.1)
  have key : sliceProjection ι L N *ᵥ v = v := by
    refine (sliceProjection_mulVec_eq_self_iff hL v).2 ⟨?_, ?_⟩
    · funext l'
      rw [centralProjection, mulVec_diagonal, Pi.zero_apply]
      split_ifs with hcl
      · obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hcl
        rw [one_mul]
        rcases c with c | f
        · simp only [hv, sliceBasis_apply_inl]
          exact blockLinkMatrix_mulVec_of_isFaceLink _ (isFaceLink_centralLink hL c')
        · simp only [hv, sliceBasis_apply_inr]
          exact ite_eq_right fun (e : f.1 = centralLink L N c') ↦
            f.2.2 (e ▸ centralLink_mem_centralLinks c')
      · rw [zero_mul]
    · funext ⟨z, n⟩
      rw [torusAxialAverage_apply_eq_blockAxialAverage hL, Pi.zero_apply]
      have hfun : (fun p ↦ v (blockLink L N z p)) =
          match c with
          | .inl c => if z = c.1 then WithLp.ofLp (b c.2 : EuclideanSpace ℝ (BlockBond ι L))
              else 0
          | .inr _ => 0 := by
        funext p
        rw [hface]
        rcases c with c | f
        · simp only [blockBasisMatrix]
          split_ifs <;> rfl
        · rfl
      rw [hfun]
      rcases c with c | f
      · dsimp only
        split_ifs
        · exact congrFun (mem_blockAxialKernel.1 (b c.2).2) n
        · rw [map_zero, Pi.zero_apply]
      · rw [map_zero, Pi.zero_apply]
  exact congrFun key l

/-- **The basis spans the fluctuation space**: `E Eᵀ w = w` for `w ∈ W`. Each block part of `w`
lies in `ker τ_0` (`torusAxialAverage_apply_eq_blockAxialAverage`), the face part is spanned by
the `δ_b`, and `w` vanishes on the central links. -/
theorem sliceBasis_mulVec_transpose_mulVec (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hw : sliceProjection ι L N *ᵥ w = w) :
    sliceBasis N b *ᵥ ((sliceBasis N b)ᵀ *ᵥ w) = w := by
  obtain ⟨hPc, hτ⟩ := (sliceProjection_mulVec_eq_self_iff hL w).1 hw
  have hu : ∀ y, WithLp.toLp 2 (fun p ↦ ((blockLinkMatrix L N)ᵀ *ᵥ w) (y, p)) ∈
      blockAxialKernel ι L := by
    intro y
    rw [mem_blockAxialKernel]
    funext n
    simp only [transpose_blockLinkMatrix_mulVec, Pi.zero_apply]
    rw [← torusAxialAverage_apply_eq_blockAxialAverage hL]
    exact congrFun hτ (y, n)
  rw [mulVec_mulVec, sliceBasis, transpose_fromCols, fromCols_mul_fromRows, add_mulVec,
    transpose_mul]
  simp only [← mulVec_mulVec]
  rw [blockBasisMatrix_mulVec_transpose_mulVec b _ hu]
  funext l
  rw [Pi.add_apply]
  rcases exists_blockLink_eq_or_isFaceLink hL l with ⟨y, p, rfl⟩ | hf
  · rw [blockLinkMatrix_mulVec_blockLink, transpose_blockLinkMatrix_mulVec, faceMatrix_mulVec,
      dite_eq_right (fun h ↦ not_isFaceLink_blockLink y p h.1), add_zero]
  · rw [blockLinkMatrix_mulVec_of_isFaceLink _ hf, zero_add, faceMatrix_mulVec]
    split_ifs with h
    · rw [transpose_faceMatrix_mulVec]
    · have hc : l ∈ centralLinks ι L N := by
        by_contra hc
        exact h ⟨hf, hc⟩
      have := congrFun hPc l
      rw [centralProjection, mulVec_diagonal, ite_eq_left hc, one_mul] at this
      exact this.symm

/-- **The basis is an orthonormal basis of the fluctuation space**: `E Eᵀ = P`. -/
theorem sliceBasis_mul_transpose (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    sliceBasis N b * (sliceBasis N b)ᵀ = sliceProjection ι L N := by
  have hPE := sliceProjection_mul_sliceBasis (N := N) hL b
  have hEP : (sliceBasis N b)ᵀ * sliceProjection ι L N = (sliceBasis N b)ᵀ := by
    conv_lhs => rw [← transpose_sliceProjection]
    rw [← transpose_mul, hPE]
  refine ext_of_mulVec_single fun l ↦ ?_
  set v : LatticeLink (ι → ZMod (L * N)) ι → ℝ := Pi.single l 1
  have hPv : sliceProjection ι L N *ᵥ (sliceProjection ι L N *ᵥ v) =
      sliceProjection ι L N *ᵥ v := by
    rw [mulVec_mulVec, sliceProjection_mul_self hL]
  rw [← mulVec_mulVec, ← sliceBasis_mulVec_transpose_mulVec hL b hPv, mulVec_mulVec _ _
    (sliceProjection ι L N), hEP]

/-- **The coordinates of the projected fluctuation are those of the fluctuation**:
`Eᵀ P x = Eᵀ x`. -/
theorem transpose_sliceBasis_mulVec_sliceProjection (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (x : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (sliceBasis N b)ᵀ *ᵥ (sliceProjection ι L N *ᵥ x) = (sliceBasis N b)ᵀ *ᵥ x := by
  rw [mulVec_mulVec, ← transpose_sliceProjection, ← transpose_mul,
    sliceProjection_mul_sliceBasis hL]

/-- **The basis reconstructs the projected fluctuation**: `E Eᵀ x = P x`. -/
theorem sliceBasis_mulVec_transpose_mulVec_eq (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (x : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceBasis N b *ᵥ ((sliceBasis N b)ᵀ *ᵥ x) = sliceProjection ι L N *ᵥ x := by
  rw [mulVec_mulVec, sliceBasis_mul_transpose hL]

/-- **The fluctuation space has at most one coordinate per link**: `dim V ≤ #links`, the basis
being orthonormal. -/
theorem card_sliceBasisIndex_le {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    Fintype.card ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ≤
      Fintype.card (LatticeLink (ι → ZMod (L * N)) ι) := by
  classical
  calc Fintype.card ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
      = ((sliceBasis N b)ᵀ * sliceBasis N b).rank := by
        rw [transpose_sliceBasis_mul_self, rank_one]
    _ ≤ (sliceBasis N b).rank := rank_mul_le_right _ _
    _ ≤ _ := rank_le_card_height _

omit [NeZero L] in
theorem abs_blockAxialKernel_apply_le_one {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (i : κ) (p : BlockBond ι L) :
    |(b i : EuclideanSpace ℝ (BlockBond ι L)) p| ≤ 1 := by
  have h1 : ‖(b i : EuclideanSpace ℝ (BlockBond ι L))‖ = 1 := by
    rw [Submodule.norm_coe]
    exact b.orthonormal.1 i
  have h := PiLp.norm_apply_le (b i : EuclideanSpace ℝ (BlockBond ι L)) p
  rw [h1, Real.norm_eq_abs] at h
  exact h

/-- **The basis is local**: a box `|z(Υ)| ≤ p₀` of the coordinates gives the fluctuation the bound
`|(E z)(l)| ≤ (#κ + 1) p₀` on every link, uniformly in the torus. -/
theorem abs_sliceBasis_mulVec_le (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    {z : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ} (hz : ∀ c, |z c| ≤ p₀)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |(sliceBasis N b *ᵥ z) l| ≤ (Fintype.card κ + 1) * p₀ := by
  have hsplit : sliceBasis N b *ᵥ z = blockLinkMatrix L N *ᵥ
      (blockBasisMatrix N b *ᵥ fun c ↦ z (.inl c)) + faceMatrix ι L N *ᵥ fun f ↦ z (.inr f) := by
    funext l'
    simp only [sliceBasis, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      fromCols_apply_inl, fromCols_apply_inr, Matrix.mul_apply, sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact sum_congr rfl fun q _ ↦ by rw [mul_sum]; exact sum_congr rfl fun c _ ↦ by ring
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rw [hsplit, Pi.add_apply]
  rcases exists_blockLink_eq_or_isFaceLink hL l with ⟨y, p, rfl⟩ | hf
  · rw [blockLinkMatrix_mulVec_blockLink, faceMatrix_mulVec,
      dite_eq_right (fun h ↦ not_isFaceLink_blockLink y p h.1), add_zero]
    simp only [mulVec, dotProduct, blockBasisMatrix, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ sum_eq_zero fun i _ ↦ by
      rw [ite_eq_right (Ne.symm hy'), zero_mul]) (fun h ↦ absurd (mem_univ _) h)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(if y = y then (b i : EuclideanSpace ℝ (BlockBond ι L)) p else 0) * z (.inl (y, i))|
        ≤ ∑ _i : κ, p₀ := sum_le_sum fun i _ ↦ by
          rw [ite_eq_left rfl, abs_mul]
          exact (mul_le_mul (abs_blockAxialKernel_apply_le_one b i p) (hz _) (abs_nonneg _)
            zero_le_one).trans (by rw [one_mul])
      _ = Fintype.card κ * p₀ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card κ + 1) * p₀ := by nlinarith
  · rw [blockLinkMatrix_mulVec_of_isFaceLink _ hf, zero_add, faceMatrix_mulVec]
    split_ifs with h
    · exact (hz _).trans (by nlinarith)
    · rw [abs_zero]
      positivity

end Torus

end LatticeGauge.Abelian
