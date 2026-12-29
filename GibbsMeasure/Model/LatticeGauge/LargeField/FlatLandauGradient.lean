/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCurlBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleScalarProjection

/-!
# CMP 99b (3.49), fourth entry, at `U = 1`, and the corrected CMP 102b (165)–(167)

T. Bałaban, CMP 99 (1985) 389 (CMP 99b), (3.49) (balaban1985-2, A.md:437): the kernel of
`D P D*`, `P = I - R`, satisfies `|(DPD*)_{μν}(x, x′)| ≤ O(1) (L^j η)^{-2} (L^{j′} η)^{-d}
e^{-(1/2) δ₀ d(y, y′)}` for `x ∈ Δ(y)`, `x′ ∈ Δ(y′)`. At `U = 1`, with the Dirichlet operator
`G′` on a union of cells `S` (`multiscaleOperatorOn`), the cell sum `Q′` and the Landau projection
`ℛ` (`multiscaleLandauProjection`), this file proves the kernel bound in the symmetric
normalisation `ℓ(x)^{-1-d/2} ℓ(x′)^{-1-d/2}` and the operator bound it gives,
`|𝒟 (1 - ℛ) 𝒟ᴴ A|_(-3) ≤ B_P |A|_(-1)` ((N2) of the GAP-165 repair, lgt
`.axiomatic/work/lanes/gap165/note.md` (c) R4), uniformly in the volume, the depth and the
domains. With (N1) (`exists_norm_conjTranspose_mul_conjTranspose_flatVariationalH_mulVec_le`)
it closes the second-order entries of CMP 102b (165) from the equation.

## Main statements

* `norm_euclideanField_mulVec_le_sum_block`: a colour vector of `M v` is bounded by the `ℓ²`
  operator norms of the colour blocks of `M`.
* `exists_norm_torusDiff_one_sub_multiscaleLandauProjection_one_block_le`: **the kernel bound
  (3.49), fourth entry, at `U = 1`**: the colour block of `𝒟 (1 - ℛ) 𝒟ᴴ` between the links
  `b = (x, μ)` and `b′ = (x′, μ′)` has norm at most
  `C ℓ(x)^{-1-d/2} ℓ(x′)^{-1-d/2} e^{-ν D(y, y′)}` — the factorisation
  `1 - ℛ = A (Aᴴ A)⁻¹ Aᴴ`, `A = G′ Q′ᴴ ℓ^{-(d+4)/2}`
  (`one_sub_multiscaleLandauProjection_eq_normalised_scalarColumn`), the decay of the gradient
  columns `𝒟 G′ Q′ᴴ` (`exists_norm_exp_layerCorner_weight_dirichletSolution_one_le`) and of the
  normalised Gram inverse (`exists_blockSchurNorm_inv_normalised_scalarGram_one_le`, (3.48)),
  composed in the block Schur norm.
* `exists_norm_euclideanField_torusDiff_one_sub_multiscaleLandauProjection_mulVec_le` ((N2)):
  `ℓ(x)^3 |(𝒟 (1 - ℛ) 𝒟ᴴ A)(x, μ)| ≤ B_P N` whenever `ℓ |A| ≤ N`.
* `exists_norm_le_max_of_eq_neg_constrainedGreen` (R5): **the corrected CMP 102b (165)–(167), `A₁`
  term**, as a reduction to the first-order entries of `G̃`: all four entries of (165) hold for
  `A₁ = -G̃ f` with the Landau rows, with `B₀′ = max {B₀, 1 + B♯ + B_P B₀}` in place of `B₀`.
  `torusDiff_bondOn_univ_mul_mul_conjTranspose_mulVec` reads `𝒟 M 𝒟ᴴ` on the `1`-form coordinates.

Not here (owed, Divergences CMP102b-P4-C4 / E2-ROUTE): the first-order entries of `G̃` uniformly
(`|G̃ f|_(-1)`, `|∇ G̃ f|_(-2)`), and the Landau rows of the fixed point of (158), i.e.
criticality on the whole `𝒬`-fibre (CMP 102b (123)–(127)).
-/

@[expose] public section

open Finset Matrix
open scoped NNReal ComplexOrder Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

/-! ### Colour blocks -/

section Blocks

variable {X Y κ : Type*} [Fintype Y] [Fintype κ] [DecidableEq κ]

/-- **A colour vector of `M v` is bounded by the colour blocks of `M`** in the `ℓ²` operator
norm: `‖(M v)(x)‖ ≤ ∑_y ‖M_{x y}‖ ‖v(y)‖`, `M_{x y}` the block between the colours of `x` and of
`y`. -/
theorem norm_euclideanField_mulVec_le_sum_block (M : Matrix (X × κ) (Y × κ) ℂ)
    (v : Y × κ → ℂ) (x : X) :
    ‖euclideanField (M *ᵥ v) x‖ ≤
      ∑ y, ‖M.submatrix (fun i ↦ (x, i)) (fun j ↦ (y, j))‖ * ‖euclideanField v y‖ := by
  have he : euclideanField (M *ᵥ v) x = ∑ y, (EuclideanSpace.equiv κ ℂ).symm
      (M.submatrix (fun i ↦ (x, i)) (fun j ↦ (y, j)) *ᵥ fun j ↦ v (y, j)) := by
    ext i
    simp [euclideanField, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦
    l2_opNorm_mulVec (M.submatrix (fun i ↦ (x, i)) (fun j ↦ (y, j))) (euclideanField v y))

end Blocks

/-! ### The kernel of `𝒟 (1 - ℛ) 𝒟ᴴ` at `U = 1` -/

section Kernel

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- **The kernel of `𝒟 (1 - ℛ) 𝒟ᴴ` from weighted gradient columns and the normalised Gram
inverse** (the single-term form of `norm_covariant_projection_sub_le_of_weighted_columns`; CMP 99b
(3.49), fourth entry, from (3.42) and (3.48)): if the gradient columns `𝒟 G′ Q′ᴴ` of the cells
decay at rate `τ` with constant `B` (scale `ℓ` of the output link) and the normalised Gram
inverse `(Aᴴ A)⁻¹`, `A = G′ Q′ᴴ ℓ^{-(d+4)/2}`, has block Schur norm at most `C` at rate `ν`,
then the colour block of `𝒟 (1 - ℛ) 𝒟ᴴ` between `b = (x, μ)` and `b′ = (x′, μ′)` has norm at most
`B² C K² ℓ(x)^{-1-d/2} ℓ(x′)^{-1-d/2} e^{-ν D(y, y′)}`, `K = L^{d+4} C(d, L, ν)`. -/
theorem norm_torusDiff_one_sub_multiscaleLandauProjection_block_le_of_weighted_columns
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n)) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {ν τ B C : ℝ} (hν : 0 < ν) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hrate : 2 * ν + (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    let X := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ
    let D := diagonal (fun j : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    let A := X * D
    let DU := (torusDiffMatrix U).submatrix id
      (Subtype.val : {b : (ι → ZMod n) × κ // b.1 ∈ S} → (ι → ZMod n) × κ)
    let dist := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
    (∀ c, layerCorner L k Ω c = c ∧ c ∈ S → ∀ v : EuclideanSpace ℂ κ,
      ‖fun z : (ι → ZMod n) × ι ↦ (Real.exp (τ * dist (layerCorner L k Ω z.1) c) /
        layerScale L k Ω z.1) • euclideanField ((DU * X) *ᵥ
          fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0) z‖ ≤ B * ‖v‖) →
    (blockSchurNorm (expWeight ν dist) (fun j : CornerIndex L k Ω S κ ↦ j.1.1)
      (fun j : CornerIndex L k Ω S κ ↦ j.1.1) (Aᴴ * A)⁻¹ : ℝ) ≤ C →
    ∀ b b' : (ι → ZMod n) × ι,
      ‖(DU * (1 - multiscaleLandauProjection S L k Ω U Q a) * DUᴴ).submatrix
          (fun i ↦ (b, i)) (fun j ↦ (b', j))‖ ≤
        B ^ 2 * C * ((L : ℝ) ^ (Fintype.card ι + 4) * layerSumConst (Fintype.card ι) L ν) ^ 2 /
          (layerScale L k Ω b.1 * Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) *
            layerScale L k Ω b'.1 * Real.sqrt (layerScale L k Ω b'.1 ^ Fintype.card ι)) *
          Real.exp (-(ν * dist (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1))) := by
  intro X D A DU dist hT hJ b b'
  let T := DU * X
  let w := expWeight ν dist
  let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
  let Kc := (L : ℝ) ^ (Fintype.card ι + 4) * layerSumConst (Fintype.card ι) L ν
  have hKc : 0 ≤ Kc := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) _) (layerSumConst_nonneg _ _ _)
  let s := fun z : (ι → ZMod n) × ι ↦ layerScale L k Ω z.1 *
    Real.sqrt (layerScale L k Ω z.1 ^ Fintype.card ι)
  have hs (z) : 0 < s z := mul_pos (layerScale_pos hgeom.one_le _)
    (Real.sqrt_pos.2 (pow_pos (layerScale_pos hgeom.one_le _) _))
  have hr (z : (ι → ZMod n) × ι) :
      (blockSchurNorm w (fun _ : κ ↦ layerCorner L k Ω z.1) q
        (T.submatrix (fun i ↦ (z, i)) id * D) : ℝ) ≤ B * Kc / s z :=
    (blockSchurNorm_gradient_fiber_le_of_weight hgeom S hϱ hsep hν hB hrate hcount
      T hT z).trans_eq (by dsimp only [Kc, s]; ring)
  -- the kernel as a product of the two gradient rows and the Gram inverse
  have heq : (DU * (1 - multiscaleLandauProjection S L k Ω U Q a) * DUᴴ).submatrix
      (fun i ↦ (b, i)) (fun j ↦ (b', j)) =
      (T.submatrix (fun i ↦ (b, i)) id * D) * (Aᴴ * A)⁻¹ *
        (T.submatrix (fun i ↦ (b', i)) id * D)ᴴ := by
    rw [one_sub_multiscaleLandauProjection_eq_normalised_scalarColumn hgeom.one_le]
    change (DU * (A * (Aᴴ * A)⁻¹ * Aᴴ) * DUᴴ).submatrix _ _ = _
    have ha : DU * (A * (Aᴴ * A)⁻¹ * Aᴴ) * DUᴴ = (DU * A) * (Aᴴ * A)⁻¹ * (DU * A)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [ha, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id id Function.bijective_id]
    simp only [submatrix_id_id]
    have hf (z : (ι → ZMod n) × ι) :
        (DU * A).submatrix (fun i ↦ (z, i)) id = T.submatrix (fun i ↦ (z, i)) id * D := by
      dsimp only [A, T]
      rw [← Matrix.mul_assoc, submatrix_mul _ _ _ id id Function.bijective_id]
      simp only [submatrix_id_id]
    rw [hf]
    congr 1
    rw [← conjTranspose_submatrix, hf]
  have htri : ∀ x y z, w x z ≤ w x y * w y z :=
    expWeight_le_mul hν.le (layerDist_triangle torus_connected (Nat.cast_nonneg L))
  have hsym : (fun x y ↦ w y x) = w := by
    funext x y
    apply NNReal.eq
    change Real.exp (ν * dist y x) = Real.exp (ν * dist x y)
    dsimp only [dist]
    rw [layerDist_comm (Nat.cast_nonneg L) y x]
  let P := T.submatrix (fun i ↦ (b, i)) id * D
  let P' := T.submatrix (fun i ↦ (b', i)) id * D
  let p := fun _ : κ ↦ layerCorner L k Ω b.1
  let p' := fun _ : κ ↦ layerCorner L k Ω b'.1
  have hP' : blockSchurNorm w q p' P'ᴴ = blockSchurNorm w p' q P' := by
    have h := l2_blockSchurNorm_conjTranspose (w := w) p' q P'
    rwa [hsym] at h
  have h1 := NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_le htri p q p' (P * (Aᴴ * A)⁻¹) P'ᴴ)
  have h2 := NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_le htri p q q P (Aᴴ * A)⁻¹)
  rw [hP'] at h1
  simp only [NNReal.coe_mul] at h1 h2
  have hn2 := NNReal.coe_nonneg (blockSchurNorm w q q (Aᴴ * A)⁻¹)
  have hn3 := NNReal.coe_nonneg (blockSchurNorm w p' q P')
  have hrb : (blockSchurNorm w p q P : ℝ) ≤ B * Kc / s b := hr b
  have hrb' : (blockSchurNorm w p' q P' : ℝ) ≤ B * Kc / s b' := hr b'
  have hprod : (blockSchurNorm w p p' (P * (Aᴴ * A)⁻¹ * P'ᴴ) : ℝ) ≤
      B * Kc / s b * C * (B * Kc / s b') :=
    h1.trans ((mul_le_mul_of_nonneg_right h2 hn3).trans (mul_le_mul
      (mul_le_mul hrb hJ hn2 (div_nonneg (mul_nonneg hB hKc) (hs b).le)) hrb' hn3
      (mul_nonneg (div_nonneg (mul_nonneg hB hKc) (hs b).le) hC)))
  have hpoint := (l2_norm_le_blockSchurNorm_const w (P * (Aᴴ * A)⁻¹ * P'ᴴ)
    (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1)).trans hprod
  rw [coe_expWeight] at hpoint
  rw [heq]
  have hE := Real.exp_pos (ν * dist (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1))
  rw [← le_div_iff₀' hE] at hpoint
  refine hpoint.trans_eq ?_
  have hd : layerScale L k Ω b.1 * Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) *
      layerScale L k Ω b'.1 * Real.sqrt (layerScale L k Ω b'.1 ^ Fintype.card ι) =
      s b * s b' := by
    dsimp only [s]
    ring
  rw [hd, Real.exp_neg]
  have hsb := (hs b).ne'
  have hsb' := (hs b').ne'
  have hE' := hE.ne'
  dsimp only [Kc]
  field_simp

variable [Nonempty ι]

variable (ι κ) in
/-- **CMP 99b (3.49), fourth entry, at `U = 1`: the kernel of `𝒟 (1 - ℛ) 𝒟ᴴ`** (balaban1985-2
A.md:437, `|(DPD*)_{μν}(x, x′)| ≤ O(1) (L^j η)^{-2} (L^{j′} η)^{-d} e^{-(1/2) δ₀ d(y, y′)}`, here
in the symmetric normalisation, which differs by a factor `L^{O(d)} e^{O(1) D}` absorbed in the
decay): there are `C ≥ 0`, `ν > 0` and `ϱ > 1`, depending on `d`, `L` and the colours only, such
that for separated domains, every Dirichlet support `S` that is a union of cells with `Ω₁`
separated from its complement (`S = univ` is the periodic case), and all links
`b = (x, μ)`, `b′ = (x′, μ′)`, the colour block of `𝒟 (1 - ℛ) 𝒟ᴴ` (`𝒟` the flat differences,
`ℛ` the Landau projection of the flat cell sum, `a = 1`) has `ℓ²` operator norm at most
`C ℓ(x)^{-1} ℓ(x)^{-d/2} ℓ(x′)^{-1} ℓ(x′)^{-d/2} e^{-ν D(y, y′)}`, `y`, `y′` the corners: the
weighted gradient columns (`exists_norm_exp_layerCorner_weight_dirichletSolution_one_le` on the
cell sources, `norm_exp_weight_conjTranspose_cellKernelMatrix_single_le`) and the normalised
Gram inverse (`exists_blockSchurNorm_inv_normalised_scalarGram_one_le`) in
`norm_torusDiff_one_sub_multiscaleLandauProjection_block_le_of_weighted_columns`. -/
theorem exists_norm_torusDiff_one_sub_multiscaleLandauProjection_one_block_le {L : ℕ}
    (hL : 2 ≤ L) :
    ∃ C ν ϱ : ℝ, 0 ≤ C ∧ 0 < ν ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ b b' : (ι → ZMod n) × ι,
      ‖(((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)) *
          (1 - multiscaleLandauProjection S L k Ω 1 (cellKernelMatrix L k Ω
            (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1) *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ).submatrix
          (fun i ↦ (b, i)) (fun j ↦ (b', j))‖ ≤
        C / (layerScale L k Ω b.1 * Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) *
          layerScale L k Ω b'.1 * Real.sqrt (layerScale L k Ω b'.1 ^ Fintype.card ι)) *
          Real.exp (-(ν * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω b.1)
              (layerCorner L k Ω b'.1))) := by
  obtain ⟨Cc, τ, ϱc, hCc, hτ, hϱc, Hcol⟩ :=
    exists_norm_exp_layerCorner_weight_dirichletSolution_one_le (ι := ι) (κ := κ) hL
  obtain ⟨Cg, σ, ϱg, hCg, hσ, hϱg, Hgram⟩ :=
    exists_blockSchurNorm_inv_normalised_scalarGram_one_le (ι := ι) (κ := κ) hL
  let ν := min (τ / 4) σ
  have hν : 0 < ν := lt_min (by positivity) hσ
  let ϱ := max (max ϱc ϱg) (2 + 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν)
  have hϱcle : ϱc ≤ ϱ := (le_max_left _ _).trans (le_max_left _ _)
  have hϱgle : ϱg ≤ ϱ := (le_max_right _ _).trans (le_max_left _ _)
  have hϱ : 1 < ϱ := hϱc.trans_le hϱcle
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlarge : 8 * (Fintype.card ι + 4 : ℝ) * Real.log L ≤ ν * (ϱ - 1) := by
    have hh : 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν ≤ ϱ - 2 := by
      linarith only [le_max_right (max ϱc ϱg)
        (2 + 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν)]
    have hh' := (div_le_iff₀ hν).1 hh
    nlinarith only [hh', hν]
  have hrate : 2 * ν + (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ := by
    have hn : 0 ≤ (Fintype.card ι + 4 : ℝ) * Real.log L := by positivity
    have hs : (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ ν := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 hϱ)]
      nlinarith only [hlarge, hn]
    have hντ : ν ≤ τ / 4 := min_le_left _ _
    linarith only [hs, hντ, hτ]
  have hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) := by
    have hdlog := mul_nonneg (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι) hlog
    nlinarith only [hlarge, hdlog, hlog]
  let Bc := Real.exp (τ * Fintype.card ι) * Cc * Real.exp (τ * Fintype.card ι)
  have hBc : 0 ≤ Bc := mul_nonneg (mul_nonneg (Real.exp_pos _).le hCc) (Real.exp_pos _).le
  refine ⟨Bc ^ 2 * Cg * ((L : ℝ) ^ (Fintype.card ι + 4) *
      layerSumConst (Fintype.card ι) L ν) ^ 2, ν, ϱ,
    mul_nonneg (mul_nonneg (by positivity) hCg) (sq_nonneg _), hν, hϱ,
    fun n _ k Ω hgeom hsep S hSc hS b b' ↦ ?_⟩
  have hsepc := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱcle (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hsepg := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱgle (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hSc' := fun x hx y hy ↦ hϱcle.trans_lt (hS x hx y hy)
  have hg := (Hgram n k Ω hgeom hsepg S hSc).2
  have ho : ((univ : Finset ι).sort (· ≤ ·)).Nodup := sort_nodup _ _
  have ho' : ∀ μ, μ ∈ (univ : Finset ι).sort (· ≤ ·) := fun μ ↦ (mem_sort _).2 (mem_univ μ)
  -- the gradient columns `𝒟 G′ Q′ᴴ` decay from their cell
  have hT₀ : ∀ c, layerCorner L k Ω c = c ∧ c ∈ S → ∀ v : EuclideanSpace ℂ κ,
      ‖fun z : (ι → ZMod n) × ι ↦ (Real.exp (τ * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1) c) / layerScale L k Ω z.1) •
        euclideanField (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) *
          ((multiscaleOperatorOn S L k Ω 1 (cellKernelMatrix L k Ω
            (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1)⁻¹ *
            (averageOn S L k Ω (cellKernelMatrix L k Ω
              (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))))ᴴ)) *ᵥ
          fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0) z‖ ≤ Bc * ‖v‖ := by
    intro c hc v
    have h1 := Hcol n k Ω hgeom hsepc S hSc' _ ho ho' c
      ((cellKernelMatrix L k Ω (fun _ _ ↦
        (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ
          fun b : (ι → ZMod n) × κ ↦ if b.1 = c then v b.2 else 0)
    have h2 := (norm_exp_weight_conjTranspose_cellKernelMatrix_single_le (L := L) (k := k)
      (Ω := Ω) (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (fun _ _ ↦ ContinuousLinearMap.norm_id_le) c v τ le_rfl (fun _ _ ↦ by simp)).1
    rw [scalarGradientColumn_single_mulVec_eq_dirichletSolution S hc v]
    exact (le_max_right _ _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hBc))
  -- the normalised Gram inverse at the common rate
  have hwle : ∀ x y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) x y ≤
      expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) x y := by
    intro x y
    apply NNReal.coe_le_coe.1
    rw [coe_expWeight, coe_expWeight]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (layerDist_nonneg (Nat.cast_nonneg L) x y))
  have hmono (M : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ) :
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω)) (fun j : CornerIndex L k Ω S κ ↦ j.1.1)
          (fun j : CornerIndex L k Ω S κ ↦ j.1.1) M : ℝ) ≤
        (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω)) (fun j : CornerIndex L k Ω S κ ↦ j.1.1)
            (fun j : CornerIndex L k Ω S κ ↦ j.1.1) M : ℝ) :=
    NNReal.coe_le_coe.2 (max_le_max (weightedRowNorm_mono hwle (fun _ _ ↦ le_rfl))
      (weightedColNorm_mono hwle (fun _ _ ↦ le_rfl)))
  exact norm_torusDiff_one_sub_multiscaleLandauProjection_block_le_of_weighted_columns hgeom S hϱ
    hsep hν hBc hCg hrate hcount hT₀ ((hmono _).trans hg) b b'

variable (ι κ) in
/-- **(N2): CMP 99b (3.49), fourth entry, at `U = 1`, as an operator bound** (GAP-165 R4;
balaban1985-2 A.md:437): there are `B_P ≥ 0` and `ϱ > 1`, depending on `d`, `L` and the colours
only, such that for separated domains and every Dirichlet support `S` as in
`exists_norm_torusDiff_one_sub_multiscaleLandauProjection_one_block_le`, a `1`-form `A` with
`|A(x, μ)| ≤ N ℓ(x)^{-1}` has `|(𝒟 (1 - ℛ) 𝒟ᴴ A)(x, μ)| ≤ B_P N ℓ(x)^{-3}`, i.e.
`|𝒟 P 𝒟ᴴ A|_(-3) ≤ B_P |A|_(-1)`, `P = 1 - ℛ`: the kernel bound summed over the fine links with
the two scale ratios (`sum_layerScale_physical_row_col_le`). -/
theorem exists_norm_euclideanField_torusDiff_one_sub_multiscaleLandauProjection_mulVec_le
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ B ϱ : ℝ, 0 ≤ B ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (A : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ),
      (∀ b, ‖euclideanField A b‖ ≤ N * (layerScale L k Ω b.1)⁻¹) →
      ∀ b, ‖euclideanField ((((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)) *
          (1 - multiscaleLandauProjection S L k Ω 1 (cellKernelMatrix L k Ω
            (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1) *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ) *ᵥ A) b‖ ≤
        B * N * (layerScale L k Ω b.1 ^ 3)⁻¹ := by
  obtain ⟨C, ν, ϱ₁, hC, hν, hϱ₁, H⟩ :=
    exists_norm_torusDiff_one_sub_multiscaleLandauProjection_one_block_le ι κ hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  let ϱ := max ϱ₁ (2 + 16 * (Fintype.card ι + 2 : ℝ) * Real.log L / ν)
  have hϱ₁le : ϱ₁ ≤ ϱ := le_max_left _ _
  have hϱ : 1 < ϱ := hϱ₁.trans_le hϱ₁le
  have hlarge : 16 * (Fintype.card ι + 2 : ℝ) * Real.log L ≤ ν * (ϱ - 1) := by
    have hh : 16 * (Fintype.card ι + 2 : ℝ) * Real.log L / ν ≤ ϱ - 2 := by
      linarith only [le_max_right ϱ₁ (2 + 16 * (Fintype.card ι + 2 : ℝ) * Real.log L / ν)]
    have hh' := (div_le_iff₀ hν).1 hh
    nlinarith only [hh', hν]
  have hrate : 0 + ν / 2 + (Fintype.card ι + 2 : ℝ) * (Real.log L / (ϱ - 1)) ≤ ν := by
    have hn : 0 ≤ (Fintype.card ι + 2 : ℝ) * Real.log L := by positivity
    have hs : (Fintype.card ι + 2 : ℝ) * (Real.log L / (ϱ - 1)) ≤ ν / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 hϱ)]
      nlinarith only [hlarge, hn, hν]
    linarith only [hs]
  have hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 / 2 * (ϱ - 1) := by
    have hdlog := mul_nonneg (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι) hlog
    nlinarith only [hlarge, hdlog, hlog]
  let K := (C * (L : ℝ) ^ (Fintype.card ι + 2)) * layerSumConst (Fintype.card ι) L (ν / 2)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC (by positivity)) (layerSumConst_nonneg _ _ _)
  refine ⟨Fintype.card ι * K, ϱ, mul_nonneg (Nat.cast_nonneg _) hK, hϱ,
    fun n _ k Ω hgeom hsep S hSc hS A N hA b ↦ ?_⟩
  have hsep₁ := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱ₁le (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hS₁ := fun x hx y hy ↦ hϱ₁le.trans_lt (hS x hx y hy)
  have hker := H n k Ω hgeom hsep₁ S hSc hS₁
  set M := ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)) *
    (1 - multiscaleLandauProjection S L k Ω 1 (cellKernelMatrix L k Ω
      (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1) *
    ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _))ᴴ with hM
  have hℓb := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1
  have hrow : ∀ μ' : ι, ∑ y, Real.exp (0 * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        (layerCorner L k Ω b.1) (layerCorner L k Ω y)) *
      (layerScale L k Ω b.1 ^ 3 / layerScale L k Ω y) *
        ‖M.submatrix (fun i ↦ (b, i)) (fun j ↦ ((y, μ'), j))‖ ≤ K := fun μ' ↦
    (sum_layerScale_physical_row_col_le hgeom hϱ hsep hC (half_pos hν) hrate hcount
      (of fun x y ↦ ‖M.submatrix (fun i ↦ ((x, b.2), i)) (fun j ↦ ((y, μ'), j))‖)
      (fun x y ↦ hker (x, b.2) (y, μ'))).1 b.1
  calc ‖euclideanField (M *ᵥ A) b‖
      ≤ ∑ b', ‖M.submatrix (fun i ↦ (b, i)) (fun j ↦ (b', j))‖ * ‖euclideanField A b'‖ :=
        norm_euclideanField_mulVec_le_sum_block M A b
    _ ≤ ∑ b', ‖M.submatrix (fun i ↦ (b, i)) (fun j ↦ (b', j))‖ *
          (N * (layerScale L k Ω b'.1)⁻¹) :=
        sum_le_sum fun b' _ ↦ mul_le_mul_of_nonneg_left (hA b') (norm_nonneg _)
    _ = N * (layerScale L k Ω b.1 ^ 3)⁻¹ * ∑ μ' : ι, ∑ y, Real.exp (0 * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ)
            k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω y)) *
          (layerScale L k Ω b.1 ^ 3 / layerScale L k Ω y) *
            ‖M.submatrix (fun i ↦ (b, i)) (fun j ↦ ((y, μ'), j))‖ := by
        rw [Fintype.sum_prod_type, sum_comm, mul_sum]
        refine sum_congr rfl fun μ' _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [zero_mul, Real.exp_zero, one_mul]
        field_simp
    _ ≤ N * (layerScale L k Ω b.1 ^ 3)⁻¹ * ∑ _μ' : ι, K := by
        have hN : 0 ≤ N := by
          have h := (norm_nonneg _).trans (hA b)
          exact le_of_mul_le_mul_right (by rwa [zero_mul]) (inv_pos.2 hℓb)
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun μ' _ ↦ hrow μ')
          (mul_nonneg hN (inv_nonneg.2 (pow_nonneg hℓb.le 3)))
    _ = Fintype.card ι * K * N * (layerScale L k Ω b.1 ^ 3)⁻¹ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end Kernel

/-! ### The corrected CMP 102b (165)–(167) -/

section Corrected

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

/-- `𝒟 M 𝒟ᴴ` read on the `1`-form coordinates of the torus is `𝒟 M 𝒟ᴴ` on all links, for every
matrix `M` on the sites. -/
theorem torusDiff_bondOn_univ_mul_mul_conjTranspose_mulVec {n : ℕ} [NeZero n] {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (M : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (b : BondOn (univ : Finset (ι → ZMod n)) κ) :
    (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) * M *
      ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ) *ᵥ
        A) b =
      (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) * M *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ) *ᵥ
        fun r ↦ A ⟨r, Or.inl (mem_univ _)⟩) b.1 := by
  have he : (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) * M *
      ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ =
      ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) * M *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              _))ᴴ).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]
  rw [he]
  exact submatrix_bondOn_univ_mulVec _ A b

variable [Nonempty ι]

variable (ι) in
/-- **CMP 102b (165)–(167), the `A₁` term, corrected: reduction to the first-order entries of
`G̃`** (F.md:145–161, at `U = 1`, one colour; GAP-165 R5, lgt `.axiomatic/work/lanes/gap165/note.md`
(c)). There are `B♯ ≥ 0` ((N1), `‖Q* H*‖_{(-3) → (-3)}`), `B_P ≥ 0` ((N2), CMP 99b (3.49),
`‖∂ P ∂*‖_{(-1) → (-3)}`) and `ϱ₀`, depending on `d` and `L` only, such that for separated domains
(`ϱ ≥ ϱ₀`) and every axial order: if `A₁ = -G̃ f` ((158), `f = (δV/δA′)(A₁ + HB)`,
`G̃ = (1 - H 𝒬) 𝒯⁻¹`, `H = flatVariationalH`) has the Landau rows `ℛ 𝒟ᴴ A₁ = 0` ((153), (157)),
`|f|_(-3) ≤ F` ((98): `F = C₄ (36 d L² B₁ M ε₀)²`) and the first-order entries
`|A₁|_(-1) ≤ B₀ F`, `|∇ A₁|_(-2) ≤ B₀ F` (the bounds of `G̃` that (165) uses; owed in the carrier,
Divergences E2-ROUTE), then all four entries of (165) hold for `A₁` with
`B₀′ = max {B₀, 1 + B♯ + B_P B₀}` in place of `B₀`:
`|A₁|_(-1)`, `|∇ A₁|_(-2)`, `|∂*∂ A₁|_(-3)`, `|Δ A₁|_(-3) ≤ B₀′ F`, `Δ = ∂*∂ + 𝒟 𝒟ᴴ` the
componentwise Laplacian (`euclideanField_half_curl_add_diff_one_mulVec`). The second-order
entries come from the equation: (165a) `∂*∂ A₁ = -(1 - 𝒬ᴴ Hᴴ) f`
(`exists_norm_half_curl_mulVec_le_of_eq_neg_constrainedGreen`), (165b)
`Δ A₁ = ∂*∂ A₁ + 𝒟 (1 - ℛ) 𝒟ᴴ A₁` (the Landau rows), (165c) the bounds (N1), (N2)
(`exists_norm_euclideanField_torusDiff_one_sub_multiscaleLandauProjection_mulVec_le`). The printed
step, an operator bound of `∂*∂ G̃`, is false
(`not_exists_forall_norm_half_curl_constrainedGreen_mulVec_le`); (166)–(169) are unchanged with
`B₀′` in the definition of `a₅`. The hypotheses are witnessed by `f = A₁ = 0`, `F = B₀ = 0`
(`zero_eq_neg_mulVec_zero_and_mulVec_zero`); the separated geometries by the one-cell torus. -/
theorem exists_norm_le_max_of_eq_neg_constrainedGreen {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B Bp ϱ₀ : ℝ, 0 ≤ B ∧ 0 ≤ Bp ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (f A₁ : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ) (F B₀ : ℝ), 0 ≤ B₀ →
        A₁ = -(((1 - flatVariationalH Unit o L k Ω *
            (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f) →
        flatLandauCodiff Unit o L k Ω *ᵥ A₁ = 0 →
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν, ‖A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ B₀ * F * (layerScale L k Ω x)⁻¹) →
        (∀ x ν μ, ‖A₁ ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ B₀ * F * (layerScale L k Ω x ^ 2)⁻¹) →
        (∀ x ν, ‖A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ, ‖A₁ ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
            max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val *ᵥ A₁)
            ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _))ᴴ) *ᵥ A₁) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B, ϱ₃, hB, H3⟩ := exists_norm_half_curl_mulVec_le_of_eq_neg_constrainedGreen ι hL
  obtain ⟨Bp, ϱP, hBp, -, HP⟩ :=
    exists_norm_euclideanField_torusDiff_one_sub_multiscaleLandauProjection_mulVec_le ι Unit hL
  refine ⟨B, Bp, max ϱ₃ ϱP, hB, hBp, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep f A₁ F B₀ hB₀ hA hR
    hf h1 h2 ↦ ?_⟩
  have hℓ (x : ι → ZMod n) := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hF : 0 ≤ F := by
    have h := (norm_nonneg _).trans (hf 0 (Classical.arbitrary ι))
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (inv_pos.2 (pow_pos (hℓ 0) 3))
  have hm₁ : B₀ ≤ max B₀ (1 + B + Bp * B₀) := le_max_left _ _
  have hm₂ : 1 + B + Bp * B₀ ≤ max B₀ (1 + B + Bp * B₀) := le_max_right _ _
  have hBB : 1 + B ≤ 1 + B + Bp * B₀ := le_add_of_nonneg_right (mul_nonneg hBp hB₀)
  obtain ⟨-, hcurl⟩ := H3 ϱ ((le_max_left _ _).trans hϱ) n k Ω o hgeom ho ho' hsep f A₁ F hA hR hf
  have hsepP := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right ((le_max_right ϱ₃ ϱP).trans hϱ)
      (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)) (hsep j hj hjk x hx y hy)
  have hQeq : cellKernelMatrix L k Ω (fun _ _ ↦
      (1 : EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) =
      layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) := by
    rw [← cellKernelMatrix_layerTransport]
    simp only [layerTransport_one, Submonoid.coe_one]
  have hP := HP n k Ω hgeom hsepP univ (fun x _ ↦ mem_univ x)
    (fun x hx ↦ absurd (mem_univ x) hx) (fun r ↦ A₁ ⟨r, Or.inl (mem_univ _)⟩) (B₀ * F)
    (fun b ↦ by rw [norm_euclideanField_unit]; exact h1 b.1 b.2)
  rw [hQeq] at hP
  refine ⟨fun x ν ↦ ?_, fun x ν μ ↦ ?_, fun x ν ↦ ?_, fun x ν ↦ ?_⟩
  · exact (h1 x ν).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₁ hF)
      (inv_nonneg.2 (hℓ x).le))
  · exact (h2 x ν μ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₁ hF)
      (inv_nonneg.2 (pow_pos (hℓ x) 2).le))
  · exact (hcurl x ν).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hBB.trans hm₂) hF) (inv_nonneg.2 (pow_pos (hℓ x) 3).le))
  · -- (165b): `Δ A₁ = ∂*∂ A₁ + 𝒟 (1 - ℛ) 𝒟ᴴ A₁` by the Landau rows
    set R := multiscaleLandauProjection univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 with hRdef
    set Dm := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
      (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} → _)
      with hDm
    have hRA : R *ᵥ (Dmᴴ *ᵥ A₁) = 0 := (mulVec_mulVec _ _ _).trans hR
    have hsplit : (Dm * (1 - R) * Dmᴴ) *ᵥ A₁ = (Dm * Dmᴴ) *ᵥ A₁ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_mulVec]
      have h0 : (Dm * R * Dmᴴ) *ᵥ A₁ = 0 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hRA, mulVec_zero]
      rw [h0, sub_zero]
    rw [add_mulVec, Pi.add_apply, ← hsplit, hDm, torusDiff_bondOn_univ_mul_mul_conjTranspose_mulVec]
    have hPb := hP ((x, ν))
    rw [norm_euclideanField_unit] at hPb
    have hK : 0 ≤ (layerScale L k Ω x ^ 3)⁻¹ := inv_nonneg.2 (pow_pos (hℓ x) 3).le
    have hint := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₂ hF) hK
    refine (norm_add_le _ _).trans ((add_le_add (hcurl x ν) hPb).trans ?_)
    dsimp only
    nlinarith [hint]

end Corrected

end LatticeGauge.Multiscale
