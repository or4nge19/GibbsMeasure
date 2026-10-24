/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragingKernel
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticAveragingRegulator

/-!
# The flat averaging data on the common fibre

The degree-zero hypotheses of `MagneticSymbol.isNatAdmissible_averagingRegulator` for the
averaging data of one block step at `U = 1`, on the common fibre
`((ℤ/ℓ)^ι × ι ⊕ (ℤ/ℓ)^ι × 1) ⊕ (ι ⊕ 1)` (`AveragingFibre`: fine fields, fine gauge parameters,
coarse fields, coarse gauge parameters), in the square encoding of
`MagneticAveragingRegulator` (each map between two summands is a block of a square matrix):

* `flatGauge`, `flatBlockMean`, `gaugeProj`, `coarseGaugeProj`: the flat gauge map
  `D = ℓ ∇̂(K)`, the flat block mean `Q′ = ℓ^{d/2} Q̂′(K)` (the Bloch symbols of Wave 2A's torus
  operators, `LatticeGauge.Abelian.blochSymbol_chartGradient`,
  `LatticeGauge.Abelian.blochSymbol_chartSiteAverage`) and the projections on the gauge
  parameters;
* `flatGreenOperator_eq`, `flatMassOperator_eq`: `D* D + Q′* Q′ + (1 - p) = 1 ⊕ B̂ ⊕ 1` and
  `Q′ G′² Q′* + (1 - p′) = 1 ⊕ (1 ⊕ ℓ^d Q̂′ B̂⁻² Q̂′*)`;
* `flat_hG'`, `flat_hM'`: **for all jets whose degree-zero coefficients are these, the
  hypotheses `hG′` (WB-5) and `hM′` (WB-2) of the admissibility theorem hold**, with
  `γ′ = (2 max(d/2, 1))⁻¹` and `γ₄ = blockMeanPropagatorConst ι 1`, uniformly in `ℓ`
  (`gradient_siteAverage_coercive`, `blockMeanPropagatorConst_mul_le_symbol_of_forall`).

The coefficients of degree one and two (the averages at the constant-curvature background,
WB-4) and the hypothesis `hcoer` (WB-1, which also involves the background operator `H`) are not
in this file.
-/

@[expose] public section

open Finset Matrix Complex MagneticKernel MagneticSymbol
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
  [DecidableEq c]

omit [DecidableEq b] in
/-- `Re ⟨v, [[1, 0], [0, S]] ⊕ 1 v⟩ = ‖v_a‖² + Re ⟨v_b, S v_b⟩ + ‖v_c‖²`. -/
theorem re_star_dotProduct_fromBlocks_one_mulVec (S : Matrix b b ℂ) (v : (a ⊕ b) ⊕ c → ℂ) :
    RCLike.re (Star.star v ⬝ᵥ (fromBlocks (fromBlocks (1 : Matrix a a ℂ) 0 0 S) 0 0
        (1 : Matrix c c ℂ) *ᵥ v)) =
      RCLike.re (Star.star (fun i ↦ v (Sum.inl (Sum.inl i))) ⬝ᵥ fun i ↦ v (Sum.inl (Sum.inl i))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inl (Sum.inr i))) ⬝ᵥ
          (S *ᵥ fun i ↦ v (Sum.inl (Sum.inr i)))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr i)) ⬝ᵥ fun i ↦ v (Sum.inr i)) := by
  have hv : v = Sum.elim (Sum.elim (fun i ↦ v (Sum.inl (Sum.inl i)))
      (fun i ↦ v (Sum.inl (Sum.inr i)))) (fun i ↦ v (Sum.inr i)) := by
    funext x
    rcases x with (x | x) | x <;> rfl
  conv_lhs => rw [hv]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, map_add]

omit [DecidableEq b] in
/-- **Quadratic-form inequalities on one block**: if `γ ≤ 1` and `γ S ≤ T` on the middle block,
then `γ (1 ⊕ S ⊕ 1) ≤ 1 ⊕ T ⊕ 1`. -/
theorem mul_re_fromBlocks_one_le {S T : Matrix b b ℂ} {γ : ℝ} (hγ : γ ≤ 1)
    (h : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ (S *ᵥ w)) ≤ RCLike.re (Star.star w ⬝ᵥ (T *ᵥ w)))
    (v : (a ⊕ b) ⊕ c → ℂ) :
    γ * RCLike.re (Star.star v ⬝ᵥ (fromBlocks (fromBlocks (1 : Matrix a a ℂ) 0 0 S) 0 0
        (1 : Matrix c c ℂ) *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ (fromBlocks (fromBlocks (1 : Matrix a a ℂ) 0 0 T) 0 0
        (1 : Matrix c c ℂ) *ᵥ v)) := by
  rw [re_star_dotProduct_fromBlocks_one_mulVec, re_star_dotProduct_fromBlocks_one_mulVec]
  have h1 : 0 ≤ RCLike.re (Star.star (fun i ↦ v (Sum.inl (Sum.inl i))) ⬝ᵥ
      fun i ↦ v (Sum.inl (Sum.inl i))) := by
    rw [re_star_dotProduct_self]; positivity
  have h3 : 0 ≤ RCLike.re (Star.star (fun i ↦ v (Sum.inr i)) ⬝ᵥ fun i ↦ v (Sum.inr i)) := by
    rw [re_star_dotProduct_self]; positivity
  have h2 := h fun i ↦ v (Sum.inl (Sum.inr i))
  nlinarith

omit [DecidableEq c] in
/-- `Re ⟨v, 1 ⊕ (1 ⊕ S) v⟩ = ‖v_a‖² + ‖v_b‖² + Re ⟨v_c, S v_c⟩` on `a ⊕ (b ⊕ c)`. -/
theorem re_star_dotProduct_fromBlocks_one_one_mulVec (S : Matrix c c ℂ) (v : a ⊕ (b ⊕ c) → ℂ) :
    RCLike.re (Star.star v ⬝ᵥ (fromBlocks (1 : Matrix a a ℂ) 0 0
        (fromBlocks (1 : Matrix b b ℂ) 0 0 S) *ᵥ v)) =
      RCLike.re (Star.star (fun i ↦ v (Sum.inl i)) ⬝ᵥ fun i ↦ v (Sum.inl i)) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr (Sum.inl i))) ⬝ᵥ
          fun i ↦ v (Sum.inr (Sum.inl i))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr (Sum.inr i))) ⬝ᵥ
          (S *ᵥ fun i ↦ v (Sum.inr (Sum.inr i)))) := by
  have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) (Sum.elim (fun i ↦ v (Sum.inr (Sum.inl i)))
      (fun i ↦ v (Sum.inr (Sum.inr i)))) := by
    funext x
    rcases x with x | x | x <;> rfl
  conv_lhs => rw [hv]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, map_add]
  ring

omit [DecidableEq c] in
/-- **A lower bound on one block**: if `γ ≤ 1` and `γ ≤ S` on the last block, then
`γ ≤ 1 ⊕ (1 ⊕ S)`. -/
theorem mul_re_le_fromBlocks_one_one {S : Matrix c c ℂ} {γ : ℝ} (hγ : γ ≤ 1)
    (h : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ w) ≤ RCLike.re (Star.star w ⬝ᵥ (S *ᵥ w)))
    (v : a ⊕ (b ⊕ c) → ℂ) :
    γ * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ (fromBlocks (1 : Matrix a a ℂ) 0 0
        (fromBlocks (1 : Matrix b b ℂ) 0 0 S) *ᵥ v)) := by
  have h1 : RCLike.re (Star.star v ⬝ᵥ v) =
      RCLike.re (Star.star (fun i ↦ v (Sum.inl i)) ⬝ᵥ fun i ↦ v (Sum.inl i)) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr (Sum.inl i))) ⬝ᵥ
          fun i ↦ v (Sum.inr (Sum.inl i))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr (Sum.inr i))) ⬝ᵥ
          fun i ↦ v (Sum.inr (Sum.inr i))) := by
    simp only [re_star_dotProduct_self, Fintype.sum_sum_type]
    ring
  rw [h1, re_star_dotProduct_fromBlocks_one_one_mulVec]
  have h2 : 0 ≤ RCLike.re (Star.star (fun i ↦ v (Sum.inl i)) ⬝ᵥ fun i ↦ v (Sum.inl i)) := by
    rw [re_star_dotProduct_self]; positivity
  have h3 : 0 ≤ RCLike.re (Star.star (fun i ↦ v (Sum.inr (Sum.inl i))) ⬝ᵥ
      fun i ↦ v (Sum.inr (Sum.inl i))) := by
    rw [re_star_dotProduct_self]; positivity
  have h4 := h fun i ↦ v (Sum.inr (Sum.inr i))
  nlinarith

end Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (ℓ : ℕ) [NeZero ℓ]

variable (ι) in
/-- **The common fibre of the averaging data** of one block step, in the order
`(fine fields ⊕ fine gauge parameters) ⊕ (coarse fields ⊕ coarse gauge parameters)`:
`((ℤ/ℓ)^ι × ι ⊕ (ℤ/ℓ)^ι × 1) ⊕ (ι ⊕ 1)`. -/
abbrev AveragingFibre := ((((ι → ZMod ℓ) × ι) ⊕ ((ι → ZMod ℓ) × Unit)) ⊕ (ι ⊕ Unit))

theorem blockMeanPropagatorConst_le_one (ι : Type*) [Fintype ι] :
    blockMeanPropagatorConst ι 1 ≤ 1 := by
  unfold blockMeanPropagatorConst
  have hπ := Real.pi_gt_three
  have h1 : (2 / Real.pi) ^ (2 * Fintype.card ι) ≤ 1 :=
    pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have h2 : (1 : ℝ) ≤ Fintype.card ι * Real.pi ^ 2 + 1 := by
    have : (0 : ℝ) ≤ Fintype.card ι * Real.pi ^ 2 := by positivity
    linarith
  have h3 : (2 / Real.pi) ^ (2 * Fintype.card ι) / (Fintype.card ι * Real.pi ^ 2 + 1) ≤ 1 :=
    (div_le_one (by linarith)).2 (h1.trans h2)
  exact pow_le_one₀ (by positivity) h3

/-- **The flat gauge map** on the common fibre: `D = ℓ ∇̂(K)` from the fine gauge parameters to
the fine fields (the gradient in the units of the coarse lattice). -/
noncomputable def flatGauge (K : ι → ℝ) : Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ :=
  fromBlocks (fromBlocks 0 (((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K) 0 0)
    0 0 0

/-- **The flat block mean** on the common fibre: `Q′ = ℓ^{d/2} Q̂′(K)` from the fine to the coarse
gauge parameters (normalised so that `Q′ Q′* = 1`). -/
noncomputable def flatBlockMean (K : ι → ℝ) :
    Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ :=
  fromBlocks 0 0 (fromBlocks 0 0 0 ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) •
    blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)) 0

variable (ι) in
/-- The projection on the fine gauge parameters. -/
noncomputable def gaugeProj : Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ :=
  fromBlocks (fromBlocks 0 0 0 1) 0 0 0

variable (ι) in
/-- The projection on the coarse gauge parameters. -/
noncomputable def coarseGaugeProj : Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ :=
  fromBlocks 0 0 0 (fromBlocks 0 0 0 1)

theorem conjTranspose_flatGauge_mul_self (K : ι → ℝ) :
    (flatGauge ℓ K)ᴴ * flatGauge ℓ K = fromBlocks (fromBlocks 0 0 0
      ((((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ *
        (((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K))) 0 0 0 := by
  simp only [flatGauge, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero]

theorem conjTranspose_flatBlockMean_mul_self (K : ι → ℝ) :
    (flatBlockMean ℓ K)ᴴ * flatBlockMean ℓ K = fromBlocks (fromBlocks 0 0 0
      ((((ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
        ((blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ *
          blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K))) 0 0 0 := by
  simp only [flatBlockMean, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) *
      star ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ)) =
        (((ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_pow,
      Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
  rw [h, smul_zero]

/-- **The operator inverted for `G′`** on the common fibre:
`D* D + Q′* Q′ + (1 - p) = 1 ⊕ B̂(K) ⊕ 1`, `B̂ = (ℓ∇̂)*(ℓ∇̂) + ℓ^d Q̂′*Q̂′`
(`blockMeanFormSymbol`). -/
theorem flatGreenOperator_eq (K : ι → ℝ) :
    (flatGauge ℓ K)ᴴ * flatGauge ℓ K + (flatBlockMean ℓ K)ᴴ * flatBlockMean ℓ K +
        (1 - gaugeProj ι ℓ) =
      fromBlocks (fromBlocks 1 0 0 (blockMeanFormSymbol ℓ 1 K)) 0 0 1 := by
  rw [conjTranspose_flatGauge_mul_self, conjTranspose_flatBlockMean_mul_self, gaugeProj,
    blockMeanFormSymbol, one_mul]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply]

/-- `1 + D* D = 1 ⊕ (1 + (ℓ∇̂)*(ℓ∇̂)) ⊕ 1`. -/
theorem one_add_flatGauge_eq (K : ι → ℝ) :
    1 + (flatGauge ℓ K)ᴴ * flatGauge ℓ K =
      fromBlocks (fromBlocks 1 0 0 (1 + (((ℓ : ℝ) : ℂ) •
        blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ *
          (((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K))) 0 0 1 := by
  rw [conjTranspose_flatGauge_mul_self]
  ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.one_apply, Matrix.add_apply]

/-- **WB-5 on the common fibre**: `γ′ (1 + D* D) ≤ D* D + Q′* Q′ + (1 - p)` at every coarse
momentum, `γ′ = (2 max(d/2, 1))⁻¹`. -/
theorem mul_re_one_add_flatGauge_le (K : ι → ℝ) (v : AveragingFibre ι ℓ → ℂ) :
    (2 * max ((Fintype.card ι : ℝ) / 2) 1)⁻¹ *
        RCLike.re (Star.star v ⬝ᵥ ((1 + (flatGauge ℓ K)ᴴ * flatGauge ℓ K) *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ (((flatGauge ℓ K)ᴴ * flatGauge ℓ K +
        (flatBlockMean ℓ K)ᴴ * flatBlockMean ℓ K + (1 - gaugeProj ι ℓ)) *ᵥ v)) := by
  rw [one_add_flatGauge_eq, flatGreenOperator_eq]
  have hM : (1 : ℝ) ≤ 2 * max ((Fintype.card ι : ℝ) / 2) 1 := by
    have := le_max_right ((Fintype.card ι : ℝ) / 2) 1
    linarith
  refine mul_re_fromBlocks_one_le (inv_le_one_of_one_le₀ hM) (fun w ↦ ?_) v
  rw [re_star_dotProduct_blockMeanFormSymbol_mulVec, one_mul, add_mulVec, one_mulVec,
    dotProduct_add, map_add, re_star_dotProduct_conjTranspose_mul_mulVec,
    re_star_dotProduct_self]
  have h := gradient_siteAverage_coercive (ℓ := ℓ) K w
  have e : ∑ b, ‖((((ℓ : ℝ) : ℂ) •
      blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K) *ᵥ w) b‖ ^ 2 =
      (ℓ : ℝ) ^ 2 * ∑ b, ‖(blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K *ᵥ w) b‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mulVec, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [e]
  exact h

theorem isUnit_det_flatGreenOperator (K : ι → ℝ) :
    IsUnit (fromBlocks (fromBlocks (1 : Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × ι) ℂ) 0 0
      (blockMeanFormSymbol ℓ 1 K)) 0 0 (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)).det := by
  rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, mul_one]
  exact isUnit_iff_ne_zero.2 (det_blockMeanFormSymbol_ne_zero one_pos K)

/-- The inverse of `1 ⊕ B̂ ⊕ 1` is `1 ⊕ B̂⁻¹ ⊕ 1`. -/
theorem ringInverse_flatGreenOperator (K : ι → ℝ) :
    Ring.inverse (fromBlocks (fromBlocks (1 : Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × ι) ℂ)
      0 0 (blockMeanFormSymbol ℓ 1 K)) 0 0 (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)) =
      fromBlocks (fromBlocks 1 0 0 (blockMeanFormSymbol ℓ 1 K)⁻¹) 0 0 1 := by
  rw [← nonsing_inv_eq_ringInverse]
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply, fromBlocks_multiply, mul_nonsing_inv _
    (isUnit_iff_ne_zero.2 (det_blockMeanFormSymbol_ne_zero one_pos K))]
  simp

/-- **The Landau mass operator on the common fibre**:
`Q′ G′² Q′* + (1 - p′) = 1 ⊕ (1 ⊕ ℓ^d Q̂′ B̂⁻² Q̂′*)`, `G′ = (D* D + Q′* Q′ + (1 - p))⁻¹`. -/
theorem flatMassOperator_eq (K : ι → ℝ) :
    flatBlockMean ℓ K * Ring.inverse ((flatGauge ℓ K)ᴴ * flatGauge ℓ K +
        (flatBlockMean ℓ K)ᴴ * flatBlockMean ℓ K + (1 - gaugeProj ι ℓ)) *
      Ring.inverse ((flatGauge ℓ K)ᴴ * flatGauge ℓ K +
        (flatBlockMean ℓ K)ᴴ * flatBlockMean ℓ K + (1 - gaugeProj ι ℓ)) *
      (flatBlockMean ℓ K)ᴴ + (1 - coarseGaugeProj ι ℓ) =
      fromBlocks 1 0 0 (fromBlocks 1 0 0 (blockMeanPropagatorSymbol ℓ 1 K)) := by
  rw [flatGreenOperator_eq, ringInverse_flatGreenOperator]
  have h : star ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ)) *
      ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ)) =
        (((ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_pow,
      Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
  simp only [flatBlockMean, coarseGaugeProj, fromBlocks_conjTranspose, conjTranspose_zero,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h, smul_zero]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [blockMeanPropagatorSymbol, Matrix.one_apply, Matrix.mul_assoc]

/-- **WB-2 on the common fibre**: `Q′ G′² Q′* + (1 - p′) ≥ γ₄` at every coarse momentum,
`γ₄ = blockMeanPropagatorConst ι 1`. -/
theorem blockMeanPropagatorConst_mul_le_flatMassOperator (K : ι → ℝ)
    (v : AveragingFibre ι ℓ → ℂ) :
    blockMeanPropagatorConst ι 1 * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ ((flatBlockMean ℓ K * Ring.inverse ((flatGauge ℓ K)ᴴ *
        flatGauge ℓ K + (flatBlockMean ℓ K)ᴴ * flatBlockMean ℓ K + (1 - gaugeProj ι ℓ)) *
      Ring.inverse ((flatGauge ℓ K)ᴴ * flatGauge ℓ K +
        (flatBlockMean ℓ K)ᴴ * flatBlockMean ℓ K + (1 - gaugeProj ι ℓ)) *
      (flatBlockMean ℓ K)ᴴ + (1 - coarseGaugeProj ι ℓ)) *ᵥ v)) := by
  rw [flatMassOperator_eq]
  refine mul_re_le_fromBlocks_one_one (blockMeanPropagatorConst_le_one ι)
    (fun w ↦ blockMeanPropagatorConst_mul_le_symbol_of_forall one_pos K w) v

/-! ### The degree-zero hypotheses of the admissibility of the averaging regulator -/

section Admissible

variable (θ : ι → ι → ℝ) {D Dd Q' Q'd : Jet ι (Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ)}

/-- **The flat averaging data satisfy `hG′`** of `MagneticSymbol.isNatAdmissible_averagingRegulator`
(WB-5): for jets `D`, `Dd`, `Q′`, `Q′d` whose degree-zero coefficients are the flat gauge map,
the flat block mean and their adjoints, and any Hermitian `J_s` with `J_s² = 1 + D* D`,
`γ′ ‖J_s v‖² ≤ Re ⟨v, (D* ⋆ D + Q′* ⋆ Q′ + (1 - p))⁽⁰⁾ v⟩`, `γ′ = (2 max(d/2, 1))⁻¹`. -/
theorem flat_hG' (hD : ∀ κ, D.c₀ κ = flatGauge ℓ κ) (hDd : ∀ κ, Dd.c₀ κ = (flatGauge ℓ κ)ᴴ)
    (hQ' : ∀ κ, Q'.c₀ κ = flatBlockMean ℓ κ) (hQ'd : ∀ κ, Q'd.c₀ κ = (flatBlockMean ℓ κ)ᴴ)
    {Js : (ι → ℝ) → Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ}
    (hJsh : ∀ κ, (Js κ).IsHermitian) (hJs2 : ∀ κ, Js κ * Js κ = 1 + Dd.c₀ κ * D.c₀ κ)
    (κ : ι → ℝ) (v : AveragingFibre ι ℓ → ℂ) :
    (2 * max ((Fintype.card ι : ℝ) / 2) 1)⁻¹ *
        RCLike.re (Star.star (Js κ *ᵥ v) ⬝ᵥ (Js κ *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ
        ((star θ Dd D + star θ Q'd Q' + Jet.const (1 - gaugeProj ι ℓ)).c₀ κ *ᵥ v)) := by
  have hJ : Star.star (Js κ *ᵥ v) ⬝ᵥ (Js κ *ᵥ v) =
      Star.star v ⬝ᵥ ((1 + (flatGauge ℓ κ)ᴴ * flatGauge ℓ κ) *ᵥ v) := by
    rw [← star_dotProduct_conjTranspose_mulVec, mulVec_mulVec, (hJsh κ).eq, hJs2, hD, hDd]
  have hc : (star θ Dd D + star θ Q'd Q' + Jet.const (1 - gaugeProj ι ℓ)).c₀ κ =
      (flatGauge ℓ κ)ᴴ * flatGauge ℓ κ + (flatBlockMean ℓ κ)ᴴ * flatBlockMean ℓ κ +
        (1 - gaugeProj ι ℓ) := by
    simp only [Jet.add_c₀, star_c₀_eq, hD, hDd, hQ', hQ'd]
    rfl
  rw [hJ, hc]
  exact mul_re_one_add_flatGauge_le ℓ κ v

/-- **The flat averaging data satisfy `hM′`** of `MagneticSymbol.isNatAdmissible_averagingRegulator`
(WB-2): `γ₄ ‖v‖² ≤ Re ⟨v, (Q′ ⋆ G′ ⋆ G′ ⋆ Q′* + (1 - p′))⁽⁰⁾ v⟩`, `G′ = landauGreen`,
`γ₄ = blockMeanPropagatorConst ι 1`, at every coarse momentum. -/
theorem flat_hM' (hD : ∀ κ, D.c₀ κ = flatGauge ℓ κ) (hDd : ∀ κ, Dd.c₀ κ = (flatGauge ℓ κ)ᴴ)
    (hQ' : ∀ κ, Q'.c₀ κ = flatBlockMean ℓ κ) (hQ'd : ∀ κ, Q'd.c₀ κ = (flatBlockMean ℓ κ)ᴴ)
    (κ : ι → ℝ) (v : AveragingFibre ι ℓ → ℂ) :
    blockMeanPropagatorConst ι 1 * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ ((star θ (star θ (star θ Q'
        (landauGreen θ D Dd Q' Q'd (gaugeProj ι ℓ))) (landauGreen θ D Dd Q' Q'd (gaugeProj ι ℓ)))
          Q'd + Jet.const (1 - coarseGaugeProj ι ℓ)).c₀ κ *ᵥ v)) := by
  have hG : (landauGreen θ D Dd Q' Q'd (gaugeProj ι ℓ)).c₀ κ =
      Ring.inverse ((flatGauge ℓ κ)ᴴ * flatGauge ℓ κ +
        (flatBlockMean ℓ κ)ᴴ * flatBlockMean ℓ κ + (1 - gaugeProj ι ℓ)) := by
    change Ring.inverse ((star θ Dd D + star θ Q'd Q' + Jet.const (1 - gaugeProj ι ℓ)).c₀ κ) = _
    simp only [Jet.add_c₀, star_c₀_eq, hD, hDd, hQ', hQ'd]
    rfl
  have hc : (star θ (star θ (star θ Q' (landauGreen θ D Dd Q' Q'd (gaugeProj ι ℓ)))
      (landauGreen θ D Dd Q' Q'd (gaugeProj ι ℓ))) Q'd +
        Jet.const (1 - coarseGaugeProj ι ℓ)).c₀ κ =
      flatBlockMean ℓ κ * Ring.inverse ((flatGauge ℓ κ)ᴴ * flatGauge ℓ κ +
        (flatBlockMean ℓ κ)ᴴ * flatBlockMean ℓ κ + (1 - gaugeProj ι ℓ)) *
      Ring.inverse ((flatGauge ℓ κ)ᴴ * flatGauge ℓ κ +
        (flatBlockMean ℓ κ)ᴴ * flatBlockMean ℓ κ + (1 - gaugeProj ι ℓ)) *
      (flatBlockMean ℓ κ)ᴴ + (1 - coarseGaugeProj ι ℓ) := by
    simp only [Jet.add_c₀, star_c₀_eq, hG, hQ', hQ'd]
    rfl
  rw [hc]
  exact blockMeanPropagatorConst_mul_le_flatMassOperator ℓ κ v

end Admissible

end LatticeGauge.Abelian
