/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragingKernel
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticAveragingRegulator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjectionWeight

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
  (`gradient_siteAverage_coercive`, `blockMeanPropagatorConst_mul_le_symbol_of_forall`);
* `flatLandauComplement_eq`, `flatBackground_add_flatFieldRegulator`: the carrier's
  `G′ Q′* M′ Q′ G′` is `1 - landauProjectionSymbol`, and
  `ℓ² Δ̂_v + Q*Q - D (1 - R̂) D* = ℓ² 𝒜̂_{ℓ^{d-4}}` (`landauFormSymbol`);
* `flat_hcoer`: **the hypothesis `hcoer` (WB-1)** holds with `H⁽⁰⁾ = flatBackground` and
  `γ₀ = landauCoercivityConst ι 1`, uniformly in `ℓ`
  (`landauCoercivityConst_mul_le_symbol_of_forall`); `flat_c₀_add_averagingRegulator`:
  `(H + W)⁽⁰⁾ = ℓ² 𝒜̂ ⊕ 1 ⊕ 1`;
* `flat_h7`: **the hypothesis `h7` (WB-3)** of the one-loop comparison holds with
  `p_k = coarseFieldProj` and `γ₇ = landauPropagatorConst ι 1`, uniformly in `ℓ`
  (`landauPropagatorConst_mul_le_symbol_of_forall`).

So all four lower bounds WB-1, WB-2, WB-3, WB-5 of `norm_add_sum_regulatedTrace_averaging_le`
hold for the flat data. The coefficients of degree one and two (the averages at the
constant-curvature background, WB-4) are not in this file.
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

omit [DecidableEq a] [DecidableEq b] [DecidableEq c] in
/-- `Re ⟨v, (S ⊕ T) ⊕ U v⟩ = Re ⟨v_a, S v_a⟩ + Re ⟨v_b, T v_b⟩ + Re ⟨v_c, U v_c⟩`. -/
theorem re_star_dotProduct_fromBlocks_diag_mulVec (S : Matrix a a ℂ) (T : Matrix b b ℂ)
    (U : Matrix c c ℂ) (v : (a ⊕ b) ⊕ c → ℂ) :
    RCLike.re (Star.star v ⬝ᵥ (fromBlocks (fromBlocks S 0 0 T) 0 0 U *ᵥ v)) =
      RCLike.re (Star.star (fun i ↦ v (Sum.inl (Sum.inl i))) ⬝ᵥ
          (S *ᵥ fun i ↦ v (Sum.inl (Sum.inl i)))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inl (Sum.inr i))) ⬝ᵥ
          (T *ᵥ fun i ↦ v (Sum.inl (Sum.inr i)))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr i)) ⬝ᵥ (U *ᵥ fun i ↦ v (Sum.inr i))) := by
  have hv : v = Sum.elim (Sum.elim (fun i ↦ v (Sum.inl (Sum.inl i)))
      (fun i ↦ v (Sum.inl (Sum.inr i)))) (fun i ↦ v (Sum.inr i)) := by
    funext x
    rcases x with (x | x) | x <;> rfl
  conv_lhs => rw [hv]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, map_add]

omit [DecidableEq a] [DecidableEq b] [DecidableEq c] in
/-- **Quadratic-form inequalities block by block**: if `γ S ≤ S'`, `γ T ≤ T'` and `γ U ≤ U'`,
then `γ ((S ⊕ T) ⊕ U) ≤ (S' ⊕ T') ⊕ U'`. -/
theorem mul_re_fromBlocks_diag_le {S S' : Matrix a a ℂ} {T T' : Matrix b b ℂ}
    {U U' : Matrix c c ℂ} {γ : ℝ}
    (hS : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ (S *ᵥ w)) ≤ RCLike.re (Star.star w ⬝ᵥ (S' *ᵥ w)))
    (hT : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ (T *ᵥ w)) ≤ RCLike.re (Star.star w ⬝ᵥ (T' *ᵥ w)))
    (hU : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ (U *ᵥ w)) ≤ RCLike.re (Star.star w ⬝ᵥ (U' *ᵥ w)))
    (v : (a ⊕ b) ⊕ c → ℂ) :
    γ * RCLike.re (Star.star v ⬝ᵥ (fromBlocks (fromBlocks S 0 0 T) 0 0 U *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ (fromBlocks (fromBlocks S' 0 0 T') 0 0 U' *ᵥ v)) := by
  rw [re_star_dotProduct_fromBlocks_diag_mulVec, re_star_dotProduct_fromBlocks_diag_mulVec,
    mul_add, mul_add]
  exact add_le_add (add_le_add (hS _) (hT _)) (hU _)

omit [DecidableEq a] [DecidableEq b] [DecidableEq c] in
/-- `Re ⟨v, S ⊕ (T ⊕ U) v⟩ = Re ⟨v_a, S v_a⟩ + Re ⟨v_b, T v_b⟩ + Re ⟨v_c, U v_c⟩`. -/
theorem re_star_dotProduct_fromBlocks_diag_right_mulVec (S : Matrix a a ℂ) (T : Matrix b b ℂ)
    (U : Matrix c c ℂ) (v : a ⊕ (b ⊕ c) → ℂ) :
    RCLike.re (Star.star v ⬝ᵥ (fromBlocks S 0 0 (fromBlocks T 0 0 U) *ᵥ v)) =
      RCLike.re (Star.star (fun i ↦ v (Sum.inl i)) ⬝ᵥ (S *ᵥ fun i ↦ v (Sum.inl i))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr (Sum.inl i))) ⬝ᵥ
          (T *ᵥ fun i ↦ v (Sum.inr (Sum.inl i)))) +
        RCLike.re (Star.star (fun i ↦ v (Sum.inr (Sum.inr i))) ⬝ᵥ
          (U *ᵥ fun i ↦ v (Sum.inr (Sum.inr i)))) := by
  have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) (Sum.elim (fun i ↦ v (Sum.inr (Sum.inl i)))
      (fun i ↦ v (Sum.inr (Sum.inr i)))) := by
    funext x
    rcases x with x | x | x <;> rfl
  conv_lhs => rw [hv]
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, map_add]
  ring

omit [DecidableEq a] [DecidableEq b] [DecidableEq c] in
/-- **Quadratic-form inequalities block by block** on `a ⊕ (b ⊕ c)`. -/
theorem mul_re_fromBlocks_diag_right_le {S S' : Matrix a a ℂ} {T T' : Matrix b b ℂ}
    {U U' : Matrix c c ℂ} {γ : ℝ}
    (hS : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ (S *ᵥ w)) ≤ RCLike.re (Star.star w ⬝ᵥ (S' *ᵥ w)))
    (hT : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ (T *ᵥ w)) ≤ RCLike.re (Star.star w ⬝ᵥ (T' *ᵥ w)))
    (hU : ∀ w, γ * RCLike.re (Star.star w ⬝ᵥ (U *ᵥ w)) ≤ RCLike.re (Star.star w ⬝ᵥ (U' *ᵥ w)))
    (v : a ⊕ (b ⊕ c) → ℂ) :
    γ * RCLike.re (Star.star v ⬝ᵥ (fromBlocks S 0 0 (fromBlocks T 0 0 U) *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ (fromBlocks S' 0 0 (fromBlocks T' 0 0 U') *ᵥ v)) := by
  rw [re_star_dotProduct_fromBlocks_diag_right_mulVec,
    re_star_dotProduct_fromBlocks_diag_right_mulVec, mul_add, mul_add]
  exact add_le_add (add_le_add (hS _) (hT _)) (hU _)

omit [DecidableEq b] [DecidableEq c] in
/-- `γ ‖w‖² ≤ ‖w‖²` for `γ ≤ 1`. -/
theorem mul_re_star_dotProduct_one_mulVec_le {γ : ℝ} (hγ : γ ≤ 1) (w : a → ℂ) :
    γ * RCLike.re (Star.star w ⬝ᵥ ((1 : Matrix a a ℂ) *ᵥ w)) ≤
      RCLike.re (Star.star w ⬝ᵥ ((1 : Matrix a a ℂ) *ᵥ w)) := by
  rw [one_mulVec]
  have h0 : 0 ≤ RCLike.re (Star.star w ⬝ᵥ w) := by
    rw [re_star_dotProduct_self]; positivity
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

/-! ### One Landau projection in the symbol -/

section LandauProjection

/-- `B̂ = ℓ² (∇̂*∇̂ + ℓ^{d-2} Q̂′*Q̂′)`. -/
theorem blockMeanFormSymbol_one_eq (K : ι → ℝ) :
    blockMeanFormSymbol ℓ 1 K = (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) •
      ((blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ *
          blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K +
        ((((ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 2 : ℝ) : ℂ)) •
          ((blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ *
            blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)) := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  rw [blockMeanFormSymbol, smul_add, smul_smul, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, one_mul]
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  congr 2
  · rw [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
  · push_cast; field_simp

theorem landauBSymbol_eq (K : ι → ℝ) :
    landauBSymbol ℓ K = (blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ *
        blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K +
      (1 : ℂ) • ((blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ *
        blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K) := by
  rw [one_smul, landauBSymbol]

/-- **One Landau projection in the symbol**: the Gram projection of the carrier's Landau vector
`X_c = ℓ^{d/2} B̂⁻¹ Q̂′*` (weights `ℓ²`, `ℓ^d`) is `1 - R̂`, `R̂ = landauProjectionSymbol` (weights
`1`, `1`): the Landau projection does not depend on the weight of the constraint. This is the
Bloch-symbol counterpart of `Matrix.landauProjectionOf_eq_one_sub` (CMP 99 (3.25)). -/
theorem gram_flatLandauVector_eq (K : ι → ℝ) :
    ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) • ((blockMeanFormSymbol ℓ 1 K)⁻¹ *
        (blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ)) *
      (((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) • ((blockMeanFormSymbol ℓ 1 K)⁻¹ *
        (blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ))ᴴ *
        ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) • ((blockMeanFormSymbol ℓ 1 K)⁻¹ *
          (blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ)))⁻¹ *
      ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) • ((blockMeanFormSymbol ℓ 1 K)⁻¹ *
        (blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ))ᴴ =
      1 - landauProjectionSymbol ℓ K := by
  set Δ := (blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ *
    blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K
  set q := blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K
  set b : ℂ := (((ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 2 : ℝ) : ℂ)
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  have hB : IsUnit (blockMeanFormSymbol ℓ 1 K).det :=
    isUnit_iff_ne_zero.2 (det_blockMeanFormSymbol_ne_zero one_pos K)
  have hBeq := blockMeanFormSymbol_one_eq ℓ K
  have hl2 : ((((ℓ : ℝ) ^ 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hℓ
  have hAb : IsUnit (Δ + b • (qᴴ * q)).det := by
    rw [hBeq, det_smul] at hB
    exact (isUnit_of_mul_isUnit_right hB)
  have hA1 : IsUnit (Δ + (1 : ℂ) • (qᴴ * q)).det := by
    rw [← landauBSymbol_eq]; exact isUnit_iff_ne_zero.2 (det_landauBSymbol_ne_zero K)
  have hX1 : IsUnit (((Δ + (1 : ℂ) • (qᴴ * q))⁻¹ * qᴴ)ᴴ *
      ((Δ + (1 : ℂ) • (qᴴ * q))⁻¹ * qᴴ)).det := by
    rw [← landauBSymbol_eq]; exact isUnit_iff_ne_zero.2 (det_landauGramSymbol_ne_zero K)
  have hBinv : (blockMeanFormSymbol ℓ 1 K)⁻¹ = (((ℓ : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ •
      (Δ + b • (qᴴ * q))⁻¹ := by
    rw [hBeq]
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hl2, one_smul, nonsing_inv_mul _ hAb]
  have hXc : ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) • ((blockMeanFormSymbol ℓ 1 K)⁻¹ *
      qᴴ)) = (Δ + b • (qᴴ * q))⁻¹ * qᴴ * (((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) *
        (((ℓ : ℝ) ^ 2 : ℝ) : ℂ)⁻¹) • (1 : Matrix Unit Unit ℂ)) := by
    rw [hBinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
  have hc : IsUnit ((((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) *
      (((ℓ : ℝ) ^ 2 : ℝ) : ℂ)⁻¹) • (1 : Matrix Unit Unit ℂ))).det := by
    rw [det_smul, det_one, mul_one, Fintype.card_unit, pow_one]
    refine isUnit_iff_ne_zero.2 (mul_ne_zero ?_ (inv_ne_zero hl2))
    exact_mod_cast pow_ne_zero _ (Real.sqrt_ne_zero'.2 (by positivity))
  rw [hXc, mul_inv_conjTranspose_mul_eq_of_eq_mul rfl hc,
    ← gram_inv_add_smul_eq Δ q hA1 hAb hX1, ← landauBSymbol_eq]
  rw [landauProjectionSymbol, landauVectorSymbol, sub_sub_cancel]

/-- The Gram projection of the Landau vector is Hermitian and idempotent: `R̂* = R̂`,
`R̂ R̂ = R̂`. -/
theorem landauProjectionSymbol_conjTranspose_mul_self (K : ι → ℝ) :
    (landauProjectionSymbol ℓ K)ᴴ * landauProjectionSymbol ℓ K = landauProjectionSymbol ℓ K := by
  set X := landauVectorSymbol ℓ K
  have hG : IsUnit (Xᴴ * X).det := isUnit_iff_ne_zero.2 (det_landauGramSymbol_ne_zero K)
  have hGh : ((Xᴴ * X)⁻¹)ᴴ = (Xᴴ * X)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP : (X * (Xᴴ * X)⁻¹ * Xᴴ)ᴴ = X * (Xᴴ * X)⁻¹ * Xᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hGh,
      Matrix.mul_assoc]
  have hPP : X * (Xᴴ * X)⁻¹ * Xᴴ * (X * (Xᴴ * X)⁻¹ * Xᴴ) = X * (Xᴴ * X)⁻¹ * Xᴴ := by
    calc X * (Xᴴ * X)⁻¹ * Xᴴ * (X * (Xᴴ * X)⁻¹ * Xᴴ)
        = X * ((Xᴴ * X)⁻¹ * (Xᴴ * X)) * (Xᴴ * X)⁻¹ * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ hG, Matrix.mul_one]
  rw [landauProjectionSymbol, conjTranspose_sub, conjTranspose_one, hP, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]

end LandauProjection

/-! ### The Landau form on the common fibre (WB-1) -/

section Landau

/-- **The flat straight-line average** on the common fibre: `Q = ℓ^{(d-2)/2} Q̂(K)` from the fine
to the coarse fields (the normalisation of the fine units: `Q*Q = ℓ^{d-2} Q̂*Q̂`). -/
noncomputable def flatLineAverage (K : ι → ℝ) :
    Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ :=
  fromBlocks 0 0 (fromBlocks ((((Real.sqrt ℓ) ^ Fintype.card ι / ℓ : ℝ) : ℂ) •
    blockKernelSymbol ℓ (lineAverageStencil (ι := ι) ℓ) K) 0 0 0) 0

/-- **The flat background operator** on the common fibre: `H⁽⁰⁾ = ℓ² Δ̂_v(K)` on the fine fields,
padded by the identity on the other summands. -/
noncomputable def flatBackground (K : ι → ℝ) :
    Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ :=
  fromBlocks (fromBlocks ((((ℓ : ℝ) ^ 2 : ℝ) : ℂ) • laplacianSymbol ℓ K) 0 0 1) 0 0 1

theorem isUnit_det_blockMeanPropagatorSymbol (K : ι → ℝ) :
    IsUnit (blockMeanPropagatorSymbol ℓ 1 K).det := by
  refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
  obtain ⟨c, hc, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h := blockMeanPropagatorConst_mul_le_symbol_of_forall (ℓ := ℓ) one_pos K c
  rw [hPc, dotProduct_zero, map_zero, re_star_dotProduct_self] at h
  have hpos := blockMeanPropagatorConst_pos ι one_pos
  have hs : ∑ x, ‖c x‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by rwa [mul_zero]) hpos
  apply hc
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg ‖c x‖).1
    (le_antisymm hs (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)) x (mem_univ x)
  simpa using this

/-- The inverse of the mass operator: `(1 ⊕ (1 ⊕ P̂))⁻¹ = 1 ⊕ (1 ⊕ P̂⁻¹)`. -/
theorem ringInverse_flatMassOperator (K : ι → ℝ) :
    Ring.inverse (fromBlocks (1 : Matrix (((ι → ZMod ℓ) × ι) ⊕ ((ι → ZMod ℓ) × Unit))
      (((ι → ZMod ℓ) × ι) ⊕ ((ι → ZMod ℓ) × Unit)) ℂ) 0 0
      (fromBlocks (1 : Matrix ι ι ℂ) 0 0 (blockMeanPropagatorSymbol ℓ 1 K))) =
      fromBlocks 1 0 0 (fromBlocks 1 0 0 (blockMeanPropagatorSymbol ℓ 1 K)⁻¹) := by
  rw [← nonsing_inv_eq_ringInverse]
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply, fromBlocks_multiply,
    mul_nonsing_inv _ (isUnit_det_blockMeanPropagatorSymbol ℓ K)]
  simp

/-- The complement `1 - R` of the Landau projection in the carrier's form,
`Π = G′ Q′* M′ Q′ G′ = B̂⁻¹ Q′* P̂⁻¹ Q′ B̂⁻¹`, on the fine gauge parameters. -/
noncomputable def flatLandauComplement (K : ι → ℝ) :
    Matrix ((ι → ZMod ℓ) × Unit) ((ι → ZMod ℓ) × Unit) ℂ :=
  (blockMeanFormSymbol ℓ 1 K)⁻¹ * ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) •
    blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K)ᴴ *
  ((blockMeanPropagatorSymbol ℓ 1 K)⁻¹ * ((((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ) •
    blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K) * (blockMeanFormSymbol ℓ 1 K)⁻¹)

/-- The averaging regulator on the fine fields:
`ℓ^{d-2} Q̂*Q̂ - (ℓ∇̂) Π (ℓ∇̂)*`. -/
noncomputable def flatFieldRegulator (K : ι → ℝ) :
    Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × ι) ℂ :=
  ((((Real.sqrt ℓ) ^ Fintype.card ι / ℓ : ℝ) : ℂ) •
      blockKernelSymbol ℓ (lineAverageStencil (ι := ι) ℓ) K)ᴴ *
    ((((Real.sqrt ℓ) ^ Fintype.card ι / ℓ : ℝ) : ℂ) •
      blockKernelSymbol ℓ (lineAverageStencil (ι := ι) ℓ) K) -
  (((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K) *
      flatLandauComplement ℓ K *
    (((ℓ : ℝ) : ℂ) • blockKernelSymbol ℓ (gradientStencil (ι := ι) ℓ) K)ᴴ

/-- **The flat averaging regulator** on the common fibre: `Q*Q - D G′ Q′* M′ Q′ G′ D*` is the
fine-field block `flatFieldRegulator`. -/
theorem flatRegulator_eq (K : ι → ℝ) :
    (flatLineAverage ℓ K)ᴴ * flatLineAverage ℓ K -
      flatGauge ℓ K * fromBlocks (fromBlocks 1 0 0 (blockMeanFormSymbol ℓ 1 K)⁻¹) 0 0 1 *
        (flatBlockMean ℓ K)ᴴ *
      (fromBlocks 1 0 0 (fromBlocks 1 0 0 (blockMeanPropagatorSymbol ℓ 1 K)⁻¹) *
        flatBlockMean ℓ K * fromBlocks (fromBlocks 1 0 0 (blockMeanFormSymbol ℓ 1 K)⁻¹) 0 0 1 *
        (flatGauge ℓ K)ᴴ) =
      fromBlocks (fromBlocks (flatFieldRegulator ℓ K) 0 0 0) 0 0 0 := by
  simp only [flatLineAverage, flatGauge, flatBlockMean, fromBlocks_conjTranspose,
    conjTranspose_zero, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_one, flatFieldRegulator, flatLandauComplement]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add]
  simp only [neg_zero, add_zero, Matrix.mul_assoc, ← sub_eq_add_neg]

theorem isHermitian_blockMeanFormSymbol (a : ℝ) (K : ι → ℝ) :
    (blockMeanFormSymbol ℓ a K).IsHermitian := by
  unfold blockMeanFormSymbol
  refine (isHermitian_conjTranspose_mul_self _).add ?_
  unfold IsHermitian
  rw [conjTranspose_smul, (isHermitian_conjTranspose_mul_self _).eq, RCLike.star_def,
    Complex.conj_ofReal]

/-- **The carrier's `1 - R` is `1 - R̂`**: `Π = B̂⁻¹ Q′* P̂⁻¹ Q′ B̂⁻¹` is the complement of
Wave 2A's Landau projection symbol. -/
theorem flatLandauComplement_eq (K : ι → ℝ) :
    flatLandauComplement ℓ K = 1 - landauProjectionSymbol ℓ K := by
  set c : ℂ := (((Real.sqrt ℓ) ^ Fintype.card ι : ℝ) : ℂ)
  set q := blockKernelSymbol ℓ (siteAverageStencil (ι := ι) ℓ) K
  set Bi := (blockMeanFormSymbol ℓ 1 K)⁻¹
  have hBi : Biᴴ = Bi := by
    rw [conjTranspose_nonsing_inv, (isHermitian_blockMeanFormSymbol ℓ 1 K).eq]
  have hc : star c = c := by simp [c, RCLike.star_def, Complex.conj_ofReal]
  have hcc : c * c = (((ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
  have hX : c • (Bi * qᴴ) = Bi * (c • q)ᴴ := by
    rw [conjTranspose_smul, hc, Matrix.mul_smul]
  have hXh : (c • (Bi * qᴴ))ᴴ = (c • q) * Bi := by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hBi, hc,
      Matrix.smul_mul]
  have hP : (c • (Bi * qᴴ))ᴴ * (c • (Bi * qᴴ)) = blockMeanPropagatorSymbol ℓ 1 K := by
    rw [hXh, blockMeanPropagatorSymbol, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, hcc]
    simp only [Matrix.mul_assoc, Bi, q]
  rw [← gram_flatLandauVector_eq]
  change _ = c • (Bi * qᴴ) * ((c • (Bi * qᴴ))ᴴ * (c • (Bi * qᴴ)))⁻¹ * (c • (Bi * qᴴ))ᴴ
  rw [hP, hXh, hX, flatLandauComplement]
  simp only [Matrix.mul_assoc, Bi, q, c]

/-- **The background plus the averaging regulator is the Landau form** on the fine fields:
`ℓ² Δ̂_v + Q*Q - D (1 - R̂) D* = ℓ² 𝒜̂_{ℓ^{d-4}}` (`landauFormSymbol`, fine units). -/
theorem flatBackground_add_flatFieldRegulator (K : ι → ℝ) :
    (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) • laplacianSymbol ℓ K + flatFieldRegulator ℓ K =
      (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) •
        landauFormSymbol ℓ ((ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4) K := by
  have hR : (landauProjectionSymbol ℓ K)ᴴ * landauProjectionSymbol ℓ K =
      landauProjectionSymbol ℓ K := landauProjectionSymbol_conjTranspose_mul_self ℓ K
  have hcQ : (((Real.sqrt ℓ) ^ Fintype.card ι / ℓ : ℝ) : ℂ) *
      (((Real.sqrt ℓ) ^ Fintype.card ι / ℓ : ℝ) : ℂ) =
      (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) * (((ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4 : ℝ) : ℂ) := by
    have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
    field_simp
  have hRR : ∀ {m : Type _} (G : Matrix m ((ι → ZMod ℓ) × Unit) ℂ),
      (landauProjectionSymbol ℓ K * Gᴴ)ᴴ * (landauProjectionSymbol ℓ K * Gᴴ) =
        G * landauProjectionSymbol ℓ K * Gᴴ := by
    intro m G
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (landauProjectionSymbol ℓ K)ᴴ, hR, Matrix.mul_assoc]
  have hreal (x : ℝ) : Star.star ((x : ℝ) : ℂ) = (x : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hll : ((ℓ : ℝ) : ℂ) * ((ℓ : ℝ) : ℂ) = (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [flatFieldRegulator, flatLandauComplement_eq, landauFormSymbol, laplacianSymbol]
  simp only [conjTranspose_smul, hreal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcQ,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_add, smul_sub, hll]
  rw [hRR]
  abel

theorem landauCoercivityConst_le (ι : Type*) [Fintype ι] (a : ℝ) :
    landauCoercivityConst ι a ≤ 2 / 5 :=
  (inv_anti₀ (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))).trans_eq (by norm_num)

/-- **WB-1 on the fine fields**: `γ (1 + ℓ² Δ̂_v) ≤ ℓ² 𝒜̂_{ℓ^{d-4}}`,
`γ = landauCoercivityConst ι 1`, uniformly in `ℓ` and `K`. -/
theorem landauCoercivityConst_mul_le_flatLandau (K : ι → ℝ) (w : (ι → ZMod ℓ) × ι → ℂ) :
    landauCoercivityConst ι 1 * RCLike.re (Star.star w ⬝ᵥ
        ((1 + (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) • laplacianSymbol ℓ K) *ᵥ w)) ≤
      RCLike.re (Star.star w ⬝ᵥ (((((ℓ : ℝ) ^ 2 : ℝ) : ℂ) •
        landauFormSymbol ℓ ((ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4) K) *ᵥ w)) := by
  have h := landauCoercivityConst_mul_le_symbol_of_forall (ℓ := ℓ) one_pos K w
  rw [one_mul] at h
  have hℓ : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  have hre (c : ℝ) (M : Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × ι) ℂ) :
      RCLike.re (Star.star w ⬝ᵥ ((((c : ℝ) : ℂ) • M) *ᵥ w)) =
        c * RCLike.re (Star.star w ⬝ᵥ (M *ᵥ w)) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact Complex.re_ofReal_mul c _
  have e : (1 : Matrix ((ι → ZMod ℓ) × ι) ((ι → ZMod ℓ) × ι) ℂ) +
      (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) • laplacianSymbol ℓ K =
      (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) • ((((((ℓ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) • 1 + laplacianSymbol ℓ K) := by
    rw [smul_add, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hℓ, Complex.ofReal_one,
      one_smul]
  rw [e, hre, hre, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

section Coercive

variable (θ : ι → ι → ℝ)
  {H Q Qd D Dd Q' Q'd : Jet ι (Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ)}

/-- **The degree-zero part of `H + W_B`** for the flat data: `H⁽⁰⁾ + W⁽⁰⁾ = ℓ² 𝒜̂ ⊕ 1 ⊕ 1`,
`𝒜̂ = landauFormSymbol ℓ ℓ^{d-4}` (`flatBackground_add_flatFieldRegulator`). -/
theorem flat_c₀_add_averagingRegulator
    (hH : ∀ κ, H.c₀ κ = flatBackground ℓ κ)
    (hQ : ∀ κ, Q.c₀ κ = flatLineAverage ℓ κ) (hQd : ∀ κ, Qd.c₀ κ = (flatLineAverage ℓ κ)ᴴ)
    (hD : ∀ κ, D.c₀ κ = flatGauge ℓ κ) (hDd : ∀ κ, Dd.c₀ κ = (flatGauge ℓ κ)ᴴ)
    (hQ' : ∀ κ, Q'.c₀ κ = flatBlockMean ℓ κ) (hQ'd : ∀ κ, Q'd.c₀ κ = (flatBlockMean ℓ κ)ᴴ)
    (κ : ι → ℝ) :
    H.c₀ κ + (averagingRegulator θ Q Qd D Dd Q' Q'd (gaugeProj ι ℓ)
      (coarseGaugeProj ι ℓ)).c₀ κ = fromBlocks (fromBlocks ((((ℓ : ℝ) ^ 2 : ℝ) : ℂ) •
        landauFormSymbol ℓ ((ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4) κ) 0 0 1) 0 0 1 := by
  set G' := landauGreen θ D Dd Q' Q'd (gaugeProj ι ℓ)
  have hG0 : G'.c₀ κ =
      Ring.inverse ((flatGauge ℓ κ)ᴴ * flatGauge ℓ κ +
        (flatBlockMean ℓ κ)ᴴ * flatBlockMean ℓ κ + (1 - gaugeProj ι ℓ)) := by
    change Ring.inverse ((star θ Dd D + star θ Q'd Q' + Jet.const (1 - gaugeProj ι ℓ)).c₀ κ) = _
    simp only [Jet.add_c₀, star_c₀_eq, hD, hDd, hQ', hQ'd]
    rfl
  have hM : (landauMass θ G' Q' Q'd (coarseGaugeProj ι ℓ)).c₀ κ =
      fromBlocks 1 0 0 (fromBlocks 1 0 0 (blockMeanPropagatorSymbol ℓ 1 κ)⁻¹) := by
    change Ring.inverse ((star θ (star θ (star θ Q' G') G') Q'd +
      Jet.const (1 - coarseGaugeProj ι ℓ)).c₀ κ) = _
    have hc : (star θ (star θ (star θ Q' G') G') Q'd +
        Jet.const (1 - coarseGaugeProj ι ℓ)).c₀ κ =
        flatBlockMean ℓ κ * Ring.inverse ((flatGauge ℓ κ)ᴴ * flatGauge ℓ κ +
          (flatBlockMean ℓ κ)ᴴ * flatBlockMean ℓ κ + (1 - gaugeProj ι ℓ)) *
        Ring.inverse ((flatGauge ℓ κ)ᴴ * flatGauge ℓ κ +
          (flatBlockMean ℓ κ)ᴴ * flatBlockMean ℓ κ + (1 - gaugeProj ι ℓ)) *
        (flatBlockMean ℓ κ)ᴴ + (1 - coarseGaugeProj ι ℓ) := by
      simp only [Jet.add_c₀, star_c₀_eq, hG0, hQ', hQ'd]
      rfl
    rw [hc, flatMassOperator_eq, ringInverse_flatMassOperator]
  rw [flatGreenOperator_eq, ringInverse_flatGreenOperator] at hG0
  have hW : (averagingRegulator θ Q Qd D Dd Q' Q'd (gaugeProj ι ℓ) (coarseGaugeProj ι ℓ)).c₀ κ =
      fromBlocks (fromBlocks (flatFieldRegulator ℓ κ) 0 0 0) 0 0 0 := by
    rw [← flatRegulator_eq]
    simp only [averagingRegulator, Jet.sub_c₀, star_c₀_eq, hQ, hQd, hD, hDd, hQ', hQ'd]
    rw [← hG0, ← hM]
  rw [hH, hW, flatBackground, fromBlocks_add, fromBlocks_add, ←
    flatBackground_add_flatFieldRegulator]
  simp

/-- **The flat averaging data satisfy `hcoer`** of
`MagneticSymbol.isNatAdmissible_averagingRegulator` (WB-1, CMP 95 Proposition 1.1): for jets
whose degree-zero coefficients are the flat line average, gauge map, block mean, their adjoints
and the background `H⁽⁰⁾ = flatBackground`, and any Hermitian `J` with `J² = 1 + H⁽⁰⁾`,
`γ₀ ‖J v‖² ≤ Re ⟨v, (H + W)⁽⁰⁾ v⟩` with `γ₀ = landauCoercivityConst ι 1`, uniformly in `ℓ` and
the momentum. -/
theorem flat_hcoer
    (hH : ∀ κ, H.c₀ κ = flatBackground ℓ κ)
    (hQ : ∀ κ, Q.c₀ κ = flatLineAverage ℓ κ) (hQd : ∀ κ, Qd.c₀ κ = (flatLineAverage ℓ κ)ᴴ)
    (hD : ∀ κ, D.c₀ κ = flatGauge ℓ κ) (hDd : ∀ κ, Dd.c₀ κ = (flatGauge ℓ κ)ᴴ)
    (hQ' : ∀ κ, Q'.c₀ κ = flatBlockMean ℓ κ) (hQ'd : ∀ κ, Q'd.c₀ κ = (flatBlockMean ℓ κ)ᴴ)
    {J : (ι → ℝ) → Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ}
    (hJh : ∀ κ, (J κ).IsHermitian) (hJ2 : ∀ κ, J κ * J κ = 1 + H.c₀ κ)
    (κ : ι → ℝ) (v : AveragingFibre ι ℓ → ℂ) :
    landauCoercivityConst ι 1 * RCLike.re (Star.star (J κ *ᵥ v) ⬝ᵥ (J κ *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ ((H.c₀ κ + (averagingRegulator θ Q Qd D Dd Q' Q'd
        (gaugeProj ι ℓ) (coarseGaugeProj ι ℓ)).c₀ κ) *ᵥ v)) := by
  have hJ : Star.star (J κ *ᵥ v) ⬝ᵥ (J κ *ᵥ v) = Star.star v ⬝ᵥ
      (fromBlocks (fromBlocks (1 + (((ℓ : ℝ) ^ 2 : ℝ) : ℂ) • laplacianSymbol ℓ κ) 0 0 (1 + 1))
        0 0 (1 + 1) *ᵥ v) := by
    rw [← star_dotProduct_conjTranspose_mulVec, mulVec_mulVec, (hJh κ).eq, hJ2, hH,
      flatBackground]
    congr 2
    ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.one_apply, Matrix.add_apply]
  have h25 := landauCoercivityConst_le ι 1
  have hγ := landauCoercivityConst_pos ι 1
  have two {m : Type _} [Fintype m] [DecidableEq m] (w : m → ℂ) :
      landauCoercivityConst ι 1 * RCLike.re (Star.star w ⬝ᵥ ((1 + 1 : Matrix m m ℂ) *ᵥ w)) ≤
        RCLike.re (Star.star w ⬝ᵥ ((1 : Matrix m m ℂ) *ᵥ w)) := by
    rw [add_mulVec, one_mulVec, dotProduct_add, map_add]
    have h0 : 0 ≤ RCLike.re (Star.star w ⬝ᵥ w) := by
      rw [re_star_dotProduct_self]; positivity
    nlinarith
  rw [hJ, flat_c₀_add_averagingRegulator ℓ θ hH hQ hQd hD hDd hQ' hQ'd]
  exact mul_re_fromBlocks_diag_le (landauCoercivityConst_mul_le_flatLandau ℓ κ) (two) (two) v

variable (ι) in
/-- The projection on the coarse fields. -/
noncomputable def coarseFieldProj : Matrix (AveragingFibre ι ℓ) (AveragingFibre ι ℓ) ℂ :=
  fromBlocks 0 0 0 (fromBlocks 1 0 0 0)

/-- **The flat averaging data satisfy `h7`** of
`MagneticSymbol.norm_add_sum_regulatedTrace_averaging_le` (WB-3, CMP 95 (1.99)–(1.101)):
`γ₇ ‖v‖² ≤ Re ⟨v, (Q ⋆ (H + W)⁻¹ ⋆ Q* + (1 - p_k))⁽⁰⁾ v⟩`, `p_k = coarseFieldProj`,
`γ₇ = landauPropagatorConst ι 1`, uniformly in `ℓ` and the momentum: on the coarse fields the
form is `ℓ^{d-4} Q̂ 𝒜̂⁻¹ Q̂*` (`landauPropagatorConst_mul_le_symbol_of_forall`). -/
theorem flat_h7
    (hH : ∀ κ, H.c₀ κ = flatBackground ℓ κ)
    (hQ : ∀ κ, Q.c₀ κ = flatLineAverage ℓ κ) (hQd : ∀ κ, Qd.c₀ κ = (flatLineAverage ℓ κ)ᴴ)
    (hD : ∀ κ, D.c₀ κ = flatGauge ℓ κ) (hDd : ∀ κ, Dd.c₀ κ = (flatGauge ℓ κ)ᴴ)
    (hQ' : ∀ κ, Q'.c₀ κ = flatBlockMean ℓ κ) (hQ'd : ∀ κ, Q'd.c₀ κ = (flatBlockMean ℓ κ)ᴴ)
    (κ : ι → ℝ) (v : AveragingFibre ι ℓ → ℂ) :
    landauPropagatorConst ι 1 * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ ((star θ (star θ Q (starInv θ (H + averagingRegulator θ Q Qd D Dd
        Q' Q'd (gaugeProj ι ℓ) (coarseGaugeProj ι ℓ)))) Qd +
          Jet.const (1 - coarseFieldProj ι ℓ)).c₀ κ *ᵥ v)) := by
  set A := landauFormSymbol ℓ ((ℓ : ℝ) ^ Fintype.card ι / (ℓ : ℝ) ^ 4) κ
  set s : ℂ := (((ℓ : ℝ) ^ 2 : ℝ) : ℂ)
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hs : s ≠ 0 := by
    simp only [s, ne_eq, Complex.ofReal_eq_zero]
    positivity
  have hA : IsUnit A.det := by
    have h := det_landauFormSymbol_ne_zero (ℓ := ℓ) (ι := ι) one_pos κ
    rw [one_mul] at h
    exact isUnit_iff_ne_zero.2 h
  have hinv : Ring.inverse ((H + averagingRegulator θ Q Qd D Dd Q' Q'd (gaugeProj ι ℓ)
      (coarseGaugeProj ι ℓ)).c₀ κ) = fromBlocks (fromBlocks (s⁻¹ • A⁻¹) 0 0 1) 0 0 1 := by
    rw [Jet.add_c₀, flat_c₀_add_averagingRegulator ℓ θ hH hQ hQd hD hDd hQ' hQ'd,
      ← nonsing_inv_eq_ringInverse]
    refine inv_eq_right_inv ?_
    rw [fromBlocks_multiply, fromBlocks_multiply, smul_mul_smul_comm, mul_inv_cancel₀ hs,
      one_smul, mul_nonsing_inv _ hA]
    simp
  have hc : (star θ (star θ Q (starInv θ (H + averagingRegulator θ Q Qd D Dd
      Q' Q'd (gaugeProj ι ℓ) (coarseGaugeProj ι ℓ)))) Qd +
        Jet.const (1 - coarseFieldProj ι ℓ)).c₀ κ =
      fromBlocks 1 0 0 (fromBlocks (landauPropagatorSymbol ℓ 1 κ) 0 0 1) := by
    have e : (star θ (star θ Q (starInv θ (H + averagingRegulator θ Q Qd D Dd
        Q' Q'd (gaugeProj ι ℓ) (coarseGaugeProj ι ℓ)))) Qd +
          Jet.const (1 - coarseFieldProj ι ℓ)).c₀ κ =
        flatLineAverage ℓ κ * Ring.inverse ((H + averagingRegulator θ Q Qd D Dd Q' Q'd
          (gaugeProj ι ℓ) (coarseGaugeProj ι ℓ)).c₀ κ) * (flatLineAverage ℓ κ)ᴴ +
          (1 - coarseFieldProj ι ℓ) := by
      simp only [Jet.add_c₀, star_c₀_eq, hQ, hQd]
      rfl
    have hX : ((((Real.sqrt ℓ) ^ Fintype.card ι / ℓ : ℝ) : ℂ) •
        blockKernelSymbol ℓ (lineAverageStencil (ι := ι) ℓ) κ) * (s⁻¹ • A⁻¹) *
        ((((Real.sqrt ℓ) ^ Fintype.card ι / ℓ : ℝ) : ℂ) •
          blockKernelSymbol ℓ (lineAverageStencil (ι := ι) ℓ) κ)ᴴ =
        landauPropagatorSymbol ℓ 1 κ := by
      rw [landauPropagatorSymbol, one_mul]
      simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      simp only [s, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul]
      congr 1
      rw [mul_comm, mul_assoc, div_mul_div_comm, ← mul_pow, Real.mul_self_sqrt hℓ.le]
      field_simp
    rw [e, hinv]
    simp only [flatLineAverage, coarseFieldProj, fromBlocks_conjTranspose, conjTranspose_zero,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_one, hX]
    ext ((i | i) | i | i) ((j | j) | j | j) <;>
      simp [Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply]
  have h1 : RCLike.re (Star.star v ⬝ᵥ v) = RCLike.re (Star.star v ⬝ᵥ
      (fromBlocks 1 0 0 (fromBlocks 1 0 0 1) *ᵥ v)) := by
    rw [fromBlocks_one, fromBlocks_one, one_mulVec]
  have hle := landauPropagatorConst_le_inv ι one_pos
  rw [inv_one] at hle
  rw [hc, h1]
  refine mul_re_fromBlocks_diag_right_le (a := ((ι → ZMod ℓ) × ι) ⊕ ((ι → ZMod ℓ) × Unit))
    (b := ι) (c := Unit) (mul_re_star_dotProduct_one_mulVec_le hle) (fun w ↦ ?_)
    (mul_re_star_dotProduct_one_mulVec_le hle) v
  rw [one_mulVec]
  exact landauPropagatorConst_mul_le_symbol_of_forall one_pos κ w

end Coercive

end Landau

end LatticeGauge.Abelian
