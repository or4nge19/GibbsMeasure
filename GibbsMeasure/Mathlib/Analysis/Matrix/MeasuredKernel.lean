/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The two-sided scale-normalized Schur norm of measured kernels

Kernels `T : Matrix I J R` between measured index sets act by `(T f)(x) = ∑_z μ_J(z) T(x,z) f(z)`,
so the product of `S : I → J` and `T : J → K` is the **measured product**
`S ⋆ T = S * diagonal μ_J * T` (`Matrix.measuredMul`) and the unit is `diagonal μ⁻¹`
(`Matrix.measuredOne`). The entries lie in a normed algebra `R` over `ℝ` (scalars, or operator
blocks embedded in one endomorphism algebra). Each index set carries a forward normalizer `W`, the
normalizer `W⋆` of its paired object (the scales of a value and of the force it pairs with
differ: in `d = 4`, `s A` pairs with `s³ f`), and positions in a pseudometric space.

The **forward kernel** `W_I(x) μ_J(z) W_J(z)⁻¹ T(x,z)` (`Matrix.forwardKernel`) and the
**paired kernel** `μ_I(x) W_I⋆(x)⁻¹ W_J⋆(z) T(x,z)` (`Matrix.pairedKernel`) are multiplicative
for the measured product (`Matrix.forwardKernel_measuredMul`, `Matrix.pairedKernel_measuredMul`),
so their weighted row and column norms (`Matrix.weightedRowNorm`, `Matrix.weightedColNorm`, with
the weight `e^{ρ d}`) form the two-sided norm of RS6 (3.4): `T` is **two-sided bounded** by `c`
(`Matrix.IsKernelBounded`) if the row norm of its forward kernel and the column norm of its paired
kernel are at most `c`. Then:

* `Matrix.IsKernelBounded.mul`: submultiplicativity (RS6 Lemma 2 (3.5)), from
  `Matrix.weightedRowNorm_mul_le` and `Matrix.weightedColNorm_mul_le`;
* `Matrix.IsKernelBounded.transpose`: transposition exchanges the two lines without identifying the
  scale diagonals (RS6 (3.5));
* `Matrix.IsKernelBounded.exists_measuredInverse`: **the Neumann bound** (RS6 (3.6)): if
  `‖K‖ ≤ q < 1`, then `𝟙 + K` has a two-sided measured inverse of norm at most `1 / (1 - q)`, from
  `Matrix.isUnit_and_weightedRowNorm_ringInverse_le` and its column form;
* `Matrix.IsKernelBounded.of_measuredMul_one_add_eq`: the solution of `(𝟙 + K) ⋆ X = Y` is bounded
  by `(1 - q)⁻¹` times the bound of `Y` (the step of RS6 (4.8) for every derivative of the
  linearising change, `GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChangeHigher`);
* `Matrix.IsKernelBounded.add`, `.sub`, `.neg`, `.mono`; **local kernels**
  (`Matrix.IsKernelBounded.of_local`): support within `r`, at most `m` entries per row and
  column and normalized entries at most `M` give the bound `m M e^{ρ r}` (the local averagings
  of CMP 98 (141)–(142), (149)); its incidence form
  `Matrix.IsKernelBounded.of_nnnorm_le_mul_weight`: entries at most `c N(x, z)` for a weight `N`
  supported within `r` with row and column sums at most `m` give `m c e^{ρ r}`;
* `Matrix.norm_forwardKernel_apply_le`: extraction of one entry (RS6 (3.7)); conversely
  `Matrix.IsKernelBounded.of_norm_apply_le`: pointwise decay of the two normalized kernels with
  summable tails gives two-sided boundedness;
* `Matrix.weightedRowNorm_forwardKernel_contractKernel_le`: **contraction of an unmarked input**
  against a field bounded in its scaled supremum norm (the step of RS6 Lemma 3, marked-source
  contraction): the contracted kernel is bounded by the field norm times the row norm of the
  vertex on the product index, the decay kept only towards the marked input. Paired lines are the
  same statement for transposed expressions (`Matrix.IsKernelBounded.transpose`).

With unit measures and normalizers the two-sided bound is the bound on
`Matrix.weightedSchurNorm` (`Matrix.isKernelBounded_one_iff`, `Matrix.measuredMul_one`).

**Not `Matrix.blockMajorantNorm`** (one line): that norm takes the `ℓ^∞ → ℓ^∞` norm of each block
of entries, one weight and the plain product; this one keeps the entries, normalizes the two lines
by different scales and uses the measured product; for singleton blocks, unit measures and unit
normalizers both are `Matrix.weightedSchurNorm` (`Matrix.blockMajorantNorm_id`).

Operator-valued blocks (RS6 (1.4)) are entries in an endomorphism algebra `R`; the scalar case is
`R = 𝕜`. This is the depth-free kernel calculus of the research note RS6 §3.1 (the depth-free
differentiated response kernel, [CA] HT-D / CMP 102b (189)); the norm is two-sided because a
one-sided bound does not control the transposes of CMP 102b (88)–(90).

## References

* T. Bałaban, CMP 102 (1985), 277, (88)–(90), (189).
-/

@[expose] public section

open Finset Real
open scoped NNReal

namespace Matrix

variable {I J K J' P R : Type*} [PseudoMetricSpace P] [NormedRing R] [NormedAlgebra ℝ R]

/-! ### Measured products and normalized kernels -/

/-- **The measured product** `S ⋆ T = S * diagonal μ_J * T` of kernels acting by
`(T f)(x) = ∑_z μ(z) T(x,z) f(z)`. -/
noncomputable def measuredMul [Fintype J] [DecidableEq J] (μ : J → ℝ) (S : Matrix I J R)
    (T : Matrix J K R) : Matrix I K R :=
  S * diagonal (fun z ↦ algebraMap ℝ R (μ z)) * T

/-- **The measured unit** `diagonal μ⁻¹`. -/
noncomputable def measuredOne [DecidableEq I] (μ : I → ℝ) : Matrix I I R :=
  diagonal fun x ↦ algebraMap ℝ R (μ x)⁻¹

/-- **The forward kernel** `W_I(x) μ_J(z) W_J(z)⁻¹ T(x,z)`. -/
noncomputable def forwardKernel (μ : J → ℝ) (WI : I → ℝ) (WJ : J → ℝ) (T : Matrix I J R) :
    Matrix I J R :=
  of fun x z ↦ (WI x * μ z / WJ z) • T x z

/-- **The paired kernel** `μ_I(x) W_I⋆(x)⁻¹ W_J⋆(z) T(x,z)`. -/
noncomputable def pairedKernel (μ : I → ℝ) (WIs : I → ℝ) (WJs : J → ℝ) (T : Matrix I J R) :
    Matrix I J R :=
  of fun x z ↦ (μ x / WIs x * WJs z) • T x z

theorem forwardKernel_add (μ : J → ℝ) (WI : I → ℝ) (WJ : J → ℝ) (S T : Matrix I J R) :
    forwardKernel μ WI WJ (S + T) = forwardKernel μ WI WJ S + forwardKernel μ WI WJ T := by
  ext x z
  simp [forwardKernel, smul_add]

theorem pairedKernel_add (μ : I → ℝ) (WIs : I → ℝ) (WJs : J → ℝ) (S T : Matrix I J R) :
    pairedKernel μ WIs WJs (S + T) = pairedKernel μ WIs WJs S + pairedKernel μ WIs WJs T := by
  ext x z
  simp [pairedKernel, smul_add]

/-- An entry of the forward kernel is the entry of the kernel times its scale factor. -/
theorem norm_forwardKernel_apply_le_abs_mul (μ : J → ℝ) (WI : I → ℝ) (WJ : J → ℝ)
    (T : Matrix I J R) (x : I) (z : J) :
    ‖forwardKernel μ WI WJ T x z‖ ≤ |WI x * μ z / WJ z| * ‖T x z‖ :=
  norm_smul_le (WI x * μ z / WJ z) (T x z)

/-- An entry of the paired kernel is the entry of the kernel times its scale factor. -/
theorem norm_pairedKernel_apply_le_abs_mul (μ : I → ℝ) (WIs : I → ℝ) (WJs : J → ℝ)
    (T : Matrix I J R) (x : I) (z : J) :
    ‖pairedKernel μ WIs WJs T x z‖ ≤ |μ x / WIs x * WJs z| * ‖T x z‖ :=
  norm_smul_le (μ x / WIs x * WJs z) (T x z)

/-- With unit measure and normalizers the forward kernel is the kernel. -/
@[simp]
theorem forwardKernel_one (T : Matrix I J R) : forwardKernel (1 : J → ℝ) (1 : I → ℝ) 1 T = T := by
  ext
  simp [forwardKernel]

/-- With unit measure and normalizers the paired kernel is the kernel. -/
@[simp]
theorem pairedKernel_one (T : Matrix I J R) :
    pairedKernel (1 : I → ℝ) (1 : I → ℝ) (1 : J → ℝ) T = T := by
  ext
  simp [pairedKernel]

theorem forwardKernel_sub (μ : J → ℝ) (WI : I → ℝ) (WJ : J → ℝ) (S T : Matrix I J R) :
    forwardKernel μ WI WJ (S - T) = forwardKernel μ WI WJ S - forwardKernel μ WI WJ T := by
  ext x z
  simp [forwardKernel, smul_sub]

theorem pairedKernel_sub (μ : I → ℝ) (WIs : I → ℝ) (WJs : J → ℝ) (S T : Matrix I J R) :
    pairedKernel μ WIs WJs (S - T) = pairedKernel μ WIs WJs S - pairedKernel μ WIs WJs T := by
  ext x z
  simp [pairedKernel, smul_sub]

theorem measuredMul_apply [Fintype J] [DecidableEq J] (μ : J → ℝ) (S : Matrix I J R)
    (T : Matrix J K R) (x : I) (w : K) :
    measuredMul μ S T x w = ∑ z, μ z • (S x z * T z w) := by
  rw [measuredMul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_diagonal, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]

/-- The forward kernel is multiplicative for the measured product. -/
theorem forwardKernel_measuredMul [Fintype J] [DecidableEq J] {μJ : J → ℝ} {μK : K → ℝ}
    {WI : I → ℝ} {WJ : J → ℝ} {WK : K → ℝ} (hWJ : ∀ z, WJ z ≠ 0) (S : Matrix I J R)
    (T : Matrix J K R) :
    forwardKernel μK WI WK (measuredMul μJ S T) =
      forwardKernel μJ WI WJ S * forwardKernel μK WJ WK T := by
  ext x w
  simp only [forwardKernel, measuredMul_apply, of_apply, Matrix.mul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_mul_smul_comm, smul_smul]
  congr 1
  field_simp [hWJ z]

/-- The paired kernel is multiplicative for the measured product. -/
theorem pairedKernel_measuredMul [Fintype J] [DecidableEq J] {μI : I → ℝ} {μJ : J → ℝ}
    {WIs : I → ℝ} {WJs : J → ℝ} {WKs : K → ℝ} (hWJs : ∀ z, WJs z ≠ 0) (S : Matrix I J R)
    (T : Matrix J K R) :
    pairedKernel μI WIs WKs (measuredMul μJ S T) =
      pairedKernel μI WIs WJs S * pairedKernel μJ WJs WKs T := by
  ext x w
  simp only [pairedKernel, measuredMul_apply, of_apply, Matrix.mul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_mul_smul_comm, smul_smul]
  congr 1
  field_simp [hWJs z]

theorem forwardKernel_measuredOne [DecidableEq I] {μ : I → ℝ} {W : I → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (hW : ∀ x, W x ≠ 0) : forwardKernel μ W W (measuredOne μ : Matrix I I R) = 1 := by
  ext x z
  by_cases h : x = z
  · subst h
    simp only [forwardKernel, measuredOne, of_apply, diagonal_apply_eq, one_apply_eq,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    rw [show W x * μ x / W x * (μ x)⁻¹ = 1 by field_simp [hW x, hμ x], one_smul]
  · simp [forwardKernel, measuredOne, one_apply_ne h, h]

theorem pairedKernel_measuredOne [DecidableEq I] {μ : I → ℝ} {Ws : I → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (hWs : ∀ x, Ws x ≠ 0) : pairedKernel μ Ws Ws (measuredOne μ : Matrix I I R) = 1 := by
  ext x z
  by_cases h : x = z
  · subst h
    simp only [pairedKernel, measuredOne, of_apply, diagonal_apply_eq, one_apply_eq,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    rw [show μ x / Ws x * Ws x * (μ x)⁻¹ = 1 by field_simp [hWs x, hμ x], one_smul]
  · simp [pairedKernel, measuredOne, one_apply_ne h, h]

theorem forwardKernel_injective {μ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ} (hμ : ∀ z, μ z ≠ 0)
    (hWI : ∀ x, WI x ≠ 0) (hWJ : ∀ z, WJ z ≠ 0) :
    Function.Injective (forwardKernel μ WI WJ : Matrix I J R → Matrix I J R) := by
  intro S T h
  ext x z
  have h' := congrFun (congrFun h x) z
  simp only [forwardKernel, of_apply] at h'
  have hc : WI x * μ z / WJ z ≠ 0 := div_ne_zero (mul_ne_zero (hWI x) (hμ z)) (hWJ z)
  exact smul_right_injective R hc h'

/-- A density with dimension `q-d-p` restores the same normalized matrix
in both physical sums, from input index `q` to output index `p`.
The paired normalizers are the reciprocals of the forward normalizers. -/
theorem forwardKernel_pairedKernel_scaleDensity {η : ℝ} (hη : η ≠ 0)
    (d p q : ℕ) (T : Matrix I J R) :
    forwardKernel (fun _ ↦ η ^ d) (fun _ ↦ η ^ p) (fun _ ↦ η ^ q)
        ((η ^ q / (η ^ d * η ^ p)) • T) = T ∧
      pairedKernel (fun _ ↦ η ^ d) (fun _ ↦ (η ^ p)⁻¹) (fun _ ↦ (η ^ q)⁻¹)
        ((η ^ q / (η ^ d * η ^ p)) • T) = T := by
  have hrow : η ^ p * η ^ d / η ^ q * (η ^ q / (η ^ d * η ^ p)) = 1 := by
    field_simp [hη]
  have hcol : η ^ d / (η ^ p)⁻¹ * (η ^ q)⁻¹ * (η ^ q / (η ^ d * η ^ p)) = 1 := by
    field_simp [hη]
  constructor
  · ext i j
    simp only [forwardKernel, of_apply, Matrix.smul_apply, smul_smul, hrow, one_smul]
  · ext i j
    simp only [pairedKernel, of_apply, Matrix.smul_apply, smul_smul, hcol, one_smul]

/-! ### The two-sided norm -/

variable [Fintype I] [Fintype J] [Fintype K] [Fintype J']

/-- **A two-sided bounded measured kernel** (RS6 (3.4)): the forward kernel has weighted row norm
at most `c` and the paired kernel weighted column norm at most `c`, for the weight `e^{ρ d}`. -/
def IsKernelBounded (ρ : ℝ) (pI : I → P) (pJ : J → P) (μI : I → ℝ) (μJ : J → ℝ)
    (WI WIs : I → ℝ) (WJ WJs : J → ℝ) (T : Matrix I J R) (c : ℝ≥0) : Prop :=
  weightedRowNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z)) (forwardKernel μJ WI WJ T) ≤ c ∧
    weightedColNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z)) (pairedKernel μI WIs WJs T) ≤ c

omit [Fintype I] [Fintype K] [Fintype J'] in
/-- With the unit measure the measured product is the matrix product. -/
theorem measuredMul_one [DecidableEq J] (S : Matrix I J R) (T : Matrix J K R) :
    measuredMul 1 S T = S * T := by
  simp [measuredMul]

omit [Fintype K] [Fintype J'] in
/-- **Unit measures and normalizers**: two-sided boundedness is the bound on the weighted Schur
norm (`Matrix.weightedSchurNorm`). -/
theorem isKernelBounded_one_iff {ρ : ℝ} {pI : I → P} {pJ : J → P} {T : Matrix I J R} {c : ℝ≥0} :
    IsKernelBounded ρ pI pJ 1 1 1 1 1 1 T c ↔
      weightedSchurNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z)) T ≤ c := by
  rw [IsKernelBounded, forwardKernel_one, pairedKernel_one, weightedSchurNorm, max_le_iff]

omit [Fintype K] [Fintype J'] in
/-- Restricting rows and columns injectively decreases both physical sums,
with the measures, positions and normalizers pulled back along the same maps. -/
theorem IsKernelBounded.submatrix {I' J' : Type*} [Fintype I'] [Fintype J']
    {ρ : ℝ} {pI : I → P} {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ}
    {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {T : Matrix I J R} {c : ℝ≥0}
    (hT : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c)
    {e : I' → I} {f : J' → J} (he : Function.Injective e) (hf : Function.Injective f) :
    IsKernelBounded ρ (pI ∘ e) (pJ ∘ f) (μI ∘ e) (μJ ∘ f)
      (WI ∘ e) (WIs ∘ e) (WJ ∘ f) (WJs ∘ f) (T.submatrix e f) c := by
  constructor
  · exact (weightedRowNorm_submatrix_le (forwardKernel μJ WI WJ T) e hf).trans hT.1
  · exact (weightedColNorm_submatrix_le (pairedKernel μI WIs WJs T) he f).trans hT.2

omit [NormedRing R] [NormedAlgebra ℝ R] [Fintype I] [Fintype J] [Fintype K] [Fintype J'] in
/-- The weight `e^{ρ d(p x, p z)}` of positions is submultiplicative along a middle index for
`ρ ≥ 0` (the rectangular form of `Matrix.expWeight_le_mul`). -/
theorem expWeight_dist_comp_le_mul {ρ : ℝ} (hρ : 0 ≤ ρ) (pI : I → P) (pJ : J → P) (pK : K → P)
    (x : I) (z : J) (w : K) :
    expWeight ρ (fun x w ↦ dist (pI x) (pK w)) x w ≤
      expWeight ρ (fun x z ↦ dist (pI x) (pJ z)) x z *
        expWeight ρ (fun z w ↦ dist (pJ z) (pK w)) z w := by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
    ← exp_add, ← mul_add]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hρ)

omit [Fintype J'] in
/-- **Submultiplicativity of the two-sided norm** (RS6 Lemma 2 (3.5)). -/
theorem IsKernelBounded.mul [DecidableEq J] {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P} {pJ : J → P}
    {pK : K → P} {μI : I → ℝ} {μJ : J → ℝ} {μK : K → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ}
    {WK WKs : K → ℝ} (hWJ : ∀ z, WJ z ≠ 0) (hWJs : ∀ z, WJs z ≠ 0) {S : Matrix I J R}
    {T : Matrix J K R} {c₁ c₂ : ℝ≥0} (hS : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs S c₁)
    (hT : IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs T c₂) :
    IsKernelBounded ρ pI pK μI μK WI WIs WK WKs (measuredMul μJ S T) (c₁ * c₂) := by
  constructor
  · rw [forwardKernel_measuredMul hWJ]
    exact (weightedRowNorm_mul_le (expWeight_dist_comp_le_mul hρ pI pJ pK) _ _).trans
      (mul_le_mul' hS.1 hT.1)
  · rw [pairedKernel_measuredMul hWJs]
    exact (weightedColNorm_mul_le (expWeight_dist_comp_le_mul hρ pI pJ pK) _ _).trans
      (mul_le_mul' hS.2 hT.2)

omit [Fintype K] [Fintype J'] in
/-- **Transposition exchanges the two lines** (RS6 (3.5)). -/
theorem IsKernelBounded.transpose {ρ : ℝ} {pI : I → P} {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ}
    {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {T : Matrix I J R} {c : ℝ≥0}
    (h : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c) :
    IsKernelBounded ρ pJ pI μJ μI WJs WJ WIs WI Tᵀ c := by
  have e1 : forwardKernel μI WJs WIs Tᵀ = (pairedKernel μI WIs WJs T)ᵀ := by
    ext z x
    simp only [forwardKernel, pairedKernel, of_apply, transpose_apply]
    congr 1
    ring
  have e2 : pairedKernel μJ WJ WI Tᵀ = (forwardKernel μJ WI WJ T)ᵀ := by
    ext z x
    simp only [forwardKernel, pairedKernel, of_apply, transpose_apply]
    congr 1
    ring
  have hw : (expWeight ρ fun z x ↦ dist (pJ z) (pI x)) =
      fun z x ↦ (expWeight ρ fun x z ↦ dist (pI x) (pJ z)) x z := by
    funext z x
    ext
    simp only [coe_expWeight, dist_comm]
  refine ⟨?_, ?_⟩
  · rw [e1, hw, ← weightedColNorm_eq_weightedRowNorm_transpose]
    exact h.2
  · rw [e2, weightedColNorm_eq_weightedRowNorm_transpose, transpose_transpose]
    have hw' : (fun x z ↦ (expWeight ρ fun z x ↦ dist (pJ z) (pI x)) z x) =
        expWeight ρ fun x z ↦ dist (pI x) (pJ z) := by
      funext x z
      ext
      simp only [coe_expWeight, dist_comm]
    rw [hw']
    exact h.1

omit [Fintype K] [Fintype J'] in
/-- Two-sided bounds add. -/
theorem IsKernelBounded.add {ρ : ℝ} {pI : I → P} {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ}
    {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {S T : Matrix I J R} {c₁ c₂ : ℝ≥0}
    (hS : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs S c₁)
    (hT : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c₂) :
    IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs (S + T) (c₁ + c₂) := by
  constructor
  · rw [forwardKernel_add]
    exact weightedRowNorm_add_le.trans (add_le_add hS.1 hT.1)
  · rw [pairedKernel_add]
    exact weightedColNorm_add_le.trans (add_le_add hS.2 hT.2)

omit [Fintype K] [Fintype J'] in
/-- Two-sided bounds of a difference add. -/
theorem IsKernelBounded.sub {ρ : ℝ} {pI : I → P} {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ}
    {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {S T : Matrix I J R} {c₁ c₂ : ℝ≥0}
    (hS : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs S c₁)
    (hT : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c₂) :
    IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs (S - T) (c₁ + c₂) := by
  constructor
  · rw [forwardKernel_sub]
    exact weightedRowNorm_sub_le.trans (add_le_add hS.1 hT.1)
  · rw [pairedKernel_sub]
    exact weightedColNorm_sub_le.trans (add_le_add hS.2 hT.2)

omit [Fintype K] [Fintype J'] in
/-- Negation preserves two-sided bounds. -/
theorem IsKernelBounded.neg {ρ : ℝ} {pI : I → P} {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ}
    {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {T : Matrix I J R} {c : ℝ≥0}
    (h : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c) :
    IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs (-T) c := by
  have hf : forwardKernel μJ WI WJ (-T) = -forwardKernel μJ WI WJ T := by
    ext x z; simp [forwardKernel, smul_neg]
  have hp : pairedKernel μI WIs WJs (-T) = -pairedKernel μI WIs WJs T := by
    ext x z; simp [pairedKernel, smul_neg]
  exact ⟨by rw [hf, weightedRowNorm_neg]; exact h.1, by rw [hp, weightedColNorm_neg]; exact h.2⟩

omit [Fintype K] [Fintype J'] in
theorem IsKernelBounded.mono {ρ : ℝ} {pI : I → P} {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ}
    {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {T : Matrix I J R} {c c' : ℝ≥0}
    (h : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c) (hc : c ≤ c') :
    IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c' :=
  ⟨h.1.trans hc, h.2.trans hc⟩

omit [Fintype K] [Fintype J'] in
/-- **A kernel dominated by a local weight is two-sided bounded** (the incidence form of
`Matrix.IsKernelBounded.of_local`): if the two normalized kernels are dominated entrywise by
`c N(x, z)` for a weight `N` with `N x z ≠ 0` only for `d(x, z) ≤ r` and with row and column sums
at most `m`, then `T` is two-sided bounded by `m c e^{ρ r}` at every rate `ρ ≥ 0`. -/
theorem IsKernelBounded.of_nnnorm_le_mul_weight {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P} {pJ : J → P}
    {μI : I → ℝ} {μJ : J → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {T : Matrix I J R} {r : ℝ}
    {N : I → J → ℝ≥0} {m c : ℝ≥0} (hloc : ∀ x z, N x z ≠ 0 → dist (pI x) (pJ z) ≤ r)
    (hrow : ∀ x, ∑ z, N x z ≤ m) (hcol : ∀ z, ∑ x, N x z ≤ m)
    (hF : ∀ x z, ‖forwardKernel μJ WI WJ T x z‖₊ ≤ c * N x z)
    (hP : ∀ x z, ‖pairedKernel μI WIs WJs T x z‖₊ ≤ c * N x z) :
    IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T (m * c * (Real.exp (ρ * r)).toNNReal) := by
  set E : ℝ≥0 := (Real.exp (ρ * r)).toNNReal
  have hterm (x : I) (z : J) (a : ℝ≥0) (ha : a ≤ c * N x z) :
      expWeight ρ (fun x z ↦ dist (pI x) (pJ z)) x z * a ≤ E * (c * N x z) := by
    by_cases hN : N x z = 0
    · rw [hN, mul_zero] at ha
      rw [nonpos_iff_eq_zero.1 ha, mul_zero]
      exact zero_le
    · refine mul_le_mul' ?_ ha
      rw [← NNReal.coe_le_coe, coe_expWeight, Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hloc x z hN) hρ)
  constructor
  · refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    calc ∑ z, expWeight ρ (fun x z ↦ dist (pI x) (pJ z)) x z * ‖forwardKernel μJ WI WJ T x z‖₊
        ≤ ∑ z, E * (c * N x z) := Finset.sum_le_sum fun z _ ↦ hterm x z _ (hF x z)
      _ = E * c * ∑ z, N x z := by rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      _ ≤ E * c * m := by gcongr; exact hrow x
      _ = m * c * E := by ring
  · refine weightedColNorm_le_iff.2 fun z ↦ ?_
    calc ∑ x, expWeight ρ (fun x z ↦ dist (pI x) (pJ z)) x z * ‖pairedKernel μI WIs WJs T x z‖₊
        ≤ ∑ x, E * (c * N x z) := Finset.sum_le_sum fun x _ ↦ hterm x z _ (hP x z)
      _ = E * c * ∑ x, N x z := by rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      _ ≤ E * c * m := by gcongr; exact hcol z
      _ = m * c * E := by ring

open Classical in
omit [Fintype K] [Fintype J'] in
/-- **A local kernel is two-sided bounded** (the local averagings of CMP 98 (141)–(142) and (149),
the local vertices of RS6 Lemma 3): if `T x z ≠ 0` only for `d(x, z) ≤ r`, every row and every
column has at most `m` nonzero entries, and the two normalized kernels are bounded by `M`
entrywise, then `T` is two-sided bounded by `m M e^{ρ r}` at every rate `ρ ≥ 0`
(`Matrix.IsKernelBounded.of_nnnorm_le_mul_weight` at the support indicator). -/
theorem IsKernelBounded.of_local {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P} {pJ : J → P}
    {μI : I → ℝ} {μJ : J → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {T : Matrix I J R} {r : ℝ}
    {m : ℕ} {M : ℝ≥0} (hloc : ∀ x z, T x z ≠ 0 → dist (pI x) (pJ z) ≤ r)
    (hrow : ∀ x, (Finset.univ.filter fun z ↦ T x z ≠ 0).card ≤ m)
    (hcol : ∀ z, (Finset.univ.filter fun x ↦ T x z ≠ 0).card ≤ m)
    (hF : ∀ x z, ‖forwardKernel μJ WI WJ T x z‖₊ ≤ M)
    (hP : ∀ x z, ‖pairedKernel μI WIs WJs T x z‖₊ ≤ M) :
    IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T (m * M * (Real.exp (ρ * r)).toNNReal) := by
  have hz (A : Matrix I J R) (hA : ∀ x z, T x z = 0 → A x z = 0) (hA' : ∀ x z, ‖A x z‖₊ ≤ M)
      (x : I) (z : J) : ‖A x z‖₊ ≤ M * if T x z ≠ 0 then 1 else 0 := by
    split_ifs with h
    · rw [mul_one]
      exact hA' x z
    · rw [hA x z (not_not.1 h), nnNorm_zero]
      exact zero_le
  refine of_nnnorm_le_mul_weight hρ (N := fun x z ↦ if T x z ≠ 0 then 1 else 0)
    (fun x z h ↦ hloc x z fun h' ↦ h (by simp [h'])) (fun x ↦ ?_) (fun z ↦ ?_)
    (hz _ (fun x z h ↦ by simp [forwardKernel, h]) hF)
    (hz _ (fun x z h ↦ by simp [pairedKernel, h]) hP)
  · rw [Finset.sum_boole]
    exact_mod_cast hrow x
  · rw [Finset.sum_boole]
    exact_mod_cast hcol z

omit [Fintype I] [Fintype K] [Fintype J'] in
/-- **Extraction of one entry** (RS6 (3.7)): a kernel whose forward kernel has row norm at most
`c` has `‖W_I(x) μ_J(z) W_J(z)⁻¹ T(x,z)‖ ≤ c e^{-ρ d(x,z)}`. -/
theorem norm_forwardKernel_apply_le [Fintype I] {ρ : ℝ} {pI : I → P} {pJ : J → P} {μJ : J → ℝ}
    {WI : I → ℝ} {WJ : J → ℝ} {T : Matrix I J R} {c : ℝ≥0}
    (h : weightedRowNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z)) (forwardKernel μJ WI WJ T) ≤ c)
    (x : I) (z : J) :
    ‖forwardKernel μJ WI WJ T x z‖ ≤ c * exp (-(ρ * dist (pI x) (pJ z))) := by
  have h1 := nnnorm_le_weightedRowNorm_div (w := expWeight ρ fun x z ↦ dist (pI x) (pJ z))
    (A := forwardKernel μJ WI WJ T) x z (expWeight_ne_zero _ _ _ _)
  have h2 : ‖forwardKernel μJ WI WJ T x z‖₊ ≤
      c / expWeight ρ (fun x z ↦ dist (pI x) (pJ z)) x z :=
    h1.trans (by gcongr)
  have h3 := NNReal.coe_le_coe.2 h2
  rw [NNReal.coe_div, coe_expWeight, coe_nnNorm] at h3
  rw [exp_neg, ← div_eq_mul_inv]
  exact h3

omit [Fintype K] [Fintype J'] in
/-- **Pointwise decay gives two-sided boundedness** (the source factor of CMP 99b (3.133) as the
measure, RS6 (3.7) read backwards): if the forward and the paired kernels decay pointwise,
`‖T^±(x, z)‖ ≤ c e^{-a d(x, z)}`, and the tails `∑ e^{-(a - ρ) d}` along rows and columns are at
most `κ`, then `T` is two-sided bounded by `c κ` at rate `ρ`. -/
theorem IsKernelBounded.of_norm_apply_le {ρ a : ℝ} {pI : I → P} {pJ : J → P} {μI : I → ℝ}
    {μJ : J → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ} {T : Matrix I J R} {c κ : ℝ≥0}
    (hF : ∀ x z, ‖forwardKernel μJ WI WJ T x z‖ ≤ c * exp (-(a * dist (pI x) (pJ z))))
    (hP : ∀ x z, ‖pairedKernel μI WIs WJs T x z‖ ≤ c * exp (-(a * dist (pI x) (pJ z))))
    (hrow : ∀ x, ∑ z, exp (-((a - ρ) * dist (pI x) (pJ z))) ≤ κ)
    (hcol : ∀ z, ∑ x, exp (-((a - ρ) * dist (pI x) (pJ z))) ≤ κ) :
    IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T (c * κ) :=
  ⟨weightedRowNorm_expWeight_le_of_norm_apply_le hF hrow,
    weightedColNorm_expWeight_le_of_norm_apply_le hP hcol⟩

/-! ### The Neumann bound -/

omit [Fintype J] [Fintype K] [Fintype J'] in
/-- **The Neumann bound** (RS6 (3.6)): if a square kernel `K` with equal normalizers on both sides
is two-sided bounded by `q < 1`, then `𝟙 + K` (`𝟙 = measuredOne μ` the measured unit) has a
two-sided measured inverse `S`, `S ⋆ (𝟙 + K) = 𝟙 = (𝟙 + K) ⋆ S`, two-sided bounded by
`1 / (1 - q)`. -/
theorem IsKernelBounded.exists_measuredInverse [DecidableEq I] [NormOneClass R] [CompleteSpace R]
    [IsStablyFiniteRing R] {ρ : ℝ} (hρ : 0 ≤ ρ) {p : I → P} {μ W Ws : I → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (hW : ∀ x, W x ≠ 0) (hWs : ∀ x, Ws x ≠ 0) {Kr : Matrix I I R} {q : ℝ≥0}
    (hK : IsKernelBounded ρ p p μ μ W Ws W Ws Kr q) (hq : q < 1) :
    ∃ S : Matrix I I R, measuredMul μ S (measuredOne μ + Kr) = measuredOne μ ∧
      measuredMul μ (measuredOne μ + Kr) S = measuredOne μ ∧
      IsKernelBounded ρ p p μ μ W Ws W Ws S (1 / (1 - q)) := by
  set w := expWeight ρ fun x z ↦ dist (p x) (p z) with hwdef
  have hw0 : ∀ i j, w i j ≠ 0 := fun i j ↦ expWeight_ne_zero _ _ _ _
  have hdiag : ∀ i, w i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe]
    simp [w, coe_expWeight, dist_self]
  have hwm : ∀ i j k, w i k ≤ w i j * w j k := fun i j k ↦ expWeight_dist_comp_le_mul hρ p p p i j k
  have hdiag' : ∀ i, (fun j i ↦ w i j) i i ≤ 1 := hdiag
  set F := forwardKernel μ W W Kr
  set Pk := pairedKernel μ Ws Ws Kr
  -- the forward inverse
  obtain ⟨hu, -, hbd⟩ := isUnit_and_weightedRowNorm_ringInverse_le (A := 1 + F) (S := 1) (T := -F)
    hw0 hwm (by rw [mul_one, sub_neg_eq_add]) (weightedRowNorm_one_le hdiag)
    (by rw [weightedRowNorm_neg]; exact hK.1) hq
  set G := Ring.inverse (1 + F)
  set S : Matrix I I R := of fun x z ↦ (W x * μ z / W z)⁻¹ • G x z
  have hFS : forwardKernel μ W W S = G := by
    ext x z
    simp only [forwardKernel, S, of_apply, smul_smul]
    rw [mul_inv_cancel₀ (div_ne_zero (mul_ne_zero (hW x) (hμ z)) (hW z)), one_smul]
  have hF1 : forwardKernel μ W W (measuredOne μ + Kr) = 1 + F := by
    rw [forwardKernel_add, forwardKernel_measuredOne hμ hW]
  have hinj := forwardKernel_injective (R := R) hμ hW hW
  have hleft : measuredMul μ S (measuredOne μ + Kr) = measuredOne μ := by
    refine hinj ?_
    rw [forwardKernel_measuredMul hW, hFS, hF1, forwardKernel_measuredOne hμ hW]
    exact Ring.inverse_mul_cancel _ hu
  have hright : measuredMul μ (measuredOne μ + Kr) S = measuredOne μ := by
    refine hinj ?_
    rw [forwardKernel_measuredMul hW, hFS, hF1, forwardKernel_measuredOne hμ hW]
    exact Ring.mul_inverse_cancel _ hu
  refine ⟨S, hleft, hright, ?_, ?_⟩
  · rw [hFS]
    simpa using hbd
  · -- the paired kernel of `S` inverts `1 + Pk`
    have hP1 : pairedKernel μ Ws Ws (measuredOne μ + Kr) = 1 + Pk := by
      rw [pairedKernel_add, pairedKernel_measuredOne hμ hWs]
    have hl : pairedKernel μ Ws Ws S * (1 + Pk) = 1 := by
      rw [← hP1, ← pairedKernel_measuredMul hWs, hleft, pairedKernel_measuredOne hμ hWs]
    have hr : (1 + Pk) * pairedKernel μ Ws Ws S = 1 := by
      rw [← hP1, ← pairedKernel_measuredMul hWs, hright, pairedKernel_measuredOne hμ hWs]
    have hinv : pairedKernel μ Ws Ws S = Ring.inverse (1 + Pk) := by
      have := Ring.inverse_unit (⟨1 + Pk, pairedKernel μ Ws Ws S, hr, hl⟩ : (Matrix I I R)ˣ)
      exact this.symm
    have hone : weightedColNorm w (1 : Matrix I I R) ≤ 1 := by
      rw [weightedColNorm_eq_weightedRowNorm_transpose, transpose_one]
      exact weightedRowNorm_one_le hdiag'
    obtain ⟨-, -, hbdc⟩ := isUnit_and_weightedColNorm_ringInverse_le (A := 1 + Pk) (S := 1)
      (T := -Pk) hw0 hwm (by rw [mul_one, sub_neg_eq_add]) hone
      (by rw [weightedColNorm_neg]; exact hK.2) hq
    rw [hinv]
    simpa using hbdc

omit [Fintype I] [Fintype J] [Fintype K] [Fintype J'] in
theorem measuredMul_assoc [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] {μJ : J → ℝ}
    {μK : K → ℝ} (S : Matrix I J R) (T : Matrix J K R) (U : Matrix K J' R) :
    measuredMul μK (measuredMul μJ S T) U = measuredMul μJ S (measuredMul μK T U) := by
  simp only [measuredMul, Matrix.mul_assoc]

omit [Fintype J] [Fintype K] [Fintype J'] in
/-- The measured unit is a left unit of the measured product. -/
theorem measuredOne_measuredMul [DecidableEq I] {μ : I → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (T : Matrix I J R) : measuredMul μ (measuredOne μ) T = T := by
  rw [measuredMul, measuredOne, diagonal_mul_diagonal]
  have : (fun x ↦ algebraMap ℝ R (μ x)⁻¹ * algebraMap ℝ R (μ x)) = fun _ ↦ 1 := by
    funext x
    rw [← map_mul, inv_mul_cancel₀ (hμ x), map_one]
  rw [this, diagonal_one, Matrix.one_mul]

omit [Fintype K] [Fintype J'] in
/-- **Solving the linearised equation in the two-sided norm** (the step of RS6 (4.8)): if
`(𝟙 + K) ⋆ X = Y` with `K` two-sided bounded by `q < 1` (equal normalizers on both sides), then
`X` is two-sided bounded by `(1 - q)⁻¹` times the bound of `Y`. -/
theorem IsKernelBounded.of_measuredMul_one_add_eq [DecidableEq I] [NormOneClass R]
    [CompleteSpace R] [IsStablyFiniteRing R] {ρ : ℝ} (hρ : 0 ≤ ρ) {p : I → P} {pJ : J → P}
    {μ W Ws : I → ℝ} {μJ : J → ℝ} {WJ WJs : J → ℝ} (hμ : ∀ x, μ x ≠ 0) (hW : ∀ x, W x ≠ 0)
    (hWs : ∀ x, Ws x ≠ 0) {Kr : Matrix I I R} {q c : ℝ≥0}
    (hK : IsKernelBounded ρ p p μ μ W Ws W Ws Kr q) (hq : q < 1) {X Y : Matrix I J R}
    (hY : IsKernelBounded ρ p pJ μ μJ W Ws WJ WJs Y c)
    (hXY : measuredMul μ (measuredOne μ + Kr) X = Y) :
    IsKernelBounded ρ p pJ μ μJ W Ws WJ WJs X (1 / (1 - q) * c) := by
  obtain ⟨S, hS, -, hSb⟩ := hK.exists_measuredInverse hρ hμ hW hWs hq
  have hX : X = measuredMul μ S Y := by
    rw [← hXY, ← measuredMul_assoc, hS, measuredOne_measuredMul hμ]
  rw [hX]
  exact hSb.mul hρ hW hWs hY

/-! ### Contraction of an unmarked input -/

/-- **The contraction of the second input** of a vertex `T₃ : I → J × J'` against a field `f` on
`J'`: `(x, z) ↦ ∑_{z'} μ'(z') T₃(x, (z, z')) f(z')`. -/
noncomputable def contractKernel (μ' : J' → ℝ) (T₃ : Matrix I (J × J') R) (f : J' → R) :
    Matrix I J R :=
  of fun x z ↦ ∑ z', μ' z' • (T₃ x (z, z') * f z')

omit [Fintype I] [Fintype K] in
/-- **Contraction of an unmarked input** (the elimination step of RS6 Lemma 3): if the field obeys
the scaled supremum bound `W'(z') ‖f(z')‖ ≤ F` and the vertex has forward row norm at most `c` on
the product index (measure `μ μ'`, normalizer `W_J W'`), with the decay towards the marked input
only, then the contracted kernel has forward row norm at most `F c`. -/
theorem weightedRowNorm_forwardKernel_contractKernel_le [Fintype I] {ρ : ℝ} {pI : I → P}
    {pJ : J → P} {μ : J → ℝ} {μ' : J' → ℝ} (hμ' : ∀ z', 0 ≤ μ' z')
    {WI : I → ℝ} {WJ : J → ℝ} {W' : J' → ℝ} (hW' : ∀ z', 0 < W' z')
    (T₃ : Matrix I (J × J') R) (f : J' → R) {F c : ℝ≥0}
    (hf : ∀ z', W' z' * ‖f z'‖ ≤ F)
    (hT : weightedRowNorm (expWeight ρ fun x zz ↦ dist (pI x) (pJ zz.1))
      (forwardKernel (fun zz : J × J' ↦ μ zz.1 * μ' zz.2) WI (fun zz ↦ WJ zz.1 * W' zz.2) T₃) ≤
        c) :
    weightedRowNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z))
      (forwardKernel μ WI WJ (contractKernel μ' T₃ f)) ≤ F * c := by
  refine weightedRowNorm_le_iff.2 fun x ↦ ?_
  have hrow := (weightedRowNorm_le_iff.1 hT) x
  rw [← NNReal.coe_le_coe] at hrow ⊢
  push_cast at hrow ⊢
  have hpt (z : J) (z' : J') : |WI x * μ z / WJ z| * ‖μ' z' • (T₃ x (z, z') * f z')‖ ≤
      F * (|WI x * (μ z * μ' z') / (WJ z * W' z')| * ‖T₃ x (z, z')‖) := by
    have hW0 := hW' z'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ' z')]
    have h1 : ‖T₃ x (z, z') * f z'‖ ≤ ‖T₃ x (z, z')‖ * ‖f z'‖ := norm_mul_le _ _
    have h2 : ‖f z'‖ ≤ F / W' z' := by rw [le_div_iff₀ hW0]; linarith [hf z']
    have e : |WI x * (μ z * μ' z') / (WJ z * W' z')| = |WI x * μ z / WJ z| * μ' z' / W' z' := by
      rw [show WI x * (μ z * μ' z') / (WJ z * W' z') = WI x * μ z / WJ z * μ' z' / W' z' by
        field_simp, abs_div, abs_mul, abs_of_nonneg (hμ' z'), abs_of_pos hW0]
    rw [e]
    have hF0 : (0 : ℝ) ≤ F := F.2
    calc |WI x * μ z / WJ z| * (μ' z' * ‖T₃ x (z, z') * f z'‖)
        ≤ |WI x * μ z / WJ z| * (μ' z' * (‖T₃ x (z, z')‖ * (F / W' z'))) := by
          gcongr
          · exact hμ' z'
          · exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = F * (|WI x * μ z / WJ z| * μ' z' / W' z' * ‖T₃ x (z, z')‖) := by
          field_simp
  calc ∑ z, exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μ WI WJ (contractKernel μ' T₃ f) x z‖
      ≤ ∑ z, exp (ρ * dist (pI x) (pJ z)) * ∑ z', F * (|WI x * (μ z * μ' z') / (WJ z * W' z')| *
          ‖T₃ x (z, z')‖) := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        simp only [forwardKernel, contractKernel, of_apply, norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z' _ ↦ hpt z z'
    _ = F * ∑ zz : J × J', exp (ρ * dist (pI x) (pJ zz.1)) *
          ‖forwardKernel (fun zz : J × J' ↦ μ zz.1 * μ' zz.2) WI (fun zz ↦ WJ zz.1 * W' zz.2) T₃
            x zz‖ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z' _ ↦ ?_
        simp only [forwardKernel, of_apply, norm_smul, Real.norm_eq_abs]
        ring
    _ ≤ F * c := mul_le_mul_of_nonneg_left hrow F.2

end Matrix
