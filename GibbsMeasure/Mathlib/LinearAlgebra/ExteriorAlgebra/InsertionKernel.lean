/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Insertion
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.GrassmannIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Inserting a matrix kernel at a crossing plane

The crossing modes at a plane are the generators `b (inl i)` (lower) and `b (inr i)` (upper) of
a Grassmann algebra, exchanged by the antilinear substitution `f` whose reflection is `Θ`
(`ExteriorAlgebra.Insertion`). Given crossing coefficients `ω i ≥ 0`, gauge phases `φ a i` of the
crossing modes for a gauge parameter `a`, and the gradient `d a` of `a` on a finite set `S` of
links, the crossing sum is `∑ᵢ ωᵢ φᵢ(a) Θ(ζᵢ) ζᵢ` (`crossingSum`; it is `-S^×_c` in [LP1, §7.2]),
and the diagonal matrices `ω^{1/2}`, `u(a)` act on the subsets of modes (`subsetDiag`).

For a matrix kernel `k(A', A)` on the subsets of modes, `A', A ∈ ℝ^S` the potentials on the two
sides, the **inserted kernel** ([LP1, eq:diag-kernel-insertion]; [M] (7.38), Def 6.14) is

  `G[k](A', A, a) = (∏_{b ∈ S} g₁(A'_b - A_b - (d a)_b))⁻¹ ·`
    `Ins[ω^{1/2} k(A', A + d a) u(a) ω^{1/2}] · e^{S^×(a)}`

(`insKernel`), `g₁` the standard Gaussian density.

## Main results

* `insKernel_heat` ([LP1, §7.2], `G₁ = 1`): for the heat kernel `k(A', A) = ∏ g₁(A'_b - A_b)`,
  `G[k] = 1`. The crossing expansion `Ins[ω^{1/2} u(a) ω^{1/2}] = e^{-S^×(a)}` (`ins_subsetDiag`)
  cancels `e^{S^×(a)}` and the Gaussian factors cancel their inverses.
* `reflection_insKernel` ([LP1, eq:diag-insertion-reflection]): for a gauge covariant kernel
  `k(A' + d a, A + d a) u(a) = u(a) k(A', A)` ([LP1, eq:diag-kernel-conditions]), with unimodular
  phases `φ(-a) = φ(a)⋆`, the
  reflection of `G[k]` at the reflected potentials `(A, A', -a)` is `G[k*]` at `(A', A, a)`, where
  `k*(A', A) = k(A, A')ᴴ`. For the convolution kernel of a Fourier multiplier, the kernel of the
  adjoint multiplier is `k*` (`MeasureTheory.Lp.fourierInv_star_apply`).

The kernels `k_X` of the elements `X` of the Weyl algebra are given by
[LP1, eq:diag-regularized-kernel] (`Matrix.gaussianKernel`); `Matrix.gaussianKernel_half_one` is the
heat kernel of `X = 1`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.2; [M] the earlier QED₃ manuscript (Def 6.14, (7.38), Prop 11.6).
-/

@[expose] public section

open Finset Module Matrix ProbabilityTheory
open scoped Real

namespace ExteriorAlgebra

variable {𝕜 M I : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M] [LinearOrder I] [Fintype I]
  [Module ℚ (ExteriorAlgebra 𝕜 M)] (b : Basis (I ⊕ₗ I) 𝕜 M) (f : M →ₛₗ[starRingEnd 𝕜] M)

/-- The diagonal matrix `s ↦ ∏_{i ∈ s} d i` on the subsets of modes. -/
noncomputable def subsetDiag (d : I → 𝕜) : Matrix (Finset I) (Finset I) 𝕜 :=
  diagonal fun s ↦ ∏ i ∈ s, d i

theorem subsetDiag_mul_subsetDiag (d d' : I → 𝕜) :
    subsetDiag d * subsetDiag d' = subsetDiag (d * d') := by
  rw [subsetDiag, subsetDiag, subsetDiag, diagonal_mul_diagonal]
  simp [prod_mul_distrib]

omit [Fintype I] in
theorem conjTranspose_subsetDiag (d : I → 𝕜) :
    (subsetDiag d)ᴴ = subsetDiag (star d) := by
  rw [subsetDiag, subsetDiag, diagonal_conjTranspose]
  congr 1
  ext s
  simp [star_prod]

/-- The crossing sum `∑ᵢ cᵢ Θ(ζᵢ) ζᵢ`, with `Θ(ζᵢ)` the lower and `ζᵢ` the upper mode. -/
noncomputable def crossingSum (c : I → 𝕜) : ExteriorAlgebra 𝕜 M :=
  quadratic univ c (fun i ↦ b (toLex (Sum.inl i))) fun i ↦ b (toLex (Sum.inr i))

variable {b f}

omit [Module ℚ (ExteriorAlgebra 𝕜 M)] [LinearOrder I] in
theorem crossingSum_neg (c : I → 𝕜) : crossingSum b (-c) = -crossingSum b c := by
  simp [crossingSum, quadratic, neg_smul, sum_neg_distrib]

/-- **The crossing expansion**: `Ins[diag (∏ c)] = exp (∑ᵢ cᵢ Θ(ζᵢ) ζᵢ)`. -/
theorem ins_subsetDiag (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (c : I → 𝕜) : ins b f (subsetDiag c) = IsNilpotent.exp (crossingSum b c) :=
  ins_diagonal hf c

variable (b f) in
/-- **The inserted kernel** `G[k](A', A, a)` at a crossing plane
([LP1, eq:diag-kernel-insertion]). -/
noncomputable def insKernel {S P : Type*} [Fintype S] [AddCommGroup P] (ω : I → ℝ)
    (φ : P → I → 𝕜) (d : P →+ (S → ℝ)) (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜)
    (A' A : S → ℝ) (a : P) : ExteriorAlgebra 𝕜 M :=
  (((∏ s, gaussianPDFReal 0 1 (A' s - A s - d a s))⁻¹ : ℝ) : 𝕜) •
    (ins b f (subsetDiag (fun i ↦ (√(ω i) : 𝕜)) * k A' (A + d a) * subsetDiag (φ a) *
      subsetDiag (fun i ↦ (√(ω i) : 𝕜))) *
      IsNilpotent.exp (-crossingSum b fun i ↦ (ω i : 𝕜) * φ a i))

theorem gaussianPDFReal_zero_one_pos (x : ℝ) : 0 < gaussianPDFReal 0 1 x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

theorem gaussianPDFReal_zero_one_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal]

variable {S P : Type*} [Fintype S] [AddCommGroup P]

/-- **`G₁ = 1`** ([LP1, §7.2]): the heat kernel `k(A', A) = ∏ g₁(A'_b - A_b)` inserts to `1`. -/
theorem insKernel_heat (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    {ω : I → ℝ} (hω : ∀ i, 0 ≤ ω i) (φ : P → I → 𝕜) (d : P →+ (S → ℝ))
    (A' A : S → ℝ) (a : P) :
    insKernel b f ω φ d
      (fun A' A ↦ ((∏ s, gaussianPDFReal 0 1 (A' s - A s) : ℝ) : 𝕜) • 1) A' A a = 1 := by
  set c : ℝ := ∏ s, gaussianPDFReal 0 1 (A' s - A s - d a s) with hc
  have hc0 : c ≠ 0 := (prod_pos fun s _ ↦ gaussianPDFReal_zero_one_pos _).ne'
  have harg : (∏ s, gaussianPDFReal 0 1 (A' s - (A + d a) s)) = c := by
    simp only [hc, Pi.add_apply, sub_add_eq_sub_sub]
  have hD : subsetDiag (fun i ↦ (√(ω i) : 𝕜)) * subsetDiag (φ a) *
      subsetDiag (fun i ↦ (√(ω i) : 𝕜)) = subsetDiag fun i ↦ (ω i : 𝕜) * φ a i := by
    rw [subsetDiag_mul_subsetDiag, subsetDiag_mul_subsetDiag]
    congr 1
    ext i
    simp only [Pi.mul_apply]
    rw [mul_comm _ (φ a i), mul_assoc, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hω i)]
    ring
  have hnil := isNilpotent_sum_smul_ι_mul_ι univ (fun i ↦ (ω i : 𝕜) * φ a i)
    (fun i ↦ b (toLex (Sum.inl i))) (fun i ↦ b (toLex (Sum.inr i)))
  rw [insKernel, harg, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, hD,
    ins_smul, ins_subsetDiag hf, smul_mul_assoc]
  rw [IsNilpotent.exp_mul_exp_neg_self (a := crossingSum b _) hnil, smul_smul,
    ← RCLike.ofReal_mul, inv_mul_cancel₀ hc0, RCLike.ofReal_one, one_smul]

/-- **`Θ_c G_X = G_{X*}`** ([LP1, eq:diag-insertion-reflection]): for a gauge covariant kernel and
unimodular phases,
the reflection of the inserted kernel at the reflected potentials is the inserted adjoint
kernel. -/
theorem reflection_insKernel (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (hff : ∀ m, f (f m) = m) (ω : I → ℝ) {φ : P → I → 𝕜}
    (hφ : ∀ a i, φ (-a) i = star (φ a i)) (hφ1 : ∀ a i, star (φ a i) * φ a i = 1)
    (d : P →+ (S → ℝ)) {k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜}
    (hk : ∀ A' A a, k (A' + d a) (A + d a) * subsetDiag (φ a) = subsetDiag (φ a) * k A' A)
    (A' A : S → ℝ) (a : P) :
    reflection f (insKernel b f ω φ d k A A' (-a)) =
      insKernel b f ω φ d (fun A' A ↦ (k A A')ᴴ) A' A a := by
  set D := subsetDiag (fun i ↦ (√(ω i) : 𝕜)) with hD
  set U := subsetDiag (φ a) with hU
  have hDH : Dᴴ = D := by
    rw [hD, conjTranspose_subsetDiag]
    congr 1
    ext i
    simp
  have hUneg : subsetDiag (φ (-a)) = Uᴴ := by
    rw [hU, conjTranspose_subsetDiag]
    congr 1
    ext i
    simp [hφ]
  have hUU : Uᴴ * U = 1 := by
    rw [hU, conjTranspose_subsetDiag, subsetDiag_mul_subsetDiag, subsetDiag, ← diagonal_one]
    congr 1
    ext s
    exact prod_eq_one fun i _ ↦ hφ1 a i
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hUU
  -- the gauge covariance at the reflected potentials
  have hcov : (k (A + d a) A')ᴴ * U = U * (k A (A' + d (-a)))ᴴ := by
    have h := hk A (A' + d (-a)) a
    rw [map_neg, neg_add_cancel_right] at h
    have hconj : Uᴴ * (k (A + d a) A')ᴴ = (k A (A' + -d a))ᴴ * Uᴴ := by
      rw [← conjTranspose_mul, h, conjTranspose_mul]
    calc (k (A + d a) A')ᴴ * U = U * (Uᴴ * (k (A + d a) A')ᴴ) * U := by
          rw [← mul_assoc, hUU', one_mul]
      _ = U * ((k A (A' + -d a))ᴴ * Uᴴ) * U := by rw [hconj]
      _ = U * (k A (A' + d (-a)))ᴴ := by
          rw [map_neg, mul_assoc, mul_assoc, hUU, mul_one]
  -- the crossing factor
  have hcross : reflection f (IsNilpotent.exp (-crossingSum b fun i ↦ (ω i : 𝕜) * φ (-a) i)) =
      IsNilpotent.exp (-crossingSum b fun i ↦ (ω i : 𝕜) * φ a i) := by
    rw [← crossingSum_neg, ← ins_subsetDiag hf, reflection_ins hff, conjTranspose_subsetDiag,
      ins_subsetDiag hf, ← crossingSum_neg]
    congr 2
    ext i
    simp [hφ]
  have hcomm : ∀ y, Commute (IsNilpotent.exp (-crossingSum b fun i ↦ (ω i : 𝕜) * φ a i)) y :=
    commute_exp_neg_quadratic (R := 𝕜) univ (fun i ↦ (ω i : 𝕜) * φ a i)
      (fun i ↦ b (toLex (Sum.inl i))) (fun i ↦ b (toLex (Sum.inr i)))
  have hscal : star ((((∏ s, gaussianPDFReal 0 1 (A s - A' s - d (-a) s))⁻¹ : ℝ) : 𝕜)) =
      (((∏ s, gaussianPDFReal 0 1 (A' s - A s - d a s))⁻¹ : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_ofReal]
    congr 2
    refine prod_congr rfl fun s _ ↦ ?_
    rw [← gaussianPDFReal_zero_one_neg, map_neg, Pi.neg_apply]
    congr 1
    ring
  have hT' : (D * k A (A' + d (-a)) * subsetDiag (φ (-a)) * D)ᴴ =
      D * (k (A + d a) A')ᴴ * U * D := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hDH, hUneg,
      conjTranspose_conjTranspose, mul_assoc D, mul_assoc D, ← mul_assoc _ U, hcov]
    simp only [mul_assoc]
  rw [insKernel, insKernel, reflection_smul, reflection_mul, hcross, reflection_ins hff, hscal,
    (hcomm _).eq, hT']

end ExteriorAlgebra
