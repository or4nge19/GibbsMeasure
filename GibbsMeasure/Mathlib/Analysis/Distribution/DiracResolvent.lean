/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierSandwich
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Yukawa

/-!
# The Dirac resolvent and its quartic response

Let `γ₀, …, γ_{d-1}` be a **Clifford family** on a complex Hilbert space `F`: self-adjoint, with
`γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν}` (`ContinuousLinearMap.IsCliffordFamily`). Then
`(γ·ξ)² = ‖ξ‖²` for `γ·ξ = ∑ ξ_μ γ_μ` (`IsCliffordFamily.cliffordDot_mul_self`), and for `M ≠ 0`
the operator `M + 2πi γ·ξ` has the inverse
`diracSymbol γ M ξ = (M - 2πi γ·ξ) / (M² + 4π² ‖ξ‖²)` (`IsCliffordFamily.mul_diracSymbol`), with
`‖diracSymbol γ M ξ‖² ≤ (M² + 4π² ‖ξ‖²)⁻¹` (`IsCliffordFamily.norm_diracSymbol_sq_le`). In
Mathlib's normalization of the Fourier transform, `𝓕 (∂_μ f) ξ = 2πi ξ_μ 𝓕 f ξ`, so this is the
symbol of `(M + γ·∂)⁻¹`; the Fourier multiplier `MeasureTheory.Lp.diracResolvent` on
`L²(ℝᵈ; F)` is defined by it (no differential operator is formalized here).

In three dimensions, for a Schwartz operator field `A` (for instance `A = iγ·a`), with
`S = diracResolvent` and `M > 0`:

* `∫ ‖diracSymbol γ M‖⁴ ≤ (8πM)⁻¹`
  (`MeasureTheory.Lp.lintegral_enorm_diracSymbolBCF_pow_four_le`, from
  `integral_inv_sq_add_four_pi_sq_mul_norm_sq_sq`);
* **`S A S` is Hilbert–Schmidt** with `‖S A S‖₂² ≤ dim F ‖𝓕 A‖₂² / (8πM)`
  (`MeasureTheory.Lp.eSchattenNorm_two_sq_diracResolvent_mul_mulL_mul_le`,
  `MeasureTheory.Lp.isSchatten_two_diracResolvent_mul_mulL_mul`), from
  `MeasureTheory.Lp.two_mul_eSchattenNorm_two_sq_fourierMultiplier_mul_mulL_mul_le`;
* **`(S A)⁴ = (S A S A)²` is trace class**
  (`MeasureTheory.Lp.isSchatten_one_diracResolvent_mul_mulL_pow_four`)
  and `|tr (S A)⁴| ≤ (‖S A S‖₂ ‖A‖_∞)²` in every Hilbert basis
  (`MeasureTheory.Lp.enorm_tsum_inner_diracResolvent_mul_mulL_pow_four_le`);
* **the quartic trace is real** when a chirality `U` (`U² = 1`) anticommutes with the `γ_μ` and
  with the values of `A`, and the values of `A` are skew-adjoint
  (`MeasureTheory.Lp.conj_tsum_inner_diracResolvent_mul_mulL_pow_four`): `S† = U S U`
  (`MeasureTheory.Lp.adjoint_diracResolvent`), `A† = U A U`
  (`MeasureTheory.Lp.adjoint_mulL_eq_mul_mul`), and the abstract
  `ContinuousLinearMap.conj_tsum_inner_mul_pow_four_of_adjoint_eq` (cyclicity of the trace on
  `S₁ × bounded`).

These are the trace-class, reality and `M⁻¹` bound clauses of [PR1] Theorem A
(eq:probe-trace-bound) for `q_{4,M}(a) = -¼ tr (S_M V_a)⁴`; the large-mass coefficient
`1/(240π M⁵)` is not formalized here.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), Theorem A and §2.1.

## Searches

Mathlib `d13f23b7` has Clifford algebras (`CliffordAlgebra`) but no operator Clifford families on
a Hilbert space, no Dirac operator and no resolvent of one; the Fourier multipliers
(`MeasureTheory.Lp.fourierMultiplierStarAlgHom`), the multiplication operators
(`MeasureTheory.Lp.mulL`)
and the Schatten classes are the carrier's.
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform BoundedContinuousFunction Filter
open scoped ENNReal InnerProduct InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **A Clifford family**: self-adjoint operators with `γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν}`. -/
structure IsCliffordFamily (γ : Fin d → F →L[ℂ] F) : Prop where
  adjoint_eq : ∀ μ, (γ μ)† = γ μ
  anticomm : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0

/-- The Clifford contraction `γ · ξ = ∑_μ ξ_μ γ_μ`. -/
noncomputable def cliffordDot (γ : Fin d → F →L[ℂ] F) (ξ : EuclideanSpace ℝ (Fin d)) :
    F →L[ℂ] F :=
  ∑ μ, (ξ μ : ℂ) • γ μ

variable {γ : Fin d → F →L[ℂ] F}

theorem IsCliffordFamily.adjoint_cliffordDot (hγ : IsCliffordFamily γ)
    (ξ : EuclideanSpace ℝ (Fin d)) : (cliffordDot γ ξ)† = cliffordDot γ ξ := by
  simp only [cliffordDot, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [LinearIsometryEquiv.map_smulₛₗ, hγ.adjoint_eq, Complex.conj_ofReal]

/-- `(γ · ξ)² = ‖ξ‖²`. -/
theorem IsCliffordFamily.cliffordDot_mul_self (hγ : IsCliffordFamily γ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    cliffordDot γ ξ * cliffordDot γ ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h2 : ∀ μ ν, (ξ μ : ℂ) • γ μ * ((ξ ν : ℂ) • γ ν) + (ξ ν : ℂ) • γ ν * ((ξ μ : ℂ) • γ μ) =
      if μ = ν then ((2 * ξ μ ^ 2 : ℝ) : ℂ) • 1 else 0 := fun μ ν ↦ by
    rw [smul_mul_smul, smul_mul_smul, mul_comm (ξ ν : ℂ), ← smul_add, hγ.anticomm]
    split_ifs with h
    · subst h
      rw [show (2 : F →L[ℂ] F) = (2 : ℂ) • (1 : F →L[ℂ] F) by rw [two_smul, one_add_one_eq_two],
        smul_smul]
      push_cast
      congr 1
      ring
    · rw [smul_zero]
  set D := cliffordDot γ ξ
  have hsq : (2 : ℂ) • (D * D) = (2 : ℂ) • (((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1) := by
    calc (2 : ℂ) • (D * D)
        = ∑ μ, ∑ ν, ((ξ μ : ℂ) • γ μ * ((ξ ν : ℂ) • γ ν) +
            (ξ ν : ℂ) • γ ν * ((ξ μ : ℂ) • γ μ)) := by
          rw [two_smul]
          simp only [D, cliffordDot, Finset.sum_mul_sum]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          simp only [Finset.sum_add_distrib]
      _ = ∑ μ, ∑ ν, if μ = ν then ((2 * ξ μ ^ 2 : ℝ) : ℂ) • (1 : F →L[ℂ] F) else 0 := by
          simp_rw [h2]
      _ = ∑ μ, ((2 * ξ μ ^ 2 : ℝ) : ℂ) • (1 : F →L[ℂ] F) := by
          simp
      _ = (2 : ℂ) • (((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1) := by
          rw [EuclideanSpace.norm_sq_eq, smul_smul, ← Finset.sum_smul]
          congr 1
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  exact smul_right_injective _ two_ne_zero hsq

open Complex in
/-- The symbol `(M + 2πi γ·ξ)⁻¹ = (M - 2πi γ·ξ) / (M² + 4π² ‖ξ‖²)` of the Dirac resolvent
`(M + γ·∂)⁻¹` in the normalization `𝓕 (∂_μ f) ξ = 2πi ξ_μ 𝓕 f ξ`. -/
noncomputable def diracSymbol (γ : Fin d → F →L[ℂ] F) (M : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    F →L[ℂ] F :=
  (((M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) •
    ((M : ℂ) • 1 - (2 * Real.pi * I : ℂ) • cliffordDot γ ξ)

open Complex in
theorem IsCliffordFamily.add_mul_sub (hγ : IsCliffordFamily γ) (M : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ((M : ℂ) • 1 + (2 * Real.pi * I : ℂ) • cliffordDot γ ξ) *
        ((M : ℂ) • 1 - (2 * Real.pi * I : ℂ) • cliffordDot γ ξ) =
      ((M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h := hγ.cliffordDot_mul_self ξ
  have hI : (2 * Real.pi * I : ℂ) * (2 * Real.pi * I) = -((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2) * I_sq
  calc ((M : ℂ) • 1 + (2 * Real.pi * I : ℂ) • cliffordDot γ ξ) *
        ((M : ℂ) • 1 - (2 * Real.pi * I : ℂ) • cliffordDot γ ξ)
      = ((M : ℂ) * M) • 1 - ((2 * Real.pi * I : ℂ) * (2 * Real.pi * I)) •
          (cliffordDot γ ξ * cliffordDot γ ξ) := by
        simp only [add_mul, mul_sub, smul_mul_smul, mul_one, one_mul]
        rw [mul_comm (2 * Real.pi * I : ℂ) (M : ℂ)]
        abel
    _ = _ := by
        rw [h, hI, smul_smul, ← sub_smul]
        congr 1
        push_cast
        ring

theorem diracSymbol_denom_pos {M : ℝ} (hM : M ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
  positivity

open Complex in
/-- `(M + 2πi γ·ξ) · diracSymbol γ M ξ = 1`. -/
theorem IsCliffordFamily.mul_diracSymbol (hγ : IsCliffordFamily γ) {M : ℝ} (hM : M ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ((M : ℂ) • 1 + (2 * Real.pi * I : ℂ) • cliffordDot γ ξ) * diracSymbol γ M ξ = 1 := by
  rw [diracSymbol, mul_smul_comm, hγ.add_mul_sub, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (diracSymbol_denom_pos hM ξ).ne', Complex.ofReal_one, one_smul]

open Complex in
/-- `(M - 2πi γ·ξ)† = M + 2πi γ·ξ`, so `diracSymbol γ M ξ† = (M + 2πi γ·ξ) / (M² + 4π² ‖ξ‖²)`. -/
theorem IsCliffordFamily.adjoint_diracSymbol (hγ : IsCliffordFamily γ) (M : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (diracSymbol γ M ξ)† = (((M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) •
      ((M : ℂ) • 1 + (2 * Real.pi * I : ℂ) • cliffordDot γ ξ) := by
  rw [diracSymbol, LinearIsometryEquiv.map_smulₛₗ, map_sub, LinearIsometryEquiv.map_smulₛₗ,
    LinearIsometryEquiv.map_smulₛₗ, hγ.adjoint_cliffordDot]
  simp only [Complex.conj_ofReal, map_mul, Complex.conj_I, map_ofNat]
  rw [show (adjoint (1 : F →L[ℂ] F)) = 1 from adjoint_id]
  congr 1
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- `(diracSymbol γ M ξ)† (diracSymbol γ M ξ) = (M² + 4π² ‖ξ‖²)⁻¹`. -/
theorem IsCliffordFamily.adjoint_diracSymbol_mul_self (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    (diracSymbol γ M ξ)† * diracSymbol γ M ξ =
      (((M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) • 1 := by
  rw [hγ.adjoint_diracSymbol, diracSymbol, smul_mul_smul, hγ.add_mul_sub, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc,
    inv_mul_cancel₀ (diracSymbol_denom_pos hM ξ).ne', mul_one]

open Complex in
/-- **A chirality operator conjugates the symbol to its adjoint**: if `U` anticommutes with every
`γ_μ` and `U² = 1`, then `U (diracSymbol γ M ξ) U = (diracSymbol γ M ξ)†`. -/
theorem IsCliffordFamily.mul_diracSymbol_mul_eq_adjoint (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (M : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    U * diracSymbol γ M ξ * U = (diracSymbol γ M ξ)† := by
  have hD : U * cliffordDot γ ξ * U = -cliffordDot γ ξ := by
    simp only [cliffordDot, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, hUγ, neg_mul, mul_assoc, hU2, mul_one, smul_neg]
  rw [hγ.adjoint_diracSymbol, diracSymbol, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, hU2, mul_smul_comm, smul_mul_assoc, hD, smul_neg,
    sub_neg_eq_add]

/-- `‖diracSymbol γ M ξ‖² ≤ (M² + 4π² ‖ξ‖²)⁻¹`. -/
theorem IsCliffordFamily.norm_diracSymbol_sq_le (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖diracSymbol γ M ξ‖ ^ 2 ≤ (M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ := by
  rw [sq, ← norm_adjoint_comp_self, ← mul_def, hγ.adjoint_diracSymbol_mul_self hM]
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (diracSymbol_denom_pos hM ξ).le)]
  exact mul_le_of_le_one_right (inv_nonneg.2 (diracSymbol_denom_pos hM ξ).le) norm_id_le

theorem continuous_cliffordDot (γ : Fin d → F →L[ℂ] F) : Continuous (cliffordDot γ) := by
  unfold cliffordDot
  fun_prop

theorem continuous_diracSymbol (γ : Fin d → F →L[ℂ] F) {M : ℝ} (hM : M ≠ 0) :
    Continuous (diracSymbol γ M) := by
  unfold diracSymbol
  have := continuous_cliffordDot γ
  have hinv : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun ξ ↦ (diracSymbol_denom_pos hM ξ).ne'
  fun_prop

theorem IsCliffordFamily.norm_diracSymbol_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖diracSymbol γ M ξ‖ ≤ M⁻¹ := by
  have h := hγ.norm_diracSymbol_sq_le hM.ne' ξ
  have hle : (M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ ≤ M⁻¹ ^ 2 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos])
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_nonneg.2 hM.le) two_ne_zero).1 (h.trans hle)

/-- The Dirac symbol as a bounded continuous operator field, of norm at most `M⁻¹`. -/
noncomputable def diracSymbolBCF (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) :
    EuclideanSpace ℝ (Fin d) →ᵇ (F →L[ℂ] F) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (diracSymbol γ M)
    (continuous_diracSymbol γ hM.ne') M⁻¹ (hγ.norm_diracSymbol_le hM)

@[simp]
theorem diracSymbolBCF_apply (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (ξ : EuclideanSpace ℝ (Fin d)) : diracSymbolBCF hγ hM ξ = diracSymbol γ M ξ :=
  rfl

section RealTrace

open ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A real quartic trace**: if `U² = 1`, `S† = U S U`, `A† = U A U` and `S A S` is
Hilbert–Schmidt, then `tr (S A)⁴` is real, in every Hilbert basis. -/
theorem conj_tsum_inner_mul_pow_four_of_adjoint_eq {S A U : H →L[ℂ] H} (hUU : U * U = 1)
    (hS : S† = U * S * U) (hA : A† = U * A * U) (hG : (S * A * S).IsSchatten 2) {ι : Type*}
    (b : HilbertBasis ι ℂ H) :
    conj (∑' i, ⟪b i, ((S * A) ^ 4) (b i)⟫_ℂ) = ∑' i, ⟪b i, ((S * A) ^ 4) (b i)⟫_ℂ := by
  have hY : (S * A * S * A * (S * A * S)).IsSchatten 1 := by
    rw [mul_def]
    exact (hG.comp_right two_pos A).comp Real.HolderConjugate.two_two hG
  have hX : ((S * A) ^ 4)† = U * (A * S) ^ 4 * U := by
    have h1 : ((S * A) ^ 4)† = (A† * S†) ^ 4 := by
      rw [← star_eq_adjoint, star_pow, star_mul, star_eq_adjoint, star_eq_adjoint]
    rw [h1, hS, hA]
    have h2 : U * A * U * (U * S * U) = U * (A * S) * U := by
      calc U * A * U * (U * S * U) = U * A * (U * U) * S * U := by simp only [mul_assoc]
        _ = U * (A * S) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
    rw [h2]
    have h3 : ∀ n : ℕ, (U * (A * S) * U) ^ (n + 1) = U * (A * S) ^ (n + 1) * U := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        calc U * (A * S) ^ (n + 1) * U * (U * (A * S) * U)
            = U * (A * S) ^ (n + 1) * (U * U) * (A * S) * U := by simp only [mul_assoc]
          _ = U * (A * S) ^ (n + 1 + 1) * U := by
            rw [hUU, mul_one, pow_succ (A * S) (n + 1)]
            simp only [mul_assoc]
    exact h3 3
  have hconj : conj (∑' i, ⟪b i, ((S * A) ^ 4) (b i)⟫_ℂ) =
      ∑' i, ⟪b i, (((S * A) ^ 4)†) (b i)⟫_ℂ := by
    rw [Complex.conj_tsum]
    refine tsum_congr fun i ↦ ?_
    rw [adjoint_inner_right, inner_conj_symm]
  have e1 : (A * S) ^ 4 = A ∘L (S * A * S * A * (S * A * S) : H →L[ℂ] H) := by
    rw [← mul_def]
    noncomm_ring
  have hZ : ((A * S) ^ 4).IsSchatten 1 := by
    rw [e1]
    exact hY.comp_left one_pos A
  have h1 : ∑' i, ⟪b i, (U * (A * S) ^ 4 * U) (b i)⟫_ℂ =
      ∑' i, ⟪b i, ((A * S) ^ 4) (b i)⟫_ℂ := by
    have hc := tsum_inner_comp_apply_comm_of_isSchatten_one (hZ.comp_right one_pos U) U b b
    have e3 : U * (A * S) ^ 4 * U = U ∘L (((A * S) ^ 4 : H →L[ℂ] H) ∘L U) := by
      rw [← mul_def, ← mul_def, mul_assoc]
    have e4 : (((A * S) ^ 4 : H →L[ℂ] H) ∘L U) ∘L U = (A * S) ^ 4 := by
      rw [← mul_def, ← mul_def, mul_assoc, hUU, mul_one]
    rw [e3, hc, e4]
  have h2 : ∑' i, ⟪b i, ((A * S) ^ 4) (b i)⟫_ℂ = ∑' i, ⟪b i, ((S * A) ^ 4) (b i)⟫_ℂ := by
    have hc := tsum_inner_comp_apply_comm_of_isSchatten_one hY A b b
    have e2 : (S * A) ^ 4 = (S * A * S * A * (S * A * S) : H →L[ℂ] H) ∘L A := by
      rw [← mul_def]
      noncomm_ring
    rw [e1, e2]
    exact hc
  rw [hconj, hX, h1, h2]

end RealTrace

end ContinuousLinearMap

namespace MeasureTheory.Lp

open ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

/-- **The Dirac resolvent** `(M + γ·∂)⁻¹` on `L²(ℝᵈ; F)`: the Fourier multiplier of
`diracSymbol γ M`. -/
noncomputable def diracResolvent (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) :
    Lp (α := EuclideanSpace ℝ (Fin d)) F 2 →L[ℂ] Lp (α := EuclideanSpace ℝ (Fin d)) F 2 :=
  fourierMultiplierStarAlgHom F (diracSymbolBCF hγ hM)

section ThreeDimensional

variable [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

omit [FiniteDimensional ℂ F] in
/-- `∫ ‖diracSymbol γ M‖⁴ ≤ (8πM)⁻¹` in three dimensions. -/
theorem lintegral_enorm_diracSymbolBCF_pow_four_le (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) :
    ∫⁻ ξ, ‖diracSymbolBCF hγ hM ξ‖ₑ ^ 4 ≤ ENNReal.ofReal ((8 * Real.pi * M)⁻¹) := by
  rw [← lintegral_ofReal_inv_sq_add_four_pi_sq_mul_norm_sq_sq (V := EuclideanSpace ℝ (Fin 3))
    (by simp) hM]
  refine lintegral_mono fun ξ ↦ ?_
  rw [diracSymbolBCF_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hγ.norm_diracSymbol_sq_le hM.ne' ξ
  calc ‖diracSymbol γ M ξ‖ ^ 4 = (‖diracSymbol γ M ξ‖ ^ 2) ^ 2 := by ring
    _ ≤ ((M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹) ^ 2 := by gcongr
    _ = _ := by rw [inv_pow]

/-- **The Hilbert–Schmidt norm of `S_M A S_M`** for the Dirac resolvent `S_M = (M + γ·∂)⁻¹` on
`L²(ℝ³; F)` and a Schwartz operator field `A`: `‖S_M A S_M‖₂² ≤ dim F ‖𝓕 A‖₂² / (8πM)`. -/
theorem eSchattenNorm_two_sq_diracResolvent_mul_mulL_mul_le (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F)) :
    (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
        diracResolvent hγ hM).eSchattenNorm 2 ^ (2 : ℝ) ≤
      Module.finrank ℂ F * (∫⁻ x, ‖𝓕 (A : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) x‖ₑ ^ 2) *
        ENNReal.ofReal ((8 * Real.pi * M)⁻¹) := by
  have h := two_mul_eSchattenNorm_two_sq_fourierMultiplier_mul_mulL_mul_le
    (diracSymbolBCF hγ hM) (diracSymbolBCF hγ hM) A
  have hI := lintegral_enorm_diracSymbolBCF_pow_four_le hγ hM
  set c := ENNReal.ofReal ((8 * Real.pi * M)⁻¹)
  have h2 : 2 * (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
        diracResolvent hγ hM).eSchattenNorm 2 ^ (2 : ℝ) ≤
      2 * (Module.finrank ℂ F *
        (∫⁻ x, ‖𝓕 (A : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) x‖ₑ ^ 2) * c) := by
    refine h.trans ?_
    calc (Module.finrank ℂ F : ℝ≥0∞) *
          ((∫⁻ x, ‖𝓕 (A : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) x‖ₑ ^ 2) *
            ((∫⁻ x, ‖diracSymbolBCF hγ hM x‖ₑ ^ 4) + ∫⁻ x, ‖diracSymbolBCF hγ hM x‖ₑ ^ 4))
        ≤ Module.finrank ℂ F *
          ((∫⁻ x, ‖𝓕 (A : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) x‖ₑ ^ 2) * (c + c)) := by
          gcongr
      _ = _ := by rw [← two_mul]; ring
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- `S_M A S_M` is Hilbert–Schmidt. -/
theorem isSchatten_two_diracResolvent_mul_mulL_mul (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F)) :
    (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
      diracResolvent hγ hM).IsSchatten 2 := by
  have h := eSchattenNorm_two_sq_diracResolvent_mul_mulL_mul_le hγ hM A
  have hfin : (Module.finrank ℂ F : ℝ≥0∞) *
      (∫⁻ x, ‖𝓕 (A : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) x‖ₑ ^ 2) *
        ENNReal.ofReal ((8 * Real.pi * M)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (lintegral_enorm_fourier_sq_ne_top A)) ENNReal.ofReal_ne_top
  exact fun ht ↦ hfin (top_le_iff.1 (((ENNReal.rpow_eq_top_iff_of_pos two_pos).2 ht) ▸ h))

omit [FiniteDimensional ℂ F] in
/-- `(S_M A)⁴ = (S_M A S_M A)²`. -/
theorem diracResolvent_mul_mulL_pow_four (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F)) :
    (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) ^ 4 =
      (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
          diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) *
        (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
          diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) := by
  noncomm_ring

/-- **`(S_M A)⁴` is trace class** on `L²(ℝ³; F)`. -/
theorem isSchatten_one_diracResolvent_mul_mulL_pow_four (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F)) :
    ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) ^ 4).IsSchatten 1 := by
  have hG := (isSchatten_two_diracResolvent_mul_mulL_mul hγ hM A).comp_right two_pos
    (mulL 2 volume A.toBoundedContinuousFunction)
  rw [diracResolvent_mul_mulL_pow_four, mul_def]
  exact hG.comp Real.HolderConjugate.two_two hG

omit [FiniteDimensional ℂ F] in
/-- **The quartic trace bound**: `|tr (S_M A)⁴| ≤ ‖S_M A S_M‖₂² ‖A‖²`, in every Hilbert basis. -/
theorem enorm_tsum_inner_diracResolvent_mul_mulL_pow_four_le (hγ : IsCliffordFamily γ)
    {M : ℝ} (hM : 0 < M) (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F)) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp (α := EuclideanSpace ℝ (Fin 3)) F 2)) :
    ‖∑' i, ⟪b i, ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) ^ 4)
        (b i)⟫_ℂ‖ₑ ≤
      ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
        diracResolvent hγ hM).eSchattenNorm 2 *
          ENNReal.ofReal ‖A.toBoundedContinuousFunction‖) ^ 2 := by
  set G := diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
    diracResolvent hγ hM
  set A' := mulL 2 volume A.toBoundedContinuousFunction
  have hGA : (G ∘L A').eSchattenNorm 2 ≤ G.eSchattenNorm 2 *
      ENNReal.ofReal ‖A.toBoundedContinuousFunction‖ :=
    (eSchattenNorm_comp_le_mul_norm two_pos G A').trans (by
      gcongr
      exact norm_mulL_le _)
  rw [diracResolvent_mul_mulL_pow_four, mul_def, sq]
  refine (enorm_tsum_inner_comp_apply_le b Real.HolderConjugate.two_two (G * A') (G * A')).trans ?_
  exact mul_le_mul' hGA hGA

omit [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem mulL_const_mul_self {U : F →L[ℂ] F} (hU2 : U * U = 1) :
    mulL 2 volume (const (EuclideanSpace ℝ (Fin 3)) U) *
      mulL 2 volume (const (EuclideanSpace ℝ (Fin 3)) U) = 1 := by
  rw [mul_def, ← mulL_mul, one_def, ← mulL_one]
  congr 1
  ext x : 1
  simp [hU2]

omit [FiniteDimensional ℂ F] in
/-- **The adjoint of the Dirac resolvent** is its conjugate by a chirality `U`. -/
theorem adjoint_diracResolvent (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {U : F →L[ℂ] F}
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) :
    (diracResolvent hγ hM)† = mulL 2 volume (const (EuclideanSpace ℝ (Fin 3)) U) *
      diracResolvent hγ hM * mulL 2 volume (const (EuclideanSpace ℝ (Fin 3)) U) := by
  have hU' : mulL 2 volume (const (EuclideanSpace ℝ (Fin 3)) U) =
      fourierMultiplierStarAlgHom F (const (EuclideanSpace ℝ (Fin 3)) U) :=
    (fourierMultiplier_const U).symm
  have hs : star (diracSymbolBCF hγ hM) = const (EuclideanSpace ℝ (Fin 3)) U *
      diracSymbolBCF hγ hM * const (EuclideanSpace ℝ (Fin 3)) U := by
    ext ξ : 1
    rw [star_apply, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply,
      const_apply, diracSymbolBCF_apply, star_eq_adjoint,
      hγ.mul_diracSymbol_mul_eq_adjoint hU2 hUγ M ξ]
  have h1 : (diracResolvent hγ hM)† = star (diracResolvent hγ hM) :=
    (star_eq_adjoint (diracResolvent hγ hM)).symm
  have h2 : star (diracResolvent hγ hM) =
    fourierMultiplierStarAlgHom F (star (diracSymbolBCF hγ hM)) :=
    (map_star (fourierMultiplierStarAlgHom F) (diracSymbolBCF hγ hM)).symm
  rw [h1, h2, hs, map_mul (fourierMultiplierStarAlgHom F), map_mul (fourierMultiplierStarAlgHom F),
    hU']
  rfl

omit [FiniteDimensional ℂ F] in
/-- The adjoint of a skew-adjoint multiplication is its conjugate by `U` when `U` anticommutes
with it. -/
theorem adjoint_mulL_eq_mul_mul (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F)) {U : F →L[ℂ] F}
    (hU2 : U * U = 1) (hA : ∀ x, (A x)† = -A x) (hUA : ∀ x, U * A x = -(A x * U)) :
    (mulL 2 volume A.toBoundedContinuousFunction)† =
      mulL 2 volume (const (EuclideanSpace ℝ (Fin 3)) U) *
        mulL 2 volume A.toBoundedContinuousFunction *
          mulL 2 volume (const (EuclideanSpace ℝ (Fin 3)) U) := by
  rw [adjoint_mulL, mul_def, mul_def, ← mulL_mul, ← mulL_mul]
  congr 1
  ext x : 1
  rw [star_apply, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply,
    const_apply, toBoundedContinuousFunction_apply, star_eq_adjoint, hA, hUA, neg_mul,
    mul_assoc, hU2, mul_one]

open ComplexConjugate in
/-- **The quartic trace is real**: if a chirality `U` (`U² = 1`) anticommutes with every `γ_μ`
and with the values of `A`, and the values of `A` are skew-adjoint (as for `A = iγ·a` with `a`
real), then `tr (S_M A)⁴` is real, in every Hilbert basis. -/
theorem conj_tsum_inner_diracResolvent_mul_mulL_pow_four (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F)) {U : F →L[ℂ] F}
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hA : ∀ x, (A x)† = -A x)
    (hUA : ∀ x, U * A x = -(A x * U)) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp (α := EuclideanSpace ℝ (Fin 3)) F 2)) :
    conj (∑' i, ⟪b i, ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) ^ 4)
      (b i)⟫_ℂ) =
      ∑' i, ⟪b i, ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) ^ 4)
        (b i)⟫_ℂ :=
  conj_tsum_inner_mul_pow_four_of_adjoint_eq (mulL_const_mul_self hU2)
    (adjoint_diracResolvent hγ hM hU2 hUγ) (adjoint_mulL_eq_mul_mul A hU2 hA hUA)
    (isSchatten_two_diracResolvent_mul_mulL_mul hγ hM A) b

end ThreeDimensional

end MeasureTheory.Lp
