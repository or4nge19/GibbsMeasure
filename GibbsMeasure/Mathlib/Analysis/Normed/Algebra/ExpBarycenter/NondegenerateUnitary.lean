/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.NondegenerateMatrix
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpDerivTrace
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExpIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Barycenters with skew-Hermitian logarithms of norm `< π / 2` are nondegenerate

T. Bałaban, CMP 109 (1987), §0 and (0.10): the mean is an analytic operation. The barycenter
map `Θ (X, V) = ((j ↦ exp (X j) * V), ∑ j, X j)` (`NormedSpace.expBarycenterMap`) has, at
`(X, V)`, the derivative `(ξ, η) ↦ ((j ↦ exp (X j) η + D exp (X j) [ξ j] V), ∑ j, ξ j)`
(`NormedSpace.fderiv_expBarycenterMap_apply`). For complex matrices with the `L²` operator norm:

* `Matrix.re_trace_star_mul_exp_neg_mul_fderiv_exp_pos`: if `X⋆ = -X` and `‖X‖ < π / 2`, then
  `Re tr (ξ⋆ e^{-X} D exp (X) [ξ]) > 0` for `ξ ≠ 0`. Diagonalising `i X = W diag θ W⋆`,
  `e^{-X} D exp (X) [ξ] = ∫₀¹ e^{-u X} ξ e^{u X} du` (`NormedSpace.exp_neg_mul_expDeriv`) and the
  trace is `∑_{a,b} |ζ_{ba}|² e^{i δ / 2} sinc (δ / 2)`, `ζ = W⋆ ξ W`, `δ = θ_b - θ_a`, `|δ| < π`;
* `Matrix.isInvertible_fderiv_expBarycenterMap_of_star_eq_neg` (every `n`): if every `X j` is
  skew-Hermitian of norm `< π / 2` and `V` is invertible, the derivative of `Θ` at `(X, V)` is
  invertible. A kernel vector has `e^{-X j} D exp (X j) [ξ j] = -η V⁻¹` for all `j` and
  `∑ ξ j = 0`, so the sum over `j` of the nonnegative quantities above vanishes;
* `Matrix.eq_of_exp_eq_of_trace_eq_zero_fin_two`: `exp` is injective on the traceless `2 × 2`
  matrices of norm `< π` (Cayley–Hamilton `X X = -det X • 1`,
  `exp X = cosh μ • 1 + S(μ²) • X`); `Matrix.star_eq_neg_of_exp_mem_unitary_fin_two`: such a
  logarithm of a unitary matrix is skew-Hermitian;
* `Matrix.isNondegenerateLieExpBarycenter_sl_fin_two_of_norm_lt_pi_div_two` (`SU(2)`): a unitary
  family with a barycenter `V` in `sl(2, ℂ)` within `r ≤ π`, unique within `r`, whose logarithms
  have norm `< π / 2`, is nondegenerate (`NormedSpace.IsNondegenerateLieExpBarycenter`);
  `Matrix.exists_isNondegenerateLieExpBarycenter_sl_fin_two_of_le_pi_div_two`: at every radius
  `r ≤ π / 2` a unique barycenter in `sl(2, ℂ)` of a unitary family is nondegenerate.

NOT proved: nondegeneracy when some logarithm has norm in `[π / 2, π)`; there the coefficient
`cos (δ / 2) sinc (δ / 2) = sin δ / δ` can vanish, and for the antipodal pair `diag (i, -i)`,
`diag (-i, i)` (logarithms of norm `π / 2`) the barycenter `1` is not isolated: within every
radius exceeding `π / 2` there is a second one (`Matrix.exists_isLieExpBarycenter_sl_ne_one_fin_two`
at `Matrix.antipodal_hypotheses_fin_two`; Divergences DEF-AVERAGE-BRANCH).
-/

@[expose] public section

open Filter Topology NormedSpace MeasureTheory
open Complex (I)

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.L2Operator

namespace NormedSpace

section Real

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]

/-- **The left conjugation average**: `e^{-X} D exp (X) [V] = ∫₀¹ e^{-u X} V e^{u X} du`. -/
theorem exp_neg_mul_expDeriv (X V : A) :
    exp (-X) * expDeriv X V = ∫ u in (0 : ℝ)..1, exp (-(u • X)) * V * exp (u • X) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hint := (continuous_exp_smul_mul_mul_exp_one_sub_smul X X V).intervalIntegrable
    (μ := volume) 0 1
  rw [expDeriv_apply]
  refine ((ContinuousLinearMap.mul ℝ A (exp (-X))).intervalIntegral_comp_comm hint).symm.trans ?_
  have hf (s : ℝ) : ContinuousLinearMap.mul ℝ A (exp (-X))
      (exp (s • X) * V * exp ((1 - s) • X)) =
        (fun u : ℝ ↦ exp (-(u • X)) * V * exp (u • X)) (1 - s) := by
    have e1 : exp (-X) * exp (s • X) = exp (-((1 - s) • X)) := by
      rw [← exp_add_of_commute ((Commute.refl X).neg_left.smul_right s)]
      congr 1
      module
    simp only [ContinuousLinearMap.mul_apply']
    rw [← mul_assoc, ← mul_assoc, e1]
  simp_rw [hf]
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ exp (-(u • X)) * V * exp (u • X)) 1,
    sub_self, sub_zero]

end Real

section Banach

variable {𝕂 A ι : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Fintype ι]

variable (𝕂) in
/-- **The derivative of the barycenter map at `(X, V)`**:
`(ξ, η) ↦ ((j ↦ exp (X j) η + D exp (X j) [ξ j] V), ∑ j, ξ j)`. -/
theorem fderiv_expBarycenterMap_apply (X : ι → A) (V : A) (v : (ι → A) × A) :
    fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (X, V) v =
      (fun j ↦ exp (X j) * v.2 + fderiv 𝕂 exp (X j) (v.1 j) * V, ∑ j, v.1 j) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  have hL (j : ι) : HasFDerivAt (fun q : (ι → A) × A ↦ q.1 j)
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)) (X, V) :=
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)).hasFDerivAt
  have hj (j : ι) : HasFDerivAt (fun q : (ι → A) × A ↦ exp (q.1 j) * q.2)
      (exp (X j) • ContinuousLinearMap.snd 𝕂 (ι → A) A +
        ((fderiv 𝕂 exp (X j)).comp ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.fst 𝕂 (ι → A) A))).smulRight V) (X, V) := by
    have he : HasFDerivAt exp (fderiv 𝕂 exp (X j)) (X j) :=
      (exp_analytic (𝕂 := 𝕂) (X j)).differentiableAt.hasFDerivAt
    exact (he.comp (X, V) (hL j)).mul' hasFDerivAt_snd
  have hD : HasFDerivAt (expBarycenterMap (ι := ι) (A := A))
      ((ContinuousLinearMap.pi fun j ↦ exp (X j) • ContinuousLinearMap.snd 𝕂 (ι → A) A +
        ((fderiv 𝕂 exp (X j)).comp ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.fst 𝕂 (ι → A) A))).smulRight V).prod
        (∑ j, (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A))) (X, V) := by
    unfold expBarycenterMap
    exact (hasFDerivAt_pi.2 hj).prodMk (HasFDerivAt.fun_sum fun j _ ↦ hL j)
  rw [hD.fderiv]
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · simp [smul_eq_mul]
  · simp

end Banach

end NormedSpace

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- **The exponential of a skew-Hermitian matrix, diagonalised**: with `i X = W diag θ W⋆`,
`exp (t X) = W diag (e^{-i t θ}) W⋆`. -/
theorem exp_smul_eq_of_isHermitian_I_smul {X : Matrix n n ℂ} (hH : (I • X).IsHermitian) (t : ℝ) :
    exp (t • X) = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun k ↦ Complex.exp (-(t * I * hH.eigenvalues k))) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  set W : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hW
  have hspec : I • X = W * diagonal (fun k ↦ ((hH.eigenvalues k : ℝ) : ℂ)) * star W := by
    have hs := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hWW : star W * W = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hWinv : W⁻¹ = star W := Matrix.inv_eq_left_inv hWW
  have hWunit : IsUnit W := (Unitary.toUnits hH.eigenvectorUnitary).isUnit
  have e : t • X = (-(t : ℂ) * I) • (I • X) := by
    rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
    exact (Complex.coe_smul t X).symm
  have hlin : t • X = W * diagonal (fun k ↦ -(t * I * hH.eigenvalues k)) * W⁻¹ := by
    have hs := congrArg (fun Y ↦ (-(t : ℂ) * I) • Y) hspec
    rw [e, hs, hWinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin, Matrix.exp_conj _ _ hWunit, exp_diagonal, hWinv, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

/-- **The trace of a conjugated diagonal pair**: for a unitary `W` and `ζ = W⋆ ξ W`,
`tr (ξ⋆ (W D W⋆) ξ (W E W⋆)) = ∑_{a,b} |ζ_{ba}|² d_b e_a`. -/
theorem trace_star_mul_conj_diagonal_mul_mul_conj_diagonal (W : unitary (Matrix n n ℂ))
    (ξ : Matrix n n ℂ) (d e : n → ℂ) :
    trace (star ξ * ((W : Matrix n n ℂ) * diagonal d * star (W : Matrix n n ℂ) * ξ *
      ((W : Matrix n n ℂ) * diagonal e * star (W : Matrix n n ℂ)))) =
        ∑ a, ∑ b, ((‖(star (W : Matrix n n ℂ) * ξ * W) b a‖ ^ 2 : ℝ) : ℂ) * (d b * e a) := by
  set ζ := star (W : Matrix n n ℂ) * ξ * W with hζ
  have hWW : star (W : Matrix n n ℂ) * W = 1 := Unitary.star_mul_self_of_mem W.2
  have hWW' : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 := Unitary.mul_star_self_of_mem W.2
  have hξ : ξ = W * ζ * star (W : Matrix n n ℂ) := by
    rw [hζ, ← mul_assoc, ← mul_assoc, hWW', one_mul, mul_assoc, hWW', mul_one]
  have hc (M : Matrix n n ℂ) : star (W : Matrix n n ℂ) * (W * M) = M := by
    rw [← mul_assoc, hWW, one_mul]
  have hprod : star ξ * ((W : Matrix n n ℂ) * diagonal d * star (W : Matrix n n ℂ) * ξ *
      ((W : Matrix n n ℂ) * diagonal e * star (W : Matrix n n ℂ))) =
        W * (star ζ * (diagonal d * (ζ * (diagonal e * star (W : Matrix n n ℂ))))) := by
    rw [hξ, star_mul, star_mul, star_star]
    simp only [mul_assoc, hc]
  have hW' : star ζ * (diagonal d * (ζ * (diagonal e * star (W : Matrix n n ℂ)))) * W =
      star ζ * (diagonal d * (ζ * diagonal e)) := by
    simp only [mul_assoc, hWW, mul_one]
  rw [hprod, trace_mul_comm, hW']
  simp only [trace, diag_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [diagonal_mul, mul_diagonal, star_apply]
  have h : star (ζ b a) * (d b * (ζ b a * e a)) = (star (ζ b a) * ζ b a) * (d b * e a) := by ring
  rw [h, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- **`0 < sinc x` for `|x| < π`.** -/
theorem _root_.Real.sinc_pos_of_abs_lt {x : ℝ} (hx : |x| < Real.pi) : 0 < Real.sinc x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sinc_of_ne_zero h.ne]
    exact div_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h (by
      linarith [neg_abs_le x])) h
  · simp
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h (by linarith [le_abs_self x])) h

/-- **Positivity of the conjugation average at a skew-Hermitian matrix of norm `< π / 2`**: if
`X⋆ = -X`, `‖X‖ < π / 2` and `ξ ≠ 0`, then `Re tr (ξ⋆ e^{-X} D exp (X) [ξ]) > 0`. With
`i X = W diag θ W⋆` and `ζ = W⋆ ξ W`, the trace is
`∑_{a,b} |ζ_{ba}|² ∫₀¹ e^{i u δ} du = ∑_{a,b} |ζ_{ba}|² e^{i δ / 2} sinc (δ / 2)`, `δ = θ_b - θ_a`,
whose real part has the coefficients `cos (δ / 2) sinc (δ / 2) > 0` (`|δ| ≤ 2 ‖X‖ < π`). -/
theorem re_trace_star_mul_exp_neg_mul_fderiv_exp_pos [Nonempty n] {X ξ : Matrix n n ℂ}
    (hX : star X = -X)
    (hXn : ‖X‖ < Real.pi / 2) (hξ : ξ ≠ 0) :
    0 < (trace (star ξ * (exp (-X) * fderiv ℂ exp X ξ))).re := by
  have hH : (I • X).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, ← star_eq_conjTranspose, hX, Complex.star_def,
      Complex.conj_I, smul_neg, neg_smul, neg_neg]
  set W := hH.eigenvectorUnitary with hWdef
  set θ := hH.eigenvalues with hθ
  set ζ := star (W : Matrix n n ℂ) * ξ * W with hζ
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hfd : fderiv ℂ exp X ξ = expDeriv X ξ := by
    rw [expDeriv_eq_restrictScalars_fderiv]
    rfl
  have hcont : Continuous fun u : ℝ ↦ exp (-(u • X)) * ξ * exp (u • X) :=
    ((exp_continuous.comp (continuous_id.smul continuous_const).neg).mul continuous_const).mul
      (exp_continuous.comp (continuous_id.smul continuous_const))
  let τ : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((traceLinearMap n ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (star ξ))
  have hτ (M : Matrix n n ℂ) : τ M = trace (star ξ * M) := rfl
  have hpt (u : ℝ) : τ (exp (-(u • X)) * ξ * exp (u • X)) = ∑ a, ∑ b,
      ((‖ζ b a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (u * I * ((θ b - θ a : ℝ) : ℂ)) := by
    rw [hτ, ← neg_smul, exp_smul_eq_of_isHermitian_I_smul hH (-u),
      exp_smul_eq_of_isHermitian_I_smul hH u, trace_star_mul_conj_diagonal_mul_mul_conj_diagonal]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfd, exp_neg_mul_expDeriv, ← hτ,
    ← τ.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun a _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  have hint (a : n) : ∫ u in (0 : ℝ)..1, ∑ b, ((‖ζ b a‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (u * I * ((θ b - θ a : ℝ) : ℂ)) = ∑ b, ((‖ζ b a‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (I * ((θ b - θ a : ℝ) : ℂ) / 2) * (Real.sinc ((θ b - θ a) / 2) : ℂ)) := by
    rw [intervalIntegral.integral_finsetSum fun b _ ↦ (by fun_prop : Continuous fun u : ℝ ↦
      ((‖ζ b a‖ ^ 2 : ℝ) : ℂ) * Complex.exp (u * I * ((θ b - θ a : ℝ) : ℂ))).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_I_mul]
  simp_rw [hint, Complex.re_sum, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  have hθX (k : n) : |θ k| < Real.pi / 2 := by
    have h := abs_eigenvalues_le_l2_opNorm hH k
    rw [norm_smul, Complex.norm_I, one_mul] at h
    exact h.trans_lt hXn
  have hκ (a b : n) : 0 < (Complex.exp (I * ((θ b - θ a : ℝ) : ℂ) / 2)).re *
      Real.sinc ((θ b - θ a) / 2) := by
    have hδ : |(θ b - θ a) / 2| < Real.pi / 2 := by
      rw [abs_div, abs_two]
      have := abs_sub (θ b) (θ a)
      linarith [hθX a, hθX b]
    have he : I * ((θ b - θ a : ℝ) : ℂ) / 2 = (((θ b - θ a) / 2 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he, Complex.exp_ofReal_mul_I_re]
    refine mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le ((θ b - θ a) / 2)],
      by linarith [le_abs_self ((θ b - θ a) / 2)]⟩) (Real.sinc_pos_of_abs_lt ?_)
    linarith [Real.pi_pos]
  have hζ0 : ζ ≠ 0 := by
    intro h0
    apply hξ
    have hWW' : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 :=
      Unitary.mul_star_self_of_mem W.2
    have : ξ = W * ζ * star (W : Matrix n n ℂ) := by
      rw [hζ, ← mul_assoc, ← mul_assoc, hWW', one_mul, mul_assoc, hWW', mul_one]
    rw [this, h0, mul_zero, zero_mul]
  obtain ⟨b₀, a₀, hba⟩ : ∃ b a, ζ b a ≠ 0 := by
    by_contra h
    exact hζ0 (Matrix.ext fun b a ↦ of_not_not fun h' ↦ h ⟨b, a, h'⟩)
  refine Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (sq_nonneg _) (hκ a b).le) ⟨a₀, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun b _ ↦ mul_nonneg (sq_nonneg _) (hκ a₀ b).le)
    ⟨b₀, Finset.mem_univ _, mul_pos (by positivity) (hκ a₀ b₀)⟩

/-- **The barycenter map is nondegenerate at skew-Hermitian logarithms of norm `< π / 2`**: if
`X j⋆ = -X j` and `‖X j‖ < π / 2` for every `j` and `V` is invertible, the derivative of the
barycenter map at `(X, V)` is invertible. A kernel vector `(ξ, η)` has
`e^{-X j} D exp (X j) [ξ j] = -η V⁻¹` for every `j` and `∑ j, ξ j = 0`, so
`∑ j, Re tr (ξ j⋆ e^{-X j} D exp (X j) [ξ j]) = -Re tr ((∑ j, ξ j)⋆ η V⁻¹) = 0`; every summand is
nonnegative and positive unless `ξ j = 0` (`re_trace_star_mul_exp_neg_mul_fderiv_exp_pos`). -/
theorem isInvertible_fderiv_expBarycenterMap_of_star_eq_neg [Nonempty n] [Fintype ι] [Nonempty ι]
    {X : ι → Matrix n n ℂ} {V : Matrix n n ℂ} (hX : ∀ j, star (X j) = -X j)
    (hXn : ∀ j, ‖X j‖ < Real.pi / 2) (hV : IsUnit V) :
    (fderiv ℂ (expBarycenterMap (ι := ι) (A := Matrix n n ℂ)) (X, V)).IsInvertible := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hinj : Function.Injective
      (fderiv ℂ (expBarycenterMap (ι := ι) (A := Matrix n n ℂ)) (X, V)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [fderiv_expBarycenterMap_apply] at hv
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Matrix n n ℂ,
        ζ = v.2 * ((hV.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := ⟨_, rfl⟩
    have hK (j : ι) : exp (-X j) * fderiv ℂ exp (X j) (v.1 j) = -ζ := by
      have h : exp (X j) * v.2 + fderiv ℂ exp (X j) (v.1 j) * V = 0 := congrFun h1 j
      have hEV : fderiv ℂ exp (X j) (v.1 j) * V = -(exp (X j) * v.2) :=
        eq_neg_iff_add_eq_zero.2 ((add_comm _ _).trans h)
      have hE : fderiv ℂ exp (X j) (v.1 j) = -(exp (X j) * ζ) := by
        calc fderiv ℂ exp (X j) (v.1 j)
            = fderiv ℂ exp (X j) (v.1 j) * V *
                ((hV.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
              rw [mul_assoc, hV.mul_val_inv, mul_one]
          _ = -(exp (X j) * ζ) := by rw [hEV, neg_mul, mul_assoc, hζ]
      rw [hE, mul_neg, ← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl (X j)).neg_left,
        neg_add_cancel, NormedSpace.exp_zero, one_mul]
    have hQ (j : ι) :
        0 ≤ (trace (star (v.1 j) * (exp (-X j) * fderiv ℂ exp (X j) (v.1 j)))).re := by
      by_cases hj : v.1 j = 0
      · simp [hj]
      · exact (re_trace_star_mul_exp_neg_mul_fderiv_exp_pos (hX j) (hXn j) hj).le
    have hsum : ∑ j, (trace (star (v.1 j) * (exp (-X j) * fderiv ℂ exp (X j) (v.1 j)))).re = 0 := by
      simp_rw [hK]
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← star_sum, h2, star_zero, zero_mul,
        trace_zero, Complex.zero_re]
    have hv1 : v.1 = 0 := funext fun j ↦ by
      by_contra hj
      exact (re_trace_star_mul_exp_neg_mul_fderiv_exp_pos (hX j) (hXn j) hj).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hQ j).1 hsum j (Finset.mem_univ j))
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have hζ0 : ζ = 0 := by
      have h := hK j₀
      rw [hv1, Pi.zero_apply, map_zero, mul_zero] at h
      exact neg_eq_zero.1 h.symm
    have hv2 : v.2 = 0 := by
      calc v.2 = v.2 * ((hV.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * V := by
            rw [mul_assoc, hV.val_inv_mul, mul_one]
        _ = 0 := by rw [← hζ, hζ0, zero_mul]
    exact Prod.ext hv1 hv2
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, rfl⟩

/-! ### Logarithms in `sl(2, ℂ)` of norm `< π` -/

/-- An integer multiple `k c` of `c > 0` of norm less than `c` is `0`. -/
theorem _root_.Complex.int_eq_zero_of_norm_intCast_mul_lt {k : ℤ} {c : ℝ} (hc : 0 < c)
    (h : ‖(k : ℂ) * c‖ < c) : k = 0 := by
  rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg hc.le] at h
  have h1 : |(k : ℝ)| < 1 := by nlinarith [abs_nonneg (k : ℝ)]
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)

/-- **Cayley–Hamilton for a traceless `2 × 2` matrix**: `X X = -det X • 1`. -/
theorem mul_self_eq_neg_det_smul_one_fin_two {X : Matrix (Fin 2) (Fin 2) ℂ} (h : X.trace = 0) :
    X * X = (-X.det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  · linear_combination X 0 0 * h
  · linear_combination X 0 1 * h
  · linear_combination X 1 0 * h
  · linear_combination X 1 1 * h

/-- **The exponential of a square root of a scalar**: if `X X = μ² • 1`, then
`exp X = cosh μ • 1 + S • X` with `S = ∑ₖ μ^{2k} / (2k+1)!`, and `μ S = sinh μ`. -/
theorem exp_eq_cosh_smul_one_add_smul_of_mul_self_eq {X : Matrix n n ℂ} {μ : ℂ}
    (h : X * X = (μ * μ) • (1 : Matrix n n ℂ)) :
    exp X = Complex.cosh μ • (1 : Matrix n n ℂ) +
      (∑' k : ℕ, (μ * μ) ^ k / ((2 * k + 1).factorial : ℂ)) • X ∧
    μ * ∑' k : ℕ, (μ * μ) ^ k / ((2 * k + 1).factorial : ℂ) = Complex.sinh μ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hpow (k : ℕ) : X ^ (2 * k) = (μ * μ) ^ k • (1 : Matrix n n ℂ) := by
    rw [pow_mul, sq, h, smul_pow, one_pow]
  have hS : Summable fun k : ℕ ↦ (μ * μ) ^ k / ((2 * k + 1).factorial : ℂ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖μ * μ‖) fun k ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (show k ≤ 2 * k + 1 by omega))
  have he : HasSum (fun k : ℕ ↦ (((2 * k).factorial : ℂ)⁻¹) • X ^ (2 * k))
      (Complex.cosh μ • (1 : Matrix n n ℂ)) := by
    have h1 := (Complex.hasSum_cosh μ).smul_const (1 : Matrix n n ℂ)
    refine h1.congr_fun fun k ↦ ?_
    rw [hpow, smul_smul, pow_mul, sq, div_eq_inv_mul]
  have ho : HasSum (fun k : ℕ ↦ (((2 * k + 1).factorial : ℂ)⁻¹) • X ^ (2 * k + 1))
      ((∑' k : ℕ, (μ * μ) ^ k / ((2 * k + 1).factorial : ℂ)) • X) := by
    refine (hS.hasSum.smul_const X).congr_fun fun k ↦ ?_
    rw [pow_succ, hpow, smul_mul_assoc, one_mul, smul_smul, div_eq_inv_mul]
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  refine ⟨(hexp.unique (HasSum.even_add_odd (f := fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • X ^ m)
    he ho)), ?_⟩
  have hsinh : HasSum (fun k : ℕ ↦ μ * ((μ * μ) ^ k / ((2 * k + 1).factorial : ℂ)))
      (Complex.sinh μ) :=
    (Complex.hasSum_sinh μ).congr_fun fun k ↦ by rw [pow_succ, pow_mul, sq]; ring
  exact (hS.hasSum.mul_left μ).unique hsinh

/-- **`exp` is injective on the traceless `2 × 2` matrices of norm `< π`.** With `X X = μ² • 1`,
`exp X = cosh μ • 1 + S(μ²) • X` (`exp_eq_cosh_smul_one_add_smul_of_mul_self_eq`) and
`|μ| ≤ ‖X‖`: equal traces give `cosh μ = cosh ν`, hence `ν = ±μ` (`|μ|, |ν| < π`), and
`S(μ²) ≠ 0` (`μ S = sinh μ ≠ 0` for `0 < |μ| < π`; `S(0) = 1`). -/
theorem eq_of_exp_eq_of_trace_eq_zero_fin_two {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0)
    (hY : Y.trace = 0) (hXn : ‖X‖ < Real.pi) (hYn : ‖Y‖ < Real.pi) (h : exp X = exp Y) :
    X = Y := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self (-X.det)
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_eq_mul_self (-Y.det)
  have hX2 : X * X = (μ * μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mul_self_eq_neg_det_smul_one_fin_two hX, hμ]
  have hY2 : Y * Y = (ν * ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mul_self_eq_neg_det_smul_one_fin_two hY, hν]
  obtain ⟨hXe, hXs⟩ := exp_eq_cosh_smul_one_add_smul_of_mul_self_eq hX2
  obtain ⟨hYe, hYs⟩ := exp_eq_cosh_smul_one_add_smul_of_mul_self_eq hY2
  have hnorm {Z : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ} (hZ : Z * Z = (w * w) • 1) : ‖w‖ ≤ ‖Z‖ := by
    have h1 : ‖w‖ * ‖w‖ ≤ ‖Z‖ * ‖Z‖ := by
      rw [← norm_mul, ← mul_one ‖w * w‖, ← norm_one (α := Matrix (Fin 2) (Fin 2) ℂ), ← norm_smul,
        ← hZ]
      exact norm_mul_le _ _
    nlinarith [norm_nonneg w, norm_nonneg Z]
  have hμn := (hnorm hX2).trans_lt hXn
  have hνn := (hnorm hY2).trans_lt hYn
  have hcosh : Complex.cosh μ = Complex.cosh ν := by
    have h1 := congrArg trace h
    rw [hXe, hYe, trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_smul, hX, hY,
      trace_one, Fintype.card_fin] at h1
    simpa using h1
  have hsq : μ * μ = ν * ν := by
    rw [← Complex.cos_mul_I, ← Complex.cos_mul_I, Complex.cos_eq_cos_iff] at hcosh
    obtain ⟨k, hk | hk⟩ := hcosh
    · have hk0 : k = 0 := by
        refine Complex.int_eq_zero_of_norm_intCast_mul_lt (c := 2 * Real.pi) (by positivity) ?_
        have e : (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (ν - μ) * Complex.I := by
          push_cast; linear_combination -hk
        rw [e, norm_mul, Complex.norm_I, mul_one]
        linarith [norm_sub_le ν μ]
      rw [hk0] at hk
      have : ν = μ := mul_right_cancel₀ Complex.I_ne_zero (by simpa using hk)
      rw [this]
    · have hk0 : k = 0 := by
        refine Complex.int_eq_zero_of_norm_intCast_mul_lt (c := 2 * Real.pi) (by positivity) ?_
        have e : (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (ν + μ) * Complex.I := by
          push_cast; linear_combination -hk
        rw [e, norm_mul, Complex.norm_I, mul_one]
        linarith [norm_add_le ν μ]
      rw [hk0] at hk
      have : ν = -μ := mul_right_cancel₀ Complex.I_ne_zero (by simpa [neg_mul] using hk)
      rw [this, neg_mul_neg]
  have hS0 : (∑' k : ℕ, (μ * μ) ^ k / ((2 * k + 1).factorial : ℂ)) ≠ 0 := by
    by_cases hμ0 : μ = 0
    · rw [hμ0, mul_zero, tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]
      simp
    · intro hS
      rw [hS, mul_zero] at hXs
      have hsin : Complex.sin (μ * Complex.I) = 0 := by rw [Complex.sin_mul_I, ← hXs, zero_mul]
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hsin
      have hk0 : k = 0 := by
        refine Complex.int_eq_zero_of_norm_intCast_mul_lt Real.pi_pos ?_
        rw [← hk, norm_mul, Complex.norm_I, mul_one]
        exact hμn
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact hμ0 ((mul_eq_zero.1 hk).resolve_right Complex.I_ne_zero)
  rw [hXe, hYe, hcosh, ← hsq] at h
  exact smul_right_injective _ hS0 (add_left_cancel h)

/-- **A traceless logarithm of norm `< π` of a unitary `2 × 2` matrix is skew-Hermitian**:
`exp X⋆ = (exp X)⋆ = (exp X)⁻¹ = exp (-X)`, both traceless of norm `< π`
(`eq_of_exp_eq_of_trace_eq_zero_fin_two`). -/
theorem star_eq_neg_of_exp_mem_unitary_fin_two {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0)
    (hXn : ‖X‖ < Real.pi) (hu : exp X ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) : star X = -X := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℂ _
  have h1 : exp (star X) = exp (-X) := by
    rw [star_eq_conjTranspose, exp_conjTranspose, ← star_eq_conjTranspose]
    calc star (exp X) = star (exp X) * (exp X * exp (-X)) := by
          rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
            NormedSpace.exp_zero, mul_one]
      _ = exp (-X) := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
  refine eq_of_exp_eq_of_trace_eq_zero_fin_two ?_ (by rw [trace_neg, hX, neg_zero]) ?_
    (by rwa [norm_neg]) h1
  · rw [star_eq_conjTranspose, trace_conjTranspose, hX, star_zero]
  · rwa [norm_star]

/-! ### `SU(2)`: unique barycenters with logarithms of norm `< π / 2` are nondegenerate -/

/-- **A unitary `2 × 2` family with a barycenter in `sl(2, ℂ)` whose logarithms have norm
`< π / 2` is nondegenerate at every radius `r ≤ π` within which the barycenter is unique.** The
logarithms are skew-Hermitian (`star_eq_neg_of_exp_mem_unitary_fin_two`: `exp (X j) = U j V⋆` is
unitary), so the derivative of the barycenter map is invertible
(`isInvertible_fderiv_expBarycenterMap_of_star_eq_neg`); a second pair within `r` has the same
barycenter (`hu`), hence logarithms with the same exponentials, equal by injectivity of `exp` on
the traceless matrices of norm `< π` (`eq_of_exp_eq_of_trace_eq_zero_fin_two`). -/
theorem isNondegenerateLieExpBarycenter_sl_fin_two_of_norm_lt_pi_div_two [Fintype ι] [Nonempty ι]
    {r : ℝ} (hr : r ≤ Real.pi) {U X : ι → Matrix (Fin 2) (Fin 2) ℂ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ j, U j ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hV : V ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hX : ∀ j, X j ∈ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule) (hXr : ∀ j, ‖X j‖ < r)
    (hXπ : ∀ j, ‖X j‖ < Real.pi / 2) (hUV : ∀ j, U j = exp (X j) * V) (hs : ∑ j, X j = 0)
    (hu : ∀ W, IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r U W →
      W = V) :
    IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r U X
      V := by
  have htr (Y : Matrix (Fin 2) (Fin 2) ℂ)
      (hY : Y ∈ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule) : Y.trace = 0 := by
    have h2 : Y ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ) := hY
    rwa [LinearMap.mem_ker, traceLinearMap_apply] at h2
  have hVu : IsUnit V := (Unitary.toUnits ⟨V, hV⟩).isUnit
  have hexpu (j : ι) : exp (X j) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    have h : exp (X j) = U j * star V := by
      rw [hUV j, mul_assoc, Unitary.mul_star_self_of_mem hV, mul_one]
    rw [h]
    exact Submonoid.mul_mem _ (hU j) (Unitary.star_mem hV)
  have hskew (j : ι) : star (X j) = -X j :=
    star_eq_neg_of_exp_mem_unitary_fin_two (htr _ (hX j))
      ((hXπ j).trans (by linarith [Real.pi_pos])) (hexpu j)
  refine ⟨⟨hX, hXr, hUV, hs⟩, fun X' V' hX' hX'r hUV' hs' ↦ ?_,
    isInvertible_fderiv_expBarycenterMap_of_star_eq_neg hskew hXπ hVu⟩
  have hV' : V' = V := hu V' ⟨X', hX', hX'r, hUV', hs'⟩
  refine ⟨funext fun j ↦ ?_, hV'⟩
  have he : exp (X' j) = exp (X j) := by
    have h1 : exp (X' j) * V = exp (X j) * V := by rw [← hV', ← hUV' j, hV', hUV j]
    exact hVu.mul_left_inj.1 h1
  exact eq_of_exp_eq_of_trace_eq_zero_fin_two (htr _ (hX' j)) (htr _ (hX j))
    ((hX'r j).trans_le hr) ((hXr j).trans_le hr) he

/-- **At a radius `r ≤ π / 2`, a unique barycenter in `sl(2, ℂ)` of a unitary `2 × 2` family is
nondegenerate** (its logarithms have norm `< r ≤ π / 2`;
`isNondegenerateLieExpBarycenter_sl_fin_two_of_norm_lt_pi_div_two`). -/
theorem exists_isNondegenerateLieExpBarycenter_sl_fin_two_of_le_pi_div_two [Fintype ι]
    [Nonempty ι] {r : ℝ} (hr : r ≤ Real.pi / 2) {U : ι → Matrix (Fin 2) (Fin 2) ℂ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ j, U j ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hV : V ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hL : IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r U V)
    (hu : ∀ W, IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r U W →
      W = V) :
    ∃ X, IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
      U X V := by
  obtain ⟨X, hX, hXr, hUV, hs⟩ := hL
  exact ⟨X, isNondegenerateLieExpBarycenter_sl_fin_two_of_norm_lt_pi_div_two
    (hr.trans (by linarith [Real.pi_pos])) hU hV hX hXr (fun j ↦ (hXr j).trans_le hr) hUV hs hu⟩

end Matrix
