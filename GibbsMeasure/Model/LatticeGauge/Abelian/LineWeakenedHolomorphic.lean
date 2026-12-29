/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation

/-!
# The weakened photon kernels are holomorphic in the parameters

MBM1 §5: "Each entry is a polynomial, independent of the connection and real for real
parameters." For parameters `σ e` depending holomorphically on `e` (in NLM1's first localization,
the restriction of the weakening parameters `s` to the photon kinds `π_M`, `π_{LM}`):

* `LatticeGauge.Abelian.differentiable_minimizerWeight`,
  `differentiable_weakenedLineMinimizer_apply`: the entries of the weakened minimiser `H(s)`;
* `differentiable_weakenedSliceCovarianceRoot_apply`: the entries of the weakened root
  `C^{1/2}(s')` in the coordinates of the basis;
* `differentiable_weakenedFluctuation_apply`, `differentiable_weakenedFluctuation_mulVec_apply`:
  the entries of `𝒵(s, s') = H(s) C C^{1/2}(s')` and the field `Z(s, s') = 𝒵(s, s') v` (NLM1
  eq:rgnl-weakened-photon) are holomorphic in `e`, at every side `n` (at `n = 1` the row factor
  is the diagonal family of level zero).

## References

* MBM1 (*Maxwell block analysis*), §5 (photon-weakened-definitions).
* NLM1 (*The nonlinear renormalization step*), §5.1, eq:rgnl-weakened-photon.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- A product of parameters is holomorphic in holomorphically moving parameters. -/
theorem differentiable_prod_apply {K : Type*} [Finite K] (S : Finset K) {σ : E → K → ℂ}
    (hσ : Differentiable ℂ σ) : Differentiable ℂ fun e ↦ ∏ a ∈ S, σ e a := by
  classical
  have := Fintype.ofFinite K
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [prod_insert ha]
    have h1 : Differentiable ℂ fun e ↦ σ e a := differentiable_pi.1 hσ a
    exact h1.mul ih

section Minimizer

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

omit [NeZero n] [NeZero N] in
/-- **The weight of the row smoothing is holomorphic in the parameters.** -/
theorem differentiable_minimizerWeight {σ : E → (ι → ZMod K) → ℂ} (hσ : Differentiable ℂ σ)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    Differentiable ℂ fun e ↦ minimizerWeight n M K (σ e) b b' := by
  unfold minimizerWeight
  exact Differentiable.fun_sum fun c _ ↦ (differentiable_prod_apply _ hσ).const_mul _

/-- **The entries of the weakened minimiser are holomorphic in the parameters.** -/
theorem differentiable_weakenedLineMinimizer_apply {σ : E → (ι → ZMod K) → ℂ}
    (hσ : Differentiable ℂ σ) (b : LatticeLink (ι → ZMod (n * N)) ι)
    (b' : LatticeLink (ι → ZMod N) ι) :
    Differentiable ℂ fun e ↦ weakenedLineMinimizer n M K (σ e) b b' := by
  unfold weakenedLineMinimizer
  exact (differentiable_minimizerWeight hσ b b').const_mul _

end Minimizer

section Root

variable {L N M K : ℕ} [NeZero L] [NeZero N] [NeZero K] {κ : Type*} [Fintype κ]

/-- **The entries of the weakened covariance root are holomorphic in the parameters.** -/
theorem differentiable_weakenedSliceCovarianceRoot_apply (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {σ : E → (ι → ZMod K) → ℂ}
    (hσ : Differentiable ℂ σ) (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    Differentiable ℂ fun e ↦ weakenedSliceCovarianceRoot L M K k b (σ e) Υ Υ' := by
  unfold weakenedSliceCovarianceRoot
  exact (differentiable_prod_apply _ hσ).const_mul _

end Root

section Fluctuation

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

/-- **The entries of the weakened fluctuation kernel `𝒵(s, s') = H(s) C C^{1/2}(s')` are
holomorphic in the parameters.** -/
theorem differentiable_weakenedFluctuation_apply (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {σ : E → (ι → ZMod K) → ℂ}
    {σ' : E → (ι → ZMod K') → ℂ} (hσ : Differentiable ℂ σ) (hσ' : Differentiable ℂ σ')
    (x : LatticeLink (ι → ZMod (n * (L * N))) ι) (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    Differentiable ℂ fun e ↦ weakenedFluctuation n L M K M' K' k b (σ e) (σ' e) x Υ := by
  unfold weakenedFluctuation
  simp only [Matrix.mul_apply]
  refine Differentiable.fun_sum fun Υ₁ _ ↦ Differentiable.mul
    (Differentiable.fun_sum fun l₂ _ ↦ Differentiable.mul_const ?_ _)
    (differentiable_weakenedSliceCovarianceRoot_apply k b hσ' Υ₁ Υ)
  by_cases hn : n = 1
  · simp only [ite_eq_left hn, diagonal_mul, weakenedDiagonal]
    exact (differentiable_prod_apply _ hσ).mul_const _
  · simp only [ite_eq_right hn]
    exact differentiable_weakenedLineMinimizer_apply hσ x l₂

/-- **The weakened photon field `Z(s, s') = 𝒵(s, s') ζ` is holomorphic in the parameters**
(NLM1 eq:rgnl-weakened-photon, `ζ` the coordinates of the box variable in the basis). -/
theorem differentiable_weakenedFluctuation_mulVec_apply (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {σ : E → (ι → ZMod K) → ℂ}
    {σ' : E → (ι → ZMod K') → ℂ} (hσ : Differentiable ℂ σ) (hσ' : Differentiable ℂ σ')
    (v : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ)
    (x : LatticeLink (ι → ZMod (n * (L * N))) ι) :
    Differentiable ℂ fun e ↦ (weakenedFluctuation n L M K M' K' k b (σ e) (σ' e) *ᵥ v) x := by
  simp only [Matrix.mulVec, dotProduct]
  exact Differentiable.fun_sum fun Υ _ ↦
    (differentiable_weakenedFluctuation_apply k b hσ hσ' x Υ).mul_const _

end Fluctuation

end LatticeGauge.Abelian
