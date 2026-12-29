/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PolarizationKernel

/-!
# Displacement convention and the coefficient moment

YM3_main.tex @5d883a6, II-56-15/18 and II-129-75 (L42730–42802), uses the displacement
from the first bond to the second. The host Hessian kernel is read with its second
bond at zero. Translation invariance and the even degree of the moment reconcile
these readings. No additional factor of one half enters the Hessian coefficient.

The weighted-moment estimate below transfers an absolutely summable kernel bound
without changing its constant. The tensor identity uses the existing polarization-kernel
and signed-permutation APIs. Proving these properties for a constructed effective
interaction is separate from the moment identities.
-/

@[expose] public section

noncomputable section

namespace LatticeGauge

variable {ι : Type*}

/-- Reversing displacement preserves the entire second-moment tensor, including
off-diagonal entries. Reindexing is valid for the host's total sums as well. -/
theorem moment2_comp_neg (K : ι → ι → (ι → ℤ) → ℝ) :
    moment2 (fun μ ν u ↦ K μ ν (-u)) = moment2 K := by
  funext μ ν ρ σ
  unfold moment2
  have h := (Equiv.neg (ι → ℤ)).tsum_eq
    (fun u ↦ K μ ν u * (u ρ : ℝ) * (u σ : ℝ))
  simpa only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, neg_neg] using h

variable [Fintype ι]

/-- An absolutely summable weighted kernel bounds each of its coefficient moments
by the same weighted sum, with the sup norm used in YM3's amplitude estimate. -/
theorem abs_betaCoefficient_le {F : (ι → ℤ) → ℝ}
    (hF : Summable fun u ↦ |F u| * (1 + ‖u‖) ^ 2) (μ ν : ι) :
    |betaCoefficient F μ ν| ≤ ∑' u, |F u| * (1 + ‖u‖) ^ 2 := by
  have hcoord (u : ι → ℤ) (i : ι) : |(u i : ℝ)| ≤ 1 + ‖u‖ := by
    have hi := norm_le_pi_norm u i
    simpa only [Int.norm_eq_abs] using hi.trans (le_add_of_nonneg_left zero_le_one)
  have hbound (u : ι → ℤ) : |F u * (u μ : ℝ) * (u ν : ℝ)| ≤
      |F u| * (1 + ‖u‖) ^ 2 := by
    rw [abs_mul, abs_mul, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hcoord u μ) (hcoord u ν) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have hs : Summable fun u ↦ |F u * (u μ : ℝ) * (u ν : ℝ)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound hF
  calc
    |betaCoefficient F μ ν| ≤ ∑' u, |F u * (u μ : ℝ) * (u ν : ℝ)| := by
      simpa only [betaCoefficient, Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun u ↦ F u * (u μ : ℝ) * (u ν : ℝ))
        (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ _ := hs.tsum_le_tsum hbound hF

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The source displacement reading and the host coupling increment agree whenever
the existing Hessian kernel is translation invariant. No symmetry or convergence is
needed for this reindexing; those source assertions are independent. -/
theorem couplingIncrement_eq_betaCoefficient_of_translationInvariant
    (M : ℕ) (Q : LocalHessian ι)
    (htrans : ∀ (x y a : ι → ℤ) (μ ν : ι),
      hessianKernel M Q ⟨x + a, μ⟩ ⟨y + a, ν⟩ = hessianKernel M Q ⟨x, μ⟩ ⟨y, ν⟩)
    (μ ν : ι) :
    couplingIncrement M Q μ ν =
      betaCoefficient (fun u ↦ hessianKernel M Q ⟨0, μ⟩ ⟨u, ν⟩) μ ν := by
  have heq (u : ι → ℤ) : hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ =
      hessianKernel M Q ⟨0, μ⟩ ⟨-u, ν⟩ := by
    simpa only [add_neg_cancel, zero_add] using (htrans u 0 (-u) μ ν).symm
  have h := congrFun (congrFun (congrFun (congrFun
    (moment2_comp_neg (fun μ ν u ↦ hessianKernel M Q ⟨0, μ⟩ ⟨u, ν⟩)) μ) ν) μ) ν
  simpa only [moment2, betaCoefficient, couplingIncrement, heq, mul_assoc] using h

open SignedPerm in
/-- The scalar in the invariant second-moment tensor is the native coefficient
at every mixed pair. This keeps the whole tensor, not just one of its entries. -/
theorem IsPolarizationKernel.moment2_eq_smul
    {K : ι → ι → (ι → ℤ) → ℝ} (hK : IsPolarizationKernel (Pi.single · 1) K)
    (hm : HasMoments3 K) (hinv : ∀ r : SignedPerm ι, tensorAct4 r (moment2 K) = moment2 K)
    {μ ν : ι} (hμν : μ ≠ ν) :
    moment2 K = -(betaCoefficient (K μ ν) μ ν) •
      quadSymbol (kulkarniNomizu (1 : Matrix ι ι ℝ)) := by
  obtain ⟨β, hβ, hcoef⟩ := exists_eq_smul_moment2_one hm hK.ward hK.reflect hK.exchange hinv
  rw [hcoef μ ν hμν]
  exact hβ

open SignedPerm in
/-- Reduction of II-129-75 (YM3_main.tex @5d883a6, L42778–42784) to the hypotheses of a
polarization kernel: the component formula, with the identity-matrix entries as the
printed Kronecker deltas and the mixed coefficient at the source sign and normalization.
The instance at the actual companion's kernel needs its Ward, reflection, exchange,
summability and invariance properties (owed, Divergences row YM3-STEP-PROGRAMME). -/
theorem IsPolarizationKernel.moment2_apply_eq
    {K : ι → ι → (ι → ℤ) → ℝ} (hK : IsPolarizationKernel (Pi.single · 1) K)
    (hm : HasMoments3 K) (hinv : ∀ r : SignedPerm ι, tensorAct4 r (moment2 K) = moment2 K)
    {a b : ι} (hab : a ≠ b) (μ ν ρ σ : ι) :
    moment2 K μ ν ρ σ = betaCoefficient (K a b) a b *
      ((1 : Matrix ι ι ℝ) μ ρ * (1 : Matrix ι ι ℝ) ν σ +
        (1 : Matrix ι ι ℝ) μ σ * (1 : Matrix ι ι ℝ) ν ρ -
          2 * (1 : Matrix ι ι ℝ) μ ν * (1 : Matrix ι ι ℝ) ρ σ) := by
  rw [hK.moment2_eq_smul hm hinv hab]
  simp only [Pi.smul_apply, smul_eq_mul, quadSymbol, kulkarniNomizu_apply,
    Matrix.one_apply, eq_comm]
  ring

open SignedPerm in
/-- For a polarization kernel all mixed pairs give the same scalar (the
well-definedness clause of II-56-18, L42786–42792, reduced to the polarization-kernel
hypotheses). No second coefficient operation is defined. -/
theorem IsPolarizationKernel.betaCoefficient_eq
    {K : ι → ι → (ι → ℤ) → ℝ} (hK : IsPolarizationKernel (Pi.single · 1) K)
    (hm : HasMoments3 K) (hinv : ∀ r : SignedPerm ι, tensorAct4 r (moment2 K) = moment2 K)
    {μ ν ρ σ : ι} (hμν : μ ≠ ν) (hρσ : ρ ≠ σ) :
    betaCoefficient (K μ ν) μ ν = betaCoefficient (K ρ σ) ρ σ := by
  obtain ⟨β, _, hβ⟩ := exists_eq_smul_moment2_one hm hK.ward hK.reflect hK.exchange hinv
  exact (hβ μ ν hμν).trans (hβ ρ σ hρσ).symm

end LatticeGauge
