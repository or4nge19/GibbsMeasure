/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.GaussianDomination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Gaussian domination of a law supported on a subspace

Let `μ` be a Gaussian dominated law on `S → ℝ`, `S` finite: `∫ e^{⟨β, F⟩} dμ ≤ e^{C ‖β‖²}`. If `μ`
is supported on a subspace `V`, the pairing with `g` only sees the part of `g` along `V`: for
every `g'` with `g - g' ⊥ V`, `∫ e^{⟨g, F⟩} dμ ≤ e^{C ‖g'‖²}`
(`RandomField.IsGaussianDominated.lintegral_exp_pairing_le_of_ae_mem`). With `g'` the orthogonal
projection of `g` onto `V` in the Euclidean structure of `S → ℝ`,
`∫ e^{⟨g, F⟩} dμ ≤ e^{C ‖P_V g‖²}`
(`RandomField.IsGaussianDominated.lintegral_exp_pairing_le_starProjection`).

## References

* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2:
  `eq:interacting-zero-flux-Gaussian`, the projection onto the exact curvatures `F_N`.
-/

@[expose] public section

open MeasureTheory

namespace RandomField

variable {S : Type*} [Fintype S] {C : NNReal}

theorem pairing_eq_sum_mul (β : S →₀ ℝ) (F : S → ℝ) : pairing β F = ∑ s, β s * F s :=
  Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _

theorem normSq_eq_sum_sq (β : S →₀ ℝ) : normSq β = ∑ s, β s ^ 2 :=
  Finsupp.sum_fintype _ _ fun _ ↦ zero_pow two_ne_zero

/-- **A Gaussian dominated law supported on a subspace `V`**: if `g - g' ⊥ V`, then
`∫ e^{⟨g, F⟩} dμ ≤ e^{C ‖g'‖²}`. -/
theorem IsGaussianDominated.lintegral_exp_pairing_le_of_ae_mem {μ : Measure (S → ℝ)}
    (h : IsGaussianDominated C μ) {V : Submodule ℝ (S → ℝ)} (hV : ∀ᵐ F ∂μ, F ∈ V)
    (g g' : S →₀ ℝ) (hg : ∀ v ∈ V, ∑ s, (g s - g' s) * v s = 0) :
    ∫⁻ F, ENNReal.ofReal (Real.exp (pairing g F)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C * normSq g')) := by
  refine le_of_eq_of_le (lintegral_congr_ae (hV.mono fun F hF ↦ ?_)) (h g')
  change ENNReal.ofReal (Real.exp (pairing g F)) = ENNReal.ofReal (Real.exp (pairing g' F))
  have hs : ∑ s, g s * F s = ∑ s, g' s * F s := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg F hF]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [pairing_eq_sum_mul, pairing_eq_sum_mul, hs]

/-- **A Gaussian dominated law supported on a subspace sees only the projection**: if `μ` is
supported on `K` (in the Euclidean structure of `S → ℝ`), then
`∫ e^{⟨g, F⟩} dμ ≤ e^{C ‖P_K g‖²}`, `P_K` the orthogonal projection onto `K`. -/
theorem IsGaussianDominated.lintegral_exp_pairing_le_starProjection {μ : Measure (S → ℝ)}
    (h : IsGaussianDominated C μ) (K : Submodule ℝ (EuclideanSpace ℝ S))
    (hK : ∀ᵐ F ∂μ, WithLp.toLp 2 F ∈ K) (g : S →₀ ℝ) :
    ∫⁻ F, ENNReal.ofReal (Real.exp (pairing g F)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C * ‖K.starProjection (WithLp.toLp 2 ⇑g)‖ ^ 2)) := by
  set p := K.starProjection (WithLp.toLp 2 ⇑g)
  set g' : S →₀ ℝ := Finsupp.equivFunOnFinite.symm p.ofLp
  have hV : ∀ᵐ F ∂μ, F ∈ K.comap (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap :=
    hK.mono fun F hF ↦ hF
  have hg : ∀ v ∈ K.comap (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap,
      ∑ s, (g s - g' s) * v s = 0 := fun v hv ↦ by
    have h1 := Submodule.inner_right_of_mem_orthogonal hv
      (K.sub_starProjection_mem_orthogonal (WithLp.toLp 2 ⇑g))
    rw [PiLp.inner_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [g', p, mul_comm]
  have hn : normSq g' = ‖p‖ ^ 2 := by
    rw [normSq_eq_sum_sq, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← hn]
  exact h.lintegral_exp_pairing_le_of_ae_mem hV g g' hg

end RandomField
