/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Integral
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Isometry
public import GibbsMeasure.Mathlib.Analysis.Matrix.EuclideanConjugation
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Isometry
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorReflection

/-!
# Integral kernels under the local Pauli reflection

The constructed source antiunitary conjugates an actual integral kernel by the
original Fock matrix and conjugates both oriented real arguments. The integral
formula is on the existing vector-valued L² space, with no padding of the modes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped BoundedContinuousFunction

namespace AbelianGauge

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- Transport of an integral formula by the constructed Pauli antiunitary
`(JΦ)(A) = U conj(Φ(θ_s* A))`: if `T` acts by the kernel `k`, then `J T J⁻¹` acts by
`U conj(k(θ_s* A, θ_s* B)) U*` (QED3.tex 31a47c5:3071–3073). Here `T` and its kernel are
arbitrary; the heat-regularized normal forms are
`coeFn_pauliLocalReflection_conj_heat_mul_sum_mul_heat`. -/
theorem coeFn_pauliLocalReflection_conj (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (T : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S)))
    (k : EuclideanSpace ℝ S → EuclideanSpace ℝ S →
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (hT : ∀ ψ, T ψ =ᵐ[volume] fun A ↦ ∫ B, k A B (ψ B))
    (φ : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    ((pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) T) φ =ᵐ[volume]
      fun A ↦ ∫ B, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (pauliFockReflection ν.succ *
          ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
            (k (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -A σ else A σ)
              (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -B σ else B σ))).map star *
          (pauliFockReflection ν.succ)ᴴ) (φ B) := by
  have key := ae_eq_integral_apply_arrowCongrSL
    (κ := fun p : EuclideanSpace ℝ S × EuclideanSpace ℝ S ↦ k p.1 p.2) hT
    (normalLinkReflection ν L).toMeasurableEquiv (normalLinkReflection ν L).measurePreserving
    (normalLinkReflection ν L).toMeasurableEquiv (normalLinkReflection ν L).measurePreserving
    (pauliFockConj J ν) (pauliFockConj J ν) φ
  rw [pauliLocalReflection_eq]
  filter_upwards [key] with A hA
  rw [hA]
  refine integral_congr_ae (ae_of_all _ fun B ↦ ?_)
  change ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν)
    (k (normalLinkReflection ν L A) (normalLinkReflection ν L B))) (φ B) = _
  rw [pauliFockConj_arrowCongrSL, normalLinkReflection_apply, normalLinkReflection_apply]

/-- **The kernel transformation of the source antiunitary at the regularized local operators**
(QED3.tex 31a47c5:3071–3073, with the kernels of :3022–3033). For a finite normal form
`X = ∑ⱼ e^{i⟨δⱼ, A⟩} uⱼ(E)`, `uⱼ = cⱼ e^{-⟨E, Qⱼ E⟩ + ⟨λⱼ, E⟩} Υⱼ`, the reflected heat sandwich
`J e^{-s|E|²} X e^{-s|E|²} J⁻¹` acts on every L² vector by the kernel
`U conj(k(θ_s* A, θ_s* B)) U*`, where `k = ∑ⱼ regularizedKernel …` is the kernel of
`e^{-s|E|²} X e^{-s|E|²}` and `θ_s*` changes the sign of the links normal to the mirror.
This is the kernel of the reflected covering insertion in
`reflection_pauli_regularizedCoverLatticeInsKernel`. -/
theorem coeFn_pauliLocalReflection_conj_heat_mul_sum_mul_heat [DecidableEq S] (ν : Fin 2)
    (L : S → (Fin 2 → ℤ) × Fin 2) {κ : Type*} [Fintype κ] {s : ℝ} (hs : 0 < s)
    {Q : κ → Matrix S S ℝ} (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → S → ℂ) (c : κ → ℂ)
    (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (u : κ → EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))
    (hu : ∀ j ξ, u j ξ = (c j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (φ : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    ((pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L)
      (Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs.le) *
        (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) *
          Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs.le))) φ =ᵐ[volume]
      fun A ↦ ∫ B, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (pauliFockReflection ν.succ *
          ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
            (∑ j, Lp.regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j)
              (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -A σ else A σ)
              (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -B σ else B σ))).map star *
          (pauliFockReflection ν.succ)ᴴ) (φ B) := by
  refine coeFn_pauliLocalReflection_conj ν L _
    (fun A B ↦ ∑ j, Lp.regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) A B)
    (fun ψ ↦ ?_) φ
  refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq ?_)
    (Lp.coeFn_heat_mul_sum_mul_heat hs hQ lam c δ Υ u hu ψ)
  simp only [mul_apply_eq_comp, _root_.sum_apply]

/-- **The heat factors under the source antiunitary** (QED3.tex 31a47c5:3076–3077):
`J e^{-s|E|²} = e^{-s|E|²} J`. -/
theorem pauliLocalReflection_heat (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2) {s : ℝ}
    (hs : 0 ≤ s)
    (f : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    pauliLocalReflection ν L (Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs) f) =
      Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs) (pauliLocalReflection ν L f) :=
  Lp.compLp_compMeasurePreserving_heat (normalLinkReflection ν L) (pauliFockConj J ν) hs f

/-- The heat sandwich of the reflected operator is the reflected heat sandwich:
`J (e^{-s|E|²} X e^{-s|E|²}) J⁻¹ = e^{-s|E|²} (J X J⁻¹) e^{-s|E|²}`. -/
theorem pauliLocalReflection_conj_heat_mul_mul_heat (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    {s : ℝ} (hs : 0 ≤ s)
    (X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))) :
    (pauliLocalReflection (J := J) ν L).arrowCongrSL (pauliLocalReflection ν L)
        (Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs) * X *
          Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs)) =
      Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs) *
        (pauliLocalReflection (J := J) ν L).arrowCongrSL (pauliLocalReflection ν L) X *
          Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs) :=
  LinearIsometryEquiv.arrowCongrSL_mul_mul_of_comp_eq _ _ _
    (pauliLocalReflection_heat ν L hs) X

/-- **The regularized kernel of the reflected local operator** (QED3.tex 31a47c5:3071–3077):
for a finite normal form `X`, the heat sandwich of `J X J⁻¹` acts on every L² vector by
`U conj(k(θ_s* A, θ_s* B)) U*`, with `k = ∑ⱼ regularizedKernel …` the kernel of the heat
sandwich of `X`. Membership of `J X J⁻¹` in the reflected local algebra is not part of this
statement (owed, C10-P5). -/
theorem coeFn_heat_mul_pauliLocalReflection_conj_mul_heat [DecidableEq S] (ν : Fin 2)
    (L : S → (Fin 2 → ℤ) × Fin 2) {κ : Type*} [Fintype κ] {s : ℝ} (hs : 0 < s)
    {Q : κ → Matrix S S ℝ} (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → S → ℂ) (c : κ → ℂ)
    (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (u : κ → EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))
    (hu : ∀ j ξ, u j ξ = (c j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (φ : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs.le)
      ((pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L)
        (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
        (Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ s hs.le) φ)) =ᵐ[volume]
      fun A ↦ ∫ B, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (pauliFockReflection ν.succ *
          ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
            (∑ j, Lp.regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j)
              (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -A σ else A σ)
              (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -B σ else B σ))).map star *
          (pauliFockReflection ν.succ)ᴴ) (φ B) := by
  have key := coeFn_pauliLocalReflection_conj_heat_mul_sum_mul_heat ν L hs hQ lam c δ Υ u hu φ
  rw [pauliLocalReflection_conj_heat_mul_mul_heat ν L hs.le] at key
  exact key

end AbelianGauge
