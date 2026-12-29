/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LightResolvent
public import GibbsMeasure.Model.ChamberDirac.FreeResponse
public import GibbsMeasure.Model.AbelianGauge.ProbeQuarticResponse
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticResponseConj

/-!
# The fourth response at the lifted spin family is the fourth response at the spin family

The chamber's light space is `ℓ²(Unit × s)`, on which a spin matrix `A` acts as `spinLift A`
(`AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift`); the continuum fourth response
`b(f) = -6 tr (S_M iγ·a)⁴` of [PR1] takes the spin matrices on `ℂ^s` itself, for
`s = Fin 2 ⊕ Fin 2` the family `γ_μ = diag(σ_μ, -σ_μ)` (`ContinuousLinearMap.doubledPauli`). The
relabelling `Unit × s ≃ s` is a linear isometry of Euclidean spaces conjugating `spinLift A` to `A`
(`AffineSignedPerm.toEuclideanCLM_eq_conjStarAlgEquiv_spinLift`), and the quartic response does
not change under such a change of the spin space
(`ContinuousLinearMap.IsCliffordFamily.quarticResponse_conjStarAlgEquiv`):

* `AbelianGauge.probeFourthResponse_conjStarAlgEquiv`: `b(f)` under a unitary change of the spin
  space;
* `AbelianGauge.probeFourthResponse_toEuclideanCLM_spinLift`: `b(f)` at `spinLift γ` is `b(f)` at
  `γ`, for every Hermitian Clifford family of matrices `γ`;
* `AbelianGauge.probeFourthResponse_spinLift_doubledPauli`: at `γ_μ = diag(σ_μ, -σ_μ)`, the
  response at the chamber's lifted family is [PR1]'s `b(f)`.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), eq:response-continuum-fourth.
-/

@[expose] public section

open Matrix ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace AffineSignedPerm

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The lifted spin matrix is conjugate to the spin matrix**: under the relabelling
`Unit × s ≃ s` of Euclidean spaces, `toEuclideanCLM (spinLift A)` becomes `toEuclideanCLM A`. -/
theorem toEuclideanCLM_eq_conjStarAlgEquiv_spinLift (A : Matrix s s ℂ) :
    toEuclideanCLM (𝕜 := ℂ) A =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.punitProd s)).conjStarAlgEquiv
        (toEuclideanCLM (𝕜 := ℂ) (spinLift A)) := by
  refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  exact (spinLift_mulVec A (fun b : Unit × s ↦ x.ofLp b.2) ((), i)).symm

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm

variable {s : Type*} [DecidableEq s] [Fintype s] {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}

/-- **The fourth response does not change under a unitary change of the spin space**: for
`γ'_μ = e γ_μ e⁻¹`, `b(f)` at `γ'` is `b(f)` at `γ`. -/
theorem probeFourthResponse_conjStarAlgEquiv {F F' : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] [CompleteSpace F'] [FiniteDimensional ℂ F']
    {γ : Fin 3 → F →L[ℂ] F} {γ' : Fin 3 → F' →L[ℂ] F'} (hγ : IsCliffordFamily γ)
    (hγ' : IsCliffordFamily γ') (e : F ≃ₗᵢ[ℂ] F') (he : ∀ μ, γ' μ = e.conjStarAlgEquiv (γ μ))
    {M : ℝ} (hM : 0 < M) (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    probeFourthResponse hγ' hM hβ = probeFourthResponse hγ hM hβ := by
  rw [probeFourthResponse, probeFourthResponse,
    hγ.quarticResponse_conjStarAlgEquiv hγ' e he hM (continuumProbeVertex γ hβ)
      (continuumProbeVertex γ' hβ)
      (fun x ↦ SchwartzMap.vertexField_conjStarAlgEquiv e he (probeVectorPotential hβ) x)]

/-- **The fourth response at the lifted spin family is the fourth response at the spin family**:
for a Hermitian Clifford family of matrices `γ` on `ℂ^s`, `b(f)` on `ℓ²(Unit × s)` at
`spinLift γ_μ` equals `b(f)` on `ℂ^s` at `γ_μ`. -/
theorem probeFourthResponse_toEuclideanCLM_spinLift {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {M : ℝ} (hM : 0 < M)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift (n := 2) hγ hγγ) hM hβ =
      probeFourthResponse (isCliffordFamily_toEuclideanCLM hγ hγγ) hM hβ :=
  (probeFourthResponse_conjStarAlgEquiv (isCliffordFamily_toEuclideanCLM_spinLift (n := 2) hγ hγγ)
    (isCliffordFamily_toEuclideanCLM hγ hγγ)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.punitProd s))
    (fun μ ↦ toEuclideanCLM_eq_conjStarAlgEquiv_spinLift (γ μ)) hM hβ).symm

/-- **The chamber's fourth response is [PR1]'s `b(f)`**: at the chamber spin matrices
`γ_μ = diag(σ_μ, -σ_μ)`, `b(f)` on the lifted light space `ℓ²(Unit × (Fin 2 ⊕ Fin 2))` equals
`b(f)` on `ℂ⁴` at `ContinuousLinearMap.doubledPauli`. -/
theorem probeFourthResponse_spinLift_doubledPauli {M : ℝ} (hM : 0 < M)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) :
    probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift isHermitian_fromBlocks_pauli
        (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)) hM hβ =
      probeFourthResponse isCliffordFamily_doubledPauli hM hβ :=
  probeFourthResponse_toEuclideanCLM_spinLift isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hM hβ

end AbelianGauge

/-- info: 'AffineSignedPerm.toEuclideanCLM_eq_conjStarAlgEquiv_spinLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.toEuclideanCLM_eq_conjStarAlgEquiv_spinLift

/-- info: 'AbelianGauge.probeFourthResponse_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.probeFourthResponse_conjStarAlgEquiv

/-- info: 'AbelianGauge.probeFourthResponse_toEuclideanCLM_spinLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.probeFourthResponse_toEuclideanCLM_spinLift

/-- info: 'AbelianGauge.probeFourthResponse_spinLift_doubledPauli' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.probeFourthResponse_spinLift_doubledPauli
