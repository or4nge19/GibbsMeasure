/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeInverseLimit
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorus
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticProbe

/-!
# The continuum light resolvent `R_0 = J S^R J*`

The light-sector limit of the rescaled free chamber inverse (`FreeInverseLimit`) is the fibre
multiplier `J (m̄ + iκγ · P)⁻¹ J*` on the antiperiodic momenta `P ∈ 𝒫_R = (2π/R)(ℤ + ½)³`. This
file identifies it with the torus Dirac resolvent `S^R` (`MeasureTheory.Lp.diracTorusResolvent`):

* `clusterInjection`: the isometric constant-label injection `J`, `(J ξ)((x, g), α) =
  |O|^{-1/2} ξ(x, α)` on Euclidean spaces (`adjoint_clusterInjection_comp_clusterInjection`:
  `J* J = 1`), with `J X J* = lightLift X` (`toEuclideanCLM_lightLift`);
* `isCliffordFamily_toEuclideanCLM_spinLift`: the lifted light family `γ_μ ⊗ 1` is a Clifford
  family;
* `toEuclideanCLM_ringInverse_lightDiracSymbol`: `(m + iκγ · 2πξ)⁻¹ = κ⁻¹ (m/κ + 2πiγ · ξ)⁻¹`,
  from the Clifford relation (`ContinuousLinearMap.IsCliffordFamily.mul_diracSymbol`);
* `lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol` ([QED3], proof of
  `prop:response-fourth`, `R_0 = J S^R J*`): on `ℓ²(ℤ³; V)`, `k ↦ P_k = (2π/R)(k + ½)`, the
  multiplier `J (m̄ + iκγ · P_k)⁻¹ J*` is `κ⁻¹ J S^R_{m̄/κ} J*`, so it is `J S^R J*` at `κ = 1`.

On `V = ℓ²(O; ℂ⁴)` with the label measure `1/|O|` of [QED3] the lift itself is isometric; the
counting measure used here changes neither adjoints nor singular values.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L15946–15991.
-/

@[expose] public section

open Finset Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {γ : Fin (n + 1) → Matrix s s ℂ}

omit [Fintype s] in
theorem conjTranspose_clusterLiftMatrix {X : Type*} [DecidableEq X] :
    (clusterLiftMatrix (n := n) (X := X) (s := s))ᴴ = (clusterLiftMatrix (n := n))ᵀ := by
  ext a b
  simp only [conjTranspose_apply, transpose_apply, clusterLiftMatrix, of_apply]
  split_ifs <;> simp

/-- **The isometric constant-label injection** `J`, `(J ξ)((x, g), α) = |O|^{-1/2} ξ(x, α)`:
the cluster lift normalised for the counting measure. -/
def clusterInjection (X : Type*) [Fintype X] [DecidableEq X] :
    EuclideanSpace ℂ (X × s) →L[ℂ] EuclideanSpace ℂ ((X × SignedPerm (Fin (n + 1))) × s) :=
  LinearMap.toContinuousLinearMap (toEuclideanLin
    ((Complex.ofReal (√(Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)))⁻¹ •
      clusterLiftMatrix (n := n) (X := X) (s := s)))

omit [DecidableEq s] in
theorem coe_mul_coe_inv_sqrt_card :
    (Complex.ofReal (√(Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)))⁻¹ *
      (Complex.ofReal (√(Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)))⁻¹ =
        (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

theorem adjoint_clusterInjection (X : Type*) [Fintype X] [DecidableEq X] :
    adjoint (clusterInjection (n := n) (s := s) X) =
      LinearMap.toContinuousLinearMap (toEuclideanLin
        ((Complex.ofReal (√(Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)))⁻¹ •
          (clusterLiftMatrix (n := n) (X := X) (s := s))ᵀ)) := by
  rw [clusterInjection, ← LinearMap.adjoint_toContinuousLinearMap,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_smul, conjTranspose_clusterLiftMatrix,
    star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- **`J` is an isometry**: `J* J = 1`. -/
theorem adjoint_clusterInjection_comp_clusterInjection (X : Type*) [Fintype X] [DecidableEq X] :
    adjoint (clusterInjection (n := n) (s := s) X) ∘L clusterInjection X = .id ℂ _ := by
  refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_
  rw [ContinuousLinearMap.comp_apply, adjoint_clusterInjection, clusterInjection]
  simp only [LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin, toLin'_apply,
    ContinuousLinearMap.id_apply, mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    coe_mul_coe_inv_sqrt_card]
  rw [← Matrix.smul_mul]
  exact (congrArg (· *ᵥ x.ofLp) clusterMeanMatrix_mul_clusterLiftMatrix).trans (one_mulVec _)

/-- **`J X J* = lightLift X`** on the light space `Unit × s`. -/
theorem toEuclideanCLM_lightLift (Y : Matrix (Unit × s) (Unit × s) ℂ) :
    toEuclideanCLM (𝕜 := ℂ) (lightLift (n := n) Y) =
      clusterInjection Unit ∘L toEuclideanCLM (𝕜 := ℂ) Y ∘L adjoint (clusterInjection Unit) := by
  refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_clusterInjection,
    clusterInjection]
  simp only [LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin, toLin'_apply,
    ofLp_toEuclideanCLM, mulVec_mulVec]
  congr 1
  rw [lightLift_apply, clusterMeanMatrix]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, coe_mul_coe_inv_sqrt_card,
    Matrix.mul_assoc]

/-- The lifted light Clifford family `γ_μ ⊗ 1` on `ℓ²(Unit × s)` is a Clifford family. -/
theorem isCliffordFamily_toEuclideanCLM_spinLift (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) :
    IsCliffordFamily fun μ ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ μ)) := by
  have hadd : ∀ A B : Matrix s s ℂ, spinLift A + spinLift B = spinLift (A + B) := fun A B ↦ by
    ext a b
    simp [spinLift]
  refine isCliffordFamily_toEuclideanCLM (fun μ ↦ ?_) fun μ ν ↦ ?_
  · exact (conjTranspose_spinLift _).trans (congrArg spinLift (hγ μ).eq)
  · rw [← spinLift_mul, ← spinLift_mul, hadd, hγγ]
    split_ifs
    · calc spinLift (2 : Matrix s s ℂ) = spinLift 1 + spinLift 1 := by
            rw [hadd, one_add_one_eq_two]
        _ = 2 := by rw [spinLift_one, one_add_one_eq_two]
    · ext a b
      simp [spinLift]

/-- **The light inverse is a rescaled Dirac symbol**: `(m + iκγ · 2πξ)⁻¹ = κ⁻¹ (m/κ + 2πiγ · ξ)⁻¹`
on `ℓ²(Unit × s)`, from the Clifford relation. -/
theorem toEuclideanCLM_ringInverse_lightDiracSymbol (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {κ m : ℝ} (hκ : κ ≠ 0)
    (hm : m ≠ 0) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    toEuclideanCLM (𝕜 := ℂ) (Ring.inverse (lightDiracSymbol γ κ m fun μ ↦ 2 * Real.pi * ξ μ)) =
      ((κ⁻¹ : ℝ) : ℂ) •
        diracSymbol (fun μ ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ μ))) (m / κ) ξ := by
  have hF := isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
  have hsum : ∑ μ, ((2 * Real.pi * ξ μ : ℝ) : ℂ) • spinLift (γ μ) =
      (2 * Real.pi : ℂ) • ∑ μ, (ξ μ : ℂ) • spinLift (γ μ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [smul_smul]
    push_cast
    rfl
  have hmat : lightDiracSymbol γ κ m (fun μ ↦ 2 * Real.pi * ξ μ) =
      (κ : ℂ) • (((m / κ : ℝ) : ℂ) • 1 +
        (2 * Real.pi * Complex.I : ℂ) • ∑ μ, (ξ μ : ℂ) • spinLift (γ μ)) := by
    simp only [lightDiracSymbol]
    rw [hsum]
    simp only [smul_add, smul_smul]
    rw [Complex.ofReal_div, mul_div_cancel₀ _ hκ']
    congr 2
    ring
  have hA : toEuclideanCLM (𝕜 := ℂ) (lightDiracSymbol γ κ m fun μ ↦ 2 * Real.pi * ξ μ) =
      (κ : ℂ) • (((m / κ : ℝ) : ℂ) • 1 + (2 * Real.pi * Complex.I : ℂ) •
        cliffordDot (fun μ ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ μ))) ξ) := by
    rw [hmat]
    simp only [map_smul, map_add, map_one, map_sum, cliffordDot]
  have hmul : (lightDiracSymbol γ κ m fun μ ↦ 2 * Real.pi * ξ μ) *
      (toEuclideanCLM (𝕜 := ℂ)).symm (((κ⁻¹ : ℝ) : ℂ) •
        diracSymbol (fun μ ↦ toEuclideanCLM (𝕜 := ℂ) (spinLift (γ μ))) (m / κ) ξ) = 1 := by
    refine EquivLike.injective (toEuclideanCLM (𝕜 := ℂ) (n := Unit × s)) ?_
    rw [map_mul, StarAlgEquiv.apply_symm_apply, hA, smul_mul_smul_comm,
      hF.mul_diracSymbol (div_ne_zero hm hκ), map_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ,
      Complex.ofReal_one, one_smul]
  rw [← nonsing_inv_eq_ringInverse, inv_eq_right_inv hmul, StarAlgEquiv.apply_symm_apply]

open MeasureTheory.Lp in
/-- **`R_0 = J S^R J*`** ([QED3], proof of `prop:response-fourth`, L15988): over the antiperiodic
momenta `P_k = (2π/R)(k + ½)`, `k ∈ ℤ³`, the fibre multiplier `J (m̄ + iκγ · P_k)⁻¹ J*` on
`ℓ²(ℤ³; V)` is `κ⁻¹ J S^R_{m̄/κ} J*`, `S^R` the torus Dirac resolvent of the lifted family
`γ_μ ⊗ 1`; at `κ = 1` it is `J S^R J*`. -/
theorem lp_diagonal_toEuclideanCLM_lightLift_ringInverse_lightDiracSymbol
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {κ mbar : ℝ} (hκ : 0 < κ)
    (hmbar : 0 < mbar) (R : ℝ) {C : ℝ}
    (hC : ∀ k : Fin 3 → ℤ, ‖toEuclideanCLM (𝕜 := ℂ) (lightLift (n := 2) (Ring.inverse
      (lightDiracSymbol γ κ mbar fun μ ↦
        EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ)))‖ ≤ C) :
    lp.diagonal (fun k ↦ toEuclideanCLM (𝕜 := ℂ) (lightLift (n := 2) (Ring.inverse
      (lightDiracSymbol γ κ mbar fun μ ↦
        EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ)))) hC =
      ((κ⁻¹ : ℝ) : ℂ) • (lp.diagonal (fun _ ↦ clusterInjection (n := 2) (s := s) Unit)
          (fun _ ↦ le_rfl) ∘L
        diracTorusResolvent (isCliffordFamily_toEuclideanCLM_spinLift hγ hγγ)
          (div_pos hmbar hκ) R ∘L
        lp.diagonal (fun _ ↦ adjoint (clusterInjection (n := 2) (s := s) Unit))
          (fun _ ↦ le_rfl)) := by
  refine ContinuousLinearMap.ext fun a ↦ lp.ext (funext fun k ↦ ?_)
  have hP : (fun μ ↦ EuclideanSpace.shiftedLatticePoint (Real.pi / R) k μ) =
      fun μ ↦ 2 * Real.pi * EuclideanSpace.shiftedFreq R halfShift k μ := by
    funext μ
    simp only [EuclideanSpace.shiftedLatticePoint, EuclideanSpace.shiftedFreq, PiLp.toLp_apply]
    ring
  rw [lp.diagonal_apply, _root_.smul_apply, lp.coeFn_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lp.diagonal_apply,
    diracTorusResolvent_apply, lp.diagonal_apply, toEuclideanCLM_lightLift, hP,
    toEuclideanCLM_ringInverse_lightDiracSymbol hγ hγγ hκ.ne' hmbar.ne']
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul]

end AffineSignedPerm
