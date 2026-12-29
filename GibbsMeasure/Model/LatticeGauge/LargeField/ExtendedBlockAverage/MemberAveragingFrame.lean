/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSquare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameWalk
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSplit
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The abstract block-spin theorems at the tower of the extended block average

The theorems stated for a uniformly averaging frame family (`IsUniformAveragingFrame`;
`MultiscaleAveragingFrame*.lean`, the abstract forms of T. Bałaban, CMP 99 (1985), 389, §3) read
six premises: the frame family is uniformly averaging (`hΦ`) with `γ, ε₁ > 0` and error constant
`C₀ ≥ 0`, and the representation `ρ` satisfies `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` with `Cρ ≥ 0`. At the leaf's
tower `finestAverageTower L 𝓜` of the extended block average (`MemberGaugePlaquette.lean`), read
through `SU(N) →* U(N)` on `B = Matrix (Fin N) (Fin N) ℂ`, they hold together for a concrete
representation:

* `exists_toEuclideanCLM_rep_isUniformAveragingFrame_extended`: for the defining representation
  of `U(N)` on `ℂ^N` with `Cρ = 1` (the joint witness of reviewer RV329's scratch S3);
* `exists_adjointColour_rep_isUniformAveragingFrame_extended`: for the adjoint representation
  in the Hermitian coordinates, the leaf's `ρ`. The Hermitian basis spans
  `Herm(N) ≅ u(N) = su(N) ⊕ iℝ·1` (`H ↦ i H`), and `ρ` is `Ad` on `su(N)` and trivial on `iℝ·1`;
  the representation `R(U) = Ad U` of CMP 99 (1985), 75, (1.17) on `su(N)` is its traceless block.

The `example`s apply every theorem stated for a uniformly averaging frame family to the second
package (the conclusions at the leaf's tower, `type_of%` of the application); the last one meets
every hypothesis of the walk expansion at the cubes of the print
(`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff`) on depth-`1` data with a
non-constant (flat) `SU(N)`-field and states only the first conjunct of its conclusion, `Δ'_a`
invertible.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

/-- **All premises of the abstract block-spin theorems at the leaf's tower, for the defining
representation** (the joint witness of reviewer RV329's scratch S3, re-typed): for every rank `N`
and `a > 0` there is a unitary representation `ρ` of `U(N)` on `ℂ^N`, the defining one
(`ρ u = toEuclideanCLM u`), with `‖ρ u - 1‖ ≤ 1 · ‖u - 1‖`, such that far enough along the order of
choice with the class constant, for `L ≥ 2`, the frames `contourFrameOfTower` of the tower
`finestAverageTower L 𝓜` of the extended block average `𝓜 =
torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary (thresholdOfTolerance … 𝔭.εBary) L`
(read through `SU(N) →* U(N)`) are uniformly averaging at `(3, a, γ, ε₁, ϱ, C₀)` with
`γ, ε₁ > 0`, `C₀ ≥ 0`. These are the premises `hΦ`, `hγ`, `hε₁`, `hC₀`, `hCρ`, `hρ` of every
theorem stated for a uniformly averaging frame family, together, at `G = SU(N)`,
`B = Matrix (Fin N) (Fin N) ℂ`, `φ = toUnitary` and `Cρ = 1`; the frame part is
`eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended` at this `ρ`. -/
theorem exists_toEuclideanCLM_rep_isUniformAveragingFrame_extended (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
        unitary (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)),
      (∀ u, ((ρ u : unitary _) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) =
        Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (u : Matrix (Fin N) (Fin N) ℂ)) ∧
      (∀ u, ‖((ρ u : unitary _) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) - 1‖ ≤
        1 * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) ∧
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∃ γ ε₁ ϱ C₀ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧
          IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) ρ a γ
            ε₁ ϱ C₀
            (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x ρ) := by
  let f : Matrix (Fin N) (Fin N) ℂ →⋆*
      (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
    { toFun := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
      map_one' := map_one _
      map_mul' := map_mul _
      map_star' := map_star _ }
  let ρ := (Unitary.map f).toMonoidHom
  have hρ : ∀ u, ‖((ρ u : unitary _) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) -
      1‖ ≤ 1 * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖ := fun u ↦ by
    rw [one_mul, Matrix.cstar_norm_def, map_sub, map_one]
    exact le_rfl
  exact ⟨ρ, fun u ↦ rfl, hρ,
    eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended N ρ zero_le_one hρ ha⟩

/-- **All premises of the abstract block-spin theorems at the leaf's tower, for the adjoint
representation** (the leaf's `ρ`): for every rank `N` and `a > 0`, the adjoint representation
`ρ` of `U(N)` in the Hermitian coordinates (`selfAdjoint.adjointColour` at
`Matrix.hermitianBasis`, orthonormal for `re tr`; the basis spans `Herm(N) ≅ u(N) =
su(N) ⊕ iℝ·1`, `H ↦ i H`, and `ρ` is `Ad` on `su(N)` and trivial on `iℝ·1`, so the
representation `R(U) = Ad U` of T. Bałaban, CMP 99 (1985), 75, (1.17), on `su(N)` is its traceless
block) satisfies `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` for a constant `Cρ ≥ 0`
(`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), and far enough along the order of choice
with the class constant, for `L ≥ 2`, the frames `contourFrameOfTower` of the tower
`finestAverageTower L 𝓜` of the extended block average (read through `SU(N) →* U(N)`) are
uniformly averaging at `(3, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`. These are the
premises `hΦ`, `hγ`, `hε₁`, `hC₀`, `hCρ`, `hρ` of every theorem stated for a uniformly averaging
frame family, together, at `G = SU(N)`, `B = Matrix (Fin N) (Fin N) ℂ`, `φ = toUnitary`; the
frame part is `eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended` at this `ρ`. -/
theorem exists_adjointColour_rep_isUniformAveragingFrame_extended (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
        unitary (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)),
      ρ = selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
        (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) ∧
      ∃ Cρ : ℝ, 0 ≤ Cρ ∧
      (∀ u, ‖((ρ u : unitary _) :
          EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) ∧
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∃ γ ε₁ ϱ C₀ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧
          IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) ρ a γ
            ε₁ ϱ C₀
            (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x ρ) := by
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm (κ := Fin N × Fin N)
    (Matrix.hermitianBasis (n := Fin N)) (τ := reTrace (Fin N)) (fun x y ↦ reTrace_mul_comm x y)
    (reTrace_hermitianBasis_mul (Fin N))
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖reTrace (Fin N)‖ *
      ‖((Matrix.hermitianBasis (n := Fin N) i : selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ)‖ *
      ‖((Matrix.hermitianBasis (n := Fin N) j : selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ)‖ := by positivity
  exact ⟨_, rfl, _, hCρ, hρ,
    eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended N _ hCρ hρ ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq` (MultiscaleAveragingFrame) at
the leaf's tower and the adjoint representation, its premises together by
`exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_and_norm_inv_cornerGreenSq
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le`
(MultiscaleAveragingFrameParametrix) at the leaf's tower and the adjoint representation, its
premises together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (_ : 0 ≤ Cρ) (_ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (_ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_norm_cornerGreenSq_apply_le
            hγ hε₁ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_norm_cornerGreenSq_apply_le
      hγ hε₁ hL ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`
(MultiscaleAveragingFrameParametrix) at the leaf's tower and the adjoint representation, its
premises together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq`
(MultiscaleAveragingFrameBound) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (_ : 0 ≤ Cρ) (_ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (_ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_ringInverse_mul_coverBump_sq_sub_eq
            hγ hε₁ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_ringInverse_mul_coverBump_sq_sub_eq
      hγ hε₁ hL ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_exp_coverBump_pieces_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_exp_coverBump_pieces_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_weightedRowNorm_ringInverse_cornerGreenSq_le
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_weightedRowNorm_ringInverse_cornerGreenSq_le
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq`
(MultiscaleAveragingFrameSquare) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff`
(MultiscaleAveragingFrameWalk) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`
(MultiscaleAveragingFrameWalk) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner`
(MultiscaleAveragingFrameWalk) at the leaf's tower and the adjoint representation, its premises
together by `exists_adjointColour_rep_isUniformAveragingFrame_extended`. -/
example (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (Cρ : ℝ) (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖((selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
          (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)) u : unitary _) :
        EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N)) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖),
      EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L] (hL : 2 ≤ L),
        ∃ (γ ε₁ ϱ C₀ : ℝ) (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
          (hΦ : IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N)))
            a γ ε₁ ϱ C₀ (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) j x
              (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
                (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))),
          type_of% (hΦ.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner
            hγ hε₁ hC₀ hCρ hρ hL ha) := by
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  refine ⟨Cρ, hCρ, hρ, H.mono fun L 𝔭 _ _ h ↦ ?_⟩
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  exact ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hΦ,
    hΦ.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner
      hγ hε₁ hC₀ hCρ hρ hL ha⟩

/-- **`Δ'_a` invertible at the leaf's tower on non-constant data** (the first conjunct of the frame
form `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff` of GWCover:632 at the
package `exists_adjointColour_rep_isUniformAveragingFrame_extended`): for `N ≥ 2` and two
directions `μ₀ < ν₀`, far enough along the order of choice, for `L ≥ 2` there are a torus, a domain
sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` nonempty and proper
(`exists_nonconstant_isDomainSequence_one`), and an `SU(N)`-field `U` that is not constant, at
which every hypothesis of that theorem holds and the operator `Δ'_a` of the kernel of the leaf's
tower at the adjoint representation is invertible. The field is the pure gauge of the frame equal
to an element `w ≠ 1` of `SU(N)` at the origin and `1` elsewhere
(`Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two`): flat (every plaquette holonomy is
`1`, `plaquetteHolonomy_gaugeTransform_one`), so the plaquette class holds at `ε = 0`. A curved
field is not supplied here. -/
example (N : ℕ) (hN : 2 ≤ N) {μ₀ ν₀ : Fin 4} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (N' M : ℕ) (_ : NeZero N') (ϱ : ℝ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ),
        IsDomainSequence L N' 1 M ϱ Ω ∧ Ω 0 = Finset.univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧
        (∃ l l', U l ≠ U l') ∧ (∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) ∧
        IsUnit (multiscaleOperator L 1 Ω
          (fun l ↦ selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
            (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ω (fun b z ↦ contourFrameOfTower _ L N' 1 contourFamily
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                L) N' 1 U j l)) (layer 1 Ω b) z
            (selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin N)) (reTrace (Fin N))
              (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin N))))) a) := by
  classical
  obtain ⟨ρ, rfl, Cρ, hCρ, hρ, H⟩ := exists_adjointColour_rep_isUniformAveragingFrame_extended N ha
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨w, hw, hw2⟩ := Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two (n := Fin N)
  have hz : (⟨w, hw⟩ : Matrix.specialUnitaryGroup (Fin N) ℂ) ≠ 1 := fun h ↦ by
    have hw1 : w = 1 := congrArg Subtype.val h
    rw [hw1, sub_self, norm_zero] at hw2
    norm_num at hw2
  refine H.mono fun L 𝔭 _ _ h ↦ ?_
  intro hL0 hL
  obtain ⟨γ, ε₁, ϱ₁, C₀, hγ, hε₁, hC₀, hΦ⟩ := @h hL0 hL
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₁, hB, ht₀, hC, hε₀, HM⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨N', M, _, ϱ, Ω, -, hΩ, h0, hne, hout, -, -, hM₁, hM5, hMN, hN', hML, hϱ13, hϱ, hA, hϱM,
    hLM, hν, hmarg, -⟩ := exists_nonconstant_isDomainSequence_one (Fin 4) Unit hL hμν ϱc hε₀ ν₁
      ⌈2 * C⌉₊
  have hCM : 2 * C ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
  have hT : 1 < towerSize L N' 1 := by
    rw [towerSize_succ, towerSize_zero]
    nlinarith
  have : Fact (1 < towerSize L N' 1) := ⟨hT⟩
  let U : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) →
      Matrix.specialUnitaryGroup (Fin N) ℂ :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Pi.mulSingle 0 ⟨w, hw⟩) 1
  have hflat : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1 := fun p ↦
    plaquetteHolonomy_gaugeTransform_one _ p
  have h1 : (Pi.single μ₀ 1 : Fin 4 → ZMod (towerSize L N' 1)) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod (towerSize L N' 1)) ≠ 0) (by simpa using congrFun h μ₀)
  have h3 : (Pi.single ν₀ 1 + Pi.single μ₀ 1 : Fin 4 → ZMod (towerSize L N' 1)) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod (towerSize L N' 1)) ≠ 0)
      (by simpa [Pi.single_apply, hμν.ne] using congrFun h ν₀)
  have hU0 : U ⟨0, μ₀⟩ = ⟨w, hw⟩ := by
    simp [U, gaugeTransform_apply]
  have hU1 : U ⟨Pi.single ν₀ 1, μ₀⟩ = 1 := by
    simp [U, gaugeTransform_apply, Pi.mulSingle_eq_of_ne h3]
  have hUp : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4),
      ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
        (plaquetteHolonomy (Pi.single · 1) U p) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 / layerScale L 1 Ω p.site ^ 2 := fun p ↦ by
    rw [hflat p, map_one, zero_div]
    simp
  refine ⟨N', M, inferInstance, ϱ, Ω, U, hΩ, h0, hne, hout,
    ⟨⟨0, μ₀⟩, ⟨Pi.single ν₀ 1, μ₀⟩, by rw [hU0, hU1]; exact hz⟩, hflat, ?_⟩
  exact (HM N' 1 M 1 M ϱ Ω hΩ h0
    (le_trans (by norm_num : 3 ≤ 2 * 2) (Nat.mul_le_mul hL (by omega))) one_pos hM5 hML hCM
    hϱM hA hϱ13 hMN hN' (one_dvd _) (by rwa [one_mul]) (one_dvd _) hmarg hν contourFamily
    isContourChoice_contourFamily Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) U 0 le_rfl hε₀.le hUp).1

end LatticeGauge

/-- info:
'LatticeGauge.exists_toEuclideanCLM_rep_isUniformAveragingFrame_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_toEuclideanCLM_rep_isUniformAveragingFrame_extended

/-- info:
'LatticeGauge.exists_adjointColour_rep_isUniformAveragingFrame_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_adjointColour_rep_isUniformAveragingFrame_extended
