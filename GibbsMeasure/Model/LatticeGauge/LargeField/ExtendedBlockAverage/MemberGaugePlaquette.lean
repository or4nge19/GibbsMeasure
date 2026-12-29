/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquetteTowerMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerMap

/-!
# Cell coercivity of the kernel of the tower of the extended block average

The funnel of the block-spin family on a generic tower,
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette`, at the tower
`finestAverageTower L 𝓜` of the extended block average
`𝓜 = torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary (thresholdOfTolerance … 𝔭.εBary) L`
(the average (0.12) of T. Bałaban, CMP 109 (1987), 249, extended off the small-field sets; over the
base side `2` this is the tower of lgt's `caStepMap`, `MemberTowerMap.lean`), read in
`Matrix (Fin N) (Fin N) ℂ` through `SU(N) →* U(N)`:
`eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended`. Its tower hypotheses are
supplied by the joint package
`eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness` (one pair of
constants `c₀, c₁` for the near-identity, covariance and torus reduction at the guard `3`).

From a global plaquette bound on a separated geometry (the generic forms
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette` and
`TowerNearIdentity.exists_isCellAverage_of_plaquette` at the same package):
`eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended_of_plaquette` and
`eventuallyChosenAt_exists_isCellAverage_extended_of_plaquette`; the coarse-inverse entry decay
`eventuallyChosenAt_exists_isUnit_and_norm_inv_cornerGreenSq_extended_of_plaquette`. The frames of
the tower are a uniformly averaging frame family (`IsUniformAveragingFrame`):
`eventuallyChosenAt_exists_isUniformAveragingFrame_extended`; with the error constant named and
nonnegative, the premises of every theorem stated for a uniformly averaging frame family in one
statement: `eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Cell coercivity of the kernel of the tower of the extended block average on every periodic
volume, at the constants of the order of choice**: for every rank `N`, every representation `ρ` of
`U(N)` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` and every `a > 0` (all fixed before the order of choice), far
enough along the order of choice with the class constant (`EventuallyChosenAt`; the letters `L`,
`rBary`, `εBary` are read), for `L ≥ 2` there are `γ, ε₁ > 0` and `c₁ ≥ 0`, chosen after `L`,
`rBary`, `εBary` and before the torus, such that on every torus with `3 ≤ L N'` (on the base side
`N' = 2` this holds for every `L ≥ 2`), for every depth, multiscale geometry, choice of contours and
field `U` whose plaquettes within `4 (d + 1) ℓ(c)` of each positive-layer corner `c` are within
`ε ℓ(c)^{-2}` of `1` (read through `SU(N) →* U(N)`), `0 ≤ ε ≤ ε₁`, the kernel of the tower
`finestAverageTower L 𝓜` at `𝓜 = torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
(thresholdOfTolerance … 𝔭.εBary) L` is an averaging kernel within `Cρ d (2 d + c₁) ε` of the axial
cell sum and an averaging of the cells with lower bound `γ`. Here `c₁` is the constant of
`TowerNearIdentity` in the joint package
`eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness`; the proof is
that package with the generic funnel
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette` at `M₀ = 3`. That
the plaquette hypothesis holds for a particular field at a later letter of the order is NOT stated
here. -/
theorem eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended (N : ℕ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ γ ε₁ c₁ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ c₁ ∧
      ∀ (N' K : ℕ) [NeZero N'] (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → 3 ≤ L * N' →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin N) ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c → 0 < layer k Ω c →
        ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        torusDist p.site c ≤ 4 * (Fintype.card (Fin 4) + 1) * layerScale L k Ω c →
        ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) :
          unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          ε / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (fun c x ↦ gaugeAverageKernelOfTower L N' K F k Ω
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                L) N' K U j l)) c x ρ)
          (Cρ * (Fintype.card (Fin 4) * (2 * Fintype.card (Fin 4) + c₁)) * ε) ∧
        IsCellAverage L k Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L k Ω
            (fun c x ↦ gaugeAverageKernelOfTower L N' K F k Ω
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) c x ρ))
          a γ :=
  (eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness N).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL0 hL
      obtain ⟨c₀, c₁, h0, h1, HP2, HP3, HP5, -⟩ := @h hL0 hL
      obtain ⟨γ, ε₁, hγ, hε₁, H⟩ :=
        HP2.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) HP3 HP5 h0 h1
          (by norm_num) ρ hCρ hρ hL ha
      exact ⟨γ, ε₁, c₁, hγ, hε₁, h1, H⟩

/-- **Cell coercivity of the kernel of the tower of the extended block average on every periodic
volume from a global plaquette bound, at the constants of the order of choice**: for every rank
`N`, every representation `ρ` of `U(N)` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` and every `a > 0` (all
fixed before the order of choice), far enough along the order of choice with the class constant
(`EventuallyChosenAt`), for `L ≥ 2` there are `γ, ε₁ > 0`, `ϱ` and `c₁ ≥ 0`, chosen after `L`,
`rBary`, `εBary` and before the torus, such that on every torus with `3 ≤ L N'`, for every depth,
multiscale geometry separated by `ϱ`, choice of contours and field `U` whose plaquettes `p` are
within `ε ℓ(p)^{-2}` of `1` (read through `SU(N) →* U(N)`), `0 ≤ ε ≤ ε₁`, the kernel of the tower
`finestAverageTower L 𝓜` is an averaging kernel within `Cρ d (2 d + c₁) L² ε` of the axial cell
sum and an averaging of the cells with lower bound `γ`. The joint package
`eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness` with
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette` at `M₀ = 3`,
`r₀ = 4 (d + 1)`. -/
theorem eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended_of_plaquette (N : ℕ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ γ ε₁ ϱ c₁ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ c₁ ∧
      ∀ (N' K : ℕ) [NeZero N'] (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → 3 ≤ L * N' →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' K)))).dist x y) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin N) ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) :
          unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (fun c x ↦ gaugeAverageKernelOfTower L N' K F k Ω
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                L) N' K U j l)) c x ρ)
          (Cρ * (Fintype.card (Fin 4) * (2 * Fintype.card (Fin 4) + c₁)) * (L ^ 2 * ε)) ∧
        IsCellAverage L k Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L k Ω
            (fun c x ↦ gaugeAverageKernelOfTower L N' K F k Ω
              (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                  (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                  L) N' K U j l)) c x ρ))
          a γ :=
  (eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness N).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL0 hL
      obtain ⟨c₀, c₁, h0, h1, HP2, HP3, HP5, -⟩ := @h hL0 hL
      obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ :=
        HP2.exists_isAveragingKernel_and_isCellAverage_of_plaquette
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) HP3 HP5 h0 h1
          (by norm_num) ρ hCρ hρ hL ha
      exact ⟨γ, ε₁, ϱ, c₁, hγ, hε₁, h1, H⟩

/-- **The cell lower bound of the kernel of the tower of the extended block average from a global
plaquette bound, at the constants of the order of choice** (the second conjunct of
`eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended_of_plaquette`;
`TowerNearIdentity.exists_isCellAverage_of_plaquette` at the joint package
`eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness`, `M₀ = 3`):
`γ, ε₁ > 0` and `ϱ` are chosen after `L`, `rBary`, `εBary` and before the torus. -/
theorem eventuallyChosenAt_exists_isCellAverage_extended_of_plaquette (N : ℕ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N' K : ℕ) [NeZero N'] (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → 3 ≤ L * N' →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' K)))).dist x y) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin N) ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) :
          unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsCellAverage L k Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
        (cellKernelMatrix L k Ω
          (fun c x ↦ gaugeAverageKernelOfTower L N' K F k Ω
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                L) N' K U j l)) c x ρ))
        a γ :=
  (eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness N).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL0 hL
      obtain ⟨c₀, c₁, h0, h1, HP2, HP3, HP5, -⟩ := @h hL0 hL
      exact HP2.exists_isCellAverage_of_plaquette
        (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) HP3 HP5 h0 h1
        (by norm_num) ρ hCρ hρ hL ha

open scoped ComplexOrder in
/-- **Coarse-inverse entry decay for the kernel of the tower of the extended block average on every
periodic volume and every union of cells, at the constants of the order of choice**: for every rank
`N`, every representation `ρ` of `U(N)` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` and every `a > 0` (all
fixed before the order of choice), far enough along the order of choice with the class constant
(`EventuallyChosenAt`), for `L ≥ 2` there are `B₀ ≥ 0`, `β > 0`, `ϱ₀` and `ε₁ > 0`, chosen after
`L`, `rBary`, `εBary` and before the torus, such that on every torus with `3 ≤ L N'`, for every
depth, multiscale geometry separated by `ϱ₀`, choice of contours, field `U` whose plaquettes `p`
are within `ε ℓ(p)^{-2}` of `1` (read through `SU(N) →* U(N)`), `0 ≤ ε ≤ ε₁`, and every union
`S` of cells, the coarse operator `cornerGreenSq` of the cell kernel `Q` of the tower
`finestAverageTower L 𝓜` is invertible with
`‖(cornerGreenSq …)⁻¹ i j‖ √(ℓ(i)^{d+4}) √(ℓ(j)^{d+4}) ≤ B₀ e^{-β ρ_L(i, j)}`. The joint package
`eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness` with
`TowerNearIdentity.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette` at `M₀ = 3`,
`r₀ = 4 (d + 1)`. -/
theorem eventuallyChosenAt_exists_isUnit_and_norm_inv_cornerGreenSq_extended_of_plaquette (N : ℕ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ B₀ β ϱ₀ ε₁ : ℝ, 0 ≤ B₀ ∧ 0 < β ∧ 0 < ε₁ ∧
      ∀ (N' K : ℕ) [NeZero N'] (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N' K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → 3 ≤ L * N' →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' K)))).dist x y) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin N) ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) :
          unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (Fin 4 → ZMod (towerSize L N' K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω
        (fun c x ↦ gaugeAverageKernelOfTower L N' K F k Ω
          (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
            (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
              (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
              L) N' K U j l)) c x ρ)
      IsUnit (cornerGreenSq S L k Ω
        (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a) ∧
      ∀ i j : CornerIndex L k Ω S κ,
      ‖(cornerGreenSq S L k Ω
          (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) Q a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card (Fin 4) + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card (Fin 4) + 4))) ≤
        B₀ * Real.exp (-(β * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' K)))) (L : ℝ) k Ω i.1.1 j.1.1)) :=
  (eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness N).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL0 hL
      obtain ⟨c₀, c₁, h0, h1, HP2, HP3, HP5, -⟩ := @h hL0 hL
      exact HP2.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette
        (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) HP3 HP5 h0 h1
        (by norm_num) ρ hCρ hρ hL ha

/-- **The frames of the tower of the extended block average are uniformly averaging, at the
constants of the order of choice**: for every rank `N`, every representation `ρ` of `U(N)` with
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` and every `a > 0` (fixed before the order of choice), far enough along
the order of choice with the class constant, for `L ≥ 2` there are `γ, ε₁ > 0`, `ϱ` and `c₁ ≥ 0`,
chosen after `L`, `rBary`, `εBary`, such that the frames `contourFrameOfTower` of the tower
`finestAverageTower L 𝓜` (read through `SU(N) →* U(N)`) are uniformly averaging at
`(3, a, γ, ε₁, ϱ, Cρ d (2 d + c₁) L²)`. The joint package
`eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness` with
`TowerNearIdentity.isUniformAveragingFrame`; every theorem stated for a uniformly averaging frame
family applies here. -/
theorem eventuallyChosenAt_exists_isUniformAveragingFrame_extended (N : ℕ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ γ ε₁ ϱ c₁ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ c₁ ∧
        IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) ρ a γ ε₁ ϱ
          (Cρ * (Fintype.card (Fin 4) * (2 * Fintype.card (Fin 4) + c₁)) * L ^ 2)
          (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                L) N' K U j l)) j x ρ) :=
  (eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness N).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL0 hL
      obtain ⟨c₀, c₁, h0, h1, HP2, HP3, HP5, -⟩ := @h hL0 hL
      obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ :=
        HP2.isUniformAveragingFrame (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) HP3 HP5
          h0 h1 (by norm_num) ρ hCρ hρ hL ha
      exact ⟨γ, ε₁, ϱ, c₁, hγ, hε₁, h1, H⟩

/-- **The premises of the abstract block-spin theorems hold together at the tower of the extended
block average**: for every rank `N`, every representation `ρ` of `U(N)` with
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` and every `a > 0` (fixed before the order of choice), far enough along
the order of choice with the class constant, for `L ≥ 2` there are `γ, ε₁ > 0`, `ϱ` and an error
constant `C₀ ≥ 0`, chosen after `L`, `rBary`, `εBary`, such that the frames `contourFrameOfTower`
of the tower `finestAverageTower L 𝓜` (read through `SU(N) →* U(N)`) are uniformly averaging at
`(3, a, γ, ε₁, ϱ, C₀)`. These are the premises `hΦ`, `hγ`, `hε₁`, `hC₀` of every theorem stated
for a uniformly averaging frame family, in one statement (the others, `hCρ` and `hρ`, are the
representation's); `C₀ = Cρ d (2 d + c₁) L²` of
`eventuallyChosenAt_exists_isUniformAveragingFrame_extended`, nonnegative as `Cρ, c₁ ≥ 0`. -/
theorem eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended (N : ℕ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ γ ε₁ ϱ C₀ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧
        IsUniformAveragingFrame L 3 (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) ρ a γ ε₁ ϱ
          C₀
          (fun N' K F U j x ↦ contourFrameOfTower _ L N' K F
            (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary)
                L) N' K U j l)) j x ρ) :=
  (eventuallyChosenAt_exists_isUniformAveragingFrame_extended N ρ hCρ hρ ha).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL0 hL
      obtain ⟨γ, ε₁, ϱ, c₁, hγ, hε₁, hc₁, hΦ⟩ := @h hL0 hL
      have hC₀ : 0 ≤ Cρ * (Fintype.card (Fin 4) * (2 * Fintype.card (Fin 4) + c₁)) *
          (L : ℝ) ^ 2 := by positivity
      exact ⟨γ, ε₁, ϱ, _, hγ, hε₁, hC₀, hΦ⟩

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_isAveragingKernel_and_isCellAverage_extended_of_plaquette

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_isCellAverage_extended_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_isCellAverage_extended_of_plaquette

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_isUnit_and_norm_inv_cornerGreenSq_extended_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_isUnit_and_norm_inv_cornerGreenSq_extended_of_plaquette

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_isUniformAveragingFrame_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_isUniformAveragingFrame_extended

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_nonneg_isUniformAveragingFrame_extended
