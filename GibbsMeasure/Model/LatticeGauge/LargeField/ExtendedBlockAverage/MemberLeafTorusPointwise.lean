/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFramePointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSecondDifference
public
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusEndpoint

/-!
# The pointwise endpoints of the `1`-form Green operator on the leaf's torus

The frame theorem `IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette`
(MultiscaleAveragingFramePointwise.lean: the value and covariant gradient entries of (3.42), p. 397,
of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, REDUCTION on (a'_E); the local part Δ'(U) of
(3.10) does not meet (a'_E) uniformly in k (at the local part of the print's `E`
the constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an `E` with an
averaging gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it), for the operator with the
kernel of a uniformly averaging frame family and the covariant line sums; the premises on `E` named)
on the torus `(ℤ/2L^p)⁴` of the leaf `exists_isBalabanRepresentation_ofAt`, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`, in the form of
`MemberLeafTorusSecondDifference.lean`: the torus read as the tower of depth `k` over `N' = 2
L^{p-k}`, the frame of the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`; the
constants functions of `(L, rBary, εBary)` outside the order of choice; the volume `ν₀ ≤ N'` of the
scalar pointwise bounds discharged at the leaf's levels (`volumeFloor L y + k ≤ p`). AGAINST THE
PRINT, FIRST: the torus in the place of `Ω₀` with Dirichlet conditions, the plaquettes only in the
place of (3.35), the line sums the covariant model (ANOTHER OBJECT than the print's `Q_j(U)` of
(3.15)), the part `Δ' - Δ'_π` of the print's operator a binder `E`.

* `exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended`: the leaf form, with the REGIME of
  every regime-dependent premise of the frame theorem exported: at `ν = min λ λ_K / 4` and
  `μ_P = min (s_B / 2) (δ / 8)`, for every `ϱ ≥ L^{m'₁}`, `μ_P ≤ t ≤ s_B`, `0 ≤ ε ≤ ε_K` and
  `e₀ ≤ K₃⁻¹`, all of them hold together.
* the `example`: the JOINT example at depth `k = 2` with `Ω₂` nonempty and `Ω₁`
  proper, a curved `SU(N)`-field, `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `e₀ = K₃⁻¹`,
  `ν = min λ λ_K / 4`, `μ = min (s_B / 2) (δ / 8) > 0` and the nonzero Hermitian `E` with one
  diagonal entry (`0 < 𝒩_ν(S E S) = e₀`) whose row-to-cell bound (a'_E) holds with
  `v_E = K₃⁻¹ ℓ(0)^{d/2} > 0`: every premise of the leaf form holds together, and the value and
  covariant gradient bounds hold with the theorem's constant `F₀`.
* `exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local`: the leaf form on the FIXED ROUTE
  (the frame theorem
  `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local_of_plaquette`; the part split as
  `E + E_loc`, (a'_E) asked of the averaged part `E` only, the local part `E_loc`
  local with row sums `e`); the regime exports, with every premise above, the smallness of the
  bootstrap with the local part for `0 ≤ e ≤ e_K` and locality `R ≤ 2 d + 2`
  (`bootstrapSmallness_local_le_of_le`).
* the second `example`: its JOINT example at depth `k = 2` with `E = 0` (so (a'_E) holds with
  `v_E = 0`) and the local part `E_loc` the diagonal single `e₀ ℓ(0)⁻²` at the bond `((0, 0), κ₀)`
  (locality `R = 0`, row sums `e = e₀ = min K₃⁻¹ e_K`, both independent of the depth): every
  premise together, the smallness with the local part from the exported regime, and the value
  and covariant gradient bounds of (3.42) hold with the theorem's `F₀`.
* `exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local` and the third `example`: the same leaf
  form and joint example at the three-entry fixed-route frame theorem
  `IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette`: the value, covariant
  gradient and `Δ_U G` entries of (3.42) (entries 1, 2 and 4; PP. 421-422 LABEL: the print states
  the `Δ_U G` entry only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says it does not
  hold for `G`, `G₁` (Theorem 3.12, p. 423); beyond the print at every `E + E_loc ≠ 0`).
* `exists_isHermitian_plaquettePair_local` and the fourth `example`: an OFF-DIAGONAL
  Hermitian local part `E_loc` coupling the bonds `((-e_μ, μ), κ₀)` and `((0, ν'), κ₀)` of one
  plaquette at distinct corners meets the premises on `E_loc` (locality `R ≥ 2 d + 1`, row sums
  `e₀`, `0 < 𝒩_ν(S E_loc S) ≤ e₀`); the joint example of the three-entry leaf form at it, with
  `E = 0` and `R = 2 d + 2`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **The value and covariant gradient of the `1`-form Green operator on the leaf's torus, with the
constants as functions of `(L, rBary, εBary)` and the regime of every frame premise** (the frame
theorem `IsUniformAveragingFrame.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette` at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`; REDUCTION of CMP 99b (3.42),
entries 1, 2 (p. 397; Thm 3.3 p. 399) BY SETTING at the instance; REDUCTION on (a'_E); the local
part Δ'(U) of (3.10) does not meet (a'_E) uniformly in k (RV350, ruling 748: at the local part of
the print's `E` the constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an `E`
with an averaging gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it)): there are functions
`K₃, c_p, δ, c_g, c_K, λ, λ_K, ϱK, εK, s_B` and `ν₀` of `(L, rBary, εBary)` such that, far enough
along the order with the class constant `εᵥ`, for `L ≥ 2`: the bounds on the constants, `ϱK ≤
L^{m'₁}`, `ν₀ ≤ L^{m'₁}`, `εᵥ ≤ εK`, `s_B > 0`; the REGIME: for every `ϱ ≥ L^{m'₁}`, `μ_P ≤ t ≤
s_B`, `0 ≤ ε ≤ εK` and `e₀ ≤ K₃⁻¹`, at `ν = min λ λ_K / 4` and `μ_P = min (s_B / 2) (δ / 8)` every
regime-dependent premise of the frame theorem holds: the rate conditions at `ν`, `4 d L ≤ ϱ`, `t ≤
1/2`, `t ≤ ν/2`, the conjugation budget at `t` (`conjugationBudget_le_of_le`), `0 < μ_P ≤ t`, `8 μ_P
≤ δ`, `2 μ_P ≤ ν`, `(d/2 + 1) θ ≤ μ_P / 4` and the counting condition at `μ_P / 4`
(`Multiscale.bootstrap_rate_conditions_of_one_add_le`) and the smallness of the bootstrap at `ε`
(`bootstrapSmallness_le_of_le`; `εK` is the frame's constant cut down by that smallness, and `1 + 16
d log L / min λ λ_K`, `1 + 16 d log L / μ_P`, `4 d L` are bounds chosen before `m'₁`); and for every
level `k` read by the leaf, every domain sequence `Ω` of the leaf's torus at any cube side `M`,
every `SU(N)`-field `U` in the plaquette class at `ε ≤ εᵥ` and every `E` with `𝒩_ν(S E S) ≤ e₀ ≤
K₃⁻¹` and its row-to-cell bound (a') at the rate `μ`: the two bounds of the frame theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}`, with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j` (the volume `ν₀ ≤ N'` from `ν₀ ≤ L^{m'₁}`, `m'₁ ≤
m'` and `11 + m' + k ≤ p`). Proof: `choose!` on the frame theorem at the package, `s_B` and `εK`
explicit, the proof of `exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended`. The
invertibility `IsUnit T` of the operator is exported (ruling 748, F2). -/
theorem exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended (N : ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (K₃ c_p δ c_g c_K lam lamK ϱK εK sB : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_p L 𝔭.rBary 𝔭.εBary ∧ 0 < δ L 𝔭.rBary 𝔭.εBary ∧
      0 ≤ c_g L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_K L 𝔭.rBary 𝔭.εBary ∧ 0 < lam L 𝔭.rBary 𝔭.εBary ∧
      0 < lamK L 𝔭.rBary 𝔭.εBary ∧ 1 < ϱK L 𝔭.rBary 𝔭.εBary ∧ 0 < εK L 𝔭.rBary 𝔭.εBary ∧
      0 < sB L 𝔭.rBary 𝔭.εBary ∧ ϱK L 𝔭.rBary 𝔭.εBary ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      ((ν₀ L 𝔭.rBary 𝔭.εBary : ℕ) : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ εK L 𝔭.rBary 𝔭.εBary ∧
      𝔭.m₁' ≤ 𝔭.m' ∧
      (∀ ϱ t ε e₀ : ℝ, ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
        min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ t →
        t ≤ sB L 𝔭.rBary 𝔭.εBary → 0 ≤ ε → ε ≤ εK L 𝔭.rBary 𝔭.εBary →
        e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ →
        let ν : ℝ := min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4
        let μ : ℝ := min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)
        0 < ν ∧ 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary ∧ 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary ∧
        Real.log L / (ϱ - 1) ≤ ν ∧ 2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        4 * Fintype.card (Fin 4) * L ≤ ϱ ∧ t ≤ 1 / 2 ∧ t ≤ ν / 2 ∧
        2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀) ≤
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 ∧
        0 < μ ∧ μ ≤ t ∧ 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary ∧ 2 * μ ≤ ν ∧
        ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
        2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) ∧
        c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
            Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2))) ≤ 1 / 2) ∧
      ∀ (p k M N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω → ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε → ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary → 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary →
          Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) +
                    e₀) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 →
      ∀ E : Matrix (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
        (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'))
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ)) * E *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                (layerScale L k Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)
      ∀ vE μ : ℝ, 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary → 2 * μ ≤ ν →
      ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2))) ≤ 1 / 2 →
      (∀ (w : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ → ℂ) (x : Fin 4 →
          ZMod (towerSize L N' k))
          (ν' : Fin 4),
        ‖euclideanField ((diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
            (layerScale L k Ω' b.1.1 : ℂ)) * E *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
                (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
                (layerCorner L k Ω' x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                layerCorner L k Ω' b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q
        (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' k)), layerCorner L k Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : Fin 4 → ZMod (towerSize L N' k)) (ν' : Fin 4),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω' x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' (layerCorner L k Ω'
                x) c)) ∧
      ∀ μ' : Fin 4, ‖euclideanField (torusDiffMatrix Uρ *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω' x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' x) c)) := by
  classical
  choose! K₃ c_p δ c_g c_K lam lamK ϱK εK ν₀ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_pointwise_inv_oneFormOperator_add_le_of_plaquette h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  obtain ⟨sB, hsB⟩ : ∃ sB : ℕ → ℝ → ℝ → ℝ, sB = fun L rB εB ↦
      min (min (1 / 2) (min (lam L rB εB) (lamK L rB εB) / 4 / 2))
        ((K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
            4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
            Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                  Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) *
                      L + 4))) ^ 2 +
                (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK
                    L rB εB) / 4)) ^ 2 *
                  (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                      rB εB) / 4)) +
                (K₃ L rB εB)⁻¹)))) :=
    ⟨_, rfl⟩
  refine ⟨K₃, c_p, δ, c_g, c_K, lam, lamK, ϱK, fun L rB εB ↦ min (εK L rB εB)
      (1 / (2 * (c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L
          rB εB / 8) / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
            Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
                2))) + 1))), sB, ν₀,
    EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  have hν₀ : 0 < min (lam L rB εB) (lamK L rB εB) / 4 := div_pos (lt_min hc2 hc3) four_pos
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
        (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν₀.le))
  have hm₁ : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 *
      Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
              4))) ^ 2 +
        (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
            εB) / 4)) ^ 2 *
          (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB εB)
              / 4)) :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hc1 (layerSumConst_nonneg _ _ _)))
  have hd : (0 : ℝ) < Fintype.card (Fin 4) := by simp
  have hC : 0 < 2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos two_pos hd) (Real.exp_pos 1))
      (mul_nonneg (by positivity) (mul_nonneg hCρ hc5.le)))
      (mul_nonneg hcν (add_nonneg hm₁ (inv_pos.2 hK₃).le))
  have hSB := conjugationBudget_rate_pos hd (sq_nonneg (L : ℝ)) hCρ hc5.le hcν hm₁ hK₃ hν₀
  have hsB0 : 0 < sB L rB εB := by
    rw [hsB]
    exact hSB
  have hsB1 : sB L rB εB ≤ 1 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hsB2 : sB L rB εB ≤ min (lam L rB εB) (lamK L rB εB) / 4 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hsB3 : sB L rB εB ≤ (K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹))) := by
    rw [hsB]
    exact min_le_right _ _
  have hμ0 : 0 < min (sB L rB εB / 2) (δ L rB εB / 8) := lt_min (half_pos hsB0) (div_pos hδ (by
      norm_num))
  have hX : 0 ≤ c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB
      εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) + 2))) :=
    mul_nonneg (mul_nonneg hcp (layerSumConst_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by positivity) hCρ) (Real.exp_pos _).le)
  have hεS : 0 < 1 / (2 * (c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1)) :=
    div_pos one_pos (by linarith only [hX])
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  refine ⟨max (max (max (ϱK L rB εB) (ν₀ L rB εB : ℝ))
        (max (1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L rB εB))
          (1 + 16 * Fintype.card (Fin 4) * Real.log L / (min (sB L rB εB / 2) (δ L rB εB / 8)))))
        (4 * Fintype.card (Fin 4) * (L : ℝ)),
    min (εK L rB εB) (1 / (2 * (c_p L rB εB *
        layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1))),
    lt_min hc5 hεS, fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hϱK1 := (le_max_left _ _).trans ((le_max_left _ _).trans hD1)
  have hν₀1 := (le_max_right _ _).trans ((le_max_left _ _).trans hD1)
  have hνR := (le_max_left _ _).trans ((le_max_right _ _).trans hD1)
  have hμR := (le_max_right _ _).trans ((le_max_right _ _).trans hD1)
  refine ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, lt_min hc5 hεS, hsB0, hϱK1, hν₀1, hev, hm₁',
    fun ϱ t ε e₀ hϱ hμt htB hε hεK he₀ ↦ ?_,
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
  · intro ν μ
    obtain ⟨h1, h2, h3, h4, h5⟩ := rate_conditions_min_div_four_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hc2 hc3 (hνR.trans hϱ)
    obtain ⟨h6, h7⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hμ0 (hμR.trans hϱ)
    have ht0 : 0 ≤ t := hμ0.le.trans hμt
    have hbud := conjugationBudget_le_of_le hd.le (sq_nonneg (L : ℝ)) hCρ hcν
      (hεK.trans (min_le_left _ _)) he₀ ht0 (by linarith only [htB, hsB1]) hC (htB.trans hsB3)
    have hsm := bootstrapSmallness_le_of_le hcp (layerSumConst_nonneg _ _ _) hd.le
      (sq_nonneg (L : ℝ)) hCρ hε (hεK.trans (min_le_right _ _))
    have h8 : t ≤ 1 / 2 := by linarith only [htB, hsB1]
    have h9 : t ≤ min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 / 2 := htB.trans hsB2
    have h10 : 8 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ δ L 𝔭.rBary 𝔭.εBary
        := by
      linarith only [min_le_right (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)]
    have h11 : 2 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤
        min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 := by
      linarith only [min_le_left (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8), hsB2, h1]
    exact ⟨h1, h2, h3, h4, h5, hD2.trans hϱ, h8, h9, hbud, hμ0, hμt, h10, h11, h6, h7, hsm⟩
  subst hN'
  intro Ω' Uρ Φ
  have hkp' := 𝔭.add_le_of_volumeFloor_add_le hguard
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have h4 : 4 * L ^ k ≤ towerSize L (towerSize L 2 (p - k)) k := by
    have hpk : 2 ≤ L ^ (p - k) := hL.trans (Nat.le_self_pow (by omega) L)
    rw [towerSize_eq, towerSize_eq]
    calc 4 * L ^ k = L ^ k * (2 * 2) := by ring
      _ ≤ L ^ k * (L ^ (p - k) * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hpk)
  have hΩ' := hΩ.image_castSite hkp hT
  have hN : ν₀ L 𝔭.rBary 𝔭.εBary ≤ towerSize L 2 (p - k) := by
    have h1 : ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := by exact_mod_cast hν₀1
    rw [towerSize_eq]
    calc ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := h1
      _ ≤ L ^ (p - k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ L ^ (p - k) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 h4 hN ϱ
    (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε ((hεv.trans hev).trans (min_le_left _ _))
        (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the pointwise leaf form, jointly, at depth two, with a nonzero local
Hermitian `E` and its row-to-cell bound (a'_E), every regime premise from the exported regime** (the
JOINT example of rulings 452 and 454 for
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended`; REDUCTION of CMP 99b (3.42), entries
1, 2 (p. 397; Thm 3.3 p. 399) BY SETTING at the instance; REDUCTION on (a'_E); the local part Δ'(U)
of (3.10) does not meet (a'_E) uniformly in k (RV350, ruling 748: at the local part of the print's
`E` the constant `v_E` grows like `ε L^{kd/2}` and `F₀` is linear in `v_E`; only an `E` with an
averaging gain, the print's `Δ'_π` via `G' R D*` (3.120), can meet it)): there are functions `K₃,
c_p, c_g, c_K, s_B` of `(L, rBary, εBary)` (those of the theorem) such that, far enough along the
order of choice with the class constant `εᵥ`, for every `N ≥ 2`, colour `κ₀`, `L ≥ 2` and coupling
`a > 0`, the leaf form applies at the level `k = 2` with `p = volumeFloor L 1 + 2 + m'`, the large
cubes `M = M₁ = L^{m'₁}`, the leaf's separation `ϱ = R₁ = L^{r'₁}`, the domain sequence
`isDomainSequence_univ_cube_cube` (`Ω₂` nonempty, `Ω₁` proper), the contour choice `contourFamily`,
the axial order, `ε = εᵥ`, the one-link curved `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at depth `2`, the rate
`ν = min λ λ_K / 4`, `e₀ = K₃⁻¹`, `t = s_B / 2`, the bootstrap rate `μ = min (s_B / 2) (δ / 8) > 0`,
and the Hermitian `E ≠ 0` with the single diagonal entry `e₀ ℓ(0)⁻²` at the bond `((0, 0), κ₀)` (`0
< 𝒩_ν(S E S) = K₃⁻¹ = e₀`), whose row-to-cell bound (a'_E) holds at the rate `μ` with `v_E = K₃⁻¹
ℓ(0)^{d/2} > 0` (`Multiscale.norm_euclideanField_diagonal_single_mulVec_le`); there the value and
covariant gradient bounds of (3.42) hold with the theorem's constant `F₀`. The hypotheses whose
satisfiability depends on the regime, with the facts that give them: `L^{m'₁} ≤ ϱ` (`m'₁ + 7 ≤ r'₁`,
`eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'`); the rate conditions at `ν`, `4 d L ≤ ϱ`, `t ≤
1/2`, `t ≤ ν/2`, the conjugation budget at `t`, `0 < μ ≤ t`, `8 μ ≤ δ`, `2 μ ≤ ν`, `(d/2 + 1) θ ≤
μ/4`, the counting condition at `μ/4` and the smallness of the bootstrap at `ε = εᵥ` (the exported
regime conjunct, at `ϱ = R₁`, `t = s_B / 2`, `εᵥ ≤ εK`, `e₀ = K₃⁻¹`); the volume `ν₀ ≤ N'` (inside
the leaf form, from `ν₀ ≤ L^{m'₁}` and the leaf's levels); the fit of both cubes in the torus (`r'₁
+ m'₁ + 4 ≤ p`). The invertibility `IsUnit T` of the operator is exported (ruling 748, F2). -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ c_p c_g c_K sB : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (ν μ vE : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (E : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < μ ∧
      μ ≤ sB L 𝔭.rBary 𝔭.εBary / 2 ∧ 0 < vE ∧ towerSize L 2 (p - 2) = N' ∧
      p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      E.IsHermitian ∧ E ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ ∧
      (∀ (w : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ → ℂ) (x : Fin 4 →
          ZMod (towerSize L N' 2))
          (ν' : Fin 4),
        ‖euclideanField ((diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
              (layerScale L 2 Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L 2 Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
                (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
                (layerCorner L 2 Ω' x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
                layerCorner L 2 Ω' b.1.1 = z), ‖w b‖ ^ 2)) ∧
      let t : ℝ := sB L 𝔭.rBary 𝔭.εBary / 2
      let o : List (Fin 4) := Finset.univ.toList
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ o L 2 Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' 2)), layerCorner L 2 Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 2 Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : Fin 4 → ZMod (towerSize L N' 2)) (ν' : Fin 4),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω' (layerCorner L 2 Ω'
                x) c)) ∧
      ∀ μ' : Fin 4, ‖euclideanField (torusDiffMatrix Uρ *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' x) c)) := by
  classical
  obtain ⟨fK₃, fc_p, fδ, fc_g, fc_K, flam, flamK, fϱK, fεK, fsB, fν₀, H⟩ :=
    exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended N ρ hCρ hρ ha
  refine ⟨fK₃, fc_p, fc_g, fc_K, fsB, (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono
    fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_p L 𝔭.rBary 𝔭.εBary = c_p at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize fsB L 𝔭.rBary 𝔭.εBary = sB at HH ⊢
  generalize fδ L 𝔭.rBary 𝔭.εBary = δ at HH
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  generalize fεK L 𝔭.rBary 𝔭.εBary = εK at HH
  obtain ⟨hK₃, -, -, -, -, -, -, -, -, hsB, -, -, hεvK, -, HR, HL⟩ := HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the regime at `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `e₀ = K₃⁻¹`: every frame premise, `ν`, `μ`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hμs : min (sB / 2) (δ / 8) ≤ sB / 2 := min_le_left _ _
  obtain ⟨hν, hνl, hνK, hθ, hcount, h4dL, ht1, htν, hbud, hμ0, hμt, hμδ, hμν, hθμ, hcountμ,
    hsmall⟩ := HR ((L ^ 𝔭.r₁' : ℕ) : ℝ) (sB / 2) εᵥ K₃⁻¹ hϱm hμs (half_le_self hsB.le) hεᵥ.le
    hεvK le_rfl
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, min lam lamK / 4 = ν := ⟨_, rfl⟩
  rw [hνdef] at hν hνl hνK hθ hcount htν hbud hμν
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, min (sB / 2) (δ / 8) = μ := ⟨_, rfl⟩
  rw [hμdef] at hμs hμ0 hμt hμδ hμν hθμ hcountμ hsmall
  -- the local perturbation `E` on the bond `((0, 0), κ₀)`, Hermitian and nonzero, `𝒩(S E S) = K₃⁻¹`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hℓ : 0 < layerScale L 2 Ω' 0 := layerScale_pos (by omega) _
  obtain ⟨E, hE⟩ : ∃ E : Matrix
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ,
      E = diagonal (Pi.single ((0, 0), κ₀) (((K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 : ℝ)) : ℂ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 := div_pos (inv_pos.2 hK₃) (pow_pos hℓ 2)
  have hEH : E.IsHermitian := by
    rw [hE]
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    change star _ = _
    funext b
    rw [Pi.star_apply, Pi.single_apply]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  have hE0 : E ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 ((0, 0), κ₀)) ((0, 0), κ₀)
    rw [hE, diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h1
    exact (Complex.ofReal_ne_zero.2 hc0.ne') h1
  have hw₁ : ∀ y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y
        ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, layerDist_self (Nat.cast_nonneg L), mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hw : ∀ y y', 1 ≤ expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y' :=
    fun y y' ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) y y')
  have hnorm : ‖(layerScale L 2 Ω' 0 : ℂ) * ((K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = K₃⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = K₃⁻¹ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = K₃⁻¹ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  have hSES : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) = K₃⁻¹ := by
    rw [hE, diagonal_mul_diagonal_single_mul_diagonal, l2_blockSchurNorm_diagonal_single hw₁ hw]
    exact hnorm
  -- the row-to-cell bound (a'_E) of `S E S` at the rate `μ`, `v_E = K₃⁻¹ ℓ(0)^{d/2}`
  obtain ⟨vE, hvE⟩ : ∃ vE : ℝ, vE = K₃⁻¹ * √(layerScale L 2 Ω' 0 ^ Fintype.card (Fin 4)) :=
    ⟨_, rfl⟩
  have hvE0 : 0 < vE := by
    rw [hvE]
    exact mul_pos (inv_pos.2 hK₃) (Real.sqrt_pos.2 (pow_pos hℓ _))
  have hEr : ∀ (w : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ →
      ℂ) (x : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))
        (ν' : Fin 4),
      ‖euclideanField ((diagonal (fun b : ((Fin 4 →
          ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
        vE * (√(layerScale L 2 Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
              (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω'
              (layerCorner L 2 Ω' x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((Fin 4 →
                ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
              layerCorner L 2 Ω' b.1.1 = z), ‖w b‖ ^ 2) := by
    intro w x ν'
    rw [hE, diagonal_mul_diagonal_single_mul_diagonal]
    refine norm_euclideanField_diagonal_single_mulVec_le (by omega) μ _ _ ?_ w x ν'
    rw [hvE]
    exact le_of_eq (congrArg (· * √(layerScale L 2 Ω' 0 ^ Fintype.card (Fin 4))) hnorm)
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL K₃⁻¹ (sB / 2) le_rfl
    (half_pos hsB).le ht1 htν hbud E hSES.le vE μ hvE0.le hμ0 hμt hμδ hμν hθμ hcountμ hsmall hEr
  exact ⟨ν, μ, vE, p, towerSize L 2 (p - 2), inferInstance, Ω, U, E, hK₃, hν, hsB, hμ0, hμs, hvE0,
    rfl, hp, hΩds, hΩ2, hΩ1', hU, hne, hEH, hE0, (inv_pos.2 hK₃).trans_eq hSES.symm, hSES.le,
    hEr, key⟩

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **The value and covariant gradient of the `1`-form Green operator on the leaf's torus on the
FIXED ROUTE (the part of the operator split as `E + E_loc`), with the constants as functions of
`(L, rBary, εBary)` and the regime of every frame premise, the local part included** (the frame
theorem `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local_of_plaquette` at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`; the ROUTE FIX of ruling 748; REDUCTION
of CMP 99b (3.42), entries 1, 2 (p. 397; Thm 3.3 p. 399) BY SETTING at the instance; REDUCTION on
(a'_E) for the averaged part `E` only): there are functions `K₃, c_p, δ, c_g, c_K, λ, λ_K, ϱK, εK,
s_B, e_K` and `ν₀` of `(L, rBary, εBary)` such that, far enough along the order with the class
constant `εᵥ`, for `L ≥ 2`: the bounds on the constants of
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended` and `e_K > 0`; the REGIME: for every
`ϱ ≥ L^{m'₁}`, `μ_P ≤ t ≤ s_B`, `0 ≤ ε ≤ εK`, `e₀ ≤ K₃⁻¹`, `0 ≤ e ≤ e_K` and `R ≤ 2 d + 2` (the
locality of the curvature term), at `ν = min λ λ_K / 4` and `μ_P = min (s_B / 2) (δ / 8)`, every
regime-dependent premise of the frame theorem holds, the smallness of the bootstrap with the local
part, `c_p κ_{μ_P/4} (d L² Cρ ε e^{(μ_P/4)(2 d + 2)} + |κ| e e^{(μ_P/4) R}) ≤ 1/2`, included
(`bootstrapSmallness_local_le_of_le`: `εK` is the frame's constant cut down to a quarter share of
the smallness, `e_K` the local part's quarter share); and for every level `k` read by the leaf,
every domain sequence `Ω` of the leaf's torus at any cube side `M`, every `SU(N)`-field `U` in the
plaquette class at `ε ≤ εᵥ`, every averaged part `E` with its row-to-cell bound (a') at the rate
`μ` and every local part `E_loc` (entries only between bonds whose corners are at layer distance at
most `R`, row sums `∑_{b'} ‖E_loc(b, b')‖ ℓ(b')² ≤ e`) with `𝒩_ν(S (E + E_loc) S) ≤ e₀ ≤ K₃⁻¹`:
the bounds (`IsUnit T`, value, covariant gradient) of the frame theorem for `T = G⁻¹ + E + E_loc` on
the torus read as the tower of depth `k` over `N' = 2 L^{p-k}`, with the kernel of the leaf's own
tower, the volume `ν₀ ≤ N'` discharged at the leaf's levels. For the print's local `Δ'(U)` of
(3.10) the premises on `E_loc` are EXPECTED, not proved here (locality `R = 2 d + 2` by
`layerDist_layerCorner_le`, `e ≤ c(d, G) (κ₀ + κ₀²) L²` with `κ₀ = Cρ ε`, so `e ≤ e_K` would be a
condition at fixed `(L, rBary, εBary)` that `εᵥ → 0` along the order can meet); the bridge from the
curvature row (HessianCurvatureRow) to `‖E_loc(b, b')‖` is owed. Proof: that of
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended`, at the fixed-route frame theorem. -/
theorem exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local (N : ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (K₃ c_p δ c_g c_K lam lamK ϱK εK sB eK : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_p L 𝔭.rBary 𝔭.εBary ∧ 0 < δ L 𝔭.rBary 𝔭.εBary ∧
      0 ≤ c_g L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_K L 𝔭.rBary 𝔭.εBary ∧ 0 < lam L 𝔭.rBary 𝔭.εBary ∧
      0 < lamK L 𝔭.rBary 𝔭.εBary ∧ 1 < ϱK L 𝔭.rBary 𝔭.εBary ∧ 0 < εK L 𝔭.rBary 𝔭.εBary ∧
      0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      ϱK L 𝔭.rBary 𝔭.εBary ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      ((ν₀ L 𝔭.rBary 𝔭.εBary : ℕ) : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ εK L 𝔭.rBary 𝔭.εBary ∧
      𝔭.m₁' ≤ 𝔭.m' ∧
      (∀ ϱ t ε e₀ e Rl : ℝ, ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
        min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ t →
        t ≤ sB L 𝔭.rBary 𝔭.εBary → 0 ≤ ε → ε ≤ εK L 𝔭.rBary 𝔭.εBary →
        e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ e → e ≤ eK L 𝔭.rBary 𝔭.εBary →
        Rl ≤ 2 * Fintype.card (Fin 4) + 2 →
        let ν : ℝ := min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4
        let μ : ℝ := min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)
        0 < ν ∧ 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary ∧ 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary ∧
        Real.log L / (ϱ - 1) ≤ ν ∧ 2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        4 * Fintype.card (Fin 4) * L ≤ ϱ ∧ t ≤ 1 / 2 ∧ t ≤ ν / 2 ∧
        2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀) ≤
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 ∧
        0 < μ ∧ μ ≤ t ∧ 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary ∧ 2 * μ ≤ ν ∧
        ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
        2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) ∧
        c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
            Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
            Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2) ∧
      ∀ (p k M N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω → ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε → ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary → 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary →
          Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) +
                    e₀) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 →
      ∀ E Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
        (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'))
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ)) * (E + Eloc) *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                (layerScale L k Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
          (layerCorner L k Ω' b.1.1) (layerCorner L k Ω' b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω' b'.1.1 ^ 2 ≤ e) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)
      ∀ vE μ : ℝ, 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary → 2 * μ ≤ ν →
      ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      (∀ (w : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ → ℂ) (x : Fin 4 →
          ZMod (towerSize L N' k))
          (ν' : Fin 4),
        ‖euclideanField ((diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
            (layerScale L k Ω' b.1.1 : ℂ)) * E *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
                (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
                (layerCorner L k Ω' x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                layerCorner L k Ω' b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q
        (levelLineSumMatrix univ o L k Ω' Uρ) a +
        (E + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' k)), layerCorner L k Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : Fin 4 → ZMod (towerSize L N' k)) (ν' : Fin 4),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω' x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' (layerCorner L k Ω'
                x) c)) ∧
      ∀ μ' : Fin 4, ‖euclideanField (torusDiffMatrix Uρ *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω' x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' x) c)) := by
  classical
  choose! K₃ c_p δ c_g c_K lam lamK ϱK εK ν₀ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_pointwise_inv_add_le_local_of_plaquette h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  obtain ⟨sB, hsB⟩ : ∃ sB : ℕ → ℝ → ℝ → ℝ, sB = fun L rB εB ↦
      min (min (1 / 2) (min (lam L rB εB) (lamK L rB εB) / 4 / 2))
        ((K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
            4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
            Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                  Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) *
                      L + 4))) ^ 2 +
                (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK
                    L rB εB) / 4)) ^ 2 *
                  (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                      rB εB) / 4)) +
                (K₃ L rB εB)⁻¹)))) :=
    ⟨_, rfl⟩
  refine ⟨K₃, c_p, δ, c_g, c_K, lam, lamK, ϱK, fun L rB εB ↦ min (εK L rB εB)
      (1 / (4 * (c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L
          rB εB / 8) / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
            Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
                2))) + 1))), sB,
    fun L rB εB ↦ 1 / (4 * (c_p L rB εB *
        layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) + 1)), ν₀,
    EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  have hν₀ : 0 < min (lam L rB εB) (lamK L rB εB) / 4 := div_pos (lt_min hc2 hc3) four_pos
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
        (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν₀.le))
  have hm₁ : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 *
      Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
              4))) ^ 2 +
        (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
            εB) / 4)) ^ 2 *
          (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB εB)
              / 4)) :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hc1 (layerSumConst_nonneg _ _ _)))
  have hd : (0 : ℝ) < Fintype.card (Fin 4) := by simp
  have hC : 0 < 2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos two_pos hd) (Real.exp_pos 1))
      (mul_nonneg (by positivity) (mul_nonneg hCρ hc5.le)))
      (mul_nonneg hcν (add_nonneg hm₁ (inv_pos.2 hK₃).le))
  have hSB := conjugationBudget_rate_pos hd (sq_nonneg (L : ℝ)) hCρ hc5.le hcν hm₁ hK₃ hν₀
  have hsB0 : 0 < sB L rB εB := by
    rw [hsB]
    exact hSB
  have hsB1 : sB L rB εB ≤ 1 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hsB2 : sB L rB εB ≤ min (lam L rB εB) (lamK L rB εB) / 4 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hsB3 : sB L rB εB ≤ (K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹))) := by
    rw [hsB]
    exact min_le_right _ _
  have hμ0 : 0 < min (sB L rB εB / 2) (δ L rB εB / 8) := lt_min (half_pos hsB0) (div_pos hδ (by
      norm_num))
  have hX : 0 ≤ c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB
      εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) + 2))) :=
    mul_nonneg (mul_nonneg hcp (layerSumConst_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by positivity) hCρ) (Real.exp_pos _).le)
  have hεS : 0 < 1 / (4 * (c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1)) :=
    div_pos one_pos (by linarith only [hX])
  have hY : 0 ≤ c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) :=
    mul_nonneg (mul_nonneg hcp (layerSumConst_nonneg _ _ _))
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have heS : 0 < 1 / (4 * (c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) + 1)) :=
    div_pos one_pos (by linarith only [hY])
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  refine ⟨max (max (max (ϱK L rB εB) (ν₀ L rB εB : ℝ))
        (max (1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L rB εB))
          (1 + 16 * Fintype.card (Fin 4) * Real.log L / (min (sB L rB εB / 2) (δ L rB εB / 8)))))
        (4 * Fintype.card (Fin 4) * (L : ℝ)),
    min (εK L rB εB) (1 / (4 * (c_p L rB εB *
        layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1))),
    lt_min hc5 hεS, fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hϱK1 := (le_max_left _ _).trans ((le_max_left _ _).trans hD1)
  have hν₀1 := (le_max_right _ _).trans ((le_max_left _ _).trans hD1)
  have hνR := (le_max_left _ _).trans ((le_max_right _ _).trans hD1)
  have hμR := (le_max_right _ _).trans ((le_max_right _ _).trans hD1)
  refine ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, lt_min hc5 hεS, hsB0, heS, hϱK1, hν₀1, hev,
    hm₁', fun ϱ t ε e₀ e Rl hϱ hμt htB hε hεK he₀ he heK hRl ↦ ?_,
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
  · intro ν μ
    obtain ⟨h1, h2, h3, h4, h5⟩ := rate_conditions_min_div_four_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hc2 hc3 (hνR.trans hϱ)
    obtain ⟨h6, h7⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hμ0 (hμR.trans hϱ)
    have ht0 : 0 ≤ t := hμ0.le.trans hμt
    have hbud := conjugationBudget_le_of_le hd.le (sq_nonneg (L : ℝ)) hCρ hcν
      (hεK.trans (min_le_left _ _)) he₀ ht0 (by linarith only [htB, hsB1]) hC (htB.trans hsB3)
    have hsm := bootstrapSmallness_local_le_of_le hcp (layerSumConst_nonneg _ _ _) hd.le
      (sq_nonneg (L : ℝ)) hCρ (Nat.cast_nonneg (Fintype.card κ))
      (mul_le_mul_of_nonneg_left hRl (div_nonneg hμ0.le zero_le_four)) hε he
      (hεK.trans (min_le_right _ _)) heK
    have h8 : t ≤ 1 / 2 := by linarith only [htB, hsB1]
    have h9 : t ≤ min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 / 2 := htB.trans hsB2
    have h10 : 8 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ δ L 𝔭.rBary 𝔭.εBary
        := by
      linarith only [min_le_right (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)]
    have h11 : 2 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤
        min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 := by
      linarith only [min_le_left (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8), hsB2, h1]
    exact ⟨h1, h2, h3, h4, h5, hD2.trans hϱ, h8, h9, hbud, hμ0, hμt, h10, h11, h6, h7, hsm⟩
  subst hN'
  intro Ω' Uρ Φ
  have hkp' := 𝔭.add_le_of_volumeFloor_add_le hguard
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have h4 : 4 * L ^ k ≤ towerSize L (towerSize L 2 (p - k)) k := by
    have hpk : 2 ≤ L ^ (p - k) := hL.trans (Nat.le_self_pow (by omega) L)
    rw [towerSize_eq, towerSize_eq]
    calc 4 * L ^ k = L ^ k * (2 * 2) := by ring
      _ ≤ L ^ k * (L ^ (p - k) * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hpk)
  have hΩ' := hΩ.image_castSite hkp hT
  have hN : ν₀ L 𝔭.rBary 𝔭.εBary ≤ towerSize L 2 (p - k) := by
    have h1 : ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := by exact_mod_cast hν₀1
    rw [towerSize_eq]
    calc ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := h1
      _ ≤ L ^ (p - k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ L ^ (p - k) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 h4 hN ϱ
    (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε ((hεv.trans hev).trans (min_le_left _ _))
        (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the fixed-route leaf form, jointly, at depth two, with the averaged part
`E = 0` and a nonzero local Hermitian part `E_loc`, every regime premise from the exported regime**
(the JOINT example of rulings 452 and 454 for
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local`; the ROUTE FIX of ruling 748; REDUCTION
of CMP 99b (3.42), entries 1, 2 (p. 397; Thm 3.3 p. 399) BY SETTING at the instance): there are
functions `K₃, c_p, c_g, c_K, s_B, e_K` of `(L, rBary, εBary)` (those of the theorem) such that, far
enough along the order of choice with the class constant `εᵥ`, for every `N ≥ 2`, colour `κ₀`,
`L ≥ 2` and coupling `a > 0`, the leaf form applies at the data of the joint example of
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended` (level `k = 2`, `Ω₂` nonempty, `Ω₁`
proper, the one-link curved `SU(N)`-field, `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `ν = min λ λ_K / 4`,
`μ = min (s_B / 2) (δ / 8) > 0`) with `e₀ = min K₃⁻¹ e_K > 0`, the averaged part `E = 0` (its
row-to-cell bound (a'_E) with `v_E = 0`) and the local part `E_loc` the Hermitian diagonal single
`e₀ ℓ(0)⁻²` at the bond `((0, 0), κ₀)`: `0 < 𝒩_ν(S (E + E_loc) S) ≤ e₀`, locality `R = 0` and row
sums `e = e₀`, both independent of the depth (the local part is not asked for (a'_E), whose
constant would grow like `ℓ(0)^{d/2}`); there the value and covariant gradient bounds of (3.42) hold
with the theorem's constant `F₀` (with `v_E = 0`). The hypotheses whose satisfiability depends on
the regime, with the facts that give them: `L^{m'₁} ≤ ϱ` (`m'₁ + 7 ≤ r'₁`); every rate, budget and
bootstrap premise, the smallness with the local part included (the exported regime conjunct at `ϱ =
R₁`, `t = s_B / 2`, `ε = εᵥ ≤ εK`, `e₀ ≤ K₃⁻¹`, `e = e₀ ≤ e_K`, `R = 0 ≤ 2 d + 2`); the volume `ν₀
≤ N'` (inside the leaf form); the fit of both cubes in the torus (`r'₁ + m'₁ + 4 ≤ p`). -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ c_p c_g c_K sB eK : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L],
      2 ≤ L →
      ∃ (ν μ e₀ : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < μ ∧
      μ ≤ sB L 𝔭.rBary 𝔭.εBary / 2 ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      e₀ = min (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ (eK L 𝔭.rBary 𝔭.εBary) ∧ 0 < e₀ ∧
      towerSize L 2 (p - 2) = N' ∧ p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      Eloc.IsHermitian ∧ Eloc ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ ∧
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
          (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0) ∧
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀) ∧
      let t : ℝ := sB L 𝔭.rBary 𝔭.εBary / 2
      let o : List (Fin 4) := Finset.univ.toList
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ o L 2 Ω' Uρ) a +
        (0 + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + 0 + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' 2)), layerCorner L 2 Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 2 Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : Fin 4 → ZMod (towerSize L N' 2)) (ν' : Fin 4),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω' (layerCorner L 2 Ω'
                x) c)) ∧
      ∀ μ' : Fin 4, ‖euclideanField (torusDiffMatrix Uρ *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' x) c)) := by
  classical
  obtain ⟨fK₃, fc_p, fδ, fc_g, fc_K, flam, flamK, fϱK, fεK, fsB, feK, fν₀, H⟩ :=
    exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local N ρ hCρ hρ ha
  refine ⟨fK₃, fc_p, fc_g, fc_K, fsB, feK,
    (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_p L 𝔭.rBary 𝔭.εBary = c_p at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize fsB L 𝔭.rBary 𝔭.εBary = sB at HH ⊢
  generalize feK L 𝔭.rBary 𝔭.εBary = eK at HH ⊢
  generalize fδ L 𝔭.rBary 𝔭.εBary = δ at HH
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  generalize fεK L 𝔭.rBary 𝔭.εBary = εK at HH
  obtain ⟨hK₃, -, -, -, -, -, -, -, -, hsB, heK, -, -, hεvK, -, HR, HL⟩ := HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the regime at `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `e₀ = e = min K₃⁻¹ e_K`, `R = 0`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hμs : min (sB / 2) (δ / 8) ≤ sB / 2 := min_le_left _ _
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : ℝ, min K₃⁻¹ eK = e₀ := ⟨_, rfl⟩
  have he₀0 : 0 < e₀ := he₀def ▸ lt_min (inv_pos.2 hK₃) heK
  have he₀K : e₀ ≤ K₃⁻¹ := he₀def ▸ min_le_left _ _
  have he₀e : e₀ ≤ eK := he₀def ▸ min_le_right _ _
  obtain ⟨hν, hνl, hνK, hθ, hcount, h4dL, ht1, htν, hbud, hμ0, hμt, hμδ, hμν, hθμ, hcountμ,
    hsmall⟩ := HR ((L ^ 𝔭.r₁' : ℕ) : ℝ) (sB / 2) εᵥ e₀ e₀ 0 hϱm hμs (half_le_self hsB.le) hεᵥ.le
    hεvK he₀K he₀0.le he₀e (by positivity)
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, min lam lamK / 4 = ν := ⟨_, rfl⟩
  rw [hνdef] at hν hνl hνK hθ hcount htν hbud hμν
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, min (sB / 2) (δ / 8) = μ := ⟨_, rfl⟩
  rw [hμdef] at hμs hμ0 hμt hμδ hμν hθμ hcountμ hsmall
  -- the local part `E_loc` on the bond `((0, 0), κ₀)`: Hermitian, nonzero, `𝒩(S E_loc S) = e₀`,
  -- locality `0`, row sums `e₀`; the averaged part `E = 0`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hℓ : 0 < layerScale L 2 Ω' 0 := layerScale_pos (by omega) _
  obtain ⟨Eloc, hE⟩ : ∃ Eloc : Matrix
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ,
      Eloc = diagonal (Pi.single ((0, 0), κ₀) (((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ)) : ℂ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < e₀ / layerScale L 2 Ω' 0 ^ 2 := div_pos he₀0 (pow_pos hℓ 2)
  have hEH : Eloc.IsHermitian := by
    rw [hE]
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    change star _ = _
    funext b
    rw [Pi.star_apply, Pi.single_apply]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  have hE0 : Eloc ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 ((0, 0), κ₀)) ((0, 0), κ₀)
    rw [hE, diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h1
    exact (Complex.ofReal_ne_zero.2 hc0.ne') h1
  have hw₁ : ∀ y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y
        ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, layerDist_self (Nat.cast_nonneg L), mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hw : ∀ y y', 1 ≤ expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y' :=
    fun y y' ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) y y')
  have hnorm : ‖(layerScale L 2 Ω' 0 : ℂ) * ((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = e₀ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (e₀ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  have hSES : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) = e₀ := by
    rw [zero_add Eloc, hE, diagonal_mul_diagonal_single_mul_diagonal,
      l2_blockSchurNorm_diagonal_single hw₁ hw]
    exact hnorm
  have hsupp : ∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω' (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0 := by
    intro b b' hbb
    by_cases h : b = b'
    · subst h
      exact (layerDist_self (Nat.cast_nonneg L) _).le
    · exact (hbb (by rw [hE]; exact diagonal_apply_ne _ h)).elim
  have hrow : ∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀ := by
    intro b
    have hz : ∀ b' ∈ (univ : Finset (((Fin 4 →
        ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)), b' ≠ b →
        ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 = 0 := fun b' _ hb' ↦ by
      rw [hE, diagonal_apply_ne _ (Ne.symm hb'), norm_zero, zero_mul]
    rw [Finset.sum_eq_single_of_mem b (mem_univ b) hz, hE, diagonal_apply_eq]
    by_cases h : b = ((0, 0), κ₀)
    · subst h
      rw [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      refine le_of_eq ?_
      calc e₀ / layerScale L 2 Ω' 0 ^ 2 * layerScale L 2 Ω' 0 ^ 2
          = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
        _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
    · rw [Pi.single_eq_of_ne h, norm_zero, zero_mul]
      exact he₀0.le
  -- the row-to-cell bound (a'_E) of the averaged part `E = 0`, with `v_E = 0`
  have hEr0 : ∀ (w : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ → ℂ)
      (x : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) (ν' : Fin 4),
      ‖euclideanField ((diagonal (fun b : ((Fin 4 →
          ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) *
          (0 : Matrix (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
            (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
        0 * (√(layerScale L 2 Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
              (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2
              Ω' (layerCorner L 2 Ω' x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((Fin 4 →
                ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
              layerCorner L 2 Ω' b.1.1 = z), ‖w b‖ ^ 2) := by
    intro w x ν'
    have h0 := euclideanField_sub
      (0 : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ → ℂ) 0 (x, ν')
    rw [sub_self, sub_self] at h0
    simp only [Matrix.mul_zero, Matrix.zero_mulVec, h0, norm_zero, zero_mul, le_refl]
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL e₀ (sB / 2) he₀K
    (half_pos hsB).le ht1 htν hbud 0 Eloc hSES.le 0 e₀ he₀0.le hsupp hrow 0 μ le_rfl hμ0 hμt hμδ
    hμν hθμ hcountμ hsmall hEr0
  exact ⟨ν, μ, e₀, p, towerSize L 2 (p - 2), inferInstance, Ω, U, Eloc, hK₃, hν, hsB, hμ0, hμs,
    heK, he₀def.symm, he₀0, rfl, hp, hΩds, hΩ2, hΩ1', hU, hne, hEH, hE0,
    he₀0.trans_eq hSES.symm, hSES.le, hsupp, hrow, key⟩

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **The value, covariant gradient and `Δ_U G` entries of (3.42) for the `1`-form Green operator on
the leaf's torus on the FIXED ROUTE (the part split as `E + E_loc`), with the constants as functions
of `(L, rBary, εBary)` and the regime of every frame premise** (the frame theorem
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette` at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`; the print states the `Δ_U G` entry only
for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (CMP 99b pp. 421-422) and says it does not hold for `G`, `G₁`
(Theorem 3.12, p. 423): that bound goes beyond the print at every `E + E_loc ≠ 0`, ruling 756; the
ROUTE FIX of ruling 748; REDUCTION of CMP 99b (3.42), entries 1, 2 and 4 (p. 397; Thm 3.3 p. 399) BY
SETTING at the instance; REDUCTION on (a'_E) for the averaged part `E` only): the functions, the
bounds on the constants, the exported REGIME conjunct (with the smallness of the bootstrap with the
local part) and the hypotheses of the main clause are those of
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local` (the same choice, the same proof:
`choose!` on the three-entry fixed-route frame theorem at the package, `s_B`, `εK` and `e_K`
explicit, the volume `ν₀ ≤ N'` discharged at the leaf's levels); the conclusion adds to `IsUnit T`
and the value and covariant gradient bounds the bound `‖(Δ₁(U) T⁻¹ f)(x, ν')‖ ≤ F₄ M₀ e^{-(μ/4)
D}` (`Δ₁(U) = ½ curlᴴ curl + D Dᴴ` at the leaf's field, no scale factor; `F₄` carries the local
part through the value bound, `|κ| e e^{(μ/4) R} 2 c_p κ_{μ/4} F₀`). COLLAPSE owed:
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local` is its first conjuncts. -/
theorem exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local (N : ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (K₃ c_p δ c_g c_K lam lamK ϱK εK sB eK : ℕ → ℝ → ℝ → ℝ) (ν₀ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_p L 𝔭.rBary 𝔭.εBary ∧ 0 < δ L 𝔭.rBary 𝔭.εBary ∧
      0 ≤ c_g L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_K L 𝔭.rBary 𝔭.εBary ∧ 0 < lam L 𝔭.rBary 𝔭.εBary ∧
      0 < lamK L 𝔭.rBary 𝔭.εBary ∧ 1 < ϱK L 𝔭.rBary 𝔭.εBary ∧ 0 < εK L 𝔭.rBary 𝔭.εBary ∧
      0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      ϱK L 𝔭.rBary 𝔭.εBary ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      ((ν₀ L 𝔭.rBary 𝔭.εBary : ℕ) : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ εK L 𝔭.rBary 𝔭.εBary ∧
      𝔭.m₁' ≤ 𝔭.m' ∧
      (∀ ϱ t ε e₀ e Rl : ℝ, ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
        min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ t →
        t ≤ sB L 𝔭.rBary 𝔭.εBary → 0 ≤ ε → ε ≤ εK L 𝔭.rBary 𝔭.εBary →
        e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ e → e ≤ eK L 𝔭.rBary 𝔭.εBary →
        Rl ≤ 2 * Fintype.card (Fin 4) + 2 →
        let ν : ℝ := min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4
        let μ : ℝ := min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)
        0 < ν ∧ 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary ∧ 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary ∧
        Real.log L / (ϱ - 1) ≤ ν ∧ 2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        4 * Fintype.card (Fin 4) * L ≤ ϱ ∧ t ≤ 1 / 2 ∧ t ≤ ν / 2 ∧
        2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀) ≤
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 ∧
        0 < μ ∧ μ ≤ t ∧ 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary ∧ 2 * μ ≤ ν ∧
        ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
        2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) ∧
        c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
            Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
            Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2) ∧
      ∀ (p k M N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω → ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε → ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam L 𝔭.rBary 𝔭.εBary → 4 * ν ≤ lamK L 𝔭.rBary 𝔭.εBary →
          Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) +
                    e₀) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 →
      ∀ E Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
        (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'))
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦ layerCorner L k Ω' b.1.1)
          (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ)) * (E + Eloc) *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                (layerScale L k Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
          (layerCorner L k Ω' b.1.1) (layerCorner L k Ω' b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω' b'.1.1 ^ 2 ≤ e) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)
      ∀ vE μ : ℝ, 0 ≤ vE → 0 < μ → μ ≤ t → 8 * μ ≤ δ L 𝔭.rBary 𝔭.εBary → 2 * μ ≤ ν →
      ((Fintype.card (Fin 4) : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card (Fin 4) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      (∀ (w : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ → ℂ) (x : Fin 4 →
          ZMod (towerSize L N' k))
          (ν' : Fin 4),
        ‖euclideanField ((diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
            (layerScale L k Ω' b.1.1 : ℂ)) * E *
            diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
              (layerScale L k Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
          vE * (√(layerScale L k Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
                (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
                (layerCorner L k Ω' x) z)) *
              √(∑ b ∈ univ.filter (fun b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ ↦
                layerCorner L k Ω' b.1.1 = z), ‖w b‖ ^ 2)) →
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q
        (levelLineSumMatrix univ o L k Ω' Uρ) a +
        (E + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + vE + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      let F₄ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + vE) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) *
          (2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' k)), layerCorner L k Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : Fin 4 → ZMod (towerSize L N' k)) (ν' : Fin 4),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω' x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' (layerCorner L k Ω'
                x) c)) ∧
      (∀ μ' : Fin 4, ‖euclideanField (torusDiffMatrix Uρ *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω' x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) Uρ)ᴴ * covariantCurlMatrix (Pi.single · 1) Uρ) +
          torusDiffMatrix Uρ * (torusDiffMatrix Uρ)ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range
          fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' x) c)) := by
  classical
  choose! K₃ c_p δ c_g c_K lam lamK ϱK εK ν₀ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_laplacian_inv_add_le_local_of_plaquette h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  obtain ⟨sB, hsB⟩ : ∃ sB : ℕ → ℝ → ℝ → ℝ, sB = fun L rB εB ↦
      min (min (1 / 2) (min (lam L rB εB) (lamK L rB εB) / 4 / 2))
        ((K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
            4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
            Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
              (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                  Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) *
                      L + 4))) ^ 2 +
                (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK
                    L rB εB) / 4)) ^ 2 *
                  (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                      rB εB) / 4)) +
                (K₃ L rB εB)⁻¹)))) :=
    ⟨_, rfl⟩
  refine ⟨K₃, c_p, δ, c_g, c_K, lam, lamK, ϱK, fun L rB εB ↦ min (εK L rB εB)
      (1 / (4 * (c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L
          rB εB / 8) / 4) *
          (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
            Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
                2))) + 1))), sB,
    fun L rB εB ↦ 1 / (4 * (c_p L rB εB *
        layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) + 1)), ν₀,
    EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  have hν₀ : 0 < min (lam L rB εB) (lamK L rB εB) / 4 := div_pos (lt_min hc2 hc3) four_pos
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
        (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν₀.le))
  have hm₁ : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 *
      Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
              4))) ^ 2 +
        (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
            εB) / 4)) ^ 2 *
          (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB εB)
              / 4)) :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hc1 (layerSumConst_nonneg _ _ _)))
  have hd : (0 : ℝ) < Fintype.card (Fin 4) := by simp
  have hC : 0 < 2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos two_pos hd) (Real.exp_pos 1))
      (mul_nonneg (by positivity) (mul_nonneg hCρ hc5.le)))
      (mul_nonneg hcν (add_nonneg hm₁ (inv_pos.2 hK₃).le))
  have hSB := conjugationBudget_rate_pos hd (sq_nonneg (L : ℝ)) hCρ hc5.le hcν hm₁ hK₃ hν₀
  have hsB0 : 0 < sB L rB εB := by
    rw [hsB]
    exact hSB
  have hsB1 : sB L rB εB ≤ 1 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hsB2 : sB L rB εB ≤ min (lam L rB εB) (lamK L rB εB) / 4 / 2 := by
    rw [hsB]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hsB3 : sB L rB εB ≤ (K₃ L rB εB)⁻¹ / (4 * (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L +
                  4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L
                rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (lam L rB εB) (lamK L rB
                  εB) / 4)) +
            (K₃ L rB εB)⁻¹))) := by
    rw [hsB]
    exact min_le_right _ _
  have hμ0 : 0 < min (sB L rB εB / 2) (δ L rB εB / 8) := lt_min (half_pos hsB0) (div_pos hδ (by
      norm_num))
  have hX : 0 ≤ c_p L rB εB * layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB
      εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) + 2))) :=
    mul_nonneg (mul_nonneg hcp (layerSumConst_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by positivity) hCρ) (Real.exp_pos _).le)
  have hεS : 0 < 1 / (4 * (c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1)) :=
    div_pos one_pos (by linarith only [hX])
  have hY : 0 ≤ c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) :=
    mul_nonneg (mul_nonneg hcp (layerSumConst_nonneg _ _ _))
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have heS : 0 < 1 / (4 * (c_p L rB εB *
      layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card κ * Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 *
          (2 * Fintype.card (Fin 4) + 2))) + 1)) :=
    div_pos one_pos (by linarith only [hY])
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  refine ⟨max (max (max (ϱK L rB εB) (ν₀ L rB εB : ℝ))
        (max (1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L rB εB))
          (1 + 16 * Fintype.card (Fin 4) * Real.log L / (min (sB L rB εB / 2) (δ L rB εB / 8)))))
        (4 * Fintype.card (Fin 4) * (L : ℝ)),
    min (εK L rB εB) (1 / (4 * (c_p L rB εB *
        layerSumConst (Fintype.card (Fin 4)) L (min (sB L rB εB / 2) (δ L rB εB / 8) / 4) *
        (Fintype.card (Fin 4) * (L : ℝ) ^ 2 * Cρ *
          Real.exp (min (sB L rB εB / 2) (δ L rB εB / 8) / 4 * (2 * Fintype.card (Fin 4) +
              2))) + 1))),
    lt_min hc5 hεS, fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hϱK1 := (le_max_left _ _).trans ((le_max_left _ _).trans hD1)
  have hν₀1 := (le_max_right _ _).trans ((le_max_left _ _).trans hD1)
  have hνR := (le_max_left _ _).trans ((le_max_right _ _).trans hD1)
  have hμR := (le_max_right _ _).trans ((le_max_right _ _).trans hD1)
  refine ⟨hK₃, hcp, hδ, hc0, hc1, hc2, hc3, hc4, lt_min hc5 hεS, hsB0, heS, hϱK1, hν₀1, hev,
    hm₁', fun ϱ t ε e₀ e Rl hϱ hμt htB hε hεK he₀ he heK hRl ↦ ?_,
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
  · intro ν μ
    obtain ⟨h1, h2, h3, h4, h5⟩ := rate_conditions_min_div_four_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hc2 hc3 (hνR.trans hϱ)
    obtain ⟨h6, h7⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le
      (d := Fintype.card (Fin 4)) (by simp) hL1 hμ0 (hμR.trans hϱ)
    have ht0 : 0 ≤ t := hμ0.le.trans hμt
    have hbud := conjugationBudget_le_of_le hd.le (sq_nonneg (L : ℝ)) hCρ hcν
      (hεK.trans (min_le_left _ _)) he₀ ht0 (by linarith only [htB, hsB1]) hC (htB.trans hsB3)
    have hsm := bootstrapSmallness_local_le_of_le hcp (layerSumConst_nonneg _ _ _) hd.le
      (sq_nonneg (L : ℝ)) hCρ (Nat.cast_nonneg (Fintype.card κ))
      (mul_le_mul_of_nonneg_left hRl (div_nonneg hμ0.le zero_le_four)) hε he
      (hεK.trans (min_le_right _ _)) heK
    have h8 : t ≤ 1 / 2 := by linarith only [htB, hsB1]
    have h9 : t ≤ min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 / 2 := htB.trans hsB2
    have h10 : 8 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤ δ L 𝔭.rBary 𝔭.εBary
        := by
      linarith only [min_le_right (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8)]
    have h11 : 2 * min (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8) ≤
        min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4 := by
      linarith only [min_le_left (sB L 𝔭.rBary 𝔭.εBary / 2) (δ L 𝔭.rBary 𝔭.εBary / 8), hsB2, h1]
    exact ⟨h1, h2, h3, h4, h5, hD2.trans hϱ, h8, h9, hbud, hμ0, hμt, h10, h11, h6, h7, hsm⟩
  subst hN'
  intro Ω' Uρ Φ
  have hkp' := 𝔭.add_le_of_volumeFloor_add_le hguard
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have h4 : 4 * L ^ k ≤ towerSize L (towerSize L 2 (p - k)) k := by
    have hpk : 2 ≤ L ^ (p - k) := hL.trans (Nat.le_self_pow (by omega) L)
    rw [towerSize_eq, towerSize_eq]
    calc 4 * L ^ k = L ^ k * (2 * 2) := by ring
      _ ≤ L ^ k * (L ^ (p - k) * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hpk)
  have hΩ' := hΩ.image_castSite hkp hT
  have hN : ν₀ L 𝔭.rBary 𝔭.εBary ≤ towerSize L 2 (p - k) := by
    have h1 : ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := by exact_mod_cast hν₀1
    rw [towerSize_eq]
    calc ν₀ L 𝔭.rBary 𝔭.εBary ≤ L ^ 𝔭.m₁' := h1
      _ ≤ L ^ (p - k) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ L ^ (p - k) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 h4 hN ϱ
    (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε ((hεv.trans hev).trans (min_le_left _ _))
        (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the three-entry fixed-route leaf form, jointly, at depth two, with `E = 0`
and a nonzero local Hermitian `E_loc`, every regime premise from the exported regime** (the JOINT
example of rulings 452 and 454 for `exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local`; the
data here (`E = 0`, `E_loc ≠ 0`) the operator is not the print's `G₀` (CMP 99b pp. 421-422) but a
perturbation of it, in the place of the print's `G` (`-Δ'_π` replaced by `E_loc`); the `Δ_U G`
bound here goes BEYOND the print, which states it only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (p. 422)
and says it does not hold for `G`, `G₁` (Theorem 3.12, p. 423); entries 1 and 2 are a REDUCTION
of CMP 99b (3.42) (p. 397; Thm 3.3 p. 399) BY SETTING at the instance; the ROUTE FIX of ruling
748): the data of the joint example of
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local` (level `k = 2`, `Ω₂` nonempty, `Ω₁`
proper, the one-link curved `SU(N)`-field, `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `ν = min λ λ_K / 4`,
`μ = min (s_B / 2) (δ / 8) > 0`, `e₀ = min K₃⁻¹ e_K > 0`, the averaged part `E = 0` with `v_E = 0`,
the local part `E_loc` the Hermitian diagonal single `e₀ ℓ(0)⁻²` at the bond `((0, 0), κ₀)` with
locality `R = 0` and row sums `e = e₀`), every premise of the leaf form together, and there the
value, covariant gradient and `Δ_U G` bounds of (3.42) hold with the theorem's constants `F₀` and
`F₄`. The regime-dependent hypotheses and the facts that give them are those listed for that
example (the exported regime conjunct at `ϱ = R₁`, `t = s_B / 2`, `εᵥ ≤ εK`, `e₀ ≤ K₃⁻¹`, `e = e₀ ≤
e_K`, `R = 0 ≤ 2 d + 2`; the volume inside the leaf form; the fit of both cubes). -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ c_p c_g c_K sB eK : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L],
      2 ≤ L →
      ∃ (ν μ e₀ : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < μ ∧
      μ ≤ sB L 𝔭.rBary 𝔭.εBary / 2 ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      e₀ = min (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ (eK L 𝔭.rBary 𝔭.εBary) ∧ 0 < e₀ ∧
      towerSize L 2 (p - 2) = N' ∧ p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      Eloc.IsHermitian ∧ Eloc ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ ∧
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
          (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0) ∧
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀) ∧
      let t : ℝ := sB L 𝔭.rBary 𝔭.εBary / 2
      let o : List (Fin 4) := Finset.univ.toList
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ o L 2 Ω' Uρ) a +
        (0 + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + 0 + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      let F₄ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + 0) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2)) +
        Fintype.card κ * e₀ * Real.exp (μ / 4 * 0) *
          (2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' 2)), layerCorner L 2 Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 2 Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : Fin 4 → ZMod (towerSize L N' 2)) (ν' : Fin 4),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω' (layerCorner L 2 Ω'
                x) c)) ∧
      (∀ μ' : Fin 4, ‖euclideanField (torusDiffMatrix Uρ *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) Uρ)ᴴ * covariantCurlMatrix (Pi.single · 1) Uρ) +
          torusDiffMatrix Uρ * (torusDiffMatrix Uρ)ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range
          fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' x) c)) := by
  classical
  obtain ⟨fK₃, fc_p, fδ, fc_g, fc_K, flam, flamK, fϱK, fεK, fsB, feK, fν₀, H⟩ :=
    exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local N ρ hCρ hρ ha
  refine ⟨fK₃, fc_p, fc_g, fc_K, fsB, feK,
    (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_p L 𝔭.rBary 𝔭.εBary = c_p at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize fsB L 𝔭.rBary 𝔭.εBary = sB at HH ⊢
  generalize feK L 𝔭.rBary 𝔭.εBary = eK at HH ⊢
  generalize fδ L 𝔭.rBary 𝔭.εBary = δ at HH
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  generalize fεK L 𝔭.rBary 𝔭.εBary = εK at HH
  obtain ⟨hK₃, -, -, -, -, -, -, -, -, hsB, heK, -, -, hεvK, -, HR, HL⟩ := HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the regime at `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `e₀ = e = min K₃⁻¹ e_K`, `R = 0`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hμs : min (sB / 2) (δ / 8) ≤ sB / 2 := min_le_left _ _
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : ℝ, min K₃⁻¹ eK = e₀ := ⟨_, rfl⟩
  have he₀0 : 0 < e₀ := he₀def ▸ lt_min (inv_pos.2 hK₃) heK
  have he₀K : e₀ ≤ K₃⁻¹ := he₀def ▸ min_le_left _ _
  have he₀e : e₀ ≤ eK := he₀def ▸ min_le_right _ _
  obtain ⟨hν, hνl, hνK, hθ, hcount, h4dL, ht1, htν, hbud, hμ0, hμt, hμδ, hμν, hθμ, hcountμ,
    hsmall⟩ := HR ((L ^ 𝔭.r₁' : ℕ) : ℝ) (sB / 2) εᵥ e₀ e₀ 0 hϱm hμs (half_le_self hsB.le) hεᵥ.le
    hεvK he₀K he₀0.le he₀e (by positivity)
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, min lam lamK / 4 = ν := ⟨_, rfl⟩
  rw [hνdef] at hν hνl hνK hθ hcount htν hbud hμν
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, min (sB / 2) (δ / 8) = μ := ⟨_, rfl⟩
  rw [hμdef] at hμs hμ0 hμt hμδ hμν hθμ hcountμ hsmall
  -- the local part `E_loc` on the bond `((0, 0), κ₀)`: Hermitian, nonzero, `𝒩(S E_loc S) = e₀`,
  -- locality `0`, row sums `e₀`; the averaged part `E = 0`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hℓ : 0 < layerScale L 2 Ω' 0 := layerScale_pos (by omega) _
  obtain ⟨Eloc, hE⟩ : ∃ Eloc : Matrix
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ,
      Eloc = diagonal (Pi.single ((0, 0), κ₀) (((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ)) : ℂ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < e₀ / layerScale L 2 Ω' 0 ^ 2 := div_pos he₀0 (pow_pos hℓ 2)
  have hEH : Eloc.IsHermitian := by
    rw [hE]
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    change star _ = _
    funext b
    rw [Pi.star_apply, Pi.single_apply]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  have hE0 : Eloc ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 ((0, 0), κ₀)) ((0, 0), κ₀)
    rw [hE, diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h1
    exact (Complex.ofReal_ne_zero.2 hc0.ne') h1
  have hw₁ : ∀ y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y
        ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, layerDist_self (Nat.cast_nonneg L), mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hw : ∀ y y', 1 ≤ expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y' :=
    fun y y' ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) y y')
  have hnorm : ‖(layerScale L 2 Ω' 0 : ℂ) * ((e₀ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = e₀ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (e₀ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  have hSES : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) = e₀ := by
    rw [zero_add Eloc, hE, diagonal_mul_diagonal_single_mul_diagonal,
      l2_blockSchurNorm_diagonal_single hw₁ hw]
    exact hnorm
  have hsupp : ∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω' (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤ 0 := by
    intro b b' hbb
    by_cases h : b = b'
    · subst h
      exact (layerDist_self (Nat.cast_nonneg L) _).le
    · exact (hbb (by rw [hE]; exact diagonal_apply_ne _ h)).elim
  have hrow : ∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀ := by
    intro b
    have hz : ∀ b' ∈ (univ : Finset (((Fin 4 →
        ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)), b' ≠ b →
        ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 = 0 := fun b' _ hb' ↦ by
      rw [hE, diagonal_apply_ne _ (Ne.symm hb'), norm_zero, zero_mul]
    rw [Finset.sum_eq_single_of_mem b (mem_univ b) hz, hE, diagonal_apply_eq]
    by_cases h : b = ((0, 0), κ₀)
    · subst h
      rw [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      refine le_of_eq ?_
      calc e₀ / layerScale L 2 Ω' 0 ^ 2 * layerScale L 2 Ω' 0 ^ 2
          = e₀ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
        _ = e₀ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
    · rw [Pi.single_eq_of_ne h, norm_zero, zero_mul]
      exact he₀0.le
  -- the row-to-cell bound (a'_E) of the averaged part `E = 0`, with `v_E = 0`
  have hEr0 : ∀ (w : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ → ℂ)
      (x : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) (ν' : Fin 4),
      ‖euclideanField ((diagonal (fun b : ((Fin 4 →
          ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) *
          (0 : Matrix (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
            (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
        0 * (√(layerScale L 2 Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
              (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2
              Ω' (layerCorner L 2 Ω' x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((Fin 4 →
                ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
              layerCorner L 2 Ω' b.1.1 = z), ‖w b‖ ^ 2) := by
    intro w x ν'
    have h0 := euclideanField_sub
      (0 : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ → ℂ) 0 (x, ν')
    rw [sub_self, sub_self] at h0
    simp only [Matrix.mul_zero, Matrix.zero_mulVec, h0, norm_zero, zero_mul, le_refl]
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL e₀ (sB / 2) he₀K
    (half_pos hsB).le ht1 htν hbud 0 Eloc hSES.le 0 e₀ he₀0.le hsupp hrow 0 μ le_rfl hμ0 hμt hμδ
    hμν hθμ hcountμ hsmall hEr0
  exact ⟨ν, μ, e₀, p, towerSize L 2 (p - 2), inferInstance, Ω, U, Eloc, hK₃, hν, hsB, hμ0, hμs,
    heK, he₀def.symm, he₀0, rfl, hp, hΩds, hΩ2, hΩ1', hU, hne, hEH, hE0,
    he₀0.trans_eq hSES.symm, hSES.le, hsupp, hrow, key⟩

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **A nonzero Hermitian local part coupling two bonds of one plaquette at distinct corners,
with the premises of the fixed route on the local part** (the premises on `E_loc` of
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local` and
`exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local` met by an OFF-DIAGONAL `E_loc`): for a
multiscale geometry on `(ℤ/n)^ι` with `L^k < n`, directions `μ, ν'`, a colour `κ₀`, a rate
`ν ≥ 0`, a locality radius `R ≥ 2 #ι + 1` and `e₀ > 0`, the Hermitian matrix
`E_loc = c (single b₁ b₂ 1 + single b₂ b₁ 1)` on the bonds `b₁ = ((-e_μ, μ), κ₀)` and
`b₂ = ((0, ν'), κ₀)` (for `ν' ≠ μ` two bonds of the plaquette at `-e_μ` in the plane `(μ, ν')`),
`c = e₀ / (2 e^{ν R} (ℓ(-e_μ) + ℓ(0))²) > 0`, has a nonzero entry between bonds whose corners
differ (the corner of `-e_μ` has the coordinate `n - 1` rounded down to a multiple of
`L^j ≤ L^k < n`, the corner of `0` is `0`), so it is not local at layer distance `0`
(distinct corners are at positive layer distance, `pow_mul_dist_le_layerDist`); it satisfies
`0 < 𝒩_ν(S E_loc S) ≤ e₀`, its entries lie between corners at layer distance at most `R` (through
the two sites: `d(r(x), x) ≤ #ι` by `layerDist_layerCorner_le` and `d(-e_μ, 0) ≤ ℓ(-e_μ)⁻¹ ≤ 1` by
`layerDist_add_single_le`), and its row sums are `∑_{b'} ‖E_loc(b, b')‖ ℓ(b')² ≤ e₀`. The block
Schur bound: `Matrix.l2_blockSchurNorm_single_le` for each entry, the weight `e^{ν d} ≤ e^{ν R}`. -/
theorem exists_isHermitian_plaquettePair_local {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (hLn : L ^ k < n)
    (μ ν' : ι) (κ₀ : κ) {ν R e₀ : ℝ} (hν : 0 ≤ ν) (hR : 2 * (Fintype.card ι : ℝ) + 1 ≤ R)
    (he₀ : 0 < e₀) :
    ∃ Eloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Eloc.IsHermitian ∧ Eloc ((-Pi.single μ 1, μ), κ₀) ((0, ν'), κ₀) ≠ 0 ∧
      layerCorner L k Ω (-Pi.single μ 1) ≠ layerCorner L k Ω 0 ∧
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * Eloc *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * Eloc *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ ∧
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω b.1.1)
          (layerCorner L k Ω b'.1.1) ≤ R) ∧
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e₀) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hLk : 1 ≤ L ^ k := Nat.one_le_pow k L (by omega)
  -- the corners of `-e_μ` and of `0` differ
  have hv1 : (-1 : ZMod n).val = n - 1 := by
    rw [ZMod.neg_val', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hcorner : layerCorner L k Ω (-Pi.single μ 1 : ι → ZMod n) ≠
      layerCorner L k Ω (0 : ι → ZMod n) := by
    intro h
    have h1 := congrArg ZMod.val (congrFun h μ)
    have e1 : (layerCorner L k Ω (-Pi.single μ 1 : ι → ZMod n) μ).val =
        (n - 1) / L ^ layer k Ω (-Pi.single μ 1 : ι → ZMod n) *
          L ^ layer k Ω (-Pi.single μ 1 : ι → ZMod n) := by
      rw [← hv1]
      have h2 := val_blockCorner L (layer k Ω (-Pi.single μ 1 : ι → ZMod n))
        (-Pi.single μ 1 : ι → ZMod n) μ
      rwa [Pi.neg_apply, Pi.single_eq_same] at h2
    have e2 : (layerCorner L k Ω (0 : ι → ZMod n) μ).val = 0 := by
      have h2 := val_blockCorner L (layer k Ω (0 : ι → ZMod n)) (0 : ι → ZMod n) μ
      rwa [Pi.zero_apply, ZMod.val_zero, Nat.zero_div, zero_mul] at h2
    rw [e1, e2] at h1
    have hLj : L ^ layer k Ω (-Pi.single μ 1 : ι → ZMod n) ≤ L ^ k :=
      Nat.pow_le_pow_right (by omega) (layer_le k Ω _)
    have hj0 : 0 < L ^ layer k Ω (-Pi.single μ 1 : ι → ZMod n) := pow_pos (by omega) _
    have hpos := Nat.mul_pos (Nat.div_pos (show L ^ layer k Ω (-Pi.single μ 1 : ι → ZMod n) ≤
      n - 1 by omega) hj0) hj0
    exact absurd h1 hpos.ne'
  -- the corners are at layer distance at most `2 #ι + 1 ≤ R`
  have hA : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω (-Pi.single μ 1 : ι → ZMod n)) (-Pi.single μ 1) ≤
        Fintype.card ι :=
    layerDist_layerCorner_le hL1 hgeom.nested hgeom.block _
  have hB : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω (0 : ι → ZMod n)) 0 ≤ Fintype.card ι :=
    layerDist_layerCorner_le hL1 hgeom.nested hgeom.block _
  have hB' : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω 0 (layerCorner L k Ω (0 : ι → ZMod n)) ≤ Fintype.card ι :=
    (layerDist_comm hL0 _ _).trans_le hB
  have hC : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (-Pi.single μ 1 : ι → ZMod n) 0 ≤ 1 := by
    have h : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (-Pi.single μ 1 : ι → ZMod n)
        (-Pi.single μ 1 + Pi.single μ 1) ≤ (layerScale L k Ω (-Pi.single μ 1 : ι → ZMod n))⁻¹ :=
      (layerDist_add_single_le hL1 _ μ).1
    rw [neg_add_cancel] at h
    exact h.trans (inv_le_one_of_one_le₀ (one_le_layerScale hL1 _))
  have hT1 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0
    (layerCorner L k Ω (-Pi.single μ 1 : ι → ZMod n)) (-Pi.single μ 1 : ι → ZMod n)
    (layerCorner L k Ω (0 : ι → ZMod n))
  have hT2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0
    (-Pi.single μ 1 : ι → ZMod n) 0 (layerCorner L k Ω (0 : ι → ZMod n))
  have hD12 : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω (-Pi.single μ 1 : ι → ZMod n))
      (layerCorner L k Ω (0 : ι → ZMod n)) ≤ R := by
    linarith only [hT1, hT2, hA, hB', hC, hR]
  have hD21 : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω (0 : ι → ZMod n))
      (layerCorner L k Ω (-Pi.single μ 1 : ι → ZMod n)) ≤ R :=
    (layerDist_comm hL0 _ _).trans_le hD12
  -- the two bonds, the scales, the coefficient `c`
  obtain ⟨B1, hB1⟩ : ∃ B : ((ι → ZMod n) × ι) × κ, B = ((-Pi.single μ 1, μ), κ₀) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B : ((ι → ZMod n) × ι) × κ, B = ((0, ν'), κ₀) := ⟨_, rfl⟩
  have hB1x : B1.1.1 = -Pi.single μ 1 := by rw [hB1]
  have hB2x : B2.1.1 = 0 := by rw [hB2]
  have hb12 : B1 ≠ B2 := fun h ↦ hcorner (by
    have h' := congrArg (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) h
    simp only [hB1x, hB2x] at h'
    exact h')
  have hℓ₁ : 1 ≤ layerScale L k Ω B1.1.1 := one_le_layerScale hL1 _
  have hℓ₂ : 1 ≤ layerScale L k Ω B2.1.1 := one_le_layerScale hL1 _
  have hR0 : 0 ≤ R := by
    have := (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)
    linarith only [this, hR]
  have hW : 1 ≤ Real.exp (ν * R) := Real.one_le_exp (mul_nonneg hν hR0)
  have hP : 0 < 2 * Real.exp (ν * R) *
      (layerScale L k Ω B1.1.1 + layerScale L k Ω B2.1.1) ^ 2 :=
    mul_pos (mul_pos two_pos (Real.exp_pos _)) (pow_pos (by linarith only [hℓ₁, hℓ₂]) 2)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = e₀ / (2 * Real.exp (ν * R) *
      (layerScale L k Ω B1.1.1 + layerScale L k Ω B2.1.1) ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcdef]
    exact div_pos he₀ hP
  have hkey : ∀ X : ℝ, X ≤ 2 * Real.exp (ν * R) *
      (layerScale L k Ω B1.1.1 + layerScale L k Ω B2.1.1) ^ 2 → c * X ≤ e₀ := fun X hX ↦ by
    rw [hcdef, div_mul_eq_mul_div, div_le_iff₀ hP]
    exact mul_le_mul_of_nonneg_left hX he₀.le
  have hXA : 2 * Real.exp (ν * R) * (layerScale L k Ω B1.1.1 * layerScale L k Ω B2.1.1) ≤
      2 * Real.exp (ν * R) * (layerScale L k Ω B1.1.1 + layerScale L k Ω B2.1.1) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith only [hℓ₁, hℓ₂]
  have hXB : layerScale L k Ω B1.1.1 ^ 2 + layerScale L k Ω B2.1.1 ^ 2 ≤
      2 * Real.exp (ν * R) * (layerScale L k Ω B1.1.1 + layerScale L k Ω B2.1.1) ^ 2 := by
    have h1 : layerScale L k Ω B1.1.1 ^ 2 + layerScale L k Ω B2.1.1 ^ 2 ≤
        (layerScale L k Ω B1.1.1 + layerScale L k Ω B2.1.1) ^ 2 := by
      nlinarith only [hℓ₁, hℓ₂]
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hW]))
  -- the matrix
  obtain ⟨Eloc, hE⟩ : ∃ Eloc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Eloc = single B1 B2 (c : ℂ) + single B2 B1 (c : ℂ) := ⟨_, rfl⟩
  have hEH : Eloc.IsHermitian := by
    have hc : star (c : ℂ) = c := Complex.conj_ofReal c
    rw [Matrix.IsHermitian, hE, conjTranspose_add, conjTranspose_single, conjTranspose_single, hc,
      add_comm]
  have hE12 : Eloc B1 B2 ≠ 0 := by
    rw [hE, Matrix.add_apply, single_apply_same,
      single_apply_of_row_ne (Ne.symm hb12) B1 B2 (c : ℂ), add_zero]
    exact Complex.ofReal_ne_zero.2 hc0.ne'
  -- locality
  have hsupp : ∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω b.1.1)
      (layerCorner L k Ω b'.1.1) ≤ R := by
    intro b b' hbb
    by_cases h1 : b = B1 ∧ b' = B2
    · rw [h1.1, h1.2, hB1x, hB2x]
      exact hD12
    · by_cases h2 : b = B2 ∧ b' = B1
      · rw [h2.1, h2.2, hB1x, hB2x]
        exact hD21
      · exfalso
        apply hbb
        rw [hE, Matrix.add_apply,
          single_apply_of_ne B1 B2 (c : ℂ) b b' (fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩),
          single_apply_of_ne B2 B1 (c : ℂ) b b' (fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩), add_zero]
  -- row sums
  have hsn : ∀ (i j a a' : ((ι → ZMod n) × ι) × κ) (z : ℂ), ‖single i j z a a'‖ ≤ ‖z‖ := by
    intro i j a a' z
    rw [single_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg z
  have hsum : ∀ (i j b : ((ι → ZMod n) × ι) × κ) (z : ℂ),
      ∑ b', ‖single i j z b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤
        ‖z‖ * layerScale L k Ω j.1.1 ^ 2 := by
    intro i j b z
    have hz : ∀ b' ∈ (univ : Finset (((ι → ZMod n) × ι) × κ)), b' ≠ j →
        ‖single i j z b b'‖ * layerScale L k Ω b'.1.1 ^ 2 = 0 := fun b' _ hb' ↦ by
      rw [single_apply_of_col_ne i b (Ne.symm hb') z, norm_zero, zero_mul]
    rw [sum_eq_single_of_mem j (mem_univ j) hz]
    exact mul_le_mul_of_nonneg_right (hsn i j b j z) (sq_nonneg _)
  have hrow : ∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e₀ := by
    intro b
    calc ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2
        ≤ ∑ b', (‖single B1 B2 (c : ℂ) b b'‖ * layerScale L k Ω b'.1.1 ^ 2 +
            ‖single B2 B1 (c : ℂ) b b'‖ * layerScale L k Ω b'.1.1 ^ 2) := by
          refine sum_le_sum fun b' _ ↦ ?_
          rw [← add_mul, hE, Matrix.add_apply]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (sq_nonneg _)
      _ = ∑ b', ‖single B1 B2 (c : ℂ) b b'‖ * layerScale L k Ω b'.1.1 ^ 2 +
            ∑ b', ‖single B2 B1 (c : ℂ) b b'‖ * layerScale L k Ω b'.1.1 ^ 2 := sum_add_distrib
      _ ≤ ‖(c : ℂ)‖ * layerScale L k Ω B2.1.1 ^ 2 + ‖(c : ℂ)‖ * layerScale L k Ω B1.1.1 ^ 2 :=
          add_le_add (hsum B1 B2 b c) (hsum B2 B1 b c)
      _ = c * (layerScale L k Ω B1.1.1 ^ 2 + layerScale L k Ω B2.1.1 ^ 2) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
          ring
      _ ≤ e₀ := hkey _ hXB
  -- the block Schur norm of `S E_loc S`
  obtain ⟨w, hwdef⟩ : ∃ w : (ι → ZMod n) → (ι → ZMod n) → NNReal, w = expWeight ν (layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) :=
    ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ pr : ((ι → ZMod n) × ι) × κ → (ι → ZMod n),
      pr = fun b ↦ layerCorner L k Ω b.1.1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      S = diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) := ⟨_, rfl⟩
  have hDS : ∀ (i j : ((ι → ZMod n) × ι) × κ) (z : ℂ), S * single i j z * S =
      single i j ((layerScale L k Ω i.1.1 : ℂ) * z * (layerScale L k Ω j.1.1 : ℂ)) := by
    intro i j z
    rw [hS]
    ext a a'
    simp only [mul_diagonal, diagonal_mul, single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · rw [mul_zero, zero_mul]
  have hSES : S * Eloc * S =
      single B1 B2 ((layerScale L k Ω B1.1.1 : ℂ) * c * (layerScale L k Ω B2.1.1 : ℂ)) +
        single B2 B1 ((layerScale L k Ω B2.1.1 : ℂ) * c * (layerScale L k Ω B1.1.1 : ℂ)) := by
    rw [hE, Matrix.mul_add, Matrix.add_mul, hDS, hDS]
  have hz : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' → ‖(s : ℂ) * (c : ℂ) * (s' : ℂ)‖ = s * c * s' :=
    fun s s' hs hs' ↦ by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg hs hc0.le) hs')]
  have hn1 := hz _ _ (zero_le_one.trans hℓ₁) (zero_le_one.trans hℓ₂)
  have hn2 := hz _ _ (zero_le_one.trans hℓ₂) (zero_le_one.trans hℓ₁)
  have hwR : ∀ y y', layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y y' ≤ R → (w y y' : ℝ) ≤ Real.exp (ν * R) :=
    fun y y' h ↦ by
      rw [hwdef, coe_expWeight]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hν)
  have hw12 : (w (pr B1) (pr B2) : ℝ) ≤ Real.exp (ν * R) := by
    refine hwR _ _ ?_
    simp only [hpr, hB1x, hB2x]
    exact hD12
  have hw21 : (w (pr B2) (pr B1) : ℝ) ≤ Real.exp (ν * R) := by
    refine hwR _ _ ?_
    simp only [hpr, hB1x, hB2x]
    exact hD21
  have hn0₁ : 0 ≤ layerScale L k Ω B1.1.1 * c * layerScale L k Ω B2.1.1 :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hℓ₁) hc0.le) (zero_le_one.trans hℓ₂)
  have hn0₂ : 0 ≤ layerScale L k Ω B2.1.1 * c * layerScale L k Ω B1.1.1 :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hℓ₂) hc0.le) (zero_le_one.trans hℓ₁)
  have hNle : (blockSchurNorm w pr pr (S * Eloc * S) : ℝ) ≤ e₀ := by
    have hadd := l2_blockSchurNorm_add_le (w := w) pr pr
      (single B1 B2 ((layerScale L k Ω B1.1.1 : ℂ) * c * (layerScale L k Ω B2.1.1 : ℂ)))
      (single B2 B1 ((layerScale L k Ω B2.1.1 : ℂ) * c * (layerScale L k Ω B1.1.1 : ℂ)))
    have h1 := l2_blockSchurNorm_single_le w pr pr B1 B2
      ((layerScale L k Ω B1.1.1 : ℂ) * c * (layerScale L k Ω B2.1.1 : ℂ))
    have h2 := l2_blockSchurNorm_single_le w pr pr B2 B1
      ((layerScale L k Ω B2.1.1 : ℂ) * c * (layerScale L k Ω B1.1.1 : ℂ))
    rw [hSES]
    calc (blockSchurNorm w pr pr
          (single B1 B2 ((layerScale L k Ω B1.1.1 : ℂ) * c * (layerScale L k Ω B2.1.1 : ℂ)) +
            single B2 B1 ((layerScale L k Ω B2.1.1 : ℂ) * c *
              (layerScale L k Ω B1.1.1 : ℂ))) : ℝ)
        ≤ (blockSchurNorm w pr pr
          (single B1 B2 ((layerScale L k Ω B1.1.1 : ℂ) * c * (layerScale L k Ω B2.1.1 : ℂ))) :
            ℝ) + (blockSchurNorm w pr pr (single B2 B1 ((layerScale L k Ω B2.1.1 : ℂ) * c *
              (layerScale L k Ω B1.1.1 : ℂ))) : ℝ) := by exact_mod_cast hadd
      _ ≤ (w (pr B1) (pr B2) : ℝ) * (layerScale L k Ω B1.1.1 * c * layerScale L k Ω B2.1.1) +
            (w (pr B2) (pr B1) : ℝ) * (layerScale L k Ω B2.1.1 * c * layerScale L k Ω B1.1.1) := by
          rw [← hn1, ← hn2]
          exact add_le_add h1 h2
      _ ≤ Real.exp (ν * R) * (layerScale L k Ω B1.1.1 * c * layerScale L k Ω B2.1.1) +
            Real.exp (ν * R) * (layerScale L k Ω B2.1.1 * c * layerScale L k Ω B1.1.1) :=
          add_le_add (mul_le_mul_of_nonneg_right hw12 hn0₁) (mul_le_mul_of_nonneg_right hw21 hn0₂)
      _ = c * (2 * Real.exp (ν * R) * (layerScale L k Ω B1.1.1 * layerScale L k Ω B2.1.1)) := by
          ring
      _ ≤ e₀ := hkey _ hXA
  have hpos : (0 : ℝ) < blockSchurNorm w pr pr (S * Eloc * S) := by
    have hw1 : ∀ y y', 1 ≤ w y y' := fun y y' ↦ by
      rw [hwdef]
      exact one_le_expWeight hν (layerDist_nonneg hL0 y y')
    have h1 := l2_opNorm_le_blockSchurNorm hw1 pr pr (S * Eloc * S)
    have h2 := norm_apply_le_l2_opNorm (S * Eloc * S) B1 B2
    have h3 : (S * Eloc * S) B1 B2 =
        (layerScale L k Ω B1.1.1 : ℂ) * c * (layerScale L k Ω B2.1.1 : ℂ) := by
      rw [hSES, Matrix.add_apply, single_apply_same, single_apply_of_row_ne (Ne.symm hb12) B1 B2,
        add_zero]
    rw [h3, hn1] at h2
    have h4 : 0 < layerScale L k Ω B1.1.1 * c * layerScale L k Ω B2.1.1 :=
      mul_pos (mul_pos (zero_lt_one.trans_le hℓ₁) hc0) (zero_lt_one.trans_le hℓ₂)
    exact h4.trans_le (h2.trans h1)
  subst hwdef hpr hS hB1 hB2
  exact ⟨Eloc, hEH, hE12, hcorner, hpos, hNle, hsupp, hrow⟩

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the three-entry fixed-route leaf form, jointly, at depth two, with `E = 0`
and an OFF-DIAGONAL local part `E_loc` coupling two bonds of one plaquette at distinct corners,
at locality `R = 2 d + 2`** (the JOINT example of rulings 452 and 454 for
`exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local`, whose premises are those of
`exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local`, at a local part that is not local at
layer distance `0` (RV357 BS-F2); at the data here (`E = 0`,
`E_loc ≠ 0`) the operator is not the print's `G₀` (CMP 99b pp. 421-422) but a perturbation of it,
in the place of the print's `G` (`-Δ'_π` replaced by `E_loc`); the `Δ_U G` bound here goes BEYOND
the print, which states it only for `G₀ = (Δ + DRD* + Q*aQ)⁻¹` (p. 422) and says it does not hold
for `G`, `G₁` (Theorem 3.12, p. 423); entries 1 and 2 are a REDUCTION of CMP 99b (3.42)
(p. 397; Thm 3.3 p. 399) BY SETTING at the instance): the data
of the joint example with the diagonal local part (level `k = 2`, `Ω₂` nonempty, `Ω₁` proper, the
one-link curved `SU(N)`-field, `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `ν = min λ λ_K / 4`,
`μ = min (s_B / 2) (δ / 8) > 0`, `e₀ = min K₃⁻¹ e_K > 0`, the averaged part `E = 0` with
`v_E = 0`) and the local part `E_loc` of `exists_isHermitian_plaquettePair_local` on the bonds
`((-e₀, 0), κ₀)` and `((0, 1), κ₀)` of the plaquette at `-e₀` in the plane `(0, 1)`: Hermitian, a
nonzero entry between bonds whose corners differ, `0 < 𝒩_ν(S E_loc S) ≤ e₀`, locality
`R = 2 d + 2` and row sums `e = e₀` (both independent of the depth); every premise of the leaf
form holds together, and there the value, covariant gradient and `Δ_U G` bounds of (3.42) hold
with the theorem's constants `F₀` and `F₄` (in `F₄` the factor `e^{(μ/4)(2 d + 2)}`). The
regime-dependent hypotheses and the facts that give them: the exported regime conjunct at
`ϱ = R₁`, `t = s_B / 2`, `εᵥ ≤ εK`, `e₀ ≤ K₃⁻¹`, `e = e₀ ≤ e_K` and `R = 2 d + 2` (the largest
locality the regime allows); the volume inside the leaf form; the fit of both cubes; `L² < 2 L^p`
for the distinct corners. -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ c_p c_g c_K sB eK : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L],
      2 ≤ L →
      ∃ (ν μ e₀ : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (Eloc : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧ 0 < μ ∧
      μ ≤ sB L 𝔭.rBary 𝔭.εBary / 2 ∧ 0 < eK L 𝔭.rBary 𝔭.εBary ∧
      e₀ = min (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ (eK L 𝔭.rBary 𝔭.εBary) ∧ 0 < e₀ ∧
      towerSize L 2 (p - 2) = N' ∧ p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      Eloc.IsHermitian ∧ Eloc ((-Pi.single 0 1, 0), κ₀) ((0, 1), κ₀) ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      layerCorner L 2 Ω' (-Pi.single 0 1) ≠ layerCorner L 2 Ω' 0 ∧
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ ∧
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
          (layerCorner L 2 Ω' b.1.1) (layerCorner L 2 Ω' b'.1.1) ≤
            2 * Fintype.card (Fin 4) + 2) ∧
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L 2 Ω' b'.1.1 ^ 2 ≤ e₀) ∧
      let t : ℝ := sB L 𝔭.rBary 𝔭.εBary / 2
      let o : List (Fin 4) := Finset.univ.toList
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ o L 2 Ω' Uρ) a +
        (0 + Eloc).submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + 0 + a) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2))
      let F₄ : ℝ := 1 + √(Fintype.card (Fin 4)) * (2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ * Real.exp (2 *
          Fintype.card (Fin 4) * t)) *
          (8 * Fintype.card (Fin 4) * a * Real.exp (2 * μ * (4 * Fintype.card (Fin 4) * L + 4)) +
            c_p L 𝔭.rBary 𝔭.εBary * √((L : ℝ) ^ (Fintype.card (Fin 4) + 4)) *
            (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) *
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) *
            layerSumConst (Fintype.card (Fin 4)) L μ ^ 2 + 0) *
          layerSumConst (Fintype.card (Fin 4)) L (μ / 2) * √((L : ℝ) ^ (Fintype.card (Fin 4) + 2)) +
        Fintype.card κ * e₀ * Real.exp (μ / 4 * (2 * Fintype.card (Fin 4) + 2)) *
          (2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : Fin 4 → ZMod (towerSize L N' 2)), layerCorner L 2 Ω' c = c →
      ∀ f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 2 Ω' i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : Fin 4 → ZMod (towerSize L N' 2)) (ν' : Fin 4),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω' (layerCorner L 2 Ω'
                x) c)) ∧
      (∀ μ' : Fin 4, ‖euclideanField (torusDiffMatrix Uρ *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L (μ / 4) * (F₀ * M₀) *
          layerScale L 2 Ω' x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) Uρ)ᴴ * covariantCurlMatrix (Pi.single · 1) Uρ) +
          torusDiffMatrix Uρ * (torusDiffMatrix Uρ)ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range
          fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'
            (layerCorner L 2 Ω' x) c)) := by
  classical
  obtain ⟨fK₃, fc_p, fδ, fc_g, fc_K, flam, flamK, fϱK, fεK, fsB, feK, fν₀, H⟩ :=
    exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local N ρ hCρ hρ ha
  refine ⟨fK₃, fc_p, fc_g, fc_K, fsB, feK,
    (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_p L 𝔭.rBary 𝔭.εBary = c_p at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize fsB L 𝔭.rBary 𝔭.εBary = sB at HH ⊢
  generalize feK L 𝔭.rBary 𝔭.εBary = eK at HH ⊢
  generalize fδ L 𝔭.rBary 𝔭.εBary = δ at HH
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  generalize fεK L 𝔭.rBary 𝔭.εBary = εK at HH
  obtain ⟨hK₃, -, -, -, -, -, -, -, -, hsB, heK, -, -, hεvK, -, HR, HL⟩ := HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the regime at `ϱ = R₁`, `t = s_B / 2`, `ε = εᵥ`, `e₀ = e = min K₃⁻¹ e_K`, `R = 2 d + 2`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hμs : min (sB / 2) (δ / 8) ≤ sB / 2 := min_le_left _ _
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : ℝ, min K₃⁻¹ eK = e₀ := ⟨_, rfl⟩
  have he₀0 : 0 < e₀ := he₀def ▸ lt_min (inv_pos.2 hK₃) heK
  have he₀K : e₀ ≤ K₃⁻¹ := he₀def ▸ min_le_left _ _
  have he₀e : e₀ ≤ eK := he₀def ▸ min_le_right _ _
  obtain ⟨hν, hνl, hνK, hθ, hcount, h4dL, ht1, htν, hbud, hμ0, hμt, hμδ, hμν, hθμ, hcountμ,
    hsmall⟩ := HR ((L ^ 𝔭.r₁' : ℕ) : ℝ) (sB / 2) εᵥ e₀ e₀ (2 * Fintype.card (Fin 4) + 2) hϱm
    hμs (half_le_self hsB.le) hεᵥ.le hεvK he₀K he₀0.le he₀e le_rfl
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, min lam lamK / 4 = ν := ⟨_, rfl⟩
  rw [hνdef] at hν hνl hνK hθ hcount htν hbud hμν
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, min (sB / 2) (δ / 8) = μ := ⟨_, rfl⟩
  rw [hμdef] at hμs hμ0 hμt hμδ hμν hθμ hcountμ hsmall
  -- the local part `E_loc`: the off-diagonal pair on the bonds `((-e₀, 0), κ₀)`, `((0, 1), κ₀)` of
  -- the plaquette at `-e₀` in the plane `(0, 1)`, at distinct corners: locality `2 d + 2`, row sums
  -- `e₀`, `0 < 𝒩(S E_loc S) ≤ e₀`; the averaged part `E = 0`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hgeom' : IsMultiscaleGeometry L 2 Ω' := by
    rw [hΩ']
    exact (hΩds.image_castSite (show 2 ≤ p by omega)
      (towerSize_towerSize_sub (show 2 ≤ p by omega)).symm).isMultiscaleGeometry
  have hLn : L ^ 2 < towerSize L (towerSize L 2 (p - 2)) 2 := by
    rw [towerSize_eq, towerSize_eq]
    have h1 : 0 < L ^ 2 := pow_pos (by omega) 2
    have h2 : 1 ≤ L ^ (p - 2) := Nat.one_le_pow _ _ (by omega)
    exact lt_mul_of_one_lt_right h1 (by omega)
  obtain ⟨Eloc, hEH, hE12, hcorner, hpos, hSES, hsupp, hrow⟩ :=
    exists_isHermitian_plaquettePair_local hgeom' hLn (0 : Fin 4) 1 κ₀ hν.le
      (by norm_num : 2 * (Fintype.card (Fin 4) : ℝ) + 1 ≤ 2 * Fintype.card (Fin 4) + 2) he₀0
  have hSES0 : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ := by
    rw [zero_add Eloc]
    exact hSES
  have hpos0 : (0 : ℝ) < blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * (0 + Eloc) *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) := by
    rw [zero_add Eloc]
    exact hpos
  -- the row-to-cell bound (a'_E) of the averaged part `E = 0`, with `v_E = 0`
  have hEr0 : ∀ (w : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ → ℂ)
      (x : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) (ν' : Fin 4),
      ‖euclideanField ((diagonal (fun b : ((Fin 4 →
          ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) *
          (0 : Matrix (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
            (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ) *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) *ᵥ w) (x, ν')‖ ≤
        0 * (√(layerScale L 2 Ω' x ^ Fintype.card (Fin 4)))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
              (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2
              Ω' (layerCorner L 2 Ω' x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((Fin 4 →
                ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
              layerCorner L 2 Ω' b.1.1 = z), ‖w b‖ ^ 2) := by
    intro w x ν'
    have h0 := euclideanField_sub
      (0 : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ → ℂ) 0 (x, ν')
    rw [sub_self, sub_self] at h0
    simp only [Matrix.mul_zero, Matrix.zero_mulVec, h0, norm_zero, zero_mul, le_refl]
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL e₀ (sB / 2) he₀K
    (half_pos hsB).le ht1 htν hbud 0 Eloc hSES0 (2 * Fintype.card (Fin 4) + 2) e₀ he₀0.le hsupp
    hrow 0 μ le_rfl hμ0 hμt hμδ hμν hθμ hcountμ hsmall hEr0
  exact ⟨ν, μ, e₀, p, towerSize L 2 (p - 2), inferInstance, Ω, U, Eloc, hK₃, hν, hsB, hμ0, hμs,
    heK, he₀def.symm, he₀0, rfl, hp, hΩds, hΩ2, hΩ1', hU, hne, hEH, hE12,
    hcorner, hpos0, hSES0, hsupp, hrow, key⟩

end LatticeGauge

/-- info:
'LatticeGauge.exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_fun_eventuallyChosenAt_pointwise_inv_add_le_extended

/-- info:
'LatticeGauge.exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_fun_eventuallyChosenAt_pointwise_inv_add_le_local

/-- info:
'LatticeGauge.exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_fun_eventuallyChosenAt_laplacian_inv_add_le_local

/-- info:
'LatticeGauge.exists_isHermitian_plaquettePair_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_isHermitian_plaquettePair_local
