/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSecondDifference
public
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusEndpoint

/-!
# The second covariant differences of the `1`-form Green operator on the leaf's torus

The frame theorem
`IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette`
(MultiscaleAveragingFrameSecondDifference.lean: entries 4 and 6 of (3.46), printed in `L²` norms,
p. 398, of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, reductions by setting only, for the
operator with the kernel of a uniformly averaging frame family and the covariant line sums, every
premise discharged) on the torus `(ℤ/2L^p)⁴` of the leaf `exists_isBalabanRepresentation_ofAt`, at
the package `eventually_exists_nonneg_isUniformAveragingFrame_extended`, in the form of
`MemberLeafTorusEndpoint.lean`: the torus read as the tower of depth `k` over `N' = 2 L^{p-k}`, the
frame of the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`; every guard on the
constants discharged; the constants functions of `(L, rBary, εBary)` outside the order of choice.
AGAINST THE PRINT, FIRST: the torus in the place of `Ω₀` with Dirichlet conditions, the plaquettes
only in the place of (3.35), the line sums the covariant model (ANOTHER OBJECT than the print's
`Q_j(U)` of (3.15)).

* `exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended`: the leaf form, with the regime of
  the conjugation budget at the rate `t₀ + log L / (ϱ - 1)` (REGIME-DEPENDENT) exported: a function
  `s_B > 0` of `(L, rBary, εBary)` with, far enough along the order, the budget met at the rate `ν₀
  = min λ λ_K / 4` for every `ϱ ≥ L^{m'₁}`, `0 ≤ t₀ ≤ s_B / 2`, `ε ≤ ε_K`, `e₀ ≤ K₃⁻¹` (`1 + 2 log L
  / s_B ≤ L^{m'₁}` and `4 d L ≤ L^{m'₁}` are bounds chosen before `m'₁`; the regime conjunct also
  exports `4 d L ≤ ϱ`, ruling 748 F3).
* the `example`: the JOINT example (rulings 452, 454) at depth `k = 2` with `Ω₂` nonempty and `Ω₁`
  proper, a curved `SU(N)`-field, the nonzero Hermitian `E` with one diagonal entry and
  `0 < 𝒩_ν(S E S) = e₀ = K₃⁻¹`, `ν = min λ λ_K / 4`, `ϱ = R₁ = L^{r'₁}`, `t₀ = s_B / 2 > 0`: every
  premise of the leaf form holds together, the budget at `t₀ + log L / (ϱ - 1)` from the exported
  regime, and the bounds of entries 4 and 6 hold with the constant `B` of the theorem.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **The second covariant differences of the `1`-form Green operator on the leaf's torus, with the
constants as functions of `(L, rBary, εBary)` and the regime of the conjugation budget** (the frame
theorem `IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette` at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`, in the form of
`exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended`; entries 4 and 6 of CMP 99b (3.46), p.
398, Theorem 3.3, p. 399, reductions by setting only): there are functions `K₃, c_g, c_K, λ, λ_K,
ϱK, εK, s_B` of `(L, rBary, εBary)` such that, far enough along the order with the class constant
`εᵥ`, for `L ≥ 2`: the bounds of the frame theorem on the constants, `ϱK ≤ L^{m'₁}`, `1 + 16 d log L
/ min λ λ_K ≤ L^{m'₁}`, `εᵥ ≤ εK`, `s_B > 0`; the REGIME of the conjugation budget: for every `ϱ ≥
L^{m'₁}`, `0 ≤ t₀ ≤ s_B / 2`, `0 ≤ ε ≤ ε_K` and `e₀ ≤ K₃⁻¹` the rate `s = t₀ + log L / (ϱ - 1)` has
`4 d L ≤ ϱ`, `s ≤ 1/2`, `s ≤ ν₀/2` and the budget at `ν₀ = min λ λ_K / 4`
(`conjugationBudget_le_of_one_add_le`, with `1 + 2 log L / s_B ≤ L^{m'₁}` and `4 d L ≤ L^{m'₁}`
chosen before `m'₁`, ruling 748 F3); and for every level `k` read by the leaf, every domain sequence
`Ω` of the leaf's torus at any cube side `M` (in particular `M = M₁`), every `SU(N)`-field `U` in
the plaquette class at `ε ≤ εᵥ` and every `E` with `𝒩_ν(S E S) ≤ e₀ ≤ K₃⁻¹`, under the budget at the
rate `t₀ + log L / (ϱ - 1)`: the two bounds of the frame theorem (the second for `E` Hermitian) on
the torus read as the tower of depth `k` over `N' = 2 L^{p-k}`, with the kernel of the leaf's own
tower `finestAverageTower L 𝓜` at the levels `p - k + j`. Proof: `choose!` on the frame theorem at
the package, `s_B` explicit, the proof of
`exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended`. The invertibility `IsUnit T` of the
operator is exported (ruling 748, F2). -/
theorem exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended (N : ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (K₃ c_g c_K lam lamK ϱK εK sB : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_g L 𝔭.rBary 𝔭.εBary ∧ 0 ≤ c_K L 𝔭.rBary 𝔭.εBary ∧
      0 < lam L 𝔭.rBary 𝔭.εBary ∧ 0 < lamK L 𝔭.rBary 𝔭.εBary ∧ 1 < ϱK L 𝔭.rBary 𝔭.εBary ∧
      0 < εK L 𝔭.rBary 𝔭.εBary ∧ ϱK L 𝔭.rBary 𝔭.εBary ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      1 + 16 * Fintype.card (Fin 4) * Real.log L /
        min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      εᵥ ≤ εK L 𝔭.rBary 𝔭.εBary ∧ 𝔭.m₁' ≤ 𝔭.m' ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧
      (∀ ϱ t₀ ε e₀ : ℝ, ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ → 0 ≤ t₀ → t₀ ≤ sB L 𝔭.rBary 𝔭.εBary / 2 →
        0 ≤ ε → ε ≤ εK L 𝔭.rBary 𝔭.εBary → e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ →
        let ν₀ : ℝ := min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) / 4
        4 * Fintype.card (Fin 4) * L ≤ ϱ ∧
        t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2 ∧ t₀ + Real.log L / (ϱ - 1) ≤ ν₀ / 2 ∧
        2 * Fintype.card (Fin 4) * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * (t₀ + Real.log L / (ϱ - 1)) +
          (t₀ + Real.log L / (ϱ - 1)) *
            (Real.exp (2 * Fintype.card (Fin 4) * ν₀) * (2 * Fintype.card (Fin 4) + 2 / ν₀)) *
            (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
                Real.exp (ν₀ * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
              (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν₀) ^ 2 *
                (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν₀) + e₀) ≤
            (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4) ∧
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
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) →
      4 * Fintype.card (Fin 4) * L ≤ ϱ →
      ∀ e₀ t₀ : ℝ, e₀ ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ → 0 ≤ t₀ → t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2 →
      t₀ + Real.log L / (ϱ - 1) ≤ ν / 2 →
      2 * Fintype.card (Fin 4) * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
          4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * (t₀ + Real.log L / (ϱ - 1)) +
          (t₀ + Real.log L / (ϱ - 1)) *
            (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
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
      let m₀ : ℝ := a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 *
          Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
        (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
          (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀
      let A₁ : ℝ := 4 / 3 * L / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹
      let A₂ : ℝ := √((1 + (m₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 *
          (Cρ * ε)) / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) *
          (2 * (1 + (2 * √(Fintype.card (Fin 4)) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 *
                (Cρ * ε)) / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) * √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹))) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹))))
      let A₃ : ℝ := (1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν))) * m₀ *
            (4 / 3 * L / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹)
      let Bc : ℝ := 2 * (1 + 4 * t₀ / 2 * Fintype.card (Fin 4)) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card (Fin 4) : ℝ) ^ 2 * ((Cρ * ε) ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) *
            A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card (Fin 4) +
            (4 * t₀ * (Cρ * ε) + Cρ * ε + Cρ * ε * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 *
              Fintype.card (Fin 4) / 2) * A₂ ^ 2 +
        2 * (((Cρ * ε) ^ 2 + 4 * t₀ * (Cρ * ε) / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card (Fin 4) ^ 2) * A₁ ^ 2
      let Nd := of fun (r : Fin 4 × ((Fin 4 × Fin 4) × ((Fin 4 → ZMod (towerSize L N' k)) × κ)))
          (b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) Uρ r.2.1.1 *
            covariantStep (Pi.single · 1) Uρ r.2.1.2) r.2.2 (b.1.1, b.2)
        else 0
      let Ndv := Nd.submatrix id
        (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ →
          ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q
        (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val
      IsUnit T ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ)
          (J : Fin 4 × ((Fin 4 × Fin 4) × ((Fin 4 → ZMod (towerSize L N' k)) × κ)) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω' Fs hFs r.2.2.1) →
        ‖star J ⬝ᵥ (Ndv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      (E.IsHermitian → ∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty)
          (D₀ : ℝ)
          (g : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ)
          (J : Fin 4 × ((Fin 4 × Fin 4) × ((Fin 4 → ZMod (towerSize L N' k)) × κ)) → ℂ),
        (∀ i, g i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω' Fs hFs r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Ndvᴴ *ᵥ J))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) := by
  classical
  choose! K₃ c_g c_K lam lamK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨K₃, c_g, c_K, lam, lamK, ϱK, εK, fun L rB εB ↦
    min (min (1 / 2) (min (lam L rB εB) (lamK L rB εB) / 4 / 2)) ((K₃ L rB εB)⁻¹ / (4 *
      (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
            Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) *
              (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L
              (min (lam L rB εB) (lamK L rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L
                (min (lam L rB εB) (lamK L rB εB) / 4)) +
            (K₃ L rB εB)⁻¹)))),
    EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hK₃, hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  have hν₀ : 0 < min (lam L rB εB) (lamK L rB εB) / 4 := div_pos (lt_min hc2 hc3) four_pos
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
      (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν₀.le))
  have hm₁ : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) :
      ℝ) *
      Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
      (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L
        (min (lam L rB εB) (lamK L rB εB) / 4)) ^ 2 *
        (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L
          (min (lam L rB εB) (lamK L rB εB) / 4)) :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hc1 (layerSumConst_nonneg _ _ _)))
  have hd : (0 : ℝ) < Fintype.card (Fin 4) := by simp
  have hSB := conjugationBudget_rate_pos hd (sq_nonneg (L : ℝ)) hCρ hc5.le hcν hm₁ hK₃ hν₀
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  refine ⟨max (max (max (ϱK L rB εB) (1 + 16 * Fintype.card (Fin 4) * Real.log L /
    min (lam L rB εB) (lamK L rB εB))) (1 + 2 * Real.log L / min (min (1 / 2)
      (min (lam L rB εB) (lamK L rB εB) / 4 / 2)) ((K₃ L rB εB)⁻¹ / (4 *
      (2 * (Fintype.card (Fin 4) : ℝ) * Real.exp 1 +
        4 * (Fintype.card (Fin 4) : ℝ) * (L : ℝ) ^ 2 * (Cρ * εK L rB εB) +
        Real.exp (2 * Fintype.card (Fin 4) * (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (2 * Fintype.card (Fin 4) + 2 / (min (lam L rB εB) (lamK L rB εB) / 4)) *
          (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
            Real.exp ((min (lam L rB εB) (lamK L rB εB) / 4) *
              (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
            (c_g L rB εB * L * layerSumConst (Fintype.card (Fin 4)) L
              (min (lam L rB εB) (lamK L rB εB) / 4)) ^ 2 *
              (c_K L rB εB * layerSumConst (Fintype.card (Fin 4)) L
                (min (lam L rB εB) (lamK L rB εB) / 4)) +
            (K₃ L rB εB)⁻¹)))))) (4 * Fintype.card (Fin 4) * (L : ℝ)), εK L rB εB, hc5,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD4 := (le_max_right _ _).trans hD
  have hD0 := (le_max_left _ _).trans hD
  have hD1 := (le_max_left _ _).trans hD0
  have hϱK1 := (le_max_left _ _).trans hD1
  have hνR1 := (le_max_right _ _).trans hD1
  have hsBR := (le_max_right _ _).trans hD0
  refine ⟨hK₃, hc0, hc1, hc2, hc3, hc4, hc5, hϱK1, hνR1, hev, hm₁', hSB,
    fun ϱ t₀ ε e₀ hϱ ht₀ ht₀B hε hεK he₀ ↦ ?_,
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
  · intro ν₀
    exact ⟨hD4.trans hϱ, conjugationBudget_le_of_one_add_le hd (sq_nonneg (L : ℝ)) hCρ hcν hm₁ hK₃
      hν₀ hlogL hε hεK he₀ ht₀ ht₀B (hsBR.trans hϱ)⟩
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
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 h4 ϱ (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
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
/-- **Every hypothesis of the second-difference leaf form, jointly, at depth two, with a nonzero
local Hermitian `E`, the budget at the rate `t₀ + log L / (ϱ - 1)` from the exported regime** (the
JOINT example of rulings 452 and 454 for
`exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended`): there are functions `K₃, c_g, c_K,
s_B` of `(L, rBary, εBary)` (those of the theorem) such that, far enough along the order of choice
with the class constant `εᵥ`, for every `N ≥ 2`, colour `κ₀`, `L ≥ 2` and coupling `a > 0`, the leaf
form applies at the level `k = 2` with `p = volumeFloor L 1 + 2 + m'`, the large cubes `M = M₁ =
L^{m'₁}`, the leaf's separation `ϱ = R₁ = L^{r'₁}`, the domain sequence
`isDomainSequence_univ_cube_cube` (`Ω₂` nonempty, `Ω₁` proper: the separation at `j = 1` exercised),
the contour choice `contourFamily`, the axial order, `ε = εᵥ`, the one-link curved `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at depth `2`, the rate
`ν = min λ λ_K / 4` (`Multiscale.rate_conditions_min_div_four_of_one_add_le`), `e₀ = K₃⁻¹`, `t₀ =
s_B / 2 > 0` and the Hermitian `E ≠ 0` with the single diagonal entry `e₀ ℓ(0)⁻²` at the bond `((0,
0), κ₀)` (`0 < 𝒩_ν(S E S) = K₃⁻¹ = e₀`); there the bounds of entries 4 and 6 hold with the constant
`B` of the theorem. The hypotheses whose satisfiability depends on the regime, with the facts that
give them: `L^{m'₁} ≤ ϱ` (`m'₁ + 7 ≤ r'₁`, `eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'`), `4 d L
≤ ϱ` (the exported regime conjunct), the rate conditions at `ϱ` (the head conjunct `1 + 16 d log L /
min λ λ_K ≤ L^{m'₁}`), the fit of both cubes in the torus (`r'₁ + m'₁ + 4 ≤ p`), `ε = εᵥ ≤ ε_K`, `e₀
= K₃⁻¹`, and the conjugation budget at `t₀ + log L / (ϱ - 1)` (the exported regime conjunct: `1 + 2
log L / s_B ≤ L^{m'₁} ≤ ϱ`, so `log L / (ϱ - 1) ≤ s_B / 2`). The invertibility `IsUnit T` of the
operator is exported (ruling 748, F2). -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ c_g c_K sB : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (ν : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (E : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < sB L 𝔭.rBary 𝔭.εBary ∧
      towerSize L 2 (p - 2) = N' ∧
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
      let ϱ : ℝ := ((L ^ 𝔭.r₁' : ℕ) : ℝ)
      let t₀ : ℝ := sB L 𝔭.rBary 𝔭.εBary / 2
      let ε : ℝ := εᵥ
      let e₀ : ℝ := (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹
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
      let m₀ : ℝ := a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 *
          Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
        (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
          (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀
      let A₁ : ℝ := 4 / 3 * L / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹
      let A₂ : ℝ := √((1 + (m₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 *
          (Cρ * ε)) / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) *
          (2 * (1 + (2 * √(Fintype.card (Fin 4)) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card (Fin 4) * (L : ℝ) ^ 2 *
                (Cρ * ε)) / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) * √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹))) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹))))
      let A₃ : ℝ := (1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν))) * m₀ *
            (4 / 3 * L / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹)
      let Bc : ℝ := 2 * (1 + 4 * t₀ / 2 * Fintype.card (Fin 4)) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card (Fin 4) : ℝ) ^ 2 * ((Cρ * ε) ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) *
            A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card (Fin 4) +
            (4 * t₀ * (Cρ * ε) + Cρ * ε + Cρ * ε * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 *
              Fintype.card (Fin 4) / 2) * A₂ ^ 2 +
        2 * (((Cρ * ε) ^ 2 + 4 * t₀ * (Cρ * ε) / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card (Fin 4) ^ 2) * A₁ ^ 2
      let Nd := of fun (r : Fin 4 × ((Fin 4 × Fin 4) × ((Fin 4 → ZMod (towerSize L N' 2)) × κ)))
          (b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) Uρ r.2.1.1 *
            covariantStep (Pi.single · 1) Uρ r.2.1.2) r.2.2 (b.1.1, b.2)
        else 0
      let Ndv := Nd.submatrix id
        (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ →
          ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ o L 2 Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val
      IsUnit T ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 2))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ)
          (J : Fin 4 × ((Fin 4 × Fin 4) × ((Fin 4 → ZMod (towerSize L N' 2)) × κ)) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L 2 Ω' Fs hFs r.2.2.1) →
        ‖star J ⬝ᵥ (Ndv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      (E.IsHermitian → ∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 2))) (hFs : Fs.Nonempty)
          (D₀ : ℝ)
          (g : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ)
          (J : Fin 4 × ((Fin 4 × Fin 4) × ((Fin 4 → ZMod (towerSize L N' 2)) × κ)) → ℂ),
        (∀ i, g i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L 2 Ω' Fs hFs r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Ndvᴴ *ᵥ J))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) := by
  classical
  obtain ⟨fK₃, fc_g, fc_K, flam, flamK, fϱK, fεK, fsB, H⟩ :=
    exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended N ρ hCρ hρ ha
  refine ⟨fK₃, fc_g, fc_K, fsB, (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono
    fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize fsB L 𝔭.rBary 𝔭.εBary = sB at HH ⊢
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  generalize fεK L 𝔭.rBary 𝔭.εBary = εK at HH
  obtain ⟨hK₃, hcg, hcK, hlam, hlamK, -, -, -, hνR, hεvK, -, hsB, HR, HL⟩ := HH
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
  -- the separation, the rate `ν` and `4 d L ≤ ϱ`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  obtain ⟨hν, hνl, hνK, hθ, hcount⟩ := rate_conditions_min_div_four_of_one_add_le
    (d := Fintype.card (Fin 4)) (by simp) hL1 hlam hlamK (hνR.trans hϱm)
  -- the regime: the conjugation budget at the rate `t₀ + log L / (ϱ - 1)`, `t₀ = s_B / 2`
  obtain ⟨h4dL, hs1, hs2, hbud⟩ := HR ((L ^ 𝔭.r₁' : ℕ) : ℝ) (sB / 2) εᵥ K₃⁻¹ hϱm (half_pos hsB).le
    le_rfl
    hεᵥ.le hεvK le_rfl
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, min lam lamK / 4 = ν := ⟨_, rfl⟩
  rw [hνdef] at hν hνl hνK hθ hcount hs2 hbud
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
    change ‖(layerScale L 2 Ω' 0 : ℂ) * ((K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = K₃⁻¹
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = K₃⁻¹ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = K₃⁻¹ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL K₃⁻¹ (sB / 2) le_rfl
    (half_pos hsB).le hs1 hs2 hbud E hSES.le
  exact ⟨ν, p, towerSize L 2 (p - 2), inferInstance, Ω, U, E, hK₃, hν, hsB, rfl, hp,
    hΩds, hΩ2, hΩ1', hU, hne, hEH, hE0, (inv_pos.2 hK₃).trans_eq hSES.symm, hSES.le, key⟩

end LatticeGauge

/-- info:
'LatticeGauge.exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended
