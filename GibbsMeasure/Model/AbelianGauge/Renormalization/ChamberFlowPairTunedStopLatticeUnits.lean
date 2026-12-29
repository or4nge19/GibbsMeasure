/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopRemainder

/-!
# eq:term-density-remainder at the stop of the tuned trajectory in lattice units

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) for the iterated box density at the stop of
the tuned trajectory of thm:rgfl-terminal-zero-pair (l.13647–13667), with both readings of
eq:term-density-remainder: in the print's units (the field `A` of the terminal unit torus,
`‖dA‖_∞ ≤ p_*`, the twist `c_θ = θ/(e_* ℓ_*)`) and in lattice units (the units of
l.13851–13858, `B^{[j]}(b) = L^{j/2} B(L^j b)`, and of l.14039–14042, `L^{-k/2} c_θ = H_θ`):
the lattice field `c_k A`, `c_k = L^{k_*/2}`, with `‖dA‖_∞ ≤ c_k p_*` and the twist
`θ/(q ℓ_*)` at the level-zero charge `q = e_0` (l.17106), `e_0 c_k = e_*` (l.13340, l.13421).

* `AbelianGauge.exists_forall_towerFineDensity_eq_mul_one_add_and_latticeUnits_of_tunedFlowStop`.

## References

* QED3.tex 31a47c5: l.13340, l.13421, l.13647–13667, l.13851–13858, l.14039–14042,
  l.14961–14971, l.17106.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION on the remaining numerical premises of
`exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits` (named first: the
calibration premises `2 e C ℓ² P ≤ c_δ`, `4 C ℓ² P ≤ e^{-ε}`, the cube relations of `K'`, the
bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the polymer sum and the weight `wt`), with its premises M1,
VAC and `0 < μ_k ≤ 1` discharged as in
`exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`. WEAKER THAN THE PRINT, said
first: the weaker-than-print items of that statement (`Y_*` is the carrier's tower fine density
from the tuned initial pair, normalised at the periodic free operator, so the real normaliser
`c = det 𝒟_M[1] / det 𝒟_M[A_χ]` divides the right side; the external families `𝔓_i` are
parameters vanishing at the zero connection, so the external connection is `𝒞 = 0`; the vacuum
term `e^{-ε_k^v ℓ³}` is `1`; `p₀` is bound before the threshold on `m`); the continuity clause of
the print (l.14971) is not stated.

**eq:term-density-remainder at the stop of the tuned trajectory, in the print's units and in
lattice units** (QED3.tex 31a47c5 l.14961–14970; the units l.13851–13858 and l.14039–14042): at
the stop level `j + 1 = k_*`, for every `θ`, (1) for every mean-zero real `A` with
`|curl A| ≤ P ≤ (-log e_*)^p`, `Y_*((L^{k_*})^{1/2}(A + θ/(e_* ℓ_*))) = c⁻¹ R_θ (1 + r)`, and
(2) for every mean-zero real `A` with `|curl A| ≤ c_k P`, `c_k = L^{k_*/2}` (`towerCurlScale`),
`Y_*(A + θ/(e_0 ℓ_*)) = c⁻¹ R_θ (1 + r)` at the level-zero charge `e_0 = exp(-v̂_K)` (l.17106),
each with `|r| ≤ e_*^{1/4-9ε}/2`, where `R_θ` is the real ratio of the twisted coarse
determinants at `θ + π𝟙` and `π𝟙`. Proof: (1) is
`exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`; for (2), `c_k⁻¹ A` is admitted
at `P` (`inv_smul_mem_terminalSmall_iff`, `dirMean_smul`) and
`(L^{k_*})^{1/2}(c_k⁻¹ A + θ/(e_* ℓ_*)) = A + θ/(e_0 ℓ_*)`, because `(L^{k_*})^{1/2} = c_k`
(`towerCurlScale_fin_three`) and `e_0 c_k = e_*` (`exp_neg_depthLogCharge_mul_towerCurlScale`,
l.13340, l.13421). -/
theorem exists_forall_towerFineDensity_eq_mul_one_add_and_latticeUnits_of_tunedFlowStop
    (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
        ∃ δ : ℂ,
          towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
              (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
              (Real.exp (-depthLogCharge L vK K))
              (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
              (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
              (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
                (A + fun l : LatticeLink (Fin 3 → ZMod
                    (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
                  θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) =
            ((((chamberDiracC (n := 2) (ZMod.torusCast
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                  depthMass L mbar K) 1).det.re /
              (chamberDiracC (n := 2) (ZMod.torusCast
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                  depthMass L mbar K)
                (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                  (chamberSeamField
                    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
              ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                  (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                  (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                  (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                  (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧
          ‖δ‖ ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε)) ∧
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (towerCurlScale L (Fin 3) (j + 1) * P), dirMean A = 0 →
      ∃ δ : ℂ,
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
            (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
            (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
            (Real.exp (-depthLogCharge L vK K))
            (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
            (chamberSeamField
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
            (A + fun l : LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
              θ l.dir / (Real.exp (-depthLogCharge L vK K) *
                ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) =
          ((((chamberDiracC (n := 2) (ZMod.torusCast
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                depthMass L mbar K) 1).det.re /
            (chamberDiracC (n := 2) (ZMod.torusCast
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                depthMass L mbar K)
              (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
            ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
              (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧
        ‖δ‖ ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  refine (exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop L hL hα0 hα1 bE hbE hLfl
    κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m hm ↦ ?_
  intro p
  obtain ⟨ē, hē, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := hm p
  refine ⟨ē, hē, 𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl
    h8 h4b he18 hpol hwt
  have H1 := H hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' cκ cfl wt hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b
    he18 hpol hwt
  refine ⟨H1, fun θ A hA hmean ↦ ?_⟩
  have hjK : j + 1 ≤ K := by
    rw [hj]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL (by linarith) hscale h31 hT hK).2.1
  have hcpos : 0 < towerCurlScale L (Fin 3) (j + 1) := towerCurlScale_pos (L := L) (ι := Fin 3) _
  have hq : Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) =
      Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
    have h := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK)
      (Nat.sub_le K (j + 1))
    rwa [Nat.sub_sub_self hjK] at h
  have hsc : ((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) = towerCurlScale L (Fin 3) (j + 1) := by
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    rw [towerCurlScale_fin_three, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (L : ℝ)) (j + 1)), ← pow_mul, mul_comm,
      pow_mul, Real.sq_sqrt hL0.le]
  have hA' := (inv_smul_mem_terminalSmall_iff hcpos P A).2 hA
  have hm' : dirMean ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • A) = 0 := by
    rw [dirMean_smul, hmean, smul_zero]
  obtain ⟨δ, hδ, hδn⟩ := H1 θ _ hA' hm'
  have e : ((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • A +
      fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) =
      A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK K) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)) := by
    rw [hsc, smul_add, smul_inv_smul₀ hcpos.ne', ← hq]
    congr 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc',
      show Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) =
        towerCurlScale L (Fin 3) (j + 1) * (Real.exp (-depthLogCharge L vK K) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)) by ring,
      mul_div_mul_left _ _ hcpos.ne']
  rw [e] at hδ
  exact ⟨δ, hδ, hδn⟩

end AbelianGauge
