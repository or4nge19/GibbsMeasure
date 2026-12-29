/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStopVacuumNormalisation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStopRemainder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservableUnits

/-!
# prop:term-remainder at the stop of the tuned trajectory for the iterated box density

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971, eq:term-density-remainder) asks two premises
of the stop density: M1, the stop density as the normalised iterated box density, and VAC, the
vacuum normalisation. This file discharges both along the tuned trajectory of
thm:rgfl-terminal-zero-pair (l.13647–13667): M1 from the twisted stop identity
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower` with the normaliser
written as a positive real (l.948–949, l.14086–14089) and the gauge clause (l.14151–14152); VAC
from `twistCoarseRatio_vacuumNormalisation_eq_ofReal` at the vacuum `0` of the stop.

* `AbelianGauge.det_chamberDiracC_one_div_det_seam_eq_ofReal`.
* `AbelianGauge.exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`.

## References

* QED3.tex 31a47c5: l.948–949, l.10265–10271, l.13647–13667, l.14086–14089, l.14151–14152,
  l.14734, l.14754–14756, l.14961–14971.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The normaliser of the level-zero density is a positive real number** (QED3.tex 31a47c5
l.948–949, l.14086–14089; l.10265–10271): both free chamber determinants are positive reals
(`det_chamberDiracC_chamberGamma_one_pos`,
`det_chamberDiracC_chamberGamma_linkPhaseC_chamberSeamField_pos`), so their ratio is the complex
number of the positive ratio of their real parts. -/
theorem det_chamberDiracC_one_div_det_seam_eq_ofReal (T : ℕ) [NeZero T] {ρ μ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    0 < (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det.re /
        (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField T αχ))).det.re ∧
    (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
        (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField T αχ))).det =
      (((chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det.re /
        (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField T αχ))).det.re : ℝ) : ℂ) := by
  have key : ∀ a b : ℂ, 0 < a.re → 0 = a.im → 0 < b.re → 0 = b.im →
      0 < a.re / b.re ∧ a / b = ((a.re / b.re : ℝ) : ℂ) := by
    intro a b ha hai hb hbi
    have ea : ((a.re : ℝ) : ℂ) = a :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hai)
    have eb : ((b.re : ℝ) : ℂ) = b :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hbi)
    refine ⟨div_pos ha hb, ?_⟩
    rw [Complex.ofReal_div, ea, eb]
  have h1 := Complex.pos_iff.1 (det_chamberDiracC_chamberGamma_one_pos T hρ hμ)
  have h2 := Complex.pos_iff.1
    (det_chamberDiracC_chamberGamma_linkPhaseC_chamberSeamField_pos T hρ hμ q αχ)
  exact key _ _ h1.1 h1.2 h2.1 h2.2

/-- REDUCTION on the remaining numerical premises of
`exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits` (named first: the
calibration premises `2 e C ℓ² P ≤ c_δ`, `4 C ℓ² P ≤ e^{-ε}`, the cube relations of `K'`, the
bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the polymer sum and the weight `wt`), with its premises M1,
VAC and `0 < μ_k ≤ 1` DISCHARGED. WEAKER THAN THE PRINT, said first: `Y_*` is the carrier's
tower fine density from the tuned initial pair (`chamberTunedFlowPair`), whose fine weight is
normalised at the periodic free operator, so the normaliser `c = det 𝒟_M[1] / det 𝒟_M[A_χ]`
(a positive real, `det_chamberDiracC_one_div_det_seam_eq_ofReal`) divides the right side; the
external families `𝔓_i` are parameters vanishing at
the zero connection; the vacuum term `e^{-ε_k^v ℓ³}` is `1` (the produced vacuum at the stop is
`0`); `p₀` is bound before the threshold on `m`; the lattice-unit clause of the reduced statement
and the continuity clause of the print are not stated; the weaker-than-print items of the two
statements composed.

**The first clause of prop:term-remainder (eq:term-density-remainder) at the stop of the tuned
trajectory, for the iterated box density of the fine weight** (QED3.tex 31a47c5 l.14961–14971;
the lattice-unit clause is not stated): at the stop level
`j + 1 = k_*`, for every `θ` and every mean-zero real `A` with `|curl A| ≤ P ≤ (-log e_*)^p`,
`Y_*((L^{k_*})^{1/2}(A + c_θ)) = c⁻¹ R_θ (1 + r)` with `|r| ≤ e_*^{1/4-9ε}/2`, where `R_θ` is the
real ratio of the twisted coarse determinants at `θ + π𝟙` and `π𝟙` and `c` the real normaliser.
Proof: M1 from `exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower` at
`ρ = 1/2`, the normaliser by `det_chamberDiracC_one_div_det_seam_eq_ofReal` and the gauge clause
`towerFineDensity_add_gradient`; VAC by `twistCoarseRatio_vacuumNormalisation_eq_ofReal`;
`μ_k = L^{k_*} m̄_K = μ̂_{K-k_*} ∈ (0, 1]` (`depthMass_succ_mul`, `depthMass_le_one`). -/
theorem exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop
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
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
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
        ‖δ‖ ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  refine ((exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower
      (ρ := 1 / 2) (by norm_num) (by norm_num) L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar
      hα p0).and (exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα)).mono fun m hm ↦ ?_
  obtain ⟨HM, HS⟩ := hm
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := HM p
  obtain ⟨ē₂, hē₂, 𝒮, h𝒮, M₀, cδ, hcδ, H2⟩ := HS p p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, 𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl
    h8 h4b he18 hpol hwt θ A hA hmean
  have hjK : j + 1 ≤ K := by
    rw [hj]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL (by linarith) hscale h31 hT hK).2.1
  have hpm : ∀ n s : ℕ, (L : ℝ) ^ n * depthMass L mbar (s + n) = depthMass L mbar s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ, ← add_assoc, mul_assoc, mul_comm (L : ℝ), depthMass_succ_mul (NeZero.pos L),
        ih]
  have hμe := hpm (j + 1) (K - (j + 1))
  rw [Nat.sub_add_cancel hjK] at hμe
  have hμ0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _) (depthMass_pos hL1 hmbar K)
  have hμ1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 :=
    hμe.trans_le (depthMass_le_one hL1 hmbar _)
  obtain ⟨hcpos, hratio⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) (ρ := 1 / 2)
    (μ := depthMass L mbar K) (by norm_num) (depthMass_pos hL1 hmbar K)
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
  have key : ∀ (c' : ℝ) (x D T1 T2 : ℂ), 0 < c' → x = (c' : ℂ) → D = x * T2 → T2 = T1 →
      T1 = ((c'⁻¹ : ℝ) : ℂ) * D := by
    intro c' x D T1 T2 hc' hx hD hT
    subst hx hD hT
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc'.ne', Complex.ofReal_one, one_mul]
  have hfield : ∀ (s : ℝ) (B C : LatticeLink (Fin 3 → ZMod
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ)
      (φ : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) → ℝ),
      s • (B - gradient (Pi.single · 1) φ + C) =
        s • (B + C) + gradient (Pi.single · 1) (-(s • φ)) := by
    intro s B C φ
    rw [map_neg, map_smul]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have alg : ∀ (c' a : ℝ) (n : ℕ), c' * Real.exp (-(0 * (n : ℝ) ^ 3) + 0) * a = c' * a := by
    intro c' a n
    simp
  refine (H2 hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans (min_le_right _ _)) j hj P hP0 hPle rfl
    ((L : ℝ) ^ (j + 1) * depthMass L mbar K) K' 0 (𝔓 (j + 1))
    (fun θ' A' ↦ towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
        (Real.exp (-depthLogCharge L vK K))
        (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
        (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
          (A' + fun l : LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
            θ' l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))
    (fun _ ↦ ((((chamberDiracC (n := 2) (ZMod.torusCast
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
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ : ℝ) : ℂ))
    (fun θ' ↦ ((chamberDiracC (n := 2) (ZMod.torusCast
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
          (fun ν ↦ ((θ' ν + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) cκ cfl wt ?_ ?_ hδ1 hδ2 hμ0 hμ1 hK' hdvd hodd h3
    h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt).1 θ A hA hmean
  · intro θ' A' hA' hmean'
    have h := H1 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
      (hstop.trans (min_le_left _ _)) 𝔓 h𝔓 j hj P hP0 hPle θ' A' hA' hmean'
    have hgauge := (congrArg (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE
      (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
      (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
      (Real.exp (-depthLogCharge L vK K))
      (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
      (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
      (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))
      (hfield (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) A' (fun l ↦ θ' l.dir /
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
        (basePointPotential A' 0))).trans (towerFineDensity_add_gradient hL _ _ _ _ _ _ _ _ _ _ _
        _ _ _)
    exact key _ _ _ _ _ hcpos hratio h hgauge
  · intro θ'
    have hv := twistCoarseRatio_vacuumNormalisation_eq_ofReal (L := L) (k := j + 1)
      (J := L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (ZMod.torusCast (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hL1
      (by omega) (fun ν ↦ ZMod.torusCast_single _ ν) hμ0 hμ1
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
      (fun _ ↦ ((((chamberDiracC (n := 2) (ZMod.torusCast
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
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ : ℝ) : ℂ))
      (fun _ ↦ ((chamberDiracC (n := 2) (ZMod.torusCast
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
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹) (fun _ ↦ rfl) 0 0
      Complex.ofReal_zero.symm 0
      ((Finset.sum_eq_zero fun X _ ↦ h𝔓 (j + 1) X).trans Complex.ofReal_zero.symm) θ'
    exact hv.2.trans (congrArg Complex.ofReal (alg _ _ _))

end AbelianGauge
