/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection
public import GibbsMeasure.Model.ChamberDirac.ZeroRowCalibrationGauge

/-!
# The weakened families at FBM1's zero-row constant (calibration of `a'`, S4)

The chain-level bounds of prop:coarse-local-family-bounds (QED3.tex 31a47c5 l.7794–7810) in
`CouplingLipschitz` run at the existential constants `(ϑ, C, C_V, C_C)` of
`exists_weakenedFamiliesC_covariance_spec_of_gauge`: their `a' = 2 C` is not tied to FBM1's
constant. This file owns the same bounds at the source data with the constants calibrated to a
zero-row constant `(γd, a')` (eq:zero-row-bounds, l.7146–7161, `IsZeroRowConstant` at the cornered
translate; the printed `a' = max(C_5, C_00) ∑_n e^{-γ|n|_∞}` of l.7150–7154 is one,
`IsZeroRowConstant.of_printed`): at every rate `0 < ϑ`, `ϑ L ≤ 1/6`, `3ϑ ≤ γd`, the four displays
hold with `a'` replaced by `4 e^{6ϑ} a'`. The factor `c_norm = 4 e^{6ϑ} ≤ 4 e^{2γd}` is a theorem
(`zeroRowCalibration_const_eq_and_le`): `2` from the carrier's `a' = 2 C'`, `e^{3ϑ}` from the chart
Hölder parametrix (`holderParametrix_blockedChamberDirac_of_zeroRowBounds`) and `2 e^{3ϑ}` from the
comparison of the carrier's fine `ℓ¹` row norm with `N_γ`
(`IsZeroRowConstant.weightedRowNorm_chart_blockedChamberDirac_inv_le`). It is a CONSTANT GAP,
never the printed constant (Divergences DEF-W111-SCALE (13)).

## Main results

* `weakenedFamilies_euclidean_le_printedFamilyBounds_of_zeroRowBounds`: the instance form of
  `weakenedFamilies_euclidean_le_printedFamilyBounds`, with the four chart zero-field bounds of
  the auxiliary torus at the one data used as hypotheses in place of the predicates
  `WeakenedHolderGaugeBounds`, `WeakenedCovarianceGaugeBounds` over all data.
* `zeroRowCalibration_const_eq_and_le`: `c_norm`.
* `exists_chargeCeiling_weakenedFamilies_euclidean_le_of_isZeroRowConstant`: the chain-level
  instance at the source data (the analogue of
  `exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_chargeDistance`).
* the same on `G̃_k`:
  `exists_chargeCeiling_weakenedFamilies_euclidean_le_of_isZeroRowConstant_of_isLocallyGaugeBounded`
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  AffineSignedPerm

namespace AbelianGauge

section ZeroRowInstance

open Metric Parametrix ChamberDirac Localization Extraction Polymer SimpleGraph MeasureTheory
  EuclideanSpace ExteriorAlgebra.WeightedEven Filter
open scoped Kronecker NNReal

/-- **prop:coarse-local-family-bounds at the carrier's families from given chart zero-field
bounds** (reduction, NOT the source statement: the carrier's `ℓ¹`-weighted row norms and the
constant `a' = 2 C'`, `C' ≥ e^{3ϑ} C`, with `C ℓ₁` the chart bound, in place of `N_γ` and the
printed `a'`; Divergences DEF-W111-SCALE (13)). The instance form of
`weakenedFamilies_euclidean_le_printedFamilyBounds`: the predicates `WeakenedHolderGaugeBounds`,
`WeakenedCovarianceGaugeBounds` (over all data) are replaced by the input forms
`weakenedFamiliesC_holder_spec_of_gauge_of_zeroRowBounds` and
`weakenedFamiliesC_covariance_spec_of_gauge_of_zeroRowBounds` at the one data used, at the rate
`ϑ > 0`, `C_V(ϑ)` and `C_C ≥ C_C(ϑ)`, with their four chart inputs (the zero-field inverse and
Hölder bounds of the auxiliary chart torus, `C ℓ₁` each, for FBM1's coefficient families
`blockPenaltyCoeffs a b' c' 0` and `a b'`) and the reference smallness at the input `C`.
`m ≤ 1/ℓ₁` is not needed. The four displays are those of
`weakenedFamilies_euclidean_le_printedFamilyBounds` at `2 C'`. -/
theorem weakenedFamilies_euclidean_le_printedFamilyBounds_of_zeroRowBounds {s : Type*}
    [DecidableEq s] [Fintype s] {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {L : ℕ}
    [NeZero L] {b κ α ϑ C C' CC : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) (hϑ : 0 < ϑ) (hC : 0 ≤ C)
    (hC' : Real.exp (3 * ϑ) * C ≤ C')
    (hCC : Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) ≤ CC)
    (hs4 : Fintype.card s ≤ 4) {N : ℕ} [NeZero N]
    (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)) (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {ℓ₁ : ℕ} [NeZero ℓ₁] {β : (Fin (2 + 1) → ZMod N) → B} (hβt : IsTorusBlocks (L * ℓ₁) β)
    {β₁ : (Fin (2 + 1) → ZMod N) → B₁} (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {a b' c' : ℝ} (hb' : 0 < b')
    (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b') (hci : κ / ℓ₁ ≤ a * b')
    {m : ℝ} (hm0 : 0 ≤ m) {sc K : ℕ} [NeZero K] (hNK : sc * K = N)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N)
    (hsc : 4 * (L * ℓ₁) < sc)
    (hF₀y : (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
            (blockPenaltyCoeffs a b' c' 0))⁻¹ : ℝ) ≤ C * ℓ₁)
    (hH₀y : (∀ (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (blockPenaltyCoeffs a b' c' 0))⁻¹) : ℝ) ≤ C * ℓ₁))
    (hF₀i : (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
            (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹ : ℝ) ≤ C * ℓ₁)
    (hH₀i : (∀ (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹) : ℝ) ≤ C * ℓ₁))
    {r : ℝ} (hr : 1 ≤ r) {π : B₁ → Bc}
    (hQPQ : ∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {q : ℝ} {τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ)}
    {ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    {A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ}
    {ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧
        x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    (h1 : (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) *
        (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1) {e : ℝ}
    (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) (hei : |a * b'| ≤ e)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C' * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ (2 + 3) * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C' * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ} (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {R : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ R)
    (ha : a * ℓ₁ = 1) {bm : ℝ} (hbm : 0 < bm) (hb'm : bm ≤ b') (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 12)
    (hD0 : 0 ≤ ϑ / ℓ₁ * D) (hDR : ϑ / ℓ₁ * D + ϑ * (R + R) ≤ 1) {κ' : ℝ} (hDκ : ϑ / ℓ₁ * D ≤ κ')
    (hκr : Real.exp κ' ≤ r) (hqs : 6 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1) (hα1 : α ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ} (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) :
    (∀ t : (Fin (2 + 1) → ZMod K) → ℂ, (∀ i, ‖t i‖ ≤ r) →
      ‖Matrix.toPiEuclideanCLM (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
        32 * Real.exp 1 * b' * (2 * C') * r ^ 27) ∧
    (∀ (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) →
      ∀ t : (Fin (2 + 1) → ZMod K) → ℂ, (∀ i, ‖t i‖ ≤ r) →
      ‖Matrix.toPiEuclideanCLM (Matrix.holderQuotient (s := s) fst snd
          (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α)
          (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
            (fst q').1 (snd q').1) *
        weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
          (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
        304 * Real.exp 1 * b' * (2 * C') * r ^ 27) ∧
    (∀ t : (Fin (2 + 1) → ZMod K) → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y' : B₁,
      (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
        ‖(Matrix.comp B₁ B₁ s s ℂ).symm (weakenedCovariance γ w ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' c' (expLinkC q A) (expPhaseC q τ A)
          t) y y'‖) ≤
        (2 * (1 + 2 * Real.exp 1) / bm + 128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C')) *
          r ^ 27 * Real.exp (-(ϑ * dY y y'))) ∧
    ∀ Z : Finset (Fin (2 + 1) → ZMod K),
      ((SimpleGraph.cubeWallGraph (Fin (2 + 1)) (ZMod K)).induce
        (Z : Set (Fin (2 + 1) → ZMod K))).Connected → ∀ y y' : B₁,
      (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
        ‖(Matrix.comp B₁ B₁ s s ℂ).symm (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) Z)
          y y'‖) ≤
        32 * Real.exp 1 * b' ^ 2 * (2 * C') * Real.exp (27 * κ') *
          Real.exp (-(ϑ * dY y y') - κ' * (EuclideanSpace.torusTreeLength K Z).toReal) := by
  have hX' : ∀ k : Fin (2 + 1) → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hκ0 : 0 ≤ κ' := hD0.trans hDκ
  have hκ1 : 1 ≤ Real.exp κ' := Real.one_le_exp hκ0
  have hrq' : (2 : ℝ) ^ (2 + 3) * Real.exp κ' ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| *
      θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
      4 * e * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C' * ℓ₁) ≤ 1 / 2 := by
    have h := mul_le_half_of_le_radius (P := r ^ 27) (P' := Real.exp κ' ^ 27)
      (Y := (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s *
        (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C' * ℓ₁))
      (pow_nonneg (Real.exp_pos _).le _) (pow_le_pow_left₀ (Real.exp_pos _).le hκr 27)
      (le_of_eq_of_le (by ring) hrq)
    exact le_of_eq_of_le (by ring) h
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  have hC'0 : 0 ≤ C' := le_trans (by positivity) hC'
  have key := weakenedFamiliesC_holder_spec_of_gauge_of_zeroRowBounds γ w ρ hγ hγγ hw hρ hw0
    L hb hκ hα1 hϑ hC hC' hCC (B := B) (B₁ := B₁) (Bc := Bc) N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ
    hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 sc K hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i
    hH₀i (Fin (2 + 1) → ZMod K) cubeNeighbours 27 hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb
    A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e hey hei hvG hrq dY D hd htri R hπ
  have keyκ := weakenedFamiliesC_holder_spec_of_gauge_of_zeroRowBounds γ w ρ hγ hγγ hw hρ hw0
    L hb hκ hα1 hϑ hC hC' hCC (B := B) (B₁ := B₁) (Bc := Bc) N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ
    hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 sc K hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i
    hH₀i (Fin (2 + 1) → ZMod K) cubeNeighbours 27 hX' (Real.exp κ') hκ1 π hQPQ q τ ctr Λ hΛ hctr
    hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e hey hei hvG hrq' dY D hd htri R hπ
  have hℓ : (0 : ℝ) < ℓ₁ := Nat.cast_pos.2 (NeZero.pos ℓ₁)
  have h2s := sqrt_card_le_two hs4
  have hE0 : (0 : ℝ) ≤ |a * b'| * (Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 *
      (C' * ℓ₁))) := by positivity
  refine ⟨fun t ht ↦ ?_, fun Q _ fst snd hshort t ht ↦ ?_, fun t ht y y' ↦ ?_,
    fun Z hZc y y' ↦ ?_⟩
  · have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := 0) (dM := 0) (nZ := 1) hℓ ha hbm
      hb'm hΛθ (θ := 0) (by norm_num) hr hC'0 hD0 hDR hDκ (by norm_num) _ rfl).1
    refine (Matrix.norm_toPiEuclideanCLM_le_of_row _ hE0 ((key.1 A hA).1 t ht)).trans ?_
    exact (mul_le_mul_of_nonneg_right h2s hE0).trans hP
  · have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    have hx0 : 0 ≤ |q| * (ℓ₁ * (θ₀ + θ₁)) := by positivity
    have hθ6 : 0 ≤ 6 * |q| * (ℓ₁ * (θ₀ + θ₁)) := by positivity
    have hrow := (key.1 A hA).2.2 Q fst snd hshort
      (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
        (fst q').1 (snd q').1) (6 * |q| * (ℓ₁ * (θ₀ + θ₁))).toNNReal
      (fun k q' hk _ ↦ by
        rw [Real.coe_toNNReal _ hθ6]
        exact Extraction.norm_pairTransport_mul_circleExp_sub_one_le_holderScale hp hθ₀ hA₀ hA
          (by linarith only [hqs, hx0]) hα1 (hshort q') hk) t ht
    rw [Real.coe_toNNReal _ hθ6] at hrow
    have hE1 : (0 : ℝ) ≤ |a * b'| * (Real.exp (|q| * (Λ * θ₁)) *
        (32 * r ^ 27 * (2 + 2 * (6 * |q| * (ℓ₁ * (θ₀ + θ₁))) + 3 * Real.pi) * (C' * ℓ₁))) := by
      have := zero_le_one.trans hr
      positivity
    have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := 0) (dM := 0) (nZ := 1) hℓ ha hbm
      hb'm hΛθ (θ := 6 * |q| * (ℓ₁ * (θ₀ + θ₁))) (by linarith only [hqs]) hr hC'0 hD0 hDR hDκ
      (by norm_num) _ rfl).2.1
    refine (Matrix.norm_toPiEuclideanCLM_le_of_row _ hE1 hrow).trans ?_
    exact (mul_le_mul_of_nonneg_right h2s hE1).trans hP
  · have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := dY y y') (dM := 0) (nZ := 1) hℓ
      ha hbm hb'm hΛθ (θ := 0) (by norm_num) hr hC'0 hD0 hDR hDκ (by norm_num) _ rfl).2.2.1
    have hG := weakenedFamiliesC_covariance_spec_of_gauge_of_zeroRowBounds γ w ρ hγ hγγ hw hρ
      hw0 L hb hκ hα1 hϑ hC hC' hCC (B := B) (B₁ := B₁) (Bc := Bc) N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ
      hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 sc K hNK hdvd hodd hN3 hsc hF₀y hH₀y
      hF₀i hH₀i (Fin (2 + 1) → ZMod K) cubeNeighbours 27 hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr
      hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e hey hei hvG hrq dY D hd htri R hπ A hA t ht y y'
    have hG0 := Matrix.blockMajorant_nonneg Prod.fst Prod.fst (weakenedCovariance γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' c' (expLinkC q A) (expPhaseC q τ A) t)
      y y'
    refine (Matrix.norm_comp_symm_apply_le_sqrt_card_mul_blockMajorant _ y y').trans ?_
    refine (mul_le_mul_of_nonneg_right h2s hG0).trans ?_
    exact (mul_le_mul_of_nonneg_left hG zero_le_two).trans hP
  · have hT := EuclideanSpace.torusTreeLength_add_one_le_card hZc
    have hTne : EuclideanSpace.torusTreeLength K Z ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le_self_add.trans hT)
    have hZ : (EuclideanSpace.torusTreeLength K Z).toReal + 1 ≤ (#Z : ℕ) := by
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hT
      rwa [ENNReal.toReal_add hTne ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_natCast] at this
    have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := dY y y') hℓ ha hbm hb'm hΛθ
      (θ := 0) (by norm_num) hr hC'0 hD0 hDR hDκ hZ _ rfl).2.2.2
    have hM := (keyκ.1 A hA).2.1 Z y y'
    have hM0 := Matrix.blockMajorant_nonneg Prod.fst Prod.fst (weakenedDiracPrimitive γ w ρ p L ℓ₁
      β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) Z)
      y y'
    refine (Matrix.norm_comp_symm_apply_le_sqrt_card_mul_blockMajorant _ y y').trans ?_
    refine (mul_le_mul_of_nonneg_right h2s hM0).trans ?_
    exact (mul_le_mul_of_nonneg_left hM zero_le_two).trans hP

/-- **The calibration factor `c_norm`** (Divergences DEF-W111-SCALE (13), a constant gap, not the
printed constant): the carrier's `a' = 2 C'` at `C' = e^{3ϑ} C`, `C = 2 e^{3ϑ} a'` is
`4 e^{6ϑ} a'`, and at most `4 e^{2γd} a'` when `3ϑ ≤ γd`. -/
theorem zeroRowCalibration_const_eq_and_le {ϑ γd a' : ℝ} (ha' : 0 ≤ a') (hϑγ : 3 * ϑ ≤ γd) :
    2 * (Real.exp (3 * ϑ) * (2 * Real.exp (3 * ϑ) * a')) = 4 * Real.exp (6 * ϑ) * a' ∧
      4 * Real.exp (6 * ϑ) * a' ≤ 4 * Real.exp (2 * γd) * a' := by
  refine ⟨?_, ?_⟩
  · rw [show (6 : ℝ) * ϑ = 3 * ϑ + 3 * ϑ by ring, Real.exp_add]
    ring
  · have h : Real.exp (6 * ϑ) ≤ Real.exp (2 * γd) := Real.exp_le_exp.2 (by linarith only [hϑγ])
    have h4 : 0 ≤ 4 * a' := by positivity
    calc 4 * Real.exp (6 * ϑ) * a' = Real.exp (6 * ϑ) * (4 * a') := by ring
      _ ≤ Real.exp (2 * γd) * (4 * a') := mul_le_mul_of_nonneg_right h h4
      _ = 4 * Real.exp (2 * γd) * a' := by ring

/-- **prop:coarse-local-family-bounds at the source data and FBM1's zero-row constant, with the
reference distances in charge units** (reduction, NOT the source statement, for three reasons:
(1) the constant: the displays hold at `4 e^{6ϑ} a'` in place of the printed `a'`, a constant gap
`c_norm = 4 e^{6ϑ}` (`zeroRowCalibration_const_eq_and_le`; the carrier's fine `ℓ¹` row norm
in place of `N_γ`, Divergences DEF-W111-SCALE (13)); (2) the depth: `k ≥ 1` only (the chart bound
`IsZeroRowConstant.weightedRowNorm_chart_blockedChamberDirac_inv_le` is at `k ≥ 1`; the level-zero
`N_γ^ker` form is owed); (3) the domain: the local reference form below, as in
`exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_chargeDistance`; the
`G̃_k` version is
`exists_chargeCeiling_weakenedFamilies_euclidean_le_of_isZeroRowConstant_of_isLocallyGaugeBounded`).
The source data (QED3.tex 31a47c5): the spinors `s = Fin 2 ⊕ Fin 2`, the Dirac matrices
`fromBlocks (pauli μ) 0 0 (-pauli μ)`, the weights `(6, 6√2, 6√2, 6)`, `Γ = fromBlocks 0 1 1 0`,
the mesh `a = η_k = 1/ℓ₁` with `ℓ₁ = L^k` (l.6878, 6881–6887), `b' = b_k` and `c' = b_L = L⁻¹`
(l.6893–6894), penalty data at `b = 1`, `κ = b_- / L` (`blockPenaltyCoeffs_mesh_conditions`).
For a zero-row constant `(γd, a')` at the cornered translate (FBM1's blocks are centred; every
translate is covered by `exists_isZeroRowConstant`, which gives `IsZeroRowConstant` for all
`a' ≥ a₀`, `γd ≤ γ₀`) and every rate `0 < ϑ`, `ϑ L ≤ 1/6` (the printed rate condition,
l.7776–7777), `3ϑ ≤ γd`: there is the polymer rate `κ` of eq:rg-contraction-polymer-parameters
such that for every large power `M` of `L`, block data `D_c + 2 R_π ≤ 6 L`, `0 < ε ≤ 1/200`, there
is a charge ceiling `ē ∈ (0, 1]` below which the four displays of
`exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_chargeDistance` hold at
`4 e^{6ϑ} a'`. The constants are explicit: `C = 2 e^{3ϑ} a'` (the chart bound), `C' = e^{3ϑ} C`,
`C_V(ϑ)`, `C_C(ϑ)` (`weakenedFamilies_euclidean_le_printedFamilyBounds_of_zeroRowBounds`); no chart
input is left. -/
theorem exists_chargeCeiling_weakenedFamilies_euclidean_le_of_isZeroRowConstant
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : |ρ| ≤ 1) {L : ℕ} [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    {α γd a' : ℝ} (hα1 : α < 1) (h : IsZeroRowConstant ρ L α γd a' fun _ ↦ 0) (ha' : 0 ≤ a')
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑL : ϑ * L ≤ 1 / 6) (hϑγ : 3 * ϑ ≤ γd) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ē ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁],
      1 ≤ k →
      ℓ₁ = L ^ k →
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := Fin 2 ⊕ Fin 2) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      sc = M * ℓ₁ →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      Λ ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      |q| = e →
      0 ≤ θ₀ → 0 ≤ θ₁ → |q| * θ₀ * ℓ₁ ≤ e ^ ε → |q| * θ₁ * ℓ₁ ≤ 3 * e ^ ε →
      ∀ {A₀ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ}
        {ν : (Fin 3 → ZMod (L * Kc)) → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ},
      (∀ j x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧
          x' ∈ cubeSites sc (L * Kc) (cubeNeighbours j)) →
        |A₀ (linkEquiv (x, μ)) - (ν j (x + p (Pi.single μ 1)) - ν j x)| ≤ θ₀) →
      ∀ {A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (weakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
          cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k) (expLinkC q A)
          (expPhaseC q τ A) t)‖ ≤
          32 * Real.exp 1 * blockPenaltyCoeff L k * (4 * Real.exp (6 * ϑ) * a') *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ (Q : Type) [Fintype Q]
          (fst snd : Q → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)),
        (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) →
        ∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
            (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α)
            (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
              (fst q').1 (snd q').1) *
          weakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k) (expLinkC q A)
            (expPhaseC q τ A) t)‖ ≤
          304 * Real.exp 1 * blockPenaltyCoeff L k * (4 * Real.exp (6 * ϑ) * a') *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
            Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K')))
              (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            (weakenedCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc
              (fromBlocks 0 1 1 0) cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k)
              (L : ℝ)⁻¹ (expLinkC q A) (expPhaseC q τ A) t) y y'‖) ≤
          (2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
            128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (4 * Real.exp (6 * ϑ) * a')) *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * Real.exp (-(ϑ * torusDist y y'))) ∧
      ∀ Z : Finset (Fin 3 → ZMod (L * Kc)),
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Z : Set (Fin 3 → ZMod (L * Kc)))).Connected → ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
            Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K')))
              (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            (weakenedDiracPrimitive (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc
              (fromBlocks 0 1 1 0) cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k)
              (expLinkC q A) (expPhaseC q τ A) Z) y y'‖) ≤
          32 * Real.exp 1 * blockPenaltyCoeff L k ^ 2 * (4 * Real.exp (6 * ϑ) * a') *
            Real.exp (27 * (κd + decay₀ + 3 + decay₀)) *
            Real.exp (-(ϑ * torusDist y y') - (κd + decay₀ + 3 + decay₀) *
              (EuclideanSpace.torusTreeLength (L * Kc) Z).toReal) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hC0 : 0 ≤ 2 * Real.exp (3 * ϑ) * a' := by positivity
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ, C' = Real.exp (3 * ϑ) * (2 * Real.exp (3 * ϑ) * a') :=
    ⟨_, rfl⟩
  have hC : 0 ≤ C' := by rw [hC'def]; positivity
  obtain ⟨CV, hCVdef⟩ : ∃ CV : ℝ, CV = Real.exp ϑ * (Fintype.card (Fin 2 ⊕ Fin 2) *
      (|(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) 3| / 2 * (|ρ| + 1))) +
      4 * 1 * ((1 + Fintype.card (Fin 2 ⊕ Fin 2)) / 2) * (4 * Real.exp (3 * ϑ * L)) := ⟨_, rfl⟩
  have hCV : 0 ≤ CV := by rw [hCVdef]; positivity
  obtain ⟨CC, hCCdef⟩ : ∃ CC : ℝ, CC = Real.pi * (Real.exp ϑ * (Fintype.card (Fin 2 ⊕ Fin 2) *
      (|(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) 3| / 2 * (|ρ| + 1))) +
      4 * (1 * (3 * L * ((1 + (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)) / 2 *
        (2 * Real.exp (3 * ϑ * L)))))) := ⟨_, rfl⟩
  obtain ⟨κd, hκ, hLκ, hev⟩ :=
    exists_pow_chargeCeiling_activityNorm_conditions L hL hL1 1 ϑ C' CV CC 0 one_pos
  refine ⟨κd, hκ, hLκ, hev.mono fun M hM ↦ ?_⟩
  intro _ Dc Rπ ε hε hε' hDc hRπ hDR
  obtain ⟨hLM, hM4L, hMF, -, -, hR', -⟩ := hM
  obtain ⟨ē, hē, hē'⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (((eventually_le_nhds (one_pos : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and <|
      (eventually_mul_rpow_le (160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M) one_pos hε).and <|
      (eventually_mul_rpow_le (2 * CV * C' * (1 + 3 * L)) one_pos hε).and <|
      eventually_mul_rpow_le (128 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C' *
        (144 * Real.exp ϑ + 720 * 1 * L * Real.exp (ϑ * (3 * L)))) one_pos hε)
  refine ⟨ē, hē, (hē' ē hē le_rfl).1, fun e he heē ↦ ?_⟩
  obtain ⟨-, h160, hFV, hFH⟩ := hē' e he heē
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m τ π q ℓ₁ _ hk hℓk hsK hp hβt hβ₁t hL₁ hm0 hm1 hdvd hodd
    hN3 hscℓ hQPQ ctr Λ hΛ hctr hτd hτr hτb hΛL θ₀ θ₁ hd hπ hq hθ₀ hθ₁ hq0 hq1 A₀ ν hA₀ A hA
  have hℓ1 : (1 : ℝ) ≤ ℓ₁ := Nat.one_le_cast.2 NeZero.one_le
  have hℓ0 : (0 : ℝ) < ℓ₁ := lt_of_lt_of_le one_pos hℓ1
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hL3 : 3 ≤ L := by rcases hL with ⟨j, hj⟩; omega
  have hM9 : 9 ≤ M := le_trans (by norm_num) ((Nat.pow_le_pow_left hL3 2).trans hLM)
  have hM8 : (8 : ℝ) ≤ M := by exact_mod_cast (by omega : 8 ≤ M)
  have hLMr : (L : ℝ) ≤ M := by
    exact_mod_cast (Nat.le_self_pow two_ne_zero L).trans hLM
  have hscR : (sc : ℝ) = M * ℓ₁ := by rw [hscℓ, Nat.cast_mul]
  have hr : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hPM := rpow_one_div_fiftyFour_pow_sq (zero_le_one.trans hM1)
  have hw3 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last (2 + 1))| ≤ 6 := by
    rw [show (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last (2 + 1)) = 6 from rfl,
      abs_of_pos (by norm_num)]
  have hcs := card_mul_weight_le (Nat.cast_nonneg (Fintype.card (Fin 2 ⊕ Fin 2)))
    (by norm_num) hw3 hρ1
  have hΛθ9 : |q| * (Λ * θ₁) ≤ 9 * L * e ^ ε := by
    have h := mul_le_mul_of_nonneg_left hΛL (mul_nonneg (abs_nonneg q) hθ₁)
    have h' := mul_le_mul_of_nonneg_left hq1 (by linarith only [hL1'] : (0 : ℝ) ≤ 3 * L)
    linarith only [h, h']
  have hB : (0 : ℝ) ≤ 1 / ℓ₁ := div_nonneg zero_le_one hℓ0.le
  have hK : 0 ≤ 144 * Real.exp ϑ + 720 * 1 * L * Real.exp (ϑ * (3 * L)) := by positivity
  have hrow := connectionRow_of_uniform hℓ0 hC (one_le_pow₀ hr) hPM hscR hK he
    (connectionRow_mul_le hϑ.le hℓ1 zero_le_one hcs.1 hcs.2.1 hcs.2.2 hθ₁
      (zero_le_one.trans hΛ) he hq1 hΛθ9) hMF hFH
  have hfr := abs_mul_frameLength_le (Λc := 0) hθ₁ hq1 hΛL (by rw [mul_zero]; positivity) h160
    hL1' hLMr he hε.le
  rw [add_zero] at hfr
  have hΛθ : |q| * (Λ * θ₁) ≤ 1 / 12 := hfr.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    linarith only [this])
  have hrate := fermionRate_conditions_of_mul_le hϑ.le hϑL hDc hRπ hDR
    (by linarith [decay₀_nonneg] : (0 : ℝ) ≤ κd)
  have hϑD : ϑ / ℓ₁ * (Dc * ℓ₁) = ϑ * Dc := by field_simp
  have h3M : 3 * M * e ^ ε ≤ 1 := by
    have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
      Real.one_le_rpow hL1' (by linarith only [hε])
    have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
    have hMe : 0 ≤ (M : ℝ) * e ^ ε := mul_nonneg (zero_le_one.trans hM1) hea.le
    have : 3 * M * e ^ ε ≤ 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by
      have h := mul_le_mul_of_nonneg_right hLp hMe
      linarith only [h, hMe]
    linarith only [this, h160]
  have hbm : (0 : ℝ) < 1 - (L : ℝ)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hL1))
  -- FBM1's penalty data at `b = 1`, `κ = b_- / L` (`blockPenaltyCoeffs_mesh_conditions`)
  have hmesh := blockPenaltyCoeffs_mesh_conditions hL1r hk hℓ0
  have hdy : ∀ x, ‖blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k) (L : ℝ)⁻¹ 0 x‖ ^ 2 ≤
      1 / ℓ₁ * (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k) (L : ℝ)⁻¹ 0 x).re :=
    fun x ↦ by simpa only [one_div] using hmesh.2.2.2.1 x
  have hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k) (L : ℝ)⁻¹ 0
      (σ, false)).re := fun σ ↦ by simpa only [one_div] using hmesh.2.2.2.2.1 σ
  have hcy : ∀ σ, (1 - (L : ℝ)⁻¹) / L / ℓ₁ ≤ (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹
      (blockPenaltyCoeff L k) (L : ℝ)⁻¹ 0 (σ, true)).re := fun σ ↦ by
    simpa only [one_div] using hmesh.2.2.2.2.2.1 σ
  have hdi : ‖(((ℓ₁ : ℝ)⁻¹ * blockPenaltyCoeff L k : ℝ) : ℂ)‖ ^ 2 ≤
      1 / ℓ₁ * ((ℓ₁ : ℝ)⁻¹ * blockPenaltyCoeff L k) := by
    simpa only [one_div] using hmesh.2.2.2.2.2.2.1
  have hfi : 0 ≤ (ℓ₁ : ℝ)⁻¹ * blockPenaltyCoeff L k := by
    simpa only [one_div] using hmesh.2.2.2.2.2.2.2.1
  have hci : (1 - (L : ℝ)⁻¹) / L / ℓ₁ ≤ (ℓ₁ : ℝ)⁻¹ * blockPenaltyCoeff L k := by
    simpa only [one_div] using hmesh.2.2.2.2.2.2.2.2
  have hbk : 0 < blockPenaltyCoeff L k := hbm.trans_le hmesh.1
  have hκ0 : 0 < (1 - (L : ℝ)⁻¹) / L := div_pos hbm hL0
  have ha : (ℓ₁ : ℝ)⁻¹ * ℓ₁ = 1 := inv_mul_cancel₀ hℓ0.ne'
  have h1 := smallConnection_of_uniform hCV hC hL0.le hθ₀ hΛL hq0 hFV
  have h1' : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * (2 * Real.exp (3 * ϑ) * a') ≤ 1 / 2 := by
    have hle : 2 * Real.exp (3 * ϑ) * a' ≤ C' := by
      rw [hC'def]; exact le_mul_of_one_le_left hC0 (Real.one_le_exp (by positivity))
    have hX : 0 ≤ CV * (|q| * ((ℓ₁ + Λ) * θ₀)) := by
      have := zero_le_one.trans hΛ
      positivity
    exact (mul_le_mul_of_nonneg_left hle hX).trans h1
  have hcn : 2 * C' = 4 * Real.exp (6 * ϑ) * a' := by
    rw [hC'def]; exact (zeroRowCalibration_const_eq_and_le ha' hϑγ).1
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have hγγ := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  have hΓΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 1 1 0 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  have hsc4 := four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ
  have hDκ : ϑ / ℓ₁ * (Dc * ℓ₁) ≤ κd + decay₀ + 3 + decay₀ := by
    rw [hϑD]; linarith only [hrate.2.2, decay₀_nonneg]
  have hD0 : 0 ≤ ϑ / ℓ₁ * (Dc * ℓ₁) := by rw [hϑD]; exact hrate.1
  have hDR : ϑ / ℓ₁ * (Dc * ℓ₁) + ϑ * (Rπ + Rπ) ≤ 1 := by
    rw [hϑD]; exact le_of_eq_of_le (by ring) hrate.2.1
  have hκr := exp_fermionPolymerRate_le_of_parameterRadius hL1' hκ hR'
  have hqs := six_mul_abs_mul_add_le he hq0 hq1 hM8 h3M
  subst hℓk hCVdef hCCdef
  have hch := h.weightedRowNorm_chart_blockedChamberDirac_inv_le hϑ.le hϑγ k
    (3 * (sc / (L * L ^ k)) / 2) hk m hm0 hm1
  have key := weakenedFamilies_euclidean_le_printedFamilyBounds_of_zeroRowBounds
    (γ := fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (w := ![6, 6 * √2, 6 * √2, 6])
    hγ hγγ sum_smul_bondDirection_standard hρ standardWeights_pos (B := B)
    (B₁ := Fin 3 → ZMod (L * (M * K'))) (Bc := Bc) (L := L) (b := 1)
    (κ := (1 - (L : ℝ)⁻¹) / L) (α := α) zero_le_one hκ0 hϑ hC0 (le_of_eq hC'def.symm) le_rfl
    (by norm_num) (N := L ^ k * (L * (M * K'))) p hp hβt hβ₁t hL₁ hΓ hΓΓ hbk (inv_nonneg.2 hL0.le)
    hdy hfy hcy hdi hfi hci hm0 (K := L * Kc) hsK hdvd hodd hN3 hsc4 (hch.1 0).1 (hch.1 0).2
    hch.2.1 hch.2.2 (r := (M : ℝ) ^ (1 / 54 : ℝ)) hr hQPQ hΛ hctr hτd hτr hτb hθ₀ hA₀ h1'
    (by linarith only [hΛθ]) (e := 1 / ((L ^ k : ℕ) : ℝ)) (norm_le_of_sq_le_mul_re hB hdy)
    (abs_le_of_sq_le_mul hB hfi hdi) (le_of_eq_of_le (by norm_num) hrow.1)
    (le_of_eq_of_le (by norm_num) hrow.2) (dY := torusDist) (D := Dc * ((L ^ k : ℕ) : ℝ)) hd
    torusDist_triangle (R := Rπ) hπ ha (bm := 1 - (L : ℝ)⁻¹) hbm hmesh.1 hΛθ hD0 hDR
    (κ' := κd + decay₀ + 3 + decay₀) hDκ hκr hqs hα1.le hA
  rw [hcn] at key
  exact key

/-- **prop:coarse-local-family-bounds at the source data and FBM1's zero-row constant, on `G̃_k`**
(reduction, NOT the source statement, for two reasons: (1) the constant `4 e^{6ϑ} a'` in place of
the printed `a'`, a constant gap `c_norm = 4 e^{6ϑ}` (`zeroRowCalibration_const_eq_and_le`,
Divergences DEF-W111-SCALE (13)); (2) the depth `k ≥ 1` only). The domain is the source's: every
cell connection `A` of `G̃_k` (QED3.tex 31a47c5 l.7213–7218), the carrier's
`IsLocallyGaugeBounded ℓ₁ (L M K') M (5 M) e^{-1+ε}` on the fine torus, `ℓ₁ = L^k`, as in
`exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_isLocallyGaugeBounded`,
whose proof this repeats from
`exists_chargeCeiling_weakenedFamilies_euclidean_le_of_isZeroRowConstant`
(`IsLocallyGaugeBounded.exists_cellReference` at `θ₀ = θ₁ = e^{-1+ε}/ℓ₁`). -/
theorem
    exists_chargeCeiling_weakenedFamilies_euclidean_le_of_isZeroRowConstant_of_isLocallyGaugeBounded
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : |ρ| ≤ 1) {L : ℕ} [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    {α γd a' : ℝ} (hα1 : α < 1) (h : IsZeroRowConstant ρ L α γd a' fun _ ↦ 0) (ha' : 0 ≤ a')
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑL : ϑ * L ≤ 1 / 6) (hϑγ : 3 * ϑ ≤ γd) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ē ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁],
      1 ≤ k →
      ℓ₁ = L ^ k →
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := Fin 2 ⊕ Fin 2) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      sc = M * ℓ₁ →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      Λ ≤ 3 * (L * ℓ₁) →
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      |q| = e →
      ∀ {A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ},
      LatticeGauge.Abelian.IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M
        ((5 * M : ℕ) : ℝ) (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (weakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
          cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k) (expLinkC q A)
          (expPhaseC q τ A) t)‖ ≤
          32 * Real.exp 1 * blockPenaltyCoeff L k * (4 * Real.exp (6 * ϑ) * a') *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ (Q : Type) [Fintype Q]
          (fst snd : Q → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)),
        (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) →
        ∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
            (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α)
            (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
              (fst q').1 (snd q').1) *
          weakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k) (expLinkC q A)
            (expPhaseC q τ A) t)‖ ≤
          304 * Real.exp 1 * blockPenaltyCoeff L k * (4 * Real.exp (6 * ϑ) * a') *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
            Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K')))
              (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            (weakenedCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc
              (fromBlocks 0 1 1 0) cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k)
              (L : ℝ)⁻¹ (expLinkC q A) (expPhaseC q τ A) t) y y'‖) ≤
          (2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
            128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (4 * Real.exp (6 * ϑ) * a')) *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * Real.exp (-(ϑ * torusDist y y'))) ∧
      ∀ Z : Finset (Fin 3 → ZMod (L * Kc)),
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Z : Set (Fin 3 → ZMod (L * Kc)))).Connected → ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
            Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K')))
              (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            (weakenedDiracPrimitive (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ p L ℓ₁ β₁
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc
              (fromBlocks 0 1 1 0) cubeNeighbours π 1 (ℓ₁ : ℝ)⁻¹ (blockPenaltyCoeff L k)
              (expLinkC q A) (expPhaseC q τ A) Z) y y'‖) ≤
          32 * Real.exp 1 * blockPenaltyCoeff L k ^ 2 * (4 * Real.exp (6 * ϑ) * a') *
            Real.exp (27 * (κd + decay₀ + 3 + decay₀)) *
            Real.exp (-(ϑ * torusDist y y') - (κd + decay₀ + 3 + decay₀) *
              (EuclideanSpace.torusTreeLength (L * Kc) Z).toReal) := by
  obtain ⟨κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_weakenedFamilies_euclidean_le_of_isZeroRowConstant hρ hρ1 hL hL1 hα1 h ha'
      hϑ hϑL hϑγ
  have hbig : ∀ᶠ M in Filter.map (L ^ ·) atTop, 2 * L ≤ M :=
    Filter.eventually_map.2 ((tendsto_pow_atTop_atTop_of_one_lt hL1).eventually_ge_atTop _)
  refine ⟨κd, hκ, hLκ, (hev.and hbig).mono fun M hMM ↦ ?_⟩
  intro _ Dc Rπ ε hε hε' hDc hRπ hDR
  obtain ⟨ē, hē, hē1, hē'⟩ := hMM.1 Dc Rπ ε hε hε' hDc hRπ hDR
  have hM2 := hMM.2
  refine ⟨ē, hē, hē1, fun e he heē ↦ ?_⟩
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m τ π q ℓ₁ _ hk hℓk hsK hp hβt hβ₁t hL₁ hm0 hm1 hdvd hodd
    hN3 hscℓ hQPQ ctr Λ hΛ hctr hτd hτr hτb hΛL hd hπ hq A hG
  subst hℓk
  have hx1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.one_le_cast.2 NeZero.one_le
  have hx0 : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := zero_lt_one.trans_le hx1
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hM2' : 2 * (L : ℝ) ≤ M := by exact_mod_cast hM2
  have hscR : (sc : ℝ) = M * ((L ^ k : ℕ) : ℝ) := by rw [hscℓ, Nat.cast_mul]
  have hR : (3 * (sc : ℝ) / 2 + 3 * ((L : ℝ) * ((L ^ k : ℕ) : ℝ)) + ((L ^ k : ℕ) : ℝ) + 1) /
      ((L ^ k : ℕ) : ℝ) ≤ ((5 * M : ℕ) : ℝ) := by
    rw [div_le_iff₀ hx0, hscR]
    have h1 : 2 * (L : ℝ) * ((L ^ k : ℕ) : ℝ) ≤ M * ((L ^ k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hM2' hx0.le
    have h2 : ((L ^ k : ℕ) : ℝ) ≤ L * ((L ^ k : ℕ) : ℝ) := le_mul_of_one_le_left hx0.le hL1'
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1, h2, hx1]
  obtain ⟨A₀, ν, hA₀, hA⟩ := hG.exists_cellReference (NeZero.pos M) hsK hR p hp
  have hθ : 0 ≤ e ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ) :=
    div_nonneg (Real.rpow_pos_of_pos he _).le hx0.le
  have hqθ : |q| * (e ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ)) * ((L ^ k : ℕ) : ℝ) = e ^ ε := by
    rw [mul_assoc, div_mul_cancel₀ _ hx0.ne', hq]
    calc e * e ^ (-1 + ε) = e ^ ((1 : ℝ) + (-1 + ε)) := by
          rw [Real.rpow_add he 1 (-1 + ε), Real.rpow_one]
      _ = e ^ ε := by congr 1; ring
  have hqθ3 : |q| * (e ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ)) * ((L ^ k : ℕ) : ℝ) ≤ 3 * e ^ ε := by
    rw [hqθ]
    linarith only [Real.rpow_pos_of_pos he ε]
  exact hē' e he heē p β β₁ m τ π q (L ^ k) hk rfl hsK hp hβt hβ₁t hL₁ hm0 hm1 hdvd hodd hN3 hscℓ
    hQPQ hΛ hctr hτd hτr hτb hΛL hd hπ hq hθ hθ hqθ.le hqθ3 hA₀ hA

end ZeroRowInstance

end AbelianGauge
