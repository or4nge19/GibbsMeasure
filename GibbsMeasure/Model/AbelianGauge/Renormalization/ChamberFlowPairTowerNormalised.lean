/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTowerDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTowerDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroNormaliser

/-!
# The normalisation constant of the fine weight, and the level-zero identity fed into the tower

QED3.tex 31a47c5 eq:term-fine-weight (l.14084–14089) divides by the free determinant on
antiperiodic fermions (l.948–949); the carrier's `fineWeight` divides by the periodic one. This file
states the constant between the two and feeds the normalised level-zero identity
(`inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight`, l.14193) into the two tower reductions of
thm:term-density (eq:term-iterated-density, l.14140–14148), so that their premise `hY₀` is
supplied:

* `AbelianGauge.eq_div_mul_fineWeight_add_chamberSeamField`: `c > 0` and the print's weight at the
  seam reference is `c` times the carrier's fine weight.
* `AbelianGauge.exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flow_levelZero` and
  `AbelianGauge.exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides_levelZero`:
  the two reductions with `hY₀` replaced by the normalised level-zero density.

## References

* QED3.tex 31a47c5: l.948–949, l.10650–10658, l.14084–14089, l.14140–14148, l.14175–14186,
  l.14193.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory ExteriorAlgebra Filter Topology
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer SimpleGraph CubicalCell

section FlowPairTowerNormalised

/-- **The normalisation constant between the print's fine weight and the carrier's** (QED3.tex
31a47c5 eq:term-fine-weight l.14084–14089, the antiperiodic fermions l.948–949; the carrier's
`fineWeight`, R/FineWeight.lean:51, and the seam reference of `chamberLevelZeroDensity`,
R/ChamberLevelZeroDensity.lean:74). READING, said first: the print's
`w_N(B) = e^{-ε^v n³} det(D^ch[qB] + m̄η + m_in) / det(D^ch[0] + m̄η)` on antiperiodic fermions is
represented by the periodic chamber operator at the field `B + A_χ`, `A_χ` the seam field of the
antiperiodic character (the left side below; the carrier has no separate object for it, and its
`fineWeight` divides by the periodic `det 𝒟_M[1]`). For `ρ ≥ 0` and `μ > 0`, with
`M = ρ/2 Σ_i w_i + μ` at the printed weights: the constant `c = det 𝒟_M[1] / det 𝒟_M[e^{iqA_χ}]` is
positive (`det_chamberDiracC_chamberGamma_one_pos`,
`det_chamberDiracC_chamberGamma_linkPhaseC_chamberSeamField_pos`), and for every complex link field
`B`: `e^{-ε^v T³} det 𝒟_{M+m}[e^{iq(B + A_χ)}] / det 𝒟_M[e^{iqA_χ}] = c · fineWeight(B + A_χ)`.
`c` is the displayed ratio: it depends on the side `T`, on `ρ`, `μ` and on `q α_χ`, and not on `B`,
`ε^v` or `m`. At the character `π/q` in every direction the seam determinant is the determinant at
the constant antiperiodic link, `det 𝒟_M[e^{iqA_χ}] = det 𝒟_M[constantLink (π/T)]`
(`det_chamberDiracC_linkPhaseC_chamberSeamField_eq_constantLink`). -/
theorem eq_div_mul_fineWeight_add_chamberSeamField (ρ μ : ℝ) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (T : ℕ)
    [NeZero T] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℝ) :
    0 < (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
        (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField T αχ))).det ∧
    ∀ B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ,
      (Real.exp (-(εv * Fintype.card (Fin 3 → ZMod T))) : ℂ) *
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ + m)
            (linkPhaseC q (B + chamberSeamField T αχ))).det /
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField T αχ))).det =
        (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField T αχ))).det *
        fineWeight (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          (B + chamberSeamField T αχ) := by
  have h1 := det_chamberDiracC_chamberGamma_one_pos T hρ hμ
  have hχ := det_chamberDiracC_chamberGamma_linkPhaseC_chamberSeamField_pos T hρ hμ q αχ
  have key : ∀ E Dm D1 Dχ : ℂ, D1 ≠ 0 → E * Dm / Dχ = D1 / Dχ * (E * Dm / D1) :=
    fun E Dm D1 Dχ hD1 ↦ by rw [div_mul_div_comm, mul_comm D1, mul_div_mul_right _ _ hD1]
  refine ⟨div_pos h1 hχ, fun B ↦ ?_⟩
  unfold fineWeight
  exact key _ _ _ _ h1.ne'

/-- **REDUCTION on hIN and hIN₀ of QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density
(l.14140–14148), along the trajectory, with the level-zero density NORMALISED BY THE CONSTANT
`c(𝒞)`.** PREMISES, named first: `hIN` (the integrated step at the levels `t - 1 - d ≥ 1`,
l.14175–14181) and `hIN₀` (the level-zero step, l.14185–14186), as in
`exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flow`; in place of its premise
`hY₀` the EQUATION `Y_t(B) = c(𝒞)⁻¹ ∫dΨ y_0(B, 𝒞)` on `Dom_t`, `y_0 = chamberLevelZeroDensity` (the
carrier's level-zero density at the seam reference, l.10650–10658 at `k = 0`) and
`c(𝒞) = e^{Σ_X 𝔓(X, 𝒞)} det 𝒟_M[1] / det 𝒟_M[e^{iqA_χ}]`; `hY₀` is then a theorem
(`inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight`). WEAKER THAN THE PRINT, said first:
every density is divided by `c(𝒞)`, the carrier's fine weight being normalised at the periodic
field and the print's `w_N` at the antiperiodic free operator (l.14086–14089, l.948–949;
`eq_div_mul_fineWeight_add_chamberSeamField`), so the right side is the iterated box density of the
carrier's fine weight at the external field `a = 𝒞 + A_χ`; the identification of `Y` with the
trajectory densities is not stated; the weaker-than-print items of that reduction apply.
INSTANCES: `γ` the chamber gammas, `w = (6, 6√2, 6√2, 6)`, `M_f = ρ/2 Σ_i w_i + μ` with `ρ ≥ 0` and
`μ > 0`. CONCLUSION: for every terminal `A ∈ Dom_0`, `Y_0(A) = Y_{t, N_t}((L^t)^{1/2} A)` at
`a = 𝒞 + A_χ`. -/
theorem exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flow_levelZero
    {ρ μ : ℝ} (hρ : 0 ≤ ρ) (hμ : 0 < μ) (L : ℕ)
    [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ t, t = stopLevel L m r T K vK → Real.exp (-depthLogCharge L vK (K - t)) ≤ ē →
      ∀ (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ))
        (pb : ℕ → ℝ),
      (∀ d, Dom d = chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
          (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α) →
      (∀ d, pb d = depthLogCharge L vK (K - (t - 1 - d)) ^ p0) →
      ∀ (Y : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ) → ℂ)
        (εv q mf : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {Cb : Type*}
        (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (towerSize L
            (L * (L ^ m * chamberFlowSide L m T K t)) t)) (Fin 3) → ℂ) → ℂ)
        [LinearOrder (ChamberSite (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t) ×
            (Fin 2 ⊕ Fin 2))]
        (C : LatticeLink (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t))
            (Fin 3) → ℂ),
      (∀ d, d + 1 < t → ∀ A' ∈ Dom d,
        Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          Y (d + 1) (chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) (t - 1 - d) bE A' ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ d, d + 1 = t → ∀ A' ∈ Dom d,
        Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          Y (d + 1) (chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) 0 bE A' ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ B ∈ Dom t, Y t B =
          (Complex.exp (∑ X ∈ Pol, 𝔓 X C) *
              ((chamberDiracC (n := 2) (ZMod.torusCast (towerSize L
                  (L * (L ^ m * chamberFlowSide L m T K t)) t)) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i,
                      (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
                (chamberDiracC (n := 2) (ZMod.torusCast
                    (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t)) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i,
                      (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
                  (linkPhaseC q (chamberSeamField (towerSize L
                      (L * (L ^ m * chamberFlowSide L m T K t)) t) αχ))).det))⁻¹ *
            berezin (Pi.basisFun ℂ ((ChamberSite (towerSize L
                (L * (L ^ m * chamberFlowSide L m T K t)) t) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
              (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ
                  (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t) q αχ εv mf Pol 𝔓
                B C))) →
      ∀ A ∈ Dom 0, Y 0 A = towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE t
        (L * (L ^ m * chamberFlowSide L m T K t)) (fun j ↦ pb j) εv q
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) mf
        (C + chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t) αχ)
        (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flow
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ L hL hL13 hL38 hε hε' hα0 hα1 bE p0
  refine ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht hstop Dom pb hDom hpb Y εv q mf αχ
    Cb Pol 𝔓 _ C hIN hIN₀ hY ↦ ?_⟩
  exact H m r T K vK hm hvK hscale h31 hT hK t ht hstop Dom pb hDom hpb Y εv q
    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) mf
    (C + chamberSeamField _ αχ) hIN hIN₀ fun B hB ↦ (hY B hB).trans
      ((inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight ρ μ hρ hμ _ q αχ εv mf Pol 𝔓 C).2 B)

/-- **REDUCTION on hIN, hW and hIN₀ of QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density
(l.14140–14148), along the trajectory, with the densities on the sides of the integrated step and
the level-zero density NORMALISED BY THE CONSTANT `c(𝒞)`.** PREMISES, named first: `hIN`
(l.14175–14181), `hW` (the side change of the step's output, l.14182–14184) and `hIN₀`
(l.14185–14186), as in `exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides`;
in place of its premise `hY₀` the EQUATION `V_t(B) = c(𝒞)⁻¹ ∫dΨ y_0(B, 𝒞)` on `Dom_t`, with
`y_0 = chamberLevelZeroDensity` and `c(𝒞) = e^{Σ_X 𝔓(X, 𝒞)} det 𝒟_M[1] / det 𝒟_M[e^{iqA_χ}]`;
`hY₀` is then a theorem (`inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight`). WEAKER THAN THE
PRINT, said first: every density is divided by `c(𝒞)` (l.14086–14089, l.948–949;
`eq_div_mul_fineWeight_add_chamberSeamField`), so the right side is the iterated box density of the
carrier's fine weight at `a = 𝒞 + A_χ`; the identification of `Z`, `W`, `V` with the integrated
densities of the trajectory is not stated; the weaker-than-print items of that reduction apply.
INSTANCES: the chamber gammas, `w = (6, 6√2, 6√2, 6)`, `M_f = ρ/2 Σ_i w_i + μ`, `ρ ≥ 0`, `μ > 0`.
CONCLUSION: for `t > 0` and every terminal `A ∈ Dom_0`, `Z_0(A) = Y_{t, N_t}((L^t)^{1/2} A)` with
`Z_0` read through the side equation, at `a = 𝒞 + A_χ`. -/
theorem exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides_levelZero
    {ρ μ : ℝ} (hρ : 0 ≤ ρ) (hμ : 0 < μ) (L : ℕ)
    [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ t, t = stopLevel L m r T K vK → Real.exp (-depthLogCharge L vK (K - t)) ≤ ē →
      ∀ (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ))
        (pb : ℕ → ℝ),
      (∀ d, Dom d = chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
          (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α) →
      (∀ d, pb d = depthLogCharge L vK (K - (t - 1 - d)) ^ p0) →
      ∀ (hS : ∀ d, d < t → towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d =
          L ^ m * chamberFlowSide L m T K (t - 1 - d))
        (Z : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (L ^ m * chamberFlowSide L m T K (t - 1 - d))) (Fin 3) → ℝ) → ℂ)
        (W : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (t - 1 - d)))) (Fin 3) → ℝ) → ℂ)
        (V : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ) → ℂ)
        (εv q mf : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {Cb : Type*}
        (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (towerSize L
            (L * (L ^ m * chamberFlowSide L m T K t)) t)) (Fin 3) → ℂ) → ℂ)
        [LinearOrder (ChamberSite (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t) ×
            (Fin 2 ⊕ Fin 2))]
        (C : LatticeLink (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t))
            (Fin 3) → ℂ),
      (∀ d (hd : d < t), d + 1 < t → ∀ A' ∈ Dom d,
        Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          W d (chamberBlockField L (L ^ m * chamberFlowSide L m T K (t - 1 - d)) (t - 1 - d) bE
            (linkTransport (hS d hd) A') ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ d (hd : d < t) (hd' : d + 1 < t) (X : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (d + 1))) (Fin 3) → ℝ),
        W d (linkTransport (congrArg (fun x ↦ L * x) (hS d hd)) X) =
          Z (d + 1) (linkTransport (hS (d + 1) hd') X)) →
      (∀ d (hd : d < t), d + 1 = t → ∀ A' ∈ Dom d,
        Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          V (d + 1) (chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) 0 bE A' ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ B ∈ Dom t, V t B =
          (Complex.exp (∑ X ∈ Pol, 𝔓 X C) *
              ((chamberDiracC (n := 2) (ZMod.torusCast (towerSize L
                  (L * (L ^ m * chamberFlowSide L m T K t)) t)) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i,
                      (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
                (chamberDiracC (n := 2) (ZMod.torusCast
                    (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t)) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i,
                      (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
                  (linkPhaseC q (chamberSeamField (towerSize L
                      (L * (L ^ m * chamberFlowSide L m T K t)) t) αχ))).det))⁻¹ *
            berezin (Pi.basisFun ℂ ((ChamberSite (towerSize L
                (L * (L ^ m * chamberFlowSide L m T K t)) t) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
              (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ
                  (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t) q αχ εv mf Pol 𝔓
                B C))) →
      ∀ h0 : 0 < t, ∀ A ∈ Dom 0, Z 0 (linkTransport (hS 0 h0) A) =
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE t
            (L * (L ^ m * chamberFlowSide L m T K t))
          (fun j ↦ pb j) εv q
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) mf
        (C + chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t) αχ)
            (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ L hL hL13 hL38 hε hε' hα0 hα1 bE p0
  refine ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht hstop Dom pb hDom hpb hS Z W V εv q
    mf αχ Cb Pol 𝔓 _ C hIN hW hIN₀ hY ↦ ?_⟩
  exact H m r T K vK hm hvK hscale h31 hT hK t ht hstop Dom pb hDom hpb hS Z W V εv q
    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) mf
    (C + chamberSeamField _ αχ) hIN hW hIN₀ fun B hB ↦ (hY B hB).trans
      ((inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight ρ μ hρ hμ _ q αχ εv mf Pol 𝔓 C).2 B)

end FlowPairTowerNormalised

end AbelianGauge
