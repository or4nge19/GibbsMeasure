/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTerminalClauses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartitionFree
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The two free determinants at the chamber gammas, and the level-zero density normalised

QED3.tex 31a47c5 l.14193 (`y_0^x(A_0; a) = w_N(A_0 + a)`), with eq:rg-step-input-density
l.10650–10658 at `k = 0` and the free chamber operator `𝒟_0 = D_B + μ` (l.10265–10271). UNITS:
the fine unit lattice at the bare charge `q` (level zero; no rescaling enters). The free
determinants `det 𝒟_M[1]` (periodic) and `det 𝒟_M[e^{i q A_χ}]` (the seam of the antiperiodic
character) at the chamber gammas `γ_μ = diag(σ_μ, -σ_μ)` are positive for `ρ ≥ 0` and a positive
unit-mesh mass `μ`, so the identity of the counting Berezin integral of the level-zero density
with the fine weight holds without a determinant hypothesis, and the constant
`c(𝒞) = e^{Σ_X 𝔓(X, 𝒞)} det 𝒟_M[1] / det 𝒟_M[A_χ]` is non-zero: `c(𝒞)⁻¹ ∫dΨ y_0(A, 𝒞)` is the fine
weight at `A + (𝒞 + A_χ)`, the premise `hY₀` of the tower-density reduction in its own form.
The six statements that consume `hY₀`: `towerFineDensity_eq_of_integratedStep_depth`,
`towerFineDensity_eq_of_integratedStep`, `towerFineDensity_eq_of_integratedStep_of_sideTransport`,
`exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides`,
`exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flow`,
`towerDensity_add_gradient_of_integratedStep_of_sideTransport`.

* `AbelianGauge.det_chamberDiracC_chamberGamma_linkPhaseC_ofReal_pos`: `det 𝒟_M[e^{iqr}] > 0` for
  every real link field `r`.
* `AbelianGauge.det_chamberDiracC_chamberGamma_linkPhaseC_chamberSeamField_pos`: at the seam.
* `AbelianGauge.det_chamberDiracC_chamberGamma_one_pos`: at the periodic field `1`.
* `AbelianGauge.berezin_chamberLevelZeroDensity_eq_mul_fineWeight_of_pos`: the level-zero
  identity without the hypothesis on `det 𝒟_M[1]`.
* `AbelianGauge.inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight`: the normaliser is non-zero
  and the normalised density is the fine weight.
* `AbelianGauge.inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight_of_external_zero`: at the
  start of the flow (`𝔓_0 = 0`, l.13524) the normaliser is the reference ratio.

## References

* QED3.tex 31a47c5: l.10265–10271, l.10650–10658, l.13524, l.14193; [PR1] §5.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm

open scoped ComplexOrder

namespace AbelianGauge

open Extraction

section LevelZeroNormaliser

/-- The printed chamber weights `(6, 6√2, 6√2, 6)` are positive. -/
theorem chamberWeights_pos : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
  intro i
  fin_cases i <;> simp

/-- **The free chamber determinant at a real link field is positive** ([PR1] §5.1,
`det 𝒟 = |det 𝒟_σ|² > 0` for the doubled spins; QED3.tex 31a47c5 l.10265–10271, the free chamber
operator `𝒟_0 = D_B + μ` with diagonal `M = ρ/2 Σ w + μ`): at the chamber gammas
`γ_μ = diag(σ_μ, -σ_μ)` and the printed weights, for `ρ ≥ 0` and `μ > 0`, every real link field
`r` and every charge `q`, `det 𝒟_M[e^{i q r}] > 0` (`linkPhaseC_ofReal_eq_circle`,
`chamberDiracC_coe`, `det_chamberDirac_fromBlocks_neg_pos`). UNITS: any torus, the bare charge. -/
theorem det_chamberDiracC_chamberGamma_linkPhaseC_ofReal_pos (T : ℕ) [NeZero T] {ρ μ : ℝ}
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) (q : ℝ) (r : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    0 < (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
      (linkPhaseC q fun l ↦ (r l : ℂ))).det := by
  rw [linkPhaseC_ofReal_eq_circle, chamberDiracC_coe]
  exact det_chamberDirac_fromBlocks_neg_pos (σ := pauli) (ZMod.torusCast T) _ ρ _
    isHermitian_pauli hρ (fun i ↦ (chamberWeights_pos i).le) (by linarith) _

/-- **The free chamber determinant at the seam is positive** (QED3.tex 31a47c5 l.10265–10271, the
antiperiodic character carried by the seam field `A_χ`, l.6428–6431): `det 𝒟_M[e^{i q A_χ}] > 0`
for `ρ ≥ 0`, `μ > 0` and every real character `α_χ` (the seam field is real). -/
theorem det_chamberDiracC_chamberGamma_linkPhaseC_chamberSeamField_pos (T : ℕ) [NeZero T]
    {ρ μ : ℝ} (hρ : 0 ≤ ρ) (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    0 < (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
      (linkPhaseC q (chamberSeamField T αχ))).det :=
  det_chamberDiracC_chamberGamma_linkPhaseC_ofReal_pos T hρ hμ q
    (fun l ↦ (CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l) : ℝ))

/-- **The periodic free chamber determinant is positive** (QED3.tex 31a47c5 l.10265–10271; the
normalisation of the carrier's fine weight): `det 𝒟_M[1] > 0` at the chamber gammas for `ρ ≥ 0`
and `μ > 0` (`det_chamberDiracC_one_pos` at `σ = pauli`). -/
theorem det_chamberDiracC_chamberGamma_one_pos (T : ℕ) [NeZero T] {ρ μ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) :
    0 < (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det :=
  det_chamberDiracC_one_pos T (σ := pauli) isHermitian_pauli (fun i ↦ (chamberWeights_pos i).le)
    hρ (by linarith)

/-- **The level-zero density is the fine weight up to the two references, without a determinant
hypothesis** (QED3.tex 31a47c5 l.14193, `y_0^x(A_0; a) = w_N(A_0 + a)`, with
eq:rg-step-input-density l.10650–10658 at `k = 0`). UNITS: the fine unit lattice at the bare
charge `q`. WEAKER than the print, said first: the factor `e^{Σ_X 𝔓(X, 𝒞)}` and the constant ratio
`det 𝒟_M[1] / det 𝒟_M[A_χ]` of the two references stay (the carrier's `fineWeight` is normalised at
the periodic field `1`, the print's `w_N` at the antiperiodic `𝒟[0]`, represented at the seam
`A_χ`). For `ρ ≥ 0` and `μ > 0` the hypothesis on `det 𝒟_M[1]` of
`berezin_chamberLevelZeroDensity_eq_mul_fineWeight` is discharged by
`det_chamberDiracC_chamberGamma_one_pos`. -/
theorem berezin_chamberLevelZeroDensity_eq_mul_fineWeight_of_pos (ρ μ : ℝ) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (T : ℕ) [NeZero T] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℝ)
    {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    berezin (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C)) =
      Complex.exp (∑ X ∈ Pol, 𝔓 X C) *
        (fineWeight (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ εv q
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
            ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ) *
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField T αχ))).det) :=
  berezin_chamberLevelZeroDensity_eq_mul_fineWeight ρ μ T q αχ εv m Pol 𝔓 A C
    (det_chamberDiracC_chamberGamma_one_pos T hρ hμ).ne'

/-- Label RV138-h. THE LEVEL-ZERO IDENTITY AT THE CARRIER'S REFERENCE; hY₀ IN FORM, NOT FED. UNITS:
the fine unit lattice at the bare charge q (the print's 'field on the original unit lattice',
l.14084). The print's w_N divides by det(D^ch[0] + m̄η) (l.14086–14089) on antiperiodic fermions
(l.948–949); the carrier's fineWeight divides by the PERIODIC free determinant det 𝒟_M[1], and
chamberLevelZeroDensity is normalised at the seam A_χ. Hence w_N of the print at B is c ·
fineWeight(B + A_χ) with c = det 𝒟_M[1]/det 𝒟_M[A_χ] > 0, and this statement is the print's
y_0^x(A_0; a) = w_N(A_0 + a) (l.14193) divided by c(𝒞) = e^{Σ_X 𝔓(X, 𝒞)} c, at a = 𝒞 + A_χ. c does
not depend on A, on 𝒞 at 𝔓 = 0, on ε^v or m; it depends on the side, ρ, μ and q α_χ. It is the
premise hY₀ of the six tower reductions in form, at V = c(𝒞)⁻¹ ∫dΨ y_0; those are linear in their
densities, so with every density divided by c(𝒞) their conclusions read c(𝒞)⁻¹ y = towerFineDensity.
NOT COMPILED: that instance. A statement that names the value of a partition function, or compares
two sides or two characters, carries c.

**The normalised level-zero density is the fine weight: `hY₀` in its own form** (QED3.tex
31a47c5 l.14193, `y_0^x(A_0; a) = w_N(A_0 + a)`; the premise `hY₀` of
`towerFineDensity_eq_of_integratedStep_of_sideTransport`, `V B = w_N(B + a)`, at
`V B = c(𝒞)⁻¹ ∫dΨ y_0(B, 𝒞)` and `a = 𝒞 + A_χ`). UNITS: the fine unit lattice at the bare charge
`q`. WEAKER than the print, said first: the normaliser
`c(𝒞) = e^{Σ_X 𝔓(X, 𝒞)} det 𝒟_M[1] / det 𝒟_M[A_χ]` is explicit (the print's `w_N` is normalised at
the antiperiodic `𝒟[0]` and its `𝔓_0` vanishes, l.13524), and `a` carries the seam field `A_χ` of
the carrier's antiperiodic reference. For `ρ ≥ 0` and `μ > 0`: `c(𝒞) ≠ 0` (both free determinants
are positive), and for every real `A`, `c(𝒞)⁻¹ ∫dΨ y_0(A, 𝒞) = w_N(A + (𝒞 + A_χ))`. -/
theorem inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight (ρ μ : ℝ) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (T : ℕ) [NeZero T] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℝ)
    {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    Complex.exp (∑ X ∈ Pol, 𝔓 X C) *
        ((chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField T αχ))).det) ≠ 0 ∧
      ∀ A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ,
        (Complex.exp (∑ X ∈ Pol, 𝔓 X C) *
            ((chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
              (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
                (linkPhaseC q (chamberSeamField T αχ))).det))⁻¹ *
          berezin (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C)) =
        fineWeight (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          ((fun l ↦ (A l : ℂ)) + (C + chamberSeamField T αχ)) := by
  have h1 := (det_chamberDiracC_chamberGamma_one_pos T hρ hμ).ne'
  have hχ := (det_chamberDiracC_chamberGamma_linkPhaseC_chamberSeamField_pos T hρ hμ q αχ).ne'
  have key : ∀ e D1 Dχ W : ℂ, e ≠ 0 → D1 ≠ 0 → Dχ ≠ 0 →
      (e * (D1 / Dχ))⁻¹ * (e * (W * D1 / Dχ)) = W := fun e D1 Dχ W he hD1 hDχ ↦ by
    rw [show e * (W * D1 / Dχ) = e * (D1 / Dχ) * W by ring,
      inv_mul_cancel_left₀ (mul_ne_zero he (div_ne_zero hD1 hDχ))]
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero h1 hχ), fun A ↦ ?_⟩
  have hW : (fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ =
      (fun l ↦ (A l : ℂ)) + (C + chamberSeamField T αχ) := add_assoc _ _ _
  rw [berezin_chamberLevelZeroDensity_eq_mul_fineWeight_of_pos ρ μ hρ hμ T q αχ εv m Pol 𝔓 A C,
    hW]
  exact key _ _ _ _ (Complex.exp_ne_zero _) h1 hχ

/-- Label RV138-h. THE LEVEL-ZERO IDENTITY AT THE CARRIER'S REFERENCE; hY₀ IN FORM, NOT FED. UNITS:
the fine unit lattice at the bare charge q (the print's 'field on the original unit lattice',
l.14084). The print's w_N divides by det(D^ch[0] + m̄η) (l.14086–14089) on antiperiodic fermions
(l.948–949); the carrier's fineWeight divides by the PERIODIC free determinant det 𝒟_M[1], and
chamberLevelZeroDensity is normalised at the seam A_χ. Hence w_N of the print at B is c ·
fineWeight(B + A_χ) with c = det 𝒟_M[1]/det 𝒟_M[A_χ] > 0, and this statement is the print's
y_0^x(A_0; a) = w_N(A_0 + a) (l.14193) divided by c(𝒞) = e^{Σ_X 𝔓(X, 𝒞)} c, at a = 𝒞 + A_χ. c does
not depend on A, on 𝒞 at 𝔓 = 0, on ε^v or m; it depends on the side, ρ, μ and q α_χ. It is the
premise hY₀ of the six tower reductions in form, at V = c(𝒞)⁻¹ ∫dΨ y_0; those are linear in their
densities, so with every density divided by c(𝒞) their conclusions read c(𝒞)⁻¹ y = towerFineDensity.
NOT COMPILED: that instance. A statement that names the value of a partition function, or compares
two sides or two characters, carries c.

**At the start of the flow the normaliser is the reference ratio** (QED3.tex 31a47c5 l.13524,
`𝔓_0 = 0`, and l.14193): with the zero external family, `c = det 𝒟_M[1] / det 𝒟_M[A_χ] ≠ 0` and
`c⁻¹ ∫dΨ y_0(A, 𝒞) = w_N(A + (𝒞 + A_χ))` for every real `A` and every external connection `𝒞`.
UNITS: the fine unit lattice at the bare charge `q`. A corollary of
`inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight` at `𝔓 = 0`. -/
theorem inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight_of_external_zero (ρ μ : ℝ)
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) (T : ℕ) [NeZero T] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (εv m : ℝ) {Cb : Type*} (Pol : Finset (Finset Cb))
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
        (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField T αχ))).det ≠ 0 ∧
      ∀ A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ,
        ((chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
            (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
              (linkPhaseC q (chamberSeamField T αχ))).det)⁻¹ *
          berezin (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1
              (chamberLevelZeroDensity ρ μ T q αχ εv m Pol (fun _ _ ↦ 0) A C)) =
        fineWeight (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          ((fun l ↦ (A l : ℂ)) + (C + chamberSeamField T αχ)) := by
  obtain ⟨h, H⟩ := inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight ρ μ hρ hμ T q αχ εv m Pol
    (fun _ _ ↦ 0) C
  simp only [Finset.sum_const_zero, Complex.exp_zero, one_mul] at h H
  exact ⟨h, H⟩

end LevelZeroNormaliser

end AbelianGauge
