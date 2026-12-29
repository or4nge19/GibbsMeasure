/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTunedLawComparisonCeiling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderCoarse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseMean
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityTunedPrintForm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlled

/-!
# The mean of the determinant of the coarse operator of the photon tower

QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 9 (l.5343–5358), first display
(l.5347–5350): `𝖤^{A'} det 𝒟 = Y_*(A') / 𝓕_{k⋆}(A'; 0)`, the quotient of the Berezin integral of
the density of the level by its scalar part, and its bound by `1.21` times a coarse
determinant. This file owns

* `AbelianGauge.berezin_val_towerDensity_mul_setIntegral_det_eq`: the identity at the
  generality of the tower, with no premise: `Y · ∫ det B = 𝓕(A; 0) · ∫ det B det 𝒟` at every real
  added mass, depth, radii and terminal field;
* `AbelianGauge.berezin_val_gaussianDensity_eq_constCoeff_mul`: for a Gaussian density with an
  even interaction `V`, `Y = 𝓕(0) e^{-V_{00}} ∫ dΨ e^{-⟨Ψ̄, D Ψ⟩} e^V`: the reference determinant
  and the scalar exponent cancel in the quotient;
* `AbelianGauge.setIntegral_det_mul_det_towerCoarseOperator_eq_of_eq_gaussianDensity`: the mean
  of `det 𝒟` of a tower whose density is such a Gaussian density;
* `AbelianGauge.isUnit_det_and_norm_terminalRemainder_coarseOperatorC_chamberSitePhase_le`: the
  terminal remainder at the level-`k` chamber operator of a real field, with that operator
  itself as the reference;
* `AbelianGauge.re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_gaussianDensity`: the
  bound `Re ∫ det B det 𝒟 ≤ 1.21 |d| ∫ det B` from a remainder `1/16` and `|V_{00}| ≤ 1/8`, and
  its form `…_of_eq_chamberGaussianDensity` at a level-`k` chamber operator of a real field;
* `AbelianGauge.setIntegral_div_le_add_three_mul_of_chamber_mean_self`: Step 9 at the chamber
  operator of a real field with the mean of the determinant bounded at that operator;
* the WITNESS of the frame statement at a nonzero coclosed field of mean zero (an
  `example` after it; the field is `exists_ne_zero_divergence_eq_zero_abs_curl_le`);
* `AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd`:
  at the tuned stop, at every terminal field of Step 1 of mean zero,
  `𝖤^{A'} det 𝒟 ≤ 1.21 det D_{k⋆}(𝒜')` and Step 9, `𝖯^{A'}(𝓖ᶜ) ≤ e_⋆^{5/4-12ε} + 3 𝖯^{0,A'}(𝓖ᶜ)`
  for every Borel set, with no premise beyond the frame.

DIFFERENCE FROM THE PRINT, said first: the print bounds `𝖤^{A'} det 𝒟` by `1.21 det D_{k⋆}(c_θ)`
through the remainder identity at the reference `c_θ` (l.5348) and then compares `det 𝒟` with
`det D_{k⋆}(c_θ)` by two applications of (K23) (l.5352), which needs
`‖D_{k⋆}(𝒜') - D_{k⋆}(c_θ)‖ ≤ ϰ_D`. Here the reference is `D_{k⋆}(𝒜')` itself: the quadratic
change of the remainder vanishes, one application of (K23) is used, and the last display of
Step 9 holds for every field of Step 1, not only for the pairs of Step 8.

Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: l.5130–5184, l.5343–5358, l.8276–8284.
* QED3.tex 31a47c5: l.14831–14858, l.14961–14995.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory LatticeGauge LatticeGauge.Abelian AffineSignedPerm
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **The arithmetic of the first display of Step 9** (QED3_supplement.tex 4c4750b
l.5347–5350: `(1 + vrem) exp(-∑ E_{⋆,00}) ≤ 1.21` from `|vrem| ≤ 1/16` and
`|∑ E_{⋆,00}| ≤ 1/8`): for complex `Z`, `d ≠ 0` and `c` with `|Z / d - 1| ≤ 1/16` and
`|c| ≤ 1/8`, `|e^{-c} Z| ≤ 1.21 |d|`; `e^{1/8} = (e^{1/16})² ≤ (273/256)²`. -/
theorem norm_exp_neg_mul_le_of_norm_div_sub_one_le {Z d c : ℂ} (hd : d ≠ 0)
    (hZ : ‖Z / d - 1‖ ≤ 1 / 16) (hc : ‖c‖ ≤ 1 / 8) :
    ‖Complex.exp (-c) * Z‖ ≤ 1.21 * ‖d‖ := by
  have h1 : ‖Z / d‖ ≤ 17 / 16 := by
    have h := norm_add_le (1 : ℂ) (Z / d - 1)
    rw [add_sub_cancel, NormOneClass.norm_one] at h
    linarith only [h, hZ]
  have hZd : d * (Z / d) = Z := by field_simp
  have h2 : ‖Z‖ ≤ ‖d‖ * (17 / 16) :=
    calc ‖Z‖ = ‖d * (Z / d)‖ := by rw [hZd]
      _ = ‖d‖ * ‖Z / d‖ := _root_.norm_mul _ _
      _ ≤ ‖d‖ * (17 / 16) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hkey : Real.exp (1 / 16) ≤ 1 + 1 / 16 + (1 / 16) ^ 2 := by
    have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 16)
      (abs_le.2 ⟨by norm_num, by norm_num⟩))).2
    linarith only [h]
  have h8 : Real.exp (1 / 8) = Real.exp (1 / 16) * Real.exp (1 / 16) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hre : (-c).re ≤ 1 / 8 := (Complex.re_le_norm _).trans (by rw [_root_.norm_neg]; exact hc)
  have h3 : ‖Complex.exp (-c)‖ ≤ 569 / 500 := by
    rw [Complex.norm_exp]
    calc Real.exp (-c).re ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 hre
      _ = Real.exp (1 / 16) * Real.exp (1 / 16) := h8
      _ ≤ (1 + 1 / 16 + (1 / 16) ^ 2) * (1 + 1 / 16 + (1 / 16) ^ 2) :=
          mul_le_mul hkey hkey (Real.exp_pos _).le (by norm_num)
      _ ≤ 569 / 500 := by norm_num
  have h121 : (1.21 : ℝ) = 121 / 100 := by norm_num
  have hd0 : 0 ≤ ‖d‖ := norm_nonneg d
  rw [_root_.norm_mul, h121]
  calc ‖Complex.exp (-c)‖ * ‖Z‖ ≤ 569 / 500 * (‖d‖ * (17 / 16)) :=
        mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)
    _ ≤ 121 / 100 * ‖d‖ := by linarith only [hd0]

/-- **The weighted norm of the stop interaction against the terminal smallness, for real
letters** (QED3_supplement.tex 4c4750b l.5351: `|∑ E_{⋆,00}| ≤ 4 e_⋆^{1/4-6ε} K_pol (ℓ_⋆/M)³`
"and the second and third clauses of the terminal smallness, with `c_fl = 3294 K_pol`, give the
two inequalities" `≤ e_⋆^{1/4-7ε} ≤ 1/8`): for `0 < e ≤ 1`, `ε ≥ 0`, `0 ≤ side ≤ n`, `K ≥ 0`
and `3 K ≤ 5 c_fl`, from `4 (2 C_0 + K + 5 c_fl + 6) n³ ≤ e^{-ε}` and `e^{1/4-9ε} ≤ 1/8`: the
size `X = 4 e^{1/4-6ε} K side³` is at most `(2 C_0 + 4 K + 4) e^{1/4-8ε} n³` (the bound asked of
the interaction by the terminal remainder at the polymer constant `4 K`), `X ≤ 1/8`, and the
second clause holds at the polymer constant `4 K` and the fluctuation constant `0`. -/
theorem four_mul_rpow_mul_le_of_terminalSmallness {e ε C₀ K cfl n side : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (hε : 0 ≤ ε) (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hcfl : 3 * K ≤ 5 * cfl)
    (hside0 : 0 ≤ side) (hside : side ≤ n)
    (hT2 : 4 * (2 * C₀ + K + 5 * cfl + 6) * n ^ 3 ≤ e ^ (-ε))
    (hT3 : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8) :
    4 * e ^ (1 / 4 - 6 * ε) * (K * side ^ 3) ≤
        (2 * C₀ + 4 * K + 4) * e ^ (1 / 4 - 8 * ε) * n ^ 3 ∧
      4 * e ^ (1 / 4 - 6 * ε) * (K * side ^ 3) ≤ 1 / 8 ∧
      4 * (2 * C₀ + 4 * K + 5 * 0 + 6) * n ^ 3 ≤ e ^ (-ε) := by
  have hn0 : 0 ≤ n := hside0.trans hside
  have hn3 : 0 ≤ n ^ 3 := pow_nonneg hn0 3
  have hs3 : side ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ hside0 hside 3
  have t6 : 0 ≤ e ^ (1 / 4 - 6 * ε) := (Real.rpow_pos_of_pos he _).le
  have t8 : 0 ≤ e ^ (1 / 4 - 8 * ε) := (Real.rpow_pos_of_pos he _).le
  have h68 : e ^ (1 / 4 - 6 * ε) ≤ e ^ (1 / 4 - 8 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith only [hε])
  have h79 : e ^ (1 / 4 - 7 * ε) ≤ e ^ (1 / 4 - 9 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith only [hε])
  have hmul : e ^ (1 / 4 - 6 * ε) * e ^ (-ε) = e ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have h4K : 4 * K * n ^ 3 ≤ e ^ (-ε) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hC, hK, hcfl]) hn3).trans hT2
  have hKs : K * side ^ 3 ≤ K * n ^ 3 := mul_le_mul_of_nonneg_left hs3 hK
  refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right (by linarith only [hcfl]) hn3).trans hT2⟩
  · calc 4 * e ^ (1 / 4 - 6 * ε) * (K * side ^ 3)
        ≤ 4 * e ^ (1 / 4 - 8 * ε) * (K * n ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h68 (by norm_num)) hKs
            (mul_nonneg hK (pow_nonneg hside0 3)) (mul_nonneg (by norm_num) t8)
      _ = 4 * K * e ^ (1 / 4 - 8 * ε) * n ^ 3 := by ring
      _ ≤ (2 * C₀ + 4 * K + 4) * e ^ (1 / 4 - 8 * ε) * n ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hC]) t8) hn3
  · calc 4 * e ^ (1 / 4 - 6 * ε) * (K * side ^ 3)
        ≤ 4 * e ^ (1 / 4 - 6 * ε) * (K * n ^ 3) :=
          mul_le_mul_of_nonneg_left hKs (mul_nonneg (by norm_num) t6)
      _ = e ^ (1 / 4 - 6 * ε) * (4 * K * n ^ 3) := by ring
      _ ≤ e ^ (1 / 4 - 6 * ε) * e ^ (-ε) := mul_le_mul_of_nonneg_left h4K t6
      _ = e ^ (1 / 4 - 7 * ε) := hmul
      _ ≤ 1 / 8 := h79.trans hT3

section Grassmann

open Filter Topology ProbabilityTheory ExteriorAlgebra EuclideanSpace
open scoped ComplexOrder
open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph
  ExteriorAlgebra.WeightedEven

/-- The Gaussian form of `D - D` has weighted coefficient norm `0`, at every nonnegative weight
(the quadratic change of the terminal remainder at the reference itself). -/
theorem weightedCoeffNorm_gaussianForm_sub_self_le {κ : Type*} [Fintype κ] [LinearOrder κ]
    (D : Matrix κ κ ℂ) {wt : κ ×ₗ Fin 2 → ℝ} (hw : 0 ≤ wt) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) wt (gaussianForm (D - D)) ≤ 0 := by
  have h := weightedCoeffNorm_gaussianForm_le (D - D) (w := wt) hw
  rw [sub_self] at h ⊢
  simp only [Matrix.zero_apply, _root_.norm_zero, zero_mul, Finset.sum_const_zero] at h
  exact h

/-- **The Berezin integral of a Gaussian density against its scalar part** (QED3_supplement.tex
4c4750b l.5345–5348: `𝓕_{k⋆}(A'; 0) = det D_{k⋆}(0)⁻¹ exp ∑_X E_{⋆,00}(X)` and
`Y_*(A') / 𝓕_{k⋆}(A'; 0)`): for the Gaussian density
`(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)` of a reference matrix `D₀`, a quadratic action `A`, a
scalar exponent `c` and an even interaction `V`, the Berezin integral is the scalar part times
`e^{-V_{00}} ∫ dΨ e^{-⟨Ψ̄, A Ψ⟩} e^V`, `V_{00}` the scalar part of `V`. The reference
determinant and the exponent `c` do not enter the quotient; there is no hypothesis. -/
theorem berezin_val_gaussianDensity_eq_constCoeff_mul {κ : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (D₀ A : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) =
      constCoeff (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) *
        (Complex.exp (-(constCoeff (WeightedEven.val _ w V))) *
          berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
            (IsNilpotent.exp (gaussianForm A) * WeightedEven.val _ w (NormedSpace.exp V))) := by
  have hcc : ∀ x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ), constCoeff x = algebraMapInv x :=
    fun x ↦ by rw [constCoeff_apply, repr_empty_eq_algebraMapInv]
  have hC : constCoeff (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) =
      (D₀.det)⁻¹ * Complex.exp c * Complex.exp (constCoeff (WeightedEven.val _ w V)) := by
    rw [WeightedEven.gaussianDensity, map_smul, map_smul, smul_eq_mul, hcc, hcc,
      WeightedEven.algebraMapInv_val_exp]
    simp only [map_add, WeightedEven.val_gaussianFormEven, algebraMapInv_gaussianForm, zero_add]
  have hB : berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) =
      (D₀.det)⁻¹ * Complex.exp c * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm A) * WeightedEven.val _ w (NormedSpace.exp V)) := by
    rw [WeightedEven.gaussianDensity, map_smul, WeightedEven.val_exp_gaussianFormEven_add,
      map_smul, smul_eq_mul]
  have key : ∀ a E E' Zb : ℂ, E * E' = 1 → a * Zb = a * E * (E' * Zb) :=
    fun a E E' Zb h ↦ by linear_combination (-(a * Zb)) * h
  rw [hB, hC]
  exact key _ _ _ _ (by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero])

end Grassmann

section Chamber

open Extraction ExteriorAlgebra

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- The level-`k` chamber link field of a real field, with the seam, is real (the photon field
`H_k X` and the seam connection are real). -/
theorem im_chamberPhotonField_add_zero_add_chamberSeamField {L : ℕ} [NeZero L] (k N : ℕ)
    [NeZero N] (X : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)) :
    ((chamberPhotonField L k N rfl X + 0 + chamberSeamField (L ^ k * N) αχ) l).im = 0 := by
  rw [chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal]
  exact Complex.ofReal_im _

/-- **The terminal remainder at the level-`j` chamber operator of a real field, with that
operator as the reference** (QED3.tex 31a47c5 eq:term-density-remainder l.14964–14969 and its
proof l.14979–14995, at the reference `D_j(B)` in the place of the twist; the remainder of
QED3_supplement.tex 4c4750b l.5348): for a Hermitian spin family, nonnegative balanced weights,
`ρ ≥ 0`, `L > 1`, `j ≥ 1`, a torus `T = L^j N'`, `μ > 0` and a REAL link field `B`, under the
first three stop conditions (l.14832–14836) at the side `N'`, at the weight
`a₂ = C₀⁻¹ e^{-1/4+ε}` and for every even interaction `V` of weighted norm at most
`(2C₀ + c_κ + 4) e^{1/4-8ε} N'³`: `D_j(B)` is invertible and
`|∫ dΨ e^{-⟨Ψ̄, D_j(B) Ψ⟩} e^V / det D_j(B) - 1| ≤ ½ e^{1/4-9ε}`. It is
`AffineSignedPerm.isUnit_and_norm_terminalRemainder_le_of_termStop` at the `U(1)` phases of `B`
on both sides: the quadratic change vanishes, so its premise is the bound of `V` alone. -/
theorem isUnit_det_and_norm_terminalRemainder_coarseOperatorC_chamberSitePhase_le
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L : ℕ) [NeZero L] (hL : 1 < L) (j : ℕ) (hj : 1 ≤ j) {T N' : ℕ} [NeZero T] [NeZero N']
    (hT : T = L ^ j * N') {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    [LinearOrder ((Fin 3 → ZMod N') × s)]
    {wt : ((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (hB : ∀ l, (B l).im = 0)
    {e ε C₀ cκ cfl : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (hC₀ : 1 ≤ C₀)
    (hcard : (Fintype.card ((Fin 3 → ZMod N') × s) : ℝ) ≤ 4 * (N' : ℝ) ^ 3)
    (hcκ : 0 ≤ cκ) (hcfl : 0 ≤ cfl) (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (hs₁ : 8 * C₀ ^ 2 * (N' : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) j)⁻¹ + μ⁻¹) ≤ e ^ (-ε / 2))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N' : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2)) 1)
    (hV : weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2)) wt
        (WeightedEven.val _ 1 V) ≤ (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (N' : ℝ) ^ 3) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L j) μ (linkPhaseC q B) (chamberSitePhase L j q B)).det ∧
      ‖berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L j) μ (linkPhaseC q B) (chamberSitePhase L j q B))) *
            WeightedEven.val _ 1 (NormedSpace.exp V)) /
          (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L j) μ (linkPhaseC q B) (chamberSitePhase L j q B)).det - 1‖ ≤
        1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  have hψ := norm_chamberSitePhase_of_im_eq_zero L j q hB
  obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_im_eq_zero hB
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) j :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hj)
  have hb1 : blockPenaltyCoeff (L : ℝ) j ≤ 1 := blockPenaltyCoeff_le_one hL1 hj
  have hη : (0 : ℝ) < ((L ^ j : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j))
  have hN0 : (L ^ j) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero j (NeZero.ne L))
  have H := isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (ZMod.torusCast T) hγ hw0 hwb hρ (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) hη hb hμ
    hN0 (card_filter_torusBlockIndex_siteCast (L ^ j) hT)
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b))) _ hψ
  rw [linkPhaseC_ofReal_eq_circle q r]
  refine isUnit_and_norm_terminalRemainder_le_of_termStop (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff (L : ℝ) j) μ hγ hρ hw0 hwb hη hb hb1 hμ hN0
    (card_filter_torusBlockIndex_siteCast (L ^ j) hT)
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L j q fun l ↦ (r l : ℂ)) hψ H.2.1 he0 he1 hε0 hε hC₀
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne N')) hcard hcκ hcfl hwt hs₁ hs₂ hs₃ _ _ V ?_
  exact (add_le_add (weightedCoeffNorm_gaussianForm_sub_self_le _
    fun g ↦ (Fact.out (p := ∀ g, 0 < wt g) g).le) hV).trans_eq (zero_add _)

/-- **Step 9 of Proposition 6.2 at the level-`k` chamber operator of a real field, with the mean
of the determinant bounded at that operator** (QED3_supplement.tex 4c4750b l.5351–5358; the form
of `setIntegral_div_le_add_three_mul_of_chamber_mean` in which the comparison operator `Z` is
`Y = D_k(H_k X)` itself, so that no distance of two chamber operators enters):
`setIntegral_div_le_add_three_mul_of_coarse_mean` at `Y = Z = D_k(H_k X)`, with
`g = g_- = b_-⁻¹ + μ⁻¹`, `b_- = 1 - L⁻¹`, and `ϰ = ϰ_D = (16 ℓ³ g_-)⁻¹` (l.5133–5134). For
`L > 1`, `k ≥ 1`, `ρ ≥ 0`, `μ > 0` and every real field `X`: PROVED here are (K10) at `H_k X`
and `4 ℓ³ g_- ϰ_D = 1/4`. The hypotheses on the law are those of
`setIntegral_div_le_add_three_mul_of_coarse_mean`, the mean being
`∫ w |det 𝒟| ≤ 1.21 |det D_k(H_k X)| I`. -/
theorem setIntegral_div_le_add_three_mul_of_chamber_mean_self {L : ℕ} [NeZero L] (hL1 : 1 < L)
    (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {ρ μ e : ℝ} (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (X : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {S : Set Ω} {w : Ω → ℝ}
    {𝒟 : Ω → Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ}
    {K : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ}
    {I E C₂ : ℝ} :
    let g := (1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹
    let κD := (16 * (N : ℝ) ^ 3 * g)⁻¹
    let Y := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC e (chamberPhotonField L k N rfl X + 0 +
          chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k e (chamberPhotonField L k N rfl X + 0 +
          chamberSeamField (L ^ k * N) αχ))
    (∀ z, 0 ≤ w z) → IntegrableOn w S ν → I = ∫ z in S, w z ∂ν → 0 < I →
    IntegrableOn (fun z ↦ w z * ‖(𝒟 z).det‖) S ν →
    IntegrableOn (fun z ↦ w z * ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2) S ν →
    ∫ z in S, w z * ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2 ∂ν ≤ I * C₂ →
    ∑ a, ∑ b, ‖K a b‖ ≤ κD / 2 → 4 / κD ^ 2 * C₂ ≤ E →
    ∫ z in S, w z * ‖(𝒟 z).det‖ ∂ν ≤ 1.21 * ‖Y.det‖ * I →
    ∀ 𝓑 : Set Ω, MeasurableSet 𝓑 →
      (∫ z in 𝓑 ∩ S, w z ∂ν) / I ≤
        E + 3 * ((∫ z in 𝓑 ∩ S, w z * ‖(𝒟 z).det‖ ∂ν) / ∫ z in S, w z * ‖(𝒟 z).det‖ ∂ν) := by
  intro g κD Y hw0 hwi hI hIpos hfi hvarI hvar hK hcheb hmean 𝓑 h𝓑
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 NeZero.one_le
  have hNpos : (0 : ℝ) < N := by linarith
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hb0 : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1r hk
  have hgpos : 0 < g := add_pos (inv_pos.2 hbm0) (inv_pos.2 hμ)
  have hκD : 0 < κD := inv_pos.2 (mul_pos (mul_pos (by norm_num) (pow_pos hNpos 3)) hgpos)
  have hY := isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le
    isHermitian_chamberGamma (fun i ↦ by fin_cases i <;> simp) sum_smul_bondDirection_standard
    hρ L hL1 k hk (T := L ^ k * N) (N' := N) rfl hμ e _
    (fun l ↦ im_chamberPhotonField_add_zero_add_chamberSeamField (L := L) k N X αχ l)
  have hg : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + μ⁻¹ ≤ g :=
    add_le_add (inv_anti₀ hbm0 hb0) le_rfl
  have hcard : (Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : ℝ) = 4 * (N : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_sum,
      Fintype.card_fin]
    push_cast
    ring
  have h4 : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → 4 * x * (y * (16 * x * y)⁻¹) = 1 / 4 :=
    fun {x y} hx hy ↦ by
      have h : 4 * x * (y * (16 * x * y)⁻¹) = 4 * 16⁻¹ * (x * x⁻¹) * (y * y⁻¹) := by
        rw [mul_inv, mul_inv]
        ring
      rw [h, mul_inv_cancel₀ hx, mul_inv_cancel₀ hy]
      norm_num
  have hd : (Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : ℝ) * (g * κD) ≤ 1 / 4 := by
    rw [hcard]
    exact le_of_eq (h4 (pow_pos hNpos 3).ne' hgpos.ne')
  have hYY : ‖Y - Y‖ ≤ κD := by
    rw [sub_self, _root_.norm_zero]
    exact hκD.le
  exact setIntegral_div_le_add_three_mul_of_coarse_mean (Y := Y) (Z := Y) (g := g) (κ := κD)
    hw0 hwi hI hIpos hfi hvarI hvar hκD hK hY.1 hY.1 (hY.2.trans hg) (hY.2.trans hg) hYY hd
    hcheb hmean h𝓑

end Chamber

section Stop

open Filter Topology ProbabilityTheory ExteriorAlgebra EuclideanSpace
open scoped ComplexOrder
open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph
  ExteriorAlgebra.WeightedEven

section Tower

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **The mean of the determinant of the coarse operator of the tower, in its form without a
quotient** (QED3_supplement.tex 4c4750b l.5347–5348, `𝖤^{A'} det 𝒟 = Y_*(A') / 𝓕_{k⋆}(A'; 0)`;
with Step 1 (i), l.5160–5166): for `L > 1` and `ρ ≥ 0`, at every reference mass, vacuum energy,
real added mass of either sign, depth, radii and terminal field,
`(∫ dΨ 𝓕(A)) · ∫_{Box} det B = 𝓕(A; 0) · ∫_{Box} det B det 𝒟`, `𝓕(A; 0)` the scalar part of the
density of the tower. No premise: where `det B` vanishes identically in the box coordinates both
sides are `0`; otherwise, off the null set `{det B = 0}`, the Berezin integral of the joint
density is `det B det 𝒟` (`berezin_val_towerJointDensity`,
`det_towerBlockedOperator_mul_det_towerCoarseOperator`), and the scalar part is the same
constant times `∫ det B` (`constCoeff_val_towerDensity_eq_mul_setIntegral_det`). -/
theorem berezin_val_towerDensity_mul_setIntegral_det_eq (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) *
      ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
    constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) *
      ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hint : IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)
      (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) :=
    (continuous_towerJointDensity_towerFluctOfBasis L bE ρ q αχ μ hL hρ m j N
      A).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hc := constCoeff_val_towerDensity_eq_mul_setIntegral_det L bE ρ q αχ μ εv hL hρ m j N qb A
  by_cases h0 : ∃ z₀ : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ,
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z₀ ⟨i, l⟩)).det ≠ 0
  · obtain ⟨z₀, hz₀⟩ := h0
    rw [hc, towerDensity_eq_smul_setIntegral_towerJointDensity L bE ρ q αχ μ εv hL hρ m j N qb A,
      map_smul, map_smul, smul_eq_mul, apply_val_integral (berezin (Pi.basisFun ℂ _)) hint,
      mul_right_comm]
    refine mul_eq_mul_left_iff.2 (Or.inl (integral_congr_ae ?_))
    filter_upwards [ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N q αχ (μ + m) A qb (z₀ := z₀) hz₀] with z hz
    exact (berezin_val_towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
      (μ + m) A _).trans (det_towerBlockedOperator_mul_det_towerCoarseOperator L chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A _ hz).symm
  · have h0' : ∀ z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det = 0 :=
      fun z ↦ not_not.1 (not_exists.1 h0 z)
    simp only [h0', zero_mul, integral_zero, mul_zero]

/-- **The mean of `det 𝒟` of a tower whose density is a Gaussian density with an interaction**
(QED3_supplement.tex 4c4750b l.5345–5348): for `L > 1` and `ρ ≥ 0`, at every real added mass and
terminal field, if the density of the tower has a nonzero scalar part and equals the Gaussian
density `(det D₀)⁻¹ e^{c₀} exp(-⟨Ψ̄, D Ψ⟩ + V)` of a matrix `D` and an even interaction `V`, then
`∫_{Box} det B det 𝒟 = (∫_{Box} det B) · e^{-V_{00}} ∫ dΨ e^{-⟨Ψ̄, D Ψ⟩} e^V`: the print's
`det D_{k⋆}(c_θ) (1 + vrem) exp(-∑ E_{⋆,00})` before the remainder is read. Both hypotheses hold
at the stop of the pair trajectory (`exists_chargeCeiling_flowPairNative_stop_printForm`,
`exists_chargeCeiling_flowPairNative_stop_eq_towerDensity`). -/
theorem setIntegral_det_mul_det_towerCoarseOperator_eq_of_eq_gaussianDensity (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    {D₀ Dk : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ} {c₀ : ℂ}
    {V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hN : towerDensity L bE ρ q αχ μ εv m j N qb A =
      WeightedEven.gaussianDensity 1 D₀ Dk c₀ V) :
    ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
      (Complex.exp (-(constCoeff (WeightedEven.val _ 1 V))) *
        berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm Dk) * WeightedEven.val _ 1 (NormedSpace.exp V))) := by
  have h1 := berezin_val_towerDensity_mul_setIntegral_det_eq L bE ρ q αχ μ εv hL hρ m j N qb A
  have h0 := berezin_val_gaussianDensity_eq_constCoeff_mul 1 D₀ Dk c₀ V
  rw [← hN] at h0
  refine mul_left_cancel₀ hF ?_
  rw [← h1, h0]
  ring

/-- **The bound of the mean of `det 𝒟` from the remainder and the scalar part of the
interaction** (QED3_supplement.tex 4c4750b l.5347–5350, the inequality `≤ 1.21 det D`): in the
frame of `setIntegral_det_mul_det_towerCoarseOperator_eq_of_eq_gaussianDensity`, with
`∫_{Box} det B` a nonnegative real `I`, a nonnegative weight at which the interaction `V` has
weighted norm at most `X ≤ 1/8`, a number `d ≠ 0` and the remainder bound
`|∫ dΨ e^{-⟨Ψ̄, D Ψ⟩} e^{V'} / d - 1| ≤ 1/16` for every even `V'` of weighted norm at most `X`:
`Re ∫_{Box} det B det 𝒟 ≤ 1.21 |d| I`. The scalar part of `V` is at most its weighted norm. -/
theorem re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_gaussianDensity (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    {D₀ Dk : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ} {c₀ : ℂ}
    {V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hN : towerDensity L bE ρ q αχ μ εv m j N qb A =
      WeightedEven.gaussianDensity 1 D₀ Dk c₀ V) {I : ℝ} (hI : 0 ≤ I)
    (hdet : ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (I : ℂ))
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} {X : ℝ}
    (hx : weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) wt
      (WeightedEven.val _ 1 V) ≤ X) (hwt : 0 ≤ wt) (hX : X ≤ 1 / 8) {d : ℂ} (hd : d ≠ 0)
    (hR : ∀ V' : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) wt
        (WeightedEven.val _ 1 V') ≤ X →
      ‖berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm Dk) * WeightedEven.val _ 1 (NormedSpace.exp V')) / d -
          1‖ ≤ 1 / 16) :
    (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)).re ≤ 1.21 * ‖d‖ * I := by
  rw [setIntegral_det_mul_det_towerCoarseOperator_eq_of_eq_gaussianDensity L bE ρ q αχ μ εv hL
    hρ m j N qb A hF hN, hdet]
  refine (Complex.re_le_norm _).trans ?_
  rw [_root_.norm_mul, Complex.norm_of_nonneg hI]
  refine (mul_le_mul_of_nonneg_left (norm_exp_neg_mul_le_of_norm_div_sub_one_le hd (hR V hx)
    (((norm_constCoeff_le hwt _).trans hx).trans hX)) hI).trans_eq ?_
  ring

/-- **The mean of `det 𝒟` of a tower whose density is the Gaussian density of a level-`k`
chamber operator at a real field** (QED3_supplement.tex 4c4750b l.5347–5351, with the remainder
read at the reference `D_k(H_k X)` itself and not at the twist): in the frame of
`re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_gaussianDensity`, if the quadratic
action of the density is the level-`(j+1)` chamber operator `D = D_{j+1}(H_{j+1} X + A_χ)` of a
real field `X` (mass `μ' > 0`, charge `e`), the interaction has weighted norm at most
`4 e^{1/4-6ε} K side³` at the weight `a₂ = C₀⁻¹ e^{-1/4+ε}` with `side ≤ N`, and the first three
stop conditions hold at the side `N` (the first with `b_{j+1}`, the second at `c_κ = K`,
`c_fl ≥ 3K/5`), then `Re ∫_{Box} det B det 𝒟 ≤ 1.21 |det D| ∫_{Box} det B`. Proof: the remainder
`isUnit_det_and_norm_terminalRemainder_coarseOperatorC_chamberSitePhase_le` at the polymer
constant `4K`, the arithmetic `four_mul_rpow_mul_le_of_terminalSmallness`, (K10) at `H_{j+1} X`
for `det D ≠ 0`. -/
theorem re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_chamberGaussianDensity
    (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    (X : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ)
    {μ' e : ℝ} {D₀ : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ} {c₀ : ℂ}
    {V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hN : towerDensity L bE ρ q αχ μ εv m j N qb A =
      WeightedEven.gaussianDensity 1 D₀
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ (j + 1)) N (siteCast rfl x))
          ((L ^ (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1)) μ'
          (linkPhaseC e (chamberPhotonField L (j + 1) N rfl X + 0 +
            chamberSeamField (L ^ (j + 1) * N) αχ'))
          (chamberSitePhase L (j + 1) e (chamberPhotonField L (j + 1) N rfl X + 0 +
            chamberSeamField (L ^ (j + 1) * N) αχ'))) c₀ V) {I : ℝ} (hI : 0 ≤ I)
    (hdet : ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (I : ℂ))
    {ε C₀ K cfl side : ℝ}
    (hx : weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) (WeightedEven.val _ 1 V) ≤
        4 * e ^ (1 / 4 - 6 * ε) * (K * side ^ 3))
    (hμ' : 0 < μ') (he : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) (hC₀ : 1 ≤ C₀)
    (hK : 0 ≤ K) (hcfl : 3 * K ≤ 5 * cfl) (hside0 : 0 ≤ side) (hside : side ≤ N)
    (hs₁ : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + μ'⁻¹) ≤
      e ^ (-ε / 2))
    (hs₂ : 4 * (2 * C₀ + K + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8) :
    (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)).re ≤
      1.21 * ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ (j + 1)) N (siteCast rfl x))
          ((L ^ (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1)) μ'
          (linkPhaseC e (chamberPhotonField L (j + 1) N rfl X + 0 +
            chamberSeamField (L ^ (j + 1) * N) αχ'))
          (chamberSitePhase L (j + 1) e (chamberPhotonField L (j + 1) N rfl X + 0 +
            chamberSeamField (L ^ (j + 1) * N) αχ'))).det‖ * I := by
  have hC₀0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
  have hnum := four_mul_rpow_mul_le_of_terminalSmallness he he1 hε0 hC₀0 hK hcfl hside0 hside
    hs₂ hs₃
  have h16 : 1 / 2 * e ^ (1 / 4 - 9 * ε) ≤ 1 / 16 := by linarith only [hs₃]
  have hcard : (Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : ℝ) = 4 * (N : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_sum,
      Fintype.card_fin]
    push_cast
    ring
  have : Fact (∀ g' : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
      0 < (fun _ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
        C₀⁻¹ * e ^ (-1 / 4 + ε)) g') :=
    ⟨fun _ ↦ mul_pos (inv_pos.2 hC₀pos) (Real.rpow_pos_of_pos he _)⟩
  have hY := isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le
    isHermitian_chamberGamma (fun i ↦ by fin_cases i <;> simp) sum_smul_bondDirection_standard
    hρ L hL (j + 1) hj1 (T := L ^ (j + 1) * N) (N' := N) rfl hμ' e _
    (fun l ↦ im_chamberPhotonField_add_zero_add_chamberSeamField (L := L) (j + 1) N X αχ' l)
  exact re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_gaussianDensity L bE ρ q αχ μ εv
    hL hρ m j N qb A hF hN hI hdet hx
    (fun _ ↦ (mul_pos (inv_pos.2 hC₀pos) (Real.rpow_pos_of_pos he _)).le) hnum.2.1
    hY.1.ne_zero fun V' hV' ↦
      ((isUnit_det_and_norm_terminalRemainder_coarseOperatorC_chamberSitePhase_le
        isHermitian_chamberGamma (fun i ↦ by fin_cases i <;> simp)
        sum_smul_bondDirection_standard hρ L hL (j + 1) hj1 (T := L ^ (j + 1) * N) (N' := N) rfl
        hμ' e (wt := fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) _
        (fun l ↦ im_chamberPhotonField_add_zero_add_chamberSeamField (L := L) (j + 1) N X αχ' l)
        (cκ := 4 * K) (cfl := 0) he he1 hε0 hε hC₀ hcard.le (mul_nonneg (by norm_num) hK) le_rfl
        (fun _ ↦ by simp only [neg_div]) hs₁ hnum.2.2 hs₃ V' (hV'.trans hnum.1)).2.trans h16)

end Tower

/-- DEPARTS FROM THE PRINT'S ROUTE, said first: the print bounds `𝖤^{A'} det 𝒟` by
`1.21 det D_{k⋆}(c_θ)` through the remainder identity at the reference `c_θ`
(QED3_supplement.tex 4c4750b l.5348) and compares `det 𝒟` with `det D_{k⋆}(c_θ)` by two
applications of (K23) (l.5352). Neither is proved here and no statement about `D_{k⋆}(c_θ)` is
made: the reference is `D_{k⋆}(𝒜')` in both places, so (1) below is NOT the print's display
l.5347–5350. What is proved is exactly (1) and (2) below. WEAKER than the print also by the
frame of `exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd` (the tuned pair of
the carrier, the integers `r = 2`, `p = 19`, `b_- = 1 - L⁻¹` of the terminal ceiling set, a
ceiling `e'` of that set with `e^{-v_K} ≤ e'`, the terminal constant
`C_0 = terminalCalibConst`).
**The mean of `det 𝒟` and Step 9 of Proposition 6.2 at the tuned stop, at every terminal field
of Step 1, with no premise** (QED3_supplement.tex 4c4750b l.5343–5358; Step 1, l.5139–5180): at
the stop level `j + 1 = k_⋆`, for every `θ` and every real `A` of mean zero in each direction
with `|curl A| ≤ P ≤ v_⋆^{19}` and `|A| ≤ ℓ_⋆^{5/2} P` (in particular a coclosed `A`), at
`A' = A + c_θ`, with `𝒜' = H_{k⋆} A'`:
(1) `𝖤^{A'} det 𝒟 ≤ 1.21 det D_{k⋆}(𝒜')`, written
`Re ∫ det B det 𝒟 ≤ 1.21 |det D_{k⋆}(𝒜')| ∫ det B`;
(2) for every Borel set `𝓖` of the box coordinates,
`𝖯^{A'}(𝓖ᶜ) ≤ e_⋆^{5/4-12ε} + 3 𝖯^{0,A'}(𝓖ᶜ)`, in the form of the Step 9 conjunct of the binder
`hgood` of `eventually_exists_neg_mul_sq_le_chamberTunedPair_of_goodPair`:
`(∫_{S∖𝓖} |det B|) / ∫_S |det B| ≤ e_⋆^{5/4-12ε} + 3 P₀`,
`P₀ = (∫_S 1_{𝓖ᶜ} Re(det B det 𝒟)) / Re ∫_S det B det 𝒟`.
PROVED from Step 1 (ii) at the field (the frame), the density of the tower in its Gaussian form
at the stop (`exists_chargeCeiling_flowPairNative_stop_eq_towerDensity`), the mean of the
determinant (`re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_gaussianDensity`) with the
remainder at the reference `D_{k⋆}(𝒜')` itself, the stop conditions and the two numerical
clauses from the ceiling set (`terminalLawCalibrations_of_mem_terminalCeilingSet`), (K10) at
`𝒜'`, and `setIntegral_div_le_add_three_mul_of_coarse_mean` at `Z = Y = D_{k⋆}(𝒜')`. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
        (∀ c, |A c| ≤
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ (5 / 2 : ℝ) * P) →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let A' := A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ tw l.dir
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q χ
          (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q χ
          (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let I := ∫ z in s, ‖B z‖ ∂ν
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast (rfl : L ^ k * N = _) x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
          (linkPhaseC e (chamberPhotonField L k N rfl A' + 0 +
            chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)))
          (chamberSitePhase L k e (chamberPhotonField L k N rfl A' + 0 +
            chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)))
        (∫ z in s, B z * (D z).det ∂ν).re ≤ 1.21 * ‖Dk.det‖ * I ∧
        ∀ 𝓖 : Set (TowerBasisIndex (Fin 3) L κb N k → ℝ), MeasurableSet 𝓖 →
          (∫ z in s \ 𝓖, ‖B z‖ ∂ν) / I ≤ e ^ (5 / 4 - 12 * ε) +
            3 * ((∫ z in s, (𝓖ᶜ).indicator (fun _ ↦ (1 : ℝ)) z * (B z * (D z).det).re ∂ν) /
              (∫ z in s, B z * (D z).det ∂ν).re) := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, HV⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd hρ hρ1 hα0 hα1
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  filter_upwards [HV L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_flowPairNative_stop_printForm (ρ := ρ) hρ hρ1 L hL hα0 hα1 bE hbE
      hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_flowPairNative_stop_eq_towerDensity (ρ := ρ) hρ hρ1 L hL hα0 hα1 bE
      hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate (ρ := ρ) hρ hρ1.le
      L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m h1 h2 h3 h4
  refine h1.elim fun ē₁ H1 ↦ h2.elim fun ē₂ H2 ↦ h3.elim fun ē₃ H3 ↦ (h4 p0).elim fun ē₄ H4 ↦
    ⟨min (min ē₁ ē₂) (min ē₃ ē₄), lt_min (lt_min H1.1 H2.1) (lt_min H3.1 H4.1), ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj P hP0 hPle θ A hA hmean hsup k N e q tw A' μ incoming χ ζ Ac B D s ν I Dk
  have hck : count₀ = orderedKZero := by rw [Polymer.count₀_eq, orderedKZero]
  -- the scales of the stop
  obtain ⟨hL1, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  obtain ⟨-, -, g31, -⟩ := he'.2.2 vK hlogK
  have hvK0 : 0 < vK := by linarith only [h8K]
  have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h15 : 15 ≤ vK := by linarith only [g31, hLnn]
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by nlinarith only [g31, h8K, sq_nonneg (vK - 8)]
  obtain ⟨-, -, -, -, t1, -⟩ := he'.2.2 (depthLogCharge L vK (K - (j + 1)))
    (hlogK.trans (le_depthLogCharge hL1.le _))
  have hcc : (orderedFluctuationConstant + 2) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
    rw [← Real.exp_mul]
    have ht : -depthLogCharge L vK (K - (j + 1)) * ε = -ε * depthLogCharge L vK (K - (j + 1)) :=
      by ring
    rw [ht]
    linarith only [t1]
  have hcX : 61 * (sizeConst * count₀) ≤ orderedFluctuationConstant := by
    rw [hck]
    unfold orderedFluctuationConstant orderedVolumeConstant sizeConst
    exact le_of_eq (by ring)
  -- the produced masses of the tuned pair below the stop
  obtain ⟨hpair, -, -, -, -, -, hbd, -⟩ := H4.2 2 T K vK mbar orderedFluctuationConstant _ rfl
    (by rw [← hj]; exact hcc) h15 le_rfl hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans ((min_le_right _ _).trans (min_le_right _ _)))
  beta_reduce at hbd
  have h18 : ∀ x y : ℝ, x ≤ 1 / 8 * y → 0 ≤ y → x ≤ y := fun x y h hy ↦ by linarith
  have hmass : ∀ i < stopLevel L m 2 T K vK,
      |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := fun i hi ↦ by
    rw [hpair]
    exact h18 _ _ (hbd i hi.le).1 (Real.rpow_nonneg (Real.exp_pos _).le _)
  -- `k_⋆ = K - s_⋆`, `ℓ_⋆ = L^{T + s_⋆}`, `L^{k⋆} μ_K = μ̂_{s⋆}`
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hvK0 hscale hT hK
  have hKs : K - (j + 1) = stopDepth L m 2 T vK := by omega
  have hkK : j + 1 ≤ K := by omega
  have hunit := (unitSide_eq_chamberFlowSide (K := K) (j := j + 1) hL13 hL hvK0
    hscale h31 hT (le_of_eq hKs.symm)).1
  have hN : N = L ^ (T + (K - (j + 1))) := by
    change L * (L ^ m * _) = _
    rw [← mul_assoc, ← hunit]
  have hμj : (L : ℝ) ^ (j + 1) * depthMass L mbar K = depthMass L mbar (K - (j + 1)) :=
    pow_mul_depthMass_eq (NeZero.pos L) hkK mbar
  -- the terminal constant, the numerical clauses and the stop conditions
  have hC₀1 : 1 ≤ terminalCalibConst CP γP CF γF :=
    one_le_terminalCalibConst _ _ ((zero_le_one.trans h𝒮).trans hCF) hγF
  have hC₀0 : 0 ≤ terminalCalibConst CP γP CF γF := zero_le_one.trans hC₀1
  have hC₀pos : 0 < terminalCalibConst CP γP CF γF := zero_lt_one.trans_le hC₀1
  have hcal := terminalLawCalibrations_of_mem_terminalCeilingSet he' hvK hT hmbar hC₀0 hCS hgS
    (by linarith only [hεbar] : ε ≤ 3 / 38)
  dsimp only at hcal
  rw [← hKs, ← hN, ← hμj] at hcal
  have hK0 : 0 ≤ orderedKZero := by norm_num [orderedKZero]
  have hcount0 : 0 ≤ count₀ := by
    rw [hck]
    exact hK0
  obtain ⟨-, hs2, hs3, -, -, -, -, -, -, he, he1, -, -, -, -, hN1⟩ :=
    stopConditions_of_mem_terminalCeilingSet he' hvK hT hmbar hC₀0 hK0 hCS hgS
      (p₀ := 9) (N := N) (v := depthLogCharge L vK (K - (j + 1))) (e := e)
      (p := depthLogCharge L vK (K - (j + 1)) ^ 19) (μ := depthMass L mbar (K - (j + 1)))
      (congrArg (depthLogCharge L vK) hKs) rfl rfl rfl (by rw [← hKs]; exact hN)
      (congrArg (depthMass L mbar) hKs)
  rw [← hck] at hs2
  have hcfl : 3 * count₀ ≤ 5 * orderedFluctuationConstant := by
    rw [hck]
    unfold orderedFluctuationConstant orderedVolumeConstant
    linarith only [hK0]
  -- Step 1 (ii) at the field
  have H := H1.2 hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))) j hj P hP0 hPle θ A hA hmean
    hsup
  obtain ⟨hdom, hVn, -, -, -, hI, hdet, -, hentry, hvarI, hvar, -⟩ := H
  rw [← chamberFlowPairActivity_chamberFlowPairProduced] at hVn
  -- the density of the tower at the stop in its Gaussian form
  have h1vK : (1 : ℝ) ≤ vK := by linarith only [h15]
  have hF := (H2.2 2 T K vK mbar h1vK le_rfl hscale h31 hT hK hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_right _ _))) _ 0 hmass (fun _ _ _ ↦ 0)
    (fun _ _ ↦ rfl) j hj _ hdom).1
  have hD := (H3.2 2 T K vK mbar h1vK le_rfl hscale h31 hT hK hmbar
    (hstop.trans ((min_le_right _ _).trans (min_le_left _ _))) _ 0 hmass (fun _ _ _ ↦ 0)
    (fun _ _ ↦ rfl) j hj _ hdom).1
  -- the letters of the level-`k` operator at `𝒜'`
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hk1' : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
  have hμ0 : 0 < μ := depthMass_pos hL1 hmbar K
  have hμk0 : 0 < (L : ℝ) ^ k * μ := mul_pos (pow_pos hL0 k) hμ0
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hb0 : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1r hk1'
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hM1 : (1 : ℝ) ≤ (L : ℝ) ^ m := one_le_pow₀ hL1r.le
  have hside : (N : ℝ) = (L : ℝ) ^ m * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) := by
    dsimp only [N, k]
    push_cast
    ring
  have hsideN : ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ≤ (N : ℝ) :=
    le_of_le_of_eq (le_mul_of_one_le_left (Nat.cast_nonneg _) hM1) hside.symm
  have hs₁ : 8 * terminalCalibConst CP γP CF γF ^ 2 * (N : ℝ) ^ 6 *
      ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + ((L : ℝ) ^ k * μ)⁻¹) ≤ e ^ (-ε / 2) :=
    (mul_le_mul_of_nonneg_left (add_le_add (inv_anti₀ hbm0 hb0) le_rfl)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hNpos.le 6))).trans
      hcal.2.2
  -- the mean of the determinant, with the remainder at the reference `D_{k⋆}(𝒜')`
  have ha := re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_chamberGaussianDensity L bE
    ρ q χ μ ((0 : ℝ) : ℂ) hL1 hρ.le incoming.1 j N
    (fun i : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) Ac hF A'
    (fun _ ↦ Real.pi / e) hD.symm hI.le hdet hVn hμk0 he he1 hε.le
    (by linarith only [hεbar]) hC₀1 hcount0 hcfl
    (Nat.cast_nonneg (L * chamberFlowSide L m T K (j + 1))) hsideN hs₁ hs2 hs3
  refine ⟨ha, fun 𝓖 h𝓖 ↦ ?_⟩
  -- the weights of the two laws
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, B z₀ ≠ 0 := by
    by_contra hcon
    have h0 : I = 0 := setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ by
      rw [not_not.1 (not_exists.1 hcon z), norm_zero]
    exact hI.ne' h0
  have hsK : IsCompact s := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBc : Continuous B := continuous_det_towerBlockedOperator_towerFluctOfBasis L
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE q χ (μ + incoming.1) k N Ac
  have hwI : IntegrableOn (fun z ↦ ‖B z‖) s ν := hBc.norm.continuousOn.integrableOn_compact hsK
  have hfi := integrableOn_norm_det_towerBlockedOperator_mul_norm_det L bE ρ q χ μ hL1 hρ.le
    incoming.1 j N (fun i : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) Ac hz₀
  have hFc := integrableOn_det_towerBlockedOperator_mul_det L bE ρ q χ μ hL1 hρ.le incoming.1
    j N (fun i : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) Ac hz₀
  have hpt := ae_norm_det_towerBlockedOperator_mul_norm_det_eq_re L bE ρ q χ hL1
    (μ + incoming.1) k N (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) Ac hz₀
  have hbr := setIntegral_sdiff_eq_setIntegral_indicator_mul_re (ν := ν) (S := s) h𝓖
    (W := fun z ↦ ‖B z‖ * ‖(D z).det‖) (F := fun z ↦ B z * (D z).det) hFc hpt
  have e1 : ∫ z in s \ 𝓖, ‖B z‖ * ‖(D z).det‖ ∂ν =
      ∫ z in s, (𝓖ᶜ).indicator (fun _ ↦ (1 : ℝ)) z * (B z * (D z).det).re ∂ν := hbr.1
  have e2 : ∫ z in s, ‖B z‖ * ‖(D z).det‖ ∂ν = (∫ z in s, B z * (D z).det ∂ν).re := hbr.2
  -- Step 9 at the chamber operator of `𝒜'`, with `Z = Y = D_{k⋆}(𝒜')`
  have key := setIntegral_div_le_add_three_mul_of_chamber_mean_self hL1 k N hk1' hρ.le hμk0 A'
    (fun _ ↦ Real.pi / e) (e := e) (ν := ν) (S := s) (w := fun z ↦ ‖B z‖) (𝒟 := D) (I := I)
    (E := e ^ (5 / 4 - 12 * ε)) (fun z ↦ norm_nonneg _) hwI rfl hI hfi hvarI hvar
    (hentry.trans hcal.1) hcal.2.1 (e2.trans_le ha) 𝓖ᶜ h𝓖.compl
  have key' : (∫ z in s \ 𝓖, ‖B z‖ ∂ν) / I ≤ e ^ (5 / 4 - 12 * ε) +
      3 * ((∫ z in s \ 𝓖, ‖B z‖ * ‖(D z).det‖ ∂ν) /
        ∫ z in s, ‖B z‖ * ‖(D z).det‖ ∂ν) := by
    rw [Set.sdiff_eq_compl_inter]
    exact key
  rw [e1, e2] at key'
  exact key'

/-- WITNESS (ruling 452; the hypotheses of
`exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd` met together at a
NONZERO field with nonzero curvature, inside its frame): at every frame datum (general odd `L`,
eigenbasis `bE`, `κ_d`, `ε`, `p₀`, large `m`, and after the ceiling `ē` every `T`, `K`, `v_K`,
`m̄`, `ē₀`, `C_Σ`, `γ_Σ`, `e'` with the frame's hypotheses and the stop level `k = j + 1`) there
are `P = 1 ≤ v_⋆^{19}` and a NONZERO coclosed field `A` of mean zero with `|dA|_∞ ≤ P`
(`exists_ne_zero_divergence_eq_zero_abs_curl_le`), which lies in `terminalSmall`, has
`dirMean A = 0` and `|A| ≤ ℓ_⋆^{5/2} P` (`coclosed_mem_terminalSmall_and_abs_le`), and at which
the statement applies: for every `θ` both conclusions hold. The frame datum itself (a ceiling of
the terminal ceiling set with its stop level) is witnessed by
`exists_stopDatum_mem_terminalCeilingSet`. -/
example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let e := Real.exp (-depthLogCharge L vK (K - k))
        ∃ P : ℝ, 0 < P ∧ P ≤ depthLogCharge L vK (K - k) ^ 19 ∧
        ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ, A ≠ 0 ∧
          LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧
          (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ P) ∧
          A ∈ terminalSmall (Fin 3) N P ∧ dirMean A = 0 ∧
          (∀ c, |A c| ≤ (N : ℝ) ^ (5 / 2 : ℝ) * P) ∧
        ∀ θ : Fin 3 → ℝ,
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let A' := A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ tw l.dir
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q χ
          (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q χ
          (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let I := ∫ z in s, ‖B z‖ ∂ν
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast (rfl : L ^ k * N = _) x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * μ)
          (linkPhaseC e (chamberPhotonField L k N rfl A' + 0 +
            chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)))
          (chamberSitePhase L k e (chamberPhotonField L k N rfl A' + 0 +
            chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)))
        (∫ z in s, B z * (D z).det ∂ν).re ≤ 1.21 * ‖Dk.det‖ * I ∧
        ∀ 𝓖 : Set (TowerBasisIndex (Fin 3) L κb N k → ℝ), MeasurableSet 𝓖 →
          (∫ z in s \ 𝓖, ‖B z‖ ∂ν) / I ≤ e ^ (5 / 4 - 12 * ε) +
            3 * ((∫ z in s, (𝓖ᶜ).indicator (fun _ ↦ (1 : ℝ)) z * (B z * (D z).det).re ∂ν) /
              (∫ z in s, B z * (D z).det ∂ν).re) := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, H⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd hρ hρ1 hα0 hα1
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  refine hm.elim fun ē hē ↦ ⟨ē, hē.1, ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj k N e
  obtain ⟨hL1, h8K, -, -⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hN2 : 1 < N := by
    have h1 : 1 ≤ L ^ m * chamberFlowSide L m T K (j + 1) := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne (chamberFlowSide L m T K (j + 1))))
    change 1 < L * (L ^ m * chamberFlowSide L m T K (j + 1))
    calc 1 < L := hL1
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := Nat.mul_le_mul_left L h1
  have hlog : vK ≤ depthLogCharge L vK (K - (j + 1)) := le_depthLogCharge hL1.le _
  have hP : (1 : ℝ) ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 :=
    one_le_pow₀ (by linarith only [hlog, h8K])
  obtain ⟨A, hA0, hdiv, hmean, hcurl⟩ :=
    exists_ne_zero_divergence_eq_zero_abs_curl_le N hN2 (t := 1) one_pos
  obtain ⟨hAs, hdm, hsup⟩ := coclosed_mem_terminalSmall_and_abs_le hdiv hmean hcurl
  refine ⟨1, one_pos, hP, A, hA0, hdiv, hcurl, hAs, hdm, hsup, fun θ ↦ ?_⟩
  exact hē.2 hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj 1 zero_le_one hP θ A hAs hdm hsup

end Stop

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.norm_exp_neg_mul_le_of_norm_div_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.norm_exp_neg_mul_le_of_norm_div_sub_one_le

/-- info:
'AbelianGauge.four_mul_rpow_mul_le_of_terminalSmallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.four_mul_rpow_mul_le_of_terminalSmallness

/-- info:
'AbelianGauge.weightedCoeffNorm_gaussianForm_sub_self_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.weightedCoeffNorm_gaussianForm_sub_self_le

/-- info:
'AbelianGauge.berezin_val_gaussianDensity_eq_constCoeff_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.berezin_val_gaussianDensity_eq_constCoeff_mul

/-- info:
'AbelianGauge.im_chamberPhotonField_add_zero_add_chamberSeamField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.im_chamberPhotonField_add_zero_add_chamberSeamField

/-- info:
'AbelianGauge.isUnit_det_and_norm_terminalRemainder_coarseOperatorC_chamberSitePhase_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.isUnit_det_and_norm_terminalRemainder_coarseOperatorC_chamberSitePhase_le

/-- info:
'AbelianGauge.setIntegral_div_le_add_three_mul_of_chamber_mean_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.setIntegral_div_le_add_three_mul_of_chamber_mean_self

/-- info:
'AbelianGauge.berezin_val_towerDensity_mul_setIntegral_det_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.berezin_val_towerDensity_mul_setIntegral_det_eq

/-- info:
'AbelianGauge.setIntegral_det_mul_det_towerCoarseOperator_eq_of_eq_gaussianDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.setIntegral_det_mul_det_towerCoarseOperator_eq_of_eq_gaussianDensity

/-- info:
'AbelianGauge.re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_gaussianDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_gaussianDensity

/-- info:
'AbelianGauge.re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_chamberGaussianDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.re_setIntegral_det_mul_det_towerCoarseOperator_le_of_eq_chamberGaussianDensity

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_law_le_add_three_mul_bdd
