/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.MeanInequalities
public import GibbsMeasure.Model.AbelianGauge.ProbeSource
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The variance and the energy of the probe

For a smooth two-form `β` on `ℝ³` supported in the cube `‖y - z‖ ≤ r` (sup norm) and a mesh
`0 < η ≤ 1`, this file compares the lattice variance of the probe of `ProbeSource`,
`v_η = ∑_σ ((f^η)_{[η]} σ)² = ∑_{μ<ν} ∑ₓ η³ (J_η f^η_{μν})(η(x + (e_μ + e_ν)/2))²`
(`latticeVariance`; `tsum_coboundary_probeSource_sq`: it is `‖d â‖²` on the covering lattice),
with the continuum norm `‖f^η‖₂² = ∑_{μ<ν} ∫ (f^η_{μν})²` (`testNormSq`).

## Main results

* `abs_sqrt_latticeVariance_sub_le` (**the cell-average part of [RRM1]
  `eq:cells-variance-limit`**): if the third partial derivatives of `β` are bounded by `K`, then
  `|√v_η - ‖f^η‖₂| ≤ 21 η K D^{3/2}`, `D = 2r + 4` (the buffered side `D_β^buf` of [RRM1]
  §2 for `D_β = 2r`). The manuscript's constant: the cell averages of a Lipschitz function of
  bounded support approximate it in `L²` (`abs_sqrt_tsum_cubeAverage_sq_sub_le`), `f^η` is
  `12K`-Lipschitz (`abs_probeTest_sub_le`), and `√3 · 12 ≤ 21` over the three plaquette
  directions.
* `latticeVariance_le` (**the energy bound `𝐃 ≤ 48 |β|_{C²}² (D_β^buf+3)³` of [RRM1]
  `eq:interacting-uniform-probe-finite`**, in the sharper form `48 B² D³`): if the second
  partial derivatives of `β` are bounded by `B`, then `v_η ≤ 48 B² (2r + 4)³`.

The route: `stepAverage η o g` is the step function equal to `J_η g` at the centre of each
half-open mesh cell of offset `o` (`meshCell`, `cellIndex`), so `∑ₓ η³ (J_η g)² = ∫ (Π_η g)²`
(`hasSum_stepAverage_sq`), and the `L²` reverse triangle inequality
(`MeasureTheory.abs_sqrt_integral_sq_sub_le`) reduces the comparison to `|Π_η g - g| ≤ L η`.
The derivative calculus: `partialDeriv i h = Dh(·) e_i` commutes with the centred differences
(`partialDeriv_centeredDiff`), the centred difference is bounded by the derivative
(`abs_centeredDiff_le`, by the mean value theorem), so `|f^η| ≤ 4 sup |∂²β|` (`abs_probeTest_le`)
and `∂_i f^η[β] = f^η[∂_i β]` (`partialDeriv_probeTest`). The supports:
`probeTest_eq_zero_of_far`, `cubeAverage_eq_zero_of_far`, `stepAverage_eq_zero_of_far`.

The second term `η² ‖β‖_{H⁴}` of `eq:cells-variance-limit`, the bound `‖f^η - f‖₂`, is the Sobolev
approximation and is not in this file.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §2,
  `eq:cells-variance-limit` (lines 504–662), and §4, `eq:interacting-uniform-probe-finite`
  (lines 1640–1690).

## Searches

No cell-average step function, mesh-cell partition of `ℝⁿ`, or lattice-sum/step-integral identity
in Mathlib or the carrier (searched `stepAverage`, `meshCell`, `cellIndex`, `cellCenter`,
`cellAverage`, `stepField` in `GibbsMeasure/` and `Mathlib/`; `LatticeGauge/MultiscaleGreen.lean`
has lattice block averages). Mathlib's partial derivatives are `fderiv` applied to a basis vector
(`lineDeriv` agrees for differentiable functions); `partialDeriv` is that abbreviation.
-/

@[expose] public section

open Finset MeasureTheory Set CubicalCochain
open scoped ContDiff

namespace AbelianGauge

/-- The partial derivative `∂_i h = Dh(·) e_i`. -/
noncomputable def partialDeriv (i : Fin 3) (h : ProbeSpace → ℝ) (y : ProbeSpace) : ℝ :=
  fderiv ℝ h y (unitVec i)

theorem contDiff_partialDeriv {h : ProbeSpace → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDeriv i h) :=
  (hh.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem contDiff_centeredDiff {h : ProbeSpace → ℝ} (hh : ContDiff ℝ ∞ h) (η : ℝ) (μ : Fin 3) :
    ContDiff ℝ ∞ (centeredDiff η μ h) := by
  unfold centeredDiff
  have h₁ : ContDiff ℝ ∞ fun y ↦ h (y + (η / 2) • unitVec μ) :=
    hh.comp (contDiff_id.add contDiff_const)
  have h₂ : ContDiff ℝ ∞ fun y ↦ h (y - (η / 2) • unitVec μ) :=
    hh.comp (contDiff_id.sub contDiff_const)
  exact (h₁.sub h₂).div_const η

/-- **Partial derivatives commute with centred differences.** -/
theorem partialDeriv_centeredDiff {h : ProbeSpace → ℝ} (hh : ContDiff ℝ ∞ h) (η : ℝ)
    (μ i : Fin 3) : partialDeriv i (centeredDiff η μ h) = centeredDiff η μ (partialDeriv i h) := by
  funext y
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have e : centeredDiff η μ h = fun w ↦ η⁻¹ • (h (w + (η / 2) • unitVec μ) -
      h (w + -((η / 2) • unitVec μ))) := by
    funext w
    simp [centeredDiff, sub_eq_add_neg, div_eq_inv_mul]
  have h₁ : DifferentiableAt ℝ (fun w ↦ h (w + (η / 2) • unitVec μ)) y :=
    (hd _).comp y (differentiableAt_id.add_const _)
  have h₂ : DifferentiableAt ℝ (fun w ↦ h (w + -((η / 2) • unitVec μ))) y :=
    (hd _).comp y (differentiableAt_id.add_const _)
  rw [e, partialDeriv, fderiv_fun_const_smul (h₁.fun_sub h₂), fderiv_fun_sub h₁ h₂,
    fderiv_comp_add_right, fderiv_comp_add_right]
  simp [centeredDiff, partialDeriv, sub_eq_add_neg, div_eq_inv_mul, mul_add]

theorem partialDeriv_sub {h₁ h₂ : ProbeSpace → ℝ} (hh₁ : ContDiff ℝ ∞ h₁)
    (hh₂ : ContDiff ℝ ∞ h₂) (i : Fin 3) :
    partialDeriv i (fun y ↦ h₁ y - h₂ y) = fun y ↦ partialDeriv i h₁ y - partialDeriv i h₂ y := by
  funext y
  simp only [partialDeriv]
  rw [fderiv_fun_sub ((hh₁.differentiable (by simp)) y) ((hh₂.differentiable (by simp)) y)]
  rfl

theorem partialDeriv_neg_sum {ι : Type*} (s : Finset ι) {h : ι → ProbeSpace → ℝ}
    (hh : ∀ k, ContDiff ℝ ∞ (h k)) (i : Fin 3) :
    partialDeriv i (fun y ↦ -∑ k ∈ s, h k y) = fun y ↦ -∑ k ∈ s, partialDeriv i (h k) y := by
  funext y
  simp only [partialDeriv]
  rw [fderiv_fun_neg, fderiv_fun_sum fun k _ ↦ (hh k).differentiable (by simp) y]
  simp

/-- **The mean value bound for a centred difference**: `|δ_{η,μ} φ| ≤ B` if `|∂_μ φ| ≤ B`. -/
theorem abs_centeredDiff_le {φ : ProbeSpace → ℝ} (hφ : Differentiable ℝ φ) {η B : ℝ} (hη : 0 < η)
    {μ : Fin 3} (hB : ∀ y, |partialDeriv μ φ y| ≤ B) (y : ProbeSpace) :
    |centeredDiff η μ φ y| ≤ B := by
  set ψ : ℝ → ℝ := fun t ↦ φ (y + t • unitVec μ)
  have hψ : ∀ t, HasDerivAt ψ (partialDeriv μ φ (y + t • unitVec μ)) t := fun t ↦ by
    have := (hφ (y + t • unitVec μ)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const (unitVec μ)).const_add y)
    simpa [ψ, partialDeriv, Function.comp_def] using this
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ) (a := -(η / 2)) (b := η / 2)
    (C := B) (fun t _ ↦ (hψ t).hasDerivWithinAt) (fun t _ ↦ by
      rw [Real.norm_eq_abs]; exact hB _) (η / 2) (right_mem_Icc.2 (by linarith))
  simp only [ψ, Real.norm_eq_abs] at hmv
  rw [centeredDiff, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have e₁ : y + (η / 2) • unitVec μ = y + (η / 2) • unitVec μ := rfl
  have e₂ : y - (η / 2) • unitVec μ = y + (-(η / 2)) • unitVec μ := by
    rw [neg_smul, sub_eq_add_neg]
  rw [e₂]
  calc |φ (y + (η / 2) • unitVec μ) - φ (y + (-(η / 2)) • unitVec μ)|
      ≤ B * (η / 2 - -(η / 2)) := hmv
    _ = B * η := by ring

theorem contDiff_probePotential {η : ℝ} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (ν : Fin 3) : ContDiff ℝ ∞ (probePotential η β ν) := by
  unfold probePotential
  exact (ContDiff.sum fun μ _ ↦ contDiff_centeredDiff (hβ μ ν) η μ).neg

theorem contDiff_probeTest {η : ℝ} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (μ ν : Fin 3) : ContDiff ℝ ∞ (probeTest η β μ ν) :=
  (contDiff_centeredDiff (contDiff_probePotential hβ ν) η μ).sub
    (contDiff_centeredDiff (contDiff_probePotential hβ μ) η ν)

theorem partialDeriv_probePotential {η : ℝ} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (ν i : Fin 3) :
    partialDeriv i (probePotential η β ν) =
      probePotential η (fun a b ↦ partialDeriv i (β a b)) ν := by
  unfold probePotential
  rw [partialDeriv_neg_sum _ fun μ ↦ contDiff_centeredDiff (hβ μ ν) η μ]
  simp only [partialDeriv_centeredDiff (hβ _ _)]

/-- **Partial derivatives commute with the probe construction**: `∂_i f^η[β] = f^η[∂_i β]`. -/
theorem partialDeriv_probeTest {η : ℝ} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (μ ν i : Fin 3) :
    partialDeriv i (probeTest η β μ ν) = probeTest η (fun a b ↦ partialDeriv i (β a b)) μ ν := by
  unfold probeTest
  rw [partialDeriv_sub (contDiff_centeredDiff (contDiff_probePotential hβ ν) η μ)
    (contDiff_centeredDiff (contDiff_probePotential hβ μ) η ν),
    partialDeriv_centeredDiff (contDiff_probePotential hβ ν),
    partialDeriv_centeredDiff (contDiff_probePotential hβ μ),
    partialDeriv_probePotential hβ, partialDeriv_probePotential hβ]

/-- A double centred difference is bounded by the corresponding second partial derivative. -/
theorem abs_centeredDiff_centeredDiff_le {φ : ProbeSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) {η B : ℝ}
    (hη : 0 < η) {a b : Fin 3} (hB : ∀ y, |partialDeriv b (partialDeriv a φ) y| ≤ B)
    (y : ProbeSpace) : |centeredDiff η a (centeredDiff η b φ) y| ≤ B := by
  refine abs_centeredDiff_le ((contDiff_centeredDiff hφ η b).differentiable (by simp)) hη
    (fun w ↦ ?_) y
  rw [partialDeriv_centeredDiff hφ]
  exact abs_centeredDiff_le ((contDiff_partialDeriv hφ a).differentiable (by simp)) hη hB w

theorem card_filter_ne_fin_three (ν : Fin 3) : #(univ.filter (· ≠ ν)) = 2 := by
  fin_cases ν <;> rfl

theorem centeredDiff_neg_sum {ι : Type*} (s : Finset ι) (g : ι → ProbeSpace → ℝ) (η : ℝ)
    (c : Fin 3) (y : ProbeSpace) :
    centeredDiff η c (fun w ↦ -∑ l ∈ s, g l w) y = -∑ l ∈ s, centeredDiff η c (g l) y := by
  simp only [centeredDiff, ← Finset.sum_div, Finset.sum_sub_distrib]
  ring

/-- **The test form is bounded by four times the second derivatives** of the two-form. -/
theorem abs_probeTest_le {η : ℝ} (hη : 0 < η) {γ : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hγ : ∀ μ ν, ContDiff ℝ ∞ (γ μ ν)) {B : ℝ}
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (γ μ ν)) y| ≤ B) (μ ν : Fin 3)
    (y : ProbeSpace) : |probeTest η γ μ ν y| ≤ 4 * B := by
  have hterm : ∀ c l ν', |centeredDiff η c (centeredDiff η l (γ l ν')) y| ≤ B := fun c l ν' ↦
    abs_centeredDiff_centeredDiff_le (hγ l ν') hη (fun w ↦ hB _ _ _ _ w) y
  have hsum : ∀ c ν', |∑ l ∈ univ.filter (· ≠ ν'), centeredDiff η c (centeredDiff η l (γ l ν')) y|
      ≤ 2 * B := fun c ν' ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ ↦ hterm c l ν').trans ?_
    rw [Finset.sum_const, card_filter_ne_fin_three, nsmul_eq_mul]
    norm_num
  unfold probeTest probePotential
  rw [centeredDiff_neg_sum, centeredDiff_neg_sum]
  calc |-∑ l ∈ univ.filter (· ≠ ν), centeredDiff η μ (centeredDiff η l (γ l ν)) y -
        -∑ l ∈ univ.filter (· ≠ μ), centeredDiff η ν (centeredDiff η l (γ l μ)) y|
      ≤ |∑ l ∈ univ.filter (· ≠ ν), centeredDiff η μ (centeredDiff η l (γ l ν)) y| +
        |∑ l ∈ univ.filter (· ≠ μ), centeredDiff η ν (centeredDiff η l (γ l μ)) y| := by
        rw [neg_sub_neg]
        exact (abs_sub _ _).trans_eq (add_comm _ _)
    _ ≤ 2 * B + 2 * B := add_le_add (hsum μ ν) (hsum ν μ)
    _ = 4 * B := by ring

/-- A linear form on `ℝ³` (sup norm) with `|L e_i| ≤ B` on the unit vectors has `‖L‖ ≤ 3B`. -/
theorem norm_le_of_abs_apply_unitVec_le (L : ProbeSpace →L[ℝ] ℝ) {B : ℝ}
    (hB : ∀ i, |L (unitVec i)| ≤ B) : ‖L‖ ≤ 3 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = ∑ i, v i • unitVec i := by
    ext j
    simp [unitVec, Pi.single_apply]
  rw [hv, map_sum, Real.norm_eq_abs]
  calc |∑ i, L (v i • unitVec i)| ≤ ∑ i, |L (v i • unitVec i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |v i| * |L (unitVec i)| := by simp [map_smul, abs_mul]
    _ ≤ ∑ _i : Fin 3, ‖∑ i, v i • unitVec i‖ * B := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hB i) (abs_nonneg _) (norm_nonneg _)
        rw [← hv, ← Real.norm_eq_abs]
        exact norm_le_pi_norm v i
    _ = 3 * B * ‖∑ i, v i • unitVec i‖ := by simp; ring

/-- **The test form is `12K`-Lipschitz** (sup norm) when the third partial derivatives of the
two-form are bounded by `K`. -/
theorem abs_probeTest_sub_le {η : ℝ} (hη : 0 < η) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {K : ℝ}
    (hK : ∀ a b i μ ν y, |partialDeriv a (partialDeriv b (partialDeriv i (β μ ν))) y| ≤ K)
    (μ ν : Fin 3) (w y : ProbeSpace) :
    |probeTest η β μ ν w - probeTest η β μ ν y| ≤ 12 * K * ‖w - y‖ := by
  have hd : Differentiable ℝ (probeTest η β μ ν) :=
    (contDiff_probeTest hβ μ ν).differentiable (by simp)
  have hbound : ∀ ξ, ‖fderiv ℝ (probeTest η β μ ν) ξ‖ ≤ 12 * K := fun ξ ↦ by
    have h := norm_le_of_abs_apply_unitVec_le (fderiv ℝ (probeTest η β μ ν) ξ) (B := 4 * K)
      fun i ↦ by
        change |partialDeriv i (probeTest η β μ ν) ξ| ≤ 4 * K
        rw [partialDeriv_probeTest hβ]
        exact abs_probeTest_le hη (fun a b ↦ contDiff_partialDeriv (hβ a b) i)
          (fun a b c d y ↦ hK a b i c d y) μ ν ξ
    linarith
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun ξ _ ↦ hd ξ) (fun ξ _ ↦ hbound ξ)
    (mem_univ y) (mem_univ w)
  rwa [Real.norm_eq_abs] at this

theorem volume_meshCube {η : ℝ} (hη : 0 ≤ η) : volume (meshCube η) = ENNReal.ofReal (η ^ 3) := by
  rw [meshCube, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [sub_neg_eq_add, add_halves, ENNReal.ofReal_pow hη]

theorem measureReal_meshCube {η : ℝ} (hη : 0 ≤ η) : volume.real (meshCube η) = η ^ 3 := by
  rw [measureReal_def, volume_meshCube hη, ENNReal.toReal_ofReal (by positivity)]

/-- **The cell-average error**: for an `L`-Lipschitz `g` (sup norm) and `‖y - c‖ ≤ η/2`,
`|J_η g(c) - g(y)| ≤ L η`. -/
theorem abs_cubeAverage_sub_le {g : ProbeSpace → ℝ} (hg : Continuous g) {L η : ℝ} (hη : 0 < η)
    (hL : ∀ w y, |g w - g y| ≤ L * ‖w - y‖) {c y : ProbeSpace} (hcy : ‖y - c‖ ≤ η / 2) :
    |cubeAverage η g c - g y| ≤ L * η := by
  have hL0 : 0 ≤ L := by
    have := hL (Pi.single 0 1) 0
    simp only [sub_zero] at this
    by_contra h
    push Not at h
    have hn : (0 : ℝ) < ‖(Pi.single 0 1 : ProbeSpace)‖ := by
      rw [norm_pos_iff]; exact Pi.single_ne_zero_iff.2 one_ne_zero
    nlinarith [abs_nonneg (g (Pi.single 0 1) - g 0)]
  have hvol := measureReal_meshCube hη.le
  have hint := integrableOn_meshCube hg η c
  have hconst : ∫ _ in meshCube η, g y = η ^ 3 * g y := by
    rw [setIntegral_const, hvol, smul_eq_mul]
  have hdiff : cubeAverage η g c - g y = (η ^ 3)⁻¹ * ∫ z in meshCube η, (g (c + z) - g y) := by
    rw [integral_sub hint (integrableOn_const (volume_meshCube hη.le ▸ ENNReal.ofReal_lt_top).ne),
      hconst, cubeAverage]
    field_simp
  rw [hdiff, abs_mul, abs_inv, abs_of_pos (by positivity)]
  have hb : ‖∫ z in meshCube η, (g (c + z) - g y)‖ ≤ L * η * volume.real (meshCube η) := by
    refine norm_setIntegral_le_of_norm_le_const ((volume_meshCube hη.le).trans_lt
      ENNReal.ofReal_lt_top) fun z hz ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    have hz' : ‖z‖ ≤ η / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      have := (Set.mem_univ_pi.1 hz) i
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨this.1, this.2⟩
    calc ‖c + z - y‖ = ‖z - (y - c)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖y - c‖ := norm_sub_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hz' hcy
      _ = η := add_halves η
  rw [Real.norm_eq_abs, hvol] at hb
  calc (η ^ 3)⁻¹ * |∫ z in meshCube η, (g (c + z) - g y)| ≤ (η ^ 3)⁻¹ * (L * η * η ^ 3) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = L * η := by field_simp

/-! ### Supports -/

theorem norm_unitVec (μ : Fin 3) : ‖unitVec μ‖ = 1 := by
  simp [unitVec, Pi.norm_single]

theorem centeredDiff_eq_zero_of_far {g : ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hg : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 ≤ η) (μ : Fin 3) {y : ProbeSpace}
    (hy : r + η / 2 < ‖y - z‖) : centeredDiff η μ g y = 0 := by
  have h₁ : g (y + (η / 2) • unitVec μ) = 0 := by
    by_contra h
    have := hg _ h
    have h2 : ‖y - z‖ ≤ ‖y + (η / 2) • unitVec μ - z‖ + η / 2 := by
      calc ‖y - z‖ = ‖(y + (η / 2) • unitVec μ - z) - (η / 2) • unitVec μ‖ := by congr 1; abel
        _ ≤ ‖y + (η / 2) • unitVec μ - z‖ + ‖(η / 2) • unitVec μ‖ := norm_sub_le _ _
        _ = _ := by rw [norm_smul, norm_unitVec, Real.norm_of_nonneg (by positivity), mul_one]
    linarith
  have h₂ : g (y - (η / 2) • unitVec μ) = 0 := by
    by_contra h
    have := hg _ h
    have h2 : ‖y - z‖ ≤ ‖y - (η / 2) • unitVec μ - z‖ + η / 2 := by
      calc ‖y - z‖ = ‖(y - (η / 2) • unitVec μ - z) + (η / 2) • unitVec μ‖ := by congr 1; abel
        _ ≤ ‖y - (η / 2) • unitVec μ - z‖ + ‖(η / 2) • unitVec μ‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, norm_unitVec, Real.norm_of_nonneg (by positivity), mul_one]
    linarith
  simp [centeredDiff, h₁, h₂]

theorem probeTest_eq_zero_of_far {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 ≤ η) (μ ν : Fin 3)
    {y : ProbeSpace} (hy : r + η < ‖y - z‖) : probeTest η β μ ν y = 0 := by
  have hpot : ∀ ν' y', probePotential η β ν' y' ≠ 0 → ‖y' - z‖ ≤ r + η / 2 := by
    intro ν' y' h
    by_contra hy'
    push Not at hy'
    refine h ?_
    simp only [probePotential, neg_eq_zero]
    exact Finset.sum_eq_zero fun l _ ↦ centeredDiff_eq_zero_of_far (hβ l ν') hη l hy'
  simp only [probeTest]
  rw [centeredDiff_eq_zero_of_far (hpot ν) hη μ (by linarith),
    centeredDiff_eq_zero_of_far (hpot μ) hη ν (by linarith), sub_zero]

theorem cubeAverage_eq_zero_of_far {g : ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hg : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 ≤ η) {c : ProbeSpace}
    (hc : r + η / 2 < ‖c - z‖) : cubeAverage η g c = 0 := by
  rw [cubeAverage]
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_)
  by_contra h
  have h1 := hg _ h
  have hw' : ‖w‖ ≤ η / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have := (Set.mem_univ_pi.1 hw) i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨this.1, this.2⟩
  have : ‖c - z‖ ≤ ‖c + w - z‖ + ‖w‖ := by
    calc ‖c - z‖ = ‖(c + w - z) - w‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- The centre `η (x + o)` of the mesh cell of index `x`, for an offset `o`. -/
def cellCenter (η : ℝ) (o : ProbeSpace) (x : ProbeLattice) : ProbeSpace := fun i ↦ η * (x i + o i)

/-- The half-open mesh cell `∏ᵢ [η(xᵢ + oᵢ) - η/2, η(xᵢ + oᵢ) + η/2)`. -/
noncomputable def meshCell (η : ℝ) (o : ProbeSpace) (x : ProbeLattice) : Set ProbeSpace :=
  Set.univ.pi fun i ↦ Ico (cellCenter η o x i - η / 2) (cellCenter η o x i + η / 2)

/-- The index of the mesh cell containing `y`. -/
noncomputable def cellIndex (η : ℝ) (o : ProbeSpace) (y : ProbeSpace) : ProbeLattice :=
  fun i ↦ ⌊y i / η - o i + 1 / 2⌋

theorem mem_Ico_iff_floor {η : ℝ} (hη : 0 < η) (a : ℝ) (k : ℤ) (y : ℝ) :
    (η * (k + a) - η / 2 ≤ y ∧ y < η * (k + a) + η / 2) ↔ ⌊y / η - a + 1 / 2⌋ = k := by
  rw [Int.floor_eq_iff]
  set q := y / η
  have hy : y = η * q := by simp only [q]; field_simp
  rw [hy]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem mem_meshCell_iff {η : ℝ} (hη : 0 < η) (o : ProbeSpace) (x : ProbeLattice)
    (y : ProbeSpace) : y ∈ meshCell η o x ↔ cellIndex η o y = x := by
  simp only [meshCell, Set.mem_univ_pi, Set.mem_Ico, cellCenter, cellIndex, funext_iff]
  exact forall_congr' fun i ↦ mem_Ico_iff_floor hη (o i) (x i) (y i)

theorem mem_meshCell_cellIndex {η : ℝ} (hη : 0 < η) (o y : ProbeSpace) :
    y ∈ meshCell η o (cellIndex η o y) :=
  (mem_meshCell_iff hη o _ y).2 rfl

theorem norm_sub_cellCenter_le {η : ℝ} (hη : 0 < η) (o y : ProbeSpace) :
    ‖y - cellCenter η o (cellIndex η o y)‖ ≤ η / 2 := by
  have h := mem_meshCell_cellIndex hη o y
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hi := (Set.mem_univ_pi.1 h) i
  rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
  constructor <;> linarith [hi.1, hi.2]

theorem pairwise_disjoint_meshCell {η : ℝ} (hη : 0 < η) (o : ProbeSpace) :
    Pairwise (Function.onFun Disjoint (meshCell η o)) := by
  intro x x' hxx'
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  exact hxx' (((mem_meshCell_iff hη o x y).1 hy).symm.trans ((mem_meshCell_iff hη o x' y).1 hy'))

theorem iUnion_meshCell {η : ℝ} (hη : 0 < η) (o : ProbeSpace) : ⋃ x, meshCell η o x = univ :=
  eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨_, mem_meshCell_cellIndex hη o y⟩

theorem measurableSet_meshCell (η : ℝ) (o : ProbeSpace) (x : ProbeLattice) :
    MeasurableSet (meshCell η o x) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

theorem volume_meshCell {η : ℝ} (hη : 0 < η) (o : ProbeSpace) (x : ProbeLattice) :
    volume (meshCell η o x) = ENNReal.ofReal (η ^ 3) := by
  rw [meshCell, volume_pi_pi]
  simp only [Real.volume_Ico, show ∀ c : ℝ, c + η / 2 - (c - η / 2) = η from fun c ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hη.le]

theorem measurable_cellIndex (η : ℝ) (o : ProbeSpace) : Measurable (cellIndex η o) :=
  Measurable.of_eval fun i ↦ Int.measurable_floor.comp (by fun_prop)

/-- The cell-average step function `Π_η g`: on each mesh cell, the average of `g` over the cube
of side `η` centred at the cell centre. -/
noncomputable def stepAverage (η : ℝ) (o : ProbeSpace) (g : ProbeSpace → ℝ) (y : ProbeSpace) : ℝ :=
  cubeAverage η g (cellCenter η o (cellIndex η o y))

theorem measurable_stepAverage (η : ℝ) (o : ProbeSpace) (g : ProbeSpace → ℝ) :
    Measurable (stepAverage η o g) :=
  (measurable_of_countable (fun x : ProbeLattice ↦ cubeAverage η g (cellCenter η o x))).comp
    (measurable_cellIndex η o)

theorem stepAverage_of_mem {η : ℝ} (hη : 0 < η) {o : ProbeSpace} (g : ProbeSpace → ℝ)
    {x : ProbeLattice} {y : ProbeSpace} (hy : y ∈ meshCell η o x) :
    stepAverage η o g y = cubeAverage η g (cellCenter η o x) := by
  rw [stepAverage, (mem_meshCell_iff hη o x y).1 hy]

theorem abs_cubeAverage_le {g : ProbeSpace → ℝ} {η M : ℝ} (hη : 0 < η) (hM : ∀ y, |g y| ≤ M)
    (c : ProbeSpace) : |cubeAverage η g c| ≤ M := by
  have hvol : volume (meshCube η) = ENNReal.ofReal (η ^ 3) := by
    rw [meshCube, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [sub_neg_eq_add, add_halves, ENNReal.ofReal_pow hη.le]
  have hb : ‖∫ z in meshCube η, g (c + z)‖ ≤ M * volume.real (meshCube η) :=
    norm_setIntegral_le_of_norm_le_const (hvol.trans_lt ENNReal.ofReal_lt_top)
      fun z _ ↦ by rw [Real.norm_eq_abs]; exact hM _
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs] at hb
  rw [cubeAverage, abs_mul, abs_inv, abs_of_pos (by positivity)]
  calc (η ^ 3)⁻¹ * |∫ z in meshCube η, g (c + z)| ≤ (η ^ 3)⁻¹ * (M * η ^ 3) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M := by field_simp

/-- **The lattice sum of the squared cell averages is the `L²` norm of the step function.** -/
theorem hasSum_stepAverage_sq {η : ℝ} (hη : 0 < η) (o : ProbeSpace) {g : ProbeSpace → ℝ}
    (hint : Integrable fun y ↦ stepAverage η o g y ^ 2) :
    HasSum (fun x ↦ η ^ 3 * cubeAverage η g (cellCenter η o x) ^ 2)
      (∫ y, stepAverage η o g y ^ 2) := by
  have hU := iUnion_meshCell hη o
  have hint' : IntegrableOn (fun y ↦ stepAverage η o g y ^ 2) (⋃ x, meshCell η o x) := by
    rw [hU]; exact hint.integrableOn
  have h := hasSum_integral_iUnion (measurableSet_meshCell η o) (pairwise_disjoint_meshCell hη o)
    hint'
  rw [hU, setIntegral_univ] at h
  have hfun : (fun x ↦ ∫ y in meshCell η o x, stepAverage η o g y ^ 2) =
      fun x ↦ η ^ 3 * cubeAverage η g (cellCenter η o x) ^ 2 := funext fun x ↦ by
    rw [setIntegral_congr_fun (measurableSet_meshCell η o x)
      (fun y hy ↦ by rw [stepAverage_of_mem hη g hy]), setIntegral_const, smul_eq_mul,
      measureReal_def, volume_meshCell hη, ENNReal.toReal_ofReal (by positivity)]
  rwa [hfun] at h

theorem integral_stepAverage_sq {η : ℝ} (hη : 0 < η) (o : ProbeSpace) {g : ProbeSpace → ℝ}
    (hint : Integrable fun y ↦ stepAverage η o g y ^ 2) :
    ∫ y, stepAverage η o g y ^ 2 =
      ∑' x, η ^ 3 * cubeAverage η g (cellCenter η o x) ^ 2 :=
  (hasSum_stepAverage_sq hη o hint).tsum_eq.symm

/-! ### Bounded functions of bounded support -/

theorem integrable_of_abs_le_of_support {F : ProbeSpace → ℝ} {C ρ : ℝ} {z : ProbeSpace}
    (hFm : Measurable F) (hFb : ∀ y, |F y| ≤ C) (hFs : ∀ y, F y ≠ 0 → ‖y - z‖ ≤ ρ) :
    Integrable F := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Metric.closedBall z ρ)
    ?_ fun y hy ↦ ?_
  · exact Measure.integrableOn_of_bounded
      (measure_closedBall_lt_top (μ := volume) (x := z) (r := ρ)).ne hFm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hFb y))
  · by_contra h
    exact hy (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hFs y h))

/-- A function bounded by `C` and supported in the cube `‖y - z‖ ≤ ρ` has integral at most
`C (2ρ)³`. -/
theorem integral_le_of_abs_le_of_support {F : ProbeSpace → ℝ} {C ρ : ℝ} {z : ProbeSpace}
    (hρ : 0 ≤ ρ) (hFb : ∀ y, |F y| ≤ C) (hFs : ∀ y, F y ≠ 0 → ‖y - z‖ ≤ ρ) :
    ∫ y, F y ≤ C * (2 * ρ) ^ 3 := by
  have hz : ∀ y ∉ Metric.closedBall z ρ, F y = 0 := fun y hy ↦ by
    by_contra h
    exact hy (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hFs y h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have h := norm_setIntegral_le_of_norm_le_const
    (measure_closedBall_lt_top (μ := volume) (x := z) (r := ρ)) (C := C)
    (f := F) fun y _ ↦ by rw [Real.norm_eq_abs]; exact hFb y
  rw [Real.norm_eq_abs, measureReal_def, Real.volume_pi_closedBall _ hρ, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact (le_abs_self _).trans h

theorem stepAverage_eq_zero_of_far {g : ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hg : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) (o : ProbeSpace) {y : ProbeSpace}
    (hy : r + η < ‖y - z‖) : stepAverage η o g y = 0 := by
  refine cubeAverage_eq_zero_of_far hg hη.le ?_
  set c := cellCenter η o (cellIndex η o y)
  have hc : ‖y - c‖ ≤ η / 2 := norm_sub_cellCenter_le hη o y
  have : ‖y - z‖ ≤ ‖c - z‖ + η / 2 :=
    calc ‖y - z‖ = ‖(c - z) + (y - c)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by gcongr
  linarith

theorem stepAverage_support {g : ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hg : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) (o : ProbeSpace) (y : ProbeSpace)
    (hy : stepAverage η o g y ≠ 0) : ‖y - z‖ ≤ r + η := by
  by_contra h
  exact hy (stepAverage_eq_zero_of_far hg hη o (lt_of_not_ge h))

theorem integrable_stepAverage_sq {g : ProbeSpace → ℝ} {z : ProbeSpace} {r M η : ℝ}
    (hg : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) (hM : ∀ y, |g y| ≤ M) (hη : 0 < η) (o : ProbeSpace) :
    Integrable fun y ↦ stepAverage η o g y ^ 2 :=
  integrable_of_abs_le_of_support (C := M ^ 2) (ρ := r + η) (z := z)
    ((measurable_stepAverage η o g).pow_const 2)
    (fun y ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cubeAverage_le hη hM _) 2)
    (fun y hy ↦ stepAverage_support hg hη o y fun h ↦ hy (by rw [h]; ring))

/-- A continuous function of bounded support is bounded. -/
theorem exists_abs_le_of_support {g : ProbeSpace → ℝ} (hgc : Continuous g) {z : ProbeSpace}
    {r : ℝ} (hg : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) : ∃ M, ∀ y, |g y| ≤ M := by
  have hcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall z r)
    fun y hy ↦ by
      by_contra h
      exact hy (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hg y h))
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support hcs
  exact ⟨M, fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hM y)⟩

/-- **The cell averages of a Lipschitz function of bounded support approximate it in `L²`**: for
`g` continuous, `L`-Lipschitz, supported in `‖y - z‖ ≤ r`, the counting norm
`(∑ₓ η³ (J_η g)(η(x + o))²)^{1/2}` differs from `‖g‖₂` by at most `L η (2(r + η))^{3/2}`. -/
theorem abs_sqrt_tsum_cubeAverage_sq_sub_le {g : ProbeSpace → ℝ} (hgc : Continuous g)
    {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r) (hg : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) {L η : ℝ}
    (hη : 0 < η) (hL : ∀ w y, |g w - g y| ≤ L * ‖w - y‖) (o : ProbeSpace) :
    |√(∑' x, η ^ 3 * cubeAverage η g (cellCenter η o x) ^ 2) - √(∫ y, g y ^ 2)| ≤
      L * η * (2 * (r + η)) ^ (3 / 2 : ℝ) := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_support hgc hg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hL0 : 0 ≤ L := by
    by_contra h
    have := hL (unitVec 0) 0
    rw [sub_zero, norm_unitVec, mul_one] at this
    linarith [abs_nonneg (g (unitVec 0) - g 0)]
  set S := stepAverage η o g
  have hS := integrable_stepAverage_sq hg hM hη o
  have hgs : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r + η := fun y hy ↦ (hg y hy).trans (by linarith)
  have hgg : Integrable fun y ↦ g y ^ 2 :=
    integrable_of_abs_le_of_support (C := M ^ 2) (hgc.measurable.pow_const 2)
      (fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2)
      (fun y hy ↦ hgs y fun h ↦ hy (by rw [h]; ring))
  have hSg : Integrable fun y ↦ S y * g y :=
    integrable_of_abs_le_of_support (C := M * M) ((measurable_stepAverage η o g).mul
      hgc.measurable)
      (fun y ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_cubeAverage_le hη hM _) (hM y) (abs_nonneg _) hM0)
      (fun y hy ↦ hgs y fun h ↦ hy (by rw [h]; ring))
  rw [← integral_stepAverage_sq hη o hS]
  refine (abs_sqrt_integral_sq_sub_le hS hgg hSg).trans ?_
  have hle : ∫ y, (S y - g y) ^ 2 ≤ (L * η) ^ 2 * (2 * (r + η)) ^ 3 := by
    refine integral_le_of_abs_le_of_support (z := z) (by positivity) (fun y ↦ ?_)
      (fun y hy ↦ ?_)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_cubeAverage_sub_le hgc hη hL (norm_sub_cellCenter_le hη o y)) 2
    · by_contra h
      push Not at h
      refine hy ?_
      rw [show S y = 0 from stepAverage_eq_zero_of_far hg hη o h, show g y = 0 by
        by_contra h'; exact absurd (hg y h') (by linarith)]
      ring
  calc √(∫ y, (S y - g y) ^ 2) ≤ √((L * η) ^ 2 * (2 * (r + η)) ^ 3) := Real.sqrt_le_sqrt hle
    _ = L * η * (2 * (r + η)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num

/-! ### The variance of the probe -/

/-- The plaquette directions `μ < ν`. -/
abbrev PlaquetteDir := {p : Fin 3 × Fin 3 // p.1 < p.2}

/-- The offset `(e_μ + e_ν)/2` of the plaquette centres of direction `p`. -/
noncomputable def plaquetteOffset (p : PlaquetteDir) : ProbeSpace :=
  (1 / 2 : ℝ) • (unitVec p.1.1 + unitVec p.1.2)

/-- The lattice variance `∑_{μ<ν} ∑_x η³ (J_η f^η_{μν})(η x + η(e_μ+e_ν)/2)²`, the squared
counting norm of `(f^η)_{[η]}`. -/
noncomputable def latticeVariance (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) : ℝ :=
  ∑ p : PlaquetteDir, ∑' x, η ^ 3 *
    cubeAverage η (probeTest η β p.1.1 p.1.2) (cellCenter η (plaquetteOffset p) x) ^ 2

/-- The squared `L²` norm `∑_{μ<ν} ∫ (f^η_{μν})²` of the test two-form. -/
noncomputable def testNormSq (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) : ℝ :=
  ∑ p : PlaquetteDir, ∫ y, probeTest η β p.1.1 p.1.2 y ^ 2

/-- The plaquette sample of a two-form, squared and summed over the covering lattice: the counting
norm `∑_σ ((g)_{[η]} σ)² = ∑_{μ<ν} ∑ₓ η³ (J_η g_{μν})(η(x + (e_μ + e_ν)/2))²`. -/
theorem tsum_plaquetteSample_sq {η : ℝ} (hη : 0 ≤ η) {g : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hs : ∀ p : PlaquetteDir, Summable fun x ↦
      η ^ 3 * cubeAverage η (g p.1.1 p.1.2) (cellCenter η (plaquetteOffset p) x) ^ 2) :
    ∑' σ, plaquetteSample η g σ ^ 2 = ∑ p : PlaquetteDir, ∑' x, η ^ 3 *
      cubeAverage η (g p.1.1 p.1.2) (cellCenter η (plaquetteOffset p) x) ^ 2 := by
  set F : PlaquetteDir × ProbeLattice → ℝ := fun q ↦
    η ^ 3 * cubeAverage η (g q.1.1.1 q.1.1.2) (cellCenter η (plaquetteOffset q.1) q.2) ^ 2
  have hF : ∀ q : ProbeLattice × PlaquetteDir,
      plaquetteSample η g (CubicalCell.plaquetteEquiv q) ^ 2 = F q.swap := by
    rintro ⟨x, ⟨⟨μ, ν⟩, h⟩⟩
    rw [plaquetteSample_plaquette]
    have hc : latticePoint η x + (η / 2) • (unitVec μ + unitVec ν) =
        cellCenter η (plaquetteOffset ⟨(μ, ν), h⟩) x := by
      funext i
      simp only [latticePoint, cellCenter, plaquetteOffset, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hc, mul_pow, mul_pow, Real.sq_sqrt hη]
    simp only [F, Prod.swap]
    ring
  have hsum : Summable F := (summable_prod_of_nonneg fun q ↦ by positivity).2
    ⟨hs, Summable.of_finite⟩
  rw [← (CubicalCell.plaquetteEquiv (X := ProbeLattice) (ι := Fin 3)).tsum_eq]
  simp only [hF]
  rw [show (∑' c : ProbeLattice × PlaquetteDir, F c.swap) =
      ∑' c, F (Equiv.prodComm ProbeLattice PlaquetteDir c) from rfl, Equiv.tsum_eq,
    hsum.tsum_prod' hs, tsum_fintype]

/-- **The variance of the probe** on the covering lattice: `v_η = ‖d â‖² = ∑_σ ((f^η)_{[η]} σ)²`
is the lattice variance. -/
theorem tsum_coboundary_probeSource_sq {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) :
    ∑' σ, coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) 1 (probeSource η β) σ ^ 2 =
      latticeVariance η β := by
  rw [coboundary_probeSource hη.ne' fun μ ν ↦ (hβ μ ν).continuous, latticeVariance]
  refine tsum_plaquetteSample_sq hη.le fun p ↦ ?_
  have hc := (contDiff_probeTest (η := η) hβ p.1.1 p.1.2).continuous
  have hs : ∀ y, probeTest η β p.1.1 p.1.2 y ≠ 0 → ‖y - z‖ ≤ r + η := fun y hy ↦ by
    by_contra h
    exact hy (probeTest_eq_zero_of_far hsupp hη.le _ _ (lt_of_not_ge h))
  obtain ⟨M, hM⟩ := exists_abs_le_of_support hc hs
  exact (hasSum_stepAverage_sq hη _ (integrable_stepAverage_sq hs hM hη _)).summable

/-- **The variance of the probe approaches the continuum norm** ([RRM1]
`eq:cells-variance-limit`, the cell-average part): if `β` is smooth, supported in the cube
`‖y - z‖ ≤ r`, with third partial derivatives bounded by `K`, then for `0 < η ≤ 1`, with the
buffered side `D = 2r + 4`, `|√v_η - ‖f^η‖₂| ≤ 21 η K D^{3/2}`. -/
theorem abs_sqrt_latticeVariance_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {K : ℝ}
    (hK : ∀ a b i μ ν y, |partialDeriv a (partialDeriv b (partialDeriv i (β μ ν))) y| ≤ K)
    {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    |√(latticeVariance η β) - √(testNormSq η β)| ≤ 21 * η * K * (2 * r + 4) ^ (3 / 2 : ℝ) := by
  set D := 2 * r + 4
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0 0 0 0 0)
  have hD : 0 < D := by positivity
  set f : PlaquetteDir → ProbeSpace → ℝ := fun p ↦ probeTest η β p.1.1 p.1.2
  have hcomp : ∀ p, |√(∑' x, η ^ 3 * cubeAverage η (f p) (cellCenter η (plaquetteOffset p) x) ^ 2)
      - √(∫ y, f p y ^ 2)| ≤ 12 * K * η * D ^ (3 / 2 : ℝ) := fun p ↦ by
    have hs : ∀ y, f p y ≠ 0 → ‖y - z‖ ≤ r + η := fun y hy ↦ by
      by_contra h
      exact hy (probeTest_eq_zero_of_far hsupp hη.le _ _ (lt_of_not_ge h))
    refine (abs_sqrt_tsum_cubeAverage_sq_sub_le (contDiff_probeTest hβ _ _).continuous
      (by positivity) hs hη (abs_probeTest_sub_le hη hβ hK _ _) _).trans ?_
    gcongr
    linarith
  have hlat : latticeVariance η β = ∑ p, √(∑' x, η ^ 3 *
      cubeAverage η (f p) (cellCenter η (plaquetteOffset p) x) ^ 2) ^ 2 := by
    rw [latticeVariance]
    exact Finset.sum_congr rfl fun p _ ↦
      (Real.sq_sqrt (tsum_nonneg fun x ↦ by positivity)).symm
  have htest : testNormSq η β = ∑ p, √(∫ y, f p y ^ 2) ^ 2 := by
    rw [testNormSq]
    exact Finset.sum_congr rfl fun p _ ↦
      (Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg _)).symm
  rw [hlat, htest]
  refine (Real.abs_sqrt_sum_sq_sub_le _ _ (fun _ ↦ 12 * K * η * D ^ (3 / 2 : ℝ)) hcomp).trans ?_
  have hcard : Fintype.card PlaquetteDir = 3 := by decide
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by positivity)]
  have h3 : √(3 : ℝ) ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have : 0 ≤ K * η * D ^ (3 / 2 : ℝ) := by positivity
  nlinarith

/-- **The energy of the probe** ([RRM1] `eq:interacting-uniform-probe-finite`, the bound on
`𝐃`): if `β` is smooth, supported in the cube `‖y - z‖ ≤ r`, with second partial derivatives
bounded by `B`, then for `0 < η ≤ 1`, `v_η ≤ 48 B² D³` with `D = 2r + 4`. -/
theorem latticeVariance_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {B : ℝ}
    (hB : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    latticeVariance η β ≤ 48 * B ^ 2 * (2 * r + 4) ^ 3 := by
  have hcomp : ∀ p : PlaquetteDir, ∑' x, η ^ 3 * cubeAverage η (probeTest η β p.1.1 p.1.2)
      (cellCenter η (plaquetteOffset p) x) ^ 2 ≤ 16 * B ^ 2 * (2 * r + 4) ^ 3 := fun p ↦ by
    have hs : ∀ y, probeTest η β p.1.1 p.1.2 y ≠ 0 → ‖y - z‖ ≤ r + η := fun y hy ↦ by
      by_contra h
      exact hy (probeTest_eq_zero_of_far hsupp hη.le _ _ (lt_of_not_ge h))
    have hM : ∀ y, |probeTest η β p.1.1 p.1.2 y| ≤ 4 * B := fun y ↦ abs_probeTest_le hη hβ hB _ _ _
    rw [← integral_stepAverage_sq hη _ (integrable_stepAverage_sq hs hM hη _)]
    refine (integral_le_of_abs_le_of_support (C := (4 * B) ^ 2) (ρ := r + η + η) (z := z)
      (by positivity) (fun y ↦ ?_) (fun y hy ↦ ?_)).trans ?_
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cubeAverage_le hη hM _) 2
    · exact stepAverage_support hs hη _ y fun h ↦ hy (by rw [h]; ring)
    · rw [mul_pow]
      norm_num
      gcongr
      linarith
  calc latticeVariance η β ≤ ∑ _p : PlaquetteDir, 16 * B ^ 2 * (2 * r + 4) ^ 3 :=
        Finset.sum_le_sum fun p _ ↦ hcomp p
    _ = 48 * B ^ 2 * (2 * r + 4) ^ 3 := by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card PlaquetteDir = 3 by decide]
      ring

end AbelianGauge
