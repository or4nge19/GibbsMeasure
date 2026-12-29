/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootBound
public import GibbsMeasure.Model.AbelianGauge.ProbeCellSmooth
public import GibbsMeasure.Model.AbelianGauge.ProbeVariance
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxWick
public import GibbsMeasure.Model.AbelianGauge.Measure
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Specification.RandomField.Character

/-!
# A datum of the terminal input at the reference roots

The premises of `referenceRoot_le_of_smallFieldRepresentation` hold together at one datum: the
reference torus `(ℤ/2)³` with `2³` cells, the zero probe, the trivial small-field
representation (`G = 0`, `L_c = 0`, `ℓ_0 = 0`) and the print's `r = e_*^{3ε}/(4C_b)`,
`κ̄_1 = 6 e_*^{1/4-9ε}` at `ε = 0`, `s = 0`, `e_* = 96⁻⁴` (QED3.tex 31a47c5 l.17920–17924,
l.19071).

* `probeTest_zero`, `latticeVariance_zero`, `referenceCellSample_zero`: the zero probe has the
  zero test form, the zero variance and the zero cell samples.
* `referenceRoot_le_of_smallFieldRepresentation_datum`: the conclusion at that datum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset MvPolynomial Matrix

namespace AbelianGauge

/-- **The zero two-form has the zero test form** `f^η = 0`. -/
theorem probeTest_zero {η : ℝ} (hη : 0 ≤ η) (μ ν : Fin 3) (y : ProbeSpace) :
    probeTest η 0 μ ν y = 0 :=
  probeTest_eq_zero_of_far (z := 0) (r := -(η + 1)) (fun _ _ _ h ↦ (h rfl).elim) hη μ ν
    (by have := norm_nonneg (y - 0); linarith)

/-- **The zero two-form has the zero lattice variance** `v_η = 0`. -/
theorem latticeVariance_zero {η : ℝ} (hη : 0 ≤ η) : latticeVariance η 0 = 0 := by
  simp [latticeVariance, cubeAverage, probeTest_zero hη]

/-- **The cells of the zero probe have the zero sample** `d â_c = 0`. -/
theorem referenceCellSample_zero (n p : ℕ) {η : ℝ} (hη : 0 ≤ η) (v : ProbeSpace)
    (c : Fin 3 → ℕ) : referenceCellSample n p η v 0 c = 0 := by
  have hs := referenceCellForm_support (β := 0) (z := 0) (r := -(η + 1))
    (fun _ _ _ h ↦ (h rfl).elim) p η v c
  have ht : ∀ μ ν y, probeTest η (referenceCellForm p η v 0 c) μ ν y = 0 := fun μ ν y ↦
    probeTest_eq_zero_of_far hs hη μ ν
      (by have := norm_nonneg (y - wallCentre p (η / 2) c (0 + v)); linarith)
  have hp : plaquetteSample η (probeTest η (referenceCellForm p η v 0 c)) = 0 := by
    funext σ
    simp [plaquetteSample, cubeAverage, ht]
  rw [referenceCellSample, periodizedSample]
  split_ifs with hfin
  · have h0 : Finsupp.ofSupportFinite _ hfin = 0 := by
      ext x
      simp [Finsupp.ofSupportFinite_coe, hp]
    rw [h0, Finsupp.mapDomain_zero]
  · rfl

/-- A DEGENERATE DATUM, said first: the zero probe `β = 0` (so `c_2 = c_4 = 0` and the reference
roots are those of the constant Wick polynomials), the trivial small-field representation
`G = 0`, `L_c = 0`, `ℓ_0 = 0` on one point, `ε = 0`, `s = 0`, `h = e = C_b = 1`; a datum with a
nonzero probe needs the small-field representation of the response chain (the premise `hGb`
bounds `e^{G}` at every field). **The premises of
`referenceRoot_le_of_smallFieldRepresentation` hold together**: on the reference torus
`(ℤ/2)³` with `2³` cells (`n = 2`, `p = L = 1`), the standard weights, `ρ = 1/2`, `μ = 0`,
`q = η = 1`, `t_x = 2`, `r = 1/4`, `R = 1`, `e_* = 96⁻⁴`, `κ̄_1 = 6 e_*^{1/4} = 1/16`
(QED3.tex 31a47c5 l.17920–17924, l.19071), and the conclusion reads `Θ_4 ≤ 3·10⁵`,
`Θ_2 ≤ 3·10⁵`. -/
theorem referenceRoot_le_of_smallFieldRepresentation_datum :
    referenceRoot 2 1 1 ![6, 6 * √2, 6 * √2, 6] (1 / 2) 0 1 1 1 0 0 0 4 ≤ 3 * 10 ^ 5 ∧
      referenceRoot 2 1 1 ![6, 6 * √2, 6 * √2, 6] (1 / 2) 0 1 1 1 0 0 0 2 ≤ 3 * 10 ^ 5 := by
  have hw : ∀ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i ≠ 0 :=
    fun i ↦ (AffineSignedPerm.standardWeights_pos i).ne'
  have hρ2 : (1 / 2 : ℝ) ^ 2 ≠ 1 := by norm_num
  have hr : (0 : ℝ) < 2 * Real.pi / 1 := by positivity
  have hZ := isProbabilityMeasure_zeroFluxLaw (m := fun _ : Fin 3 ↦ 2) pauli_mul_add_pauli_mul
    hw hρ2 (0 + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) hr
  have : IsProbabilityMeasure
      (cubicZeroFluxFieldLaw 2 ![6, 6 * √2, 6 * √2, 6] (1 / 2) 0 1) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fieldStrength.aemeasurable).2 hZ
  have hκ : (1 / 16 : ℝ) = 6 * ((1 / 96 : ℝ) ^ 4) ^ (1 / 4 - 9 * 0 : ℝ) := by
    rw [show (1 / 4 - 9 * 0 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨h4, h2⟩ := referenceRoot_le_of_smallFieldRepresentation 2 1 1 le_rfl one_pos hw
    (AffineSignedPerm.standardWeights_pos 0).le (AffineSignedPerm.standardWeights_pos _).le
    (ρ := 1 / 2) (by norm_num) 0 one_pos one_pos 0 (β := 0) (z := 0) (r₀ := -2)
    (fun _ _ _ h ↦ (h rfl).elim) (Ω := Unit)
    (P := Measure.dirac ()) (G := fun _ _ ↦ 0) (Φ := fun _ ↦ 1) (Rsf := fun _ ↦ 1)
    (Lc := fun _ ↦ 0) (ℓ₀ := fun _ ↦ 0) (wc := fun _ _ _ ↦ 0) (tx := 2) (ρc := 1 / 2)
    (Bg := 1) (r := 1 / 4) (R := 1) (M₁ := 0) (κ := 1 / 16) (s := 0) (ϖ := 0) (ϖp := 0)
    (ν := 1) (e := 1) (c₂ := 0) (c₄ := 0) (es := (1 / 96) ^ 4) (Cb := 1) (ε := 0) (h := 1)
    (by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (by fun_prop)
    (by simp [iteratedFDeriv_fun_zero, weightedCoeffNorm_zero])
    (fun _ _ _ _ _ ↦ by simp [Function.variableSetComponent]) le_rfl
    (fun _ _ ↦ Differentiable.diffContOnCl (by fun_prop)) (fun _ _ _ _ ↦ by simp)
    (fun _ _ ↦ by simp [-one_div, latticeVariance_zero zero_le_one, referenceCellSample_zero 2 1
      zero_le_one 0])
    (by simp [iteratedDeriv_const]) (by simp [iteratedDeriv_const]) (by norm_num) (by fun_prop)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (by norm_num)
    (by norm_num) (fun _ _ _ ↦ by simp) (fun _ ↦ rfl) rfl (fun _ _ _ ↦ by simp) (by fun_prop)
    (Differentiable.diffContOnCl (by fun_prop)) (fun _ _ ↦ by simp) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by rw [mul_zero]; positivity) (by norm_num [Fintype.card_fun]) zero_le_one
    (by simp) (by positivity) (by norm_num) le_rfl (by norm_num) hκ zero_le_one le_rfl
    (by norm_num) le_rfl one_pos (by norm_num)
  exact ⟨by simpa using h4, by simpa using h2⟩

end AbelianGauge
