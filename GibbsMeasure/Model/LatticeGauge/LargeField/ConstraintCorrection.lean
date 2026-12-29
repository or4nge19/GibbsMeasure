/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NonlinearResponse
public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# The constraint correction `𝖣`: existence, uniqueness, holomorphy and first differences

`YM3/YM3_main.tex` @5d883a6 (YM3), Proposition I-86-52 (L26318–26350) and its proof
(L26424–26475), for the response data `ResponseMaps` of `sec:nonlinear-response` ("The letters
`Q, 𝖧, 𝖲, 𝖪, 𝖦` below denote maps satisfying the stated assumptions", L26200–26201), at the
weight `w = 1`:

* `ResponseMaps.supNorm` `sup|A| = sup_y |A|_y` (L26219–26222) and its seminorm API
  (`supNorm_add_le`, `supNorm_le_responseNorm`, `continuous_supNorm`);
* `constraintCorrectionDefined_of_supNorm_le`: for `sup|A'| ≤ ε` the equation
  `X = 𝖢(A' - 𝖧X)` has exactly one solution with `sup|X| ≤ ε / 𝖻̂` (I-86-53);
* `norm_constraintCorrection_le`: `sup|𝖣(A')| ≤ 4 C₂ sup|A'|²`, `constraintCorrection_zero`;
* `analyticOnNhd_constraintCorrection`: `𝖣` is holomorphic on `sup|A'| < ε` (the Picard iterates
  converge uniformly, `exists_analyticOnNhd_fixedPoint`), and
  `hasFDerivAt_constraintCorrection_zero`: `𝖣'(0) = 0` ("the constraint correction has no linear
  term");
* `norm_constraintCorrection_sub_le`, `responseNorm_lift_constraintCorrection_sub_le`,
  `responseMap_sub_bounds`: the first differences (eq:response-first-differences) at `w = 1`, the
  first with `16 C₂ ε` for the printed `16 C₂ 𝖾 ε` (`𝖾 ≥ 1`);
* `constraintCorrection_source`: these at the radius `ε₃ = c_W / 𝖻̂` of (I-86-46)
  (`responseRadius` = `c_W`), the solution ball `sup|X| ≤ ε₃ / 𝖻̂`;
* `constraintDeriv_eq` (the differentiated equation `𝔇 = 𝖢'_T (I - 𝖧𝔇)`, `T = 𝓛(A')`),
  `norm_fderiv_meanRemainder_lift_le` (`‖𝖢'_T 𝖧 X‖ ≤ ‖X‖ / 4`) and
  `pairingTranspose_constraintDeriv`: (I-86-59), `I + 𝖧ᵀ 𝖢'_Tᵀ` invertible and
  `𝔇ᵀ = 𝖢'_Tᵀ (I + 𝖧ᵀ 𝖢'_Tᵀ)⁻¹`, on the transpose API `eq_pairingTranspose`,
  `pairingTranspose_comp`, `pairingTranspose_one`, `pairingTranspose_add`,
  `isUnit_pairingTranspose`;
* witness of the hypotheses: `constraintHypotheses_of_meanRemainder_eq_zero` (`𝖢 = 0`, `𝖧 = 0`).

The hypotheses are the consequences at `w = 1` of the source's: (ii) gives
`sup|𝖢(A)| ≤ C₂ sup|A|²` on `sup|A| < c₄` and `sup|𝖢(A₁) - 𝖢(A₂)| ≤ 4 C₂ r sup|A₁ - A₂|` for
`sup|A_i| ≤ r ≤ c₄/4` (a maximum over `N(y)` is at most the supremum; `sup|X|` over the rows is
the norm `‖X‖`, every row being placed at a top); (I-86-50) at the admissible weight `w = 1` gives
`‖𝖧X‖ ≤ 𝖻̂ ‖X‖` for the response norm. The spacings `ξ_y` are nonnegative. NOT here (lgt
Divergences YM3-DECOUPLED-RESPONSE): the weighted first differences at admissible `w ≠ 1` and the
weighted Neumann bound `|Ψ_T φ|_w ≤ 2 |φ|_w` (they need the row placement `y_c`, the distance
`d_{𝐁♭}` and the neighbourhoods `N(y)`, not data of `ResponseMaps`).
-/

@[expose] public section

open Filter Topology Metric Set

namespace LatticeGauge.LargeField

section SupNorm

open scoped Matrix.Norms.L2Operator

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Finite β]

namespace ResponseMaps

variable (M : ResponseMaps n β ρ τ)

omit [Finite β] in
/-- **The sup norm** `sup|A| = sup_y |A|_y` of a bond field (YM3 L26219–26222, the weight
`w = 1`), an empty supremum zero. -/
noncomputable def supNorm (A : β → tracelessSubmodule n) : ℝ :=
  ⨆ y, M.topNorm y A

theorem norm_le_iSup_norm (A : β → tracelessSubmodule n) {y : τ}
    (b : {b // M.bondTop b = y}) : ‖A b‖ ≤ ⨆ b : {b // M.bondTop b = y}, ‖A b‖ :=
  le_ciSup (f := fun b : {b // M.bondTop b = y} ↦ ‖A b‖) (Set.finite_range _).bddAbove b

omit [Finite β] in
theorem iSup_norm_nonneg (A : β → tracelessSubmodule n) (y : τ) :
    0 ≤ ⨆ b : {b // M.bondTop b = y}, ‖A b‖ :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

omit [Finite β] in
theorem topNorm_nonneg {y : τ} (hξ : 0 ≤ M.topSpacing y) (A : β → tracelessSubmodule n) :
    0 ≤ M.topNorm y A :=
  mul_nonneg hξ (M.iSup_norm_nonneg A y)

theorem topNorm_add_le {y : τ} (hξ : 0 ≤ M.topSpacing y) (A B : β → tracelessSubmodule n) :
    M.topNorm y (A + B) ≤ M.topNorm y A + M.topNorm y B := by
  rw [topNorm, topNorm, topNorm, ← mul_add]
  refine mul_le_mul_of_nonneg_left (Real.iSup_le (fun b ↦ ?_)
    (add_nonneg (M.iSup_norm_nonneg A y) (M.iSup_norm_nonneg B y))) hξ
  exact (norm_add_le (A b) (B b)).trans
    (add_le_add (M.norm_le_iSup_norm A b) (M.norm_le_iSup_norm B b))

omit [Finite β] in
@[simp]
theorem topNorm_neg (y : τ) (A : β → tracelessSubmodule n) : M.topNorm y (-A) = M.topNorm y A := by
  simp only [topNorm, Pi.neg_apply, norm_neg]

omit [Finite β] in
theorem topNorm_le_mul_norm [Fintype β] {y : τ} (hξ : 0 ≤ M.topSpacing y)
    (A : β → tracelessSubmodule n) : M.topNorm y A ≤ M.topSpacing y * ‖A‖ :=
  mul_le_mul_of_nonneg_left (Real.iSup_le (fun b ↦ norm_le_pi_norm A b) (norm_nonneg A)) hξ

omit [Finite β] in
@[simp]
theorem supNorm_zero : M.supNorm 0 = 0 := by
  simp [supNorm, topNorm, Real.iSup_const_zero]

omit [Finite β] in
@[simp]
theorem supNorm_neg (A : β → tracelessSubmodule n) : M.supNorm (-A) = M.supNorm A := by
  simp only [supNorm, topNorm_neg]

omit [Finite β] in
theorem supNorm_nonneg (hξ : ∀ y, 0 ≤ M.topSpacing y) (A : β → tracelessSubmodule n) :
    0 ≤ M.supNorm A :=
  Real.iSup_nonneg fun y ↦ M.topNorm_nonneg (hξ y) A

omit [Finite β] in
theorem topNorm_le_supNorm [Finite τ] (y : τ) (A : β → tracelessSubmodule n) :
    M.topNorm y A ≤ M.supNorm A :=
  le_ciSup (f := fun y ↦ M.topNorm y A) (Set.finite_range _).bddAbove y

theorem supNorm_add_le [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A B : β → tracelessSubmodule n) : M.supNorm (A + B) ≤ M.supNorm A + M.supNorm B :=
  Real.iSup_le (fun y ↦ (M.topNorm_add_le (hξ y) A B).trans
      (add_le_add (M.topNorm_le_supNorm y A) (M.topNorm_le_supNorm y B)))
    (add_nonneg (M.supNorm_nonneg hξ A) (M.supNorm_nonneg hξ B))

theorem supNorm_sub_le [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A B : β → tracelessSubmodule n) : M.supNorm (A - B) ≤ M.supNorm A + M.supNorm B := by
  rw [sub_eq_add_neg]
  exact (M.supNorm_add_le hξ A (-B)).trans_eq (by rw [supNorm_neg])

theorem supNorm_le_supNorm_add_supNorm_sub [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A B : β → tracelessSubmodule n) : M.supNorm A ≤ M.supNorm B + M.supNorm (A - B) := by
  have h := M.supNorm_add_le hξ B (A - B)
  rwa [add_sub_cancel] at h

omit [Finite β] in
theorem supNorm_le_mul_norm [Fintype β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A : β → tracelessSubmodule n) : M.supNorm A ≤ (⨆ y, M.topSpacing y) * ‖A‖ :=
  Real.iSup_le (fun y ↦ (M.topNorm_le_mul_norm (hξ y) A).trans
      (mul_le_mul_of_nonneg_right (le_ciSup (Set.finite_range _).bddAbove y) (norm_nonneg A)))
    (mul_nonneg (Real.iSup_nonneg hξ) (norm_nonneg A))

theorem continuous_supNorm [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y) :
    Continuous M.supNorm := by
  have := Fintype.ofFinite β
  exact (LipschitzWith.of_le_add_mul' (⨆ y, M.topSpacing y) fun A B ↦
    (M.supNorm_le_supNorm_add_supNorm_sub hξ A B).trans
      (add_le_add_right (by rw [dist_eq_norm]; exact M.supNorm_le_mul_norm hξ (A - B))
        _)).continuous

theorem isOpen_supNorm_lt [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y) (c : ℝ) :
    IsOpen {A | M.supNorm A < c} :=
  isOpen_lt (M.continuous_supNorm hξ) continuous_const

omit [Finite β] in
theorem supNorm_le_responseNorm [Finite τ] (A : β → tracelessSubmodule n) :
    M.supNorm A ≤ M.responseNorm A :=
  ciSup_mono (Set.finite_range _).bddAbove fun _ ↦ le_max_left _ _

omit [Finite β] in
theorem responseNorm_nonneg (hξ : ∀ y, 0 ≤ M.topSpacing y) (A : β → tracelessSubmodule n) :
    0 ≤ M.responseNorm A :=
  Real.iSup_nonneg fun y ↦ (M.topNorm_nonneg (hξ y) A).trans (le_max_left _ _)

theorem responseNorm_add_le [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A B : β → tracelessSubmodule n) :
    M.responseNorm (A + B) ≤ M.responseNorm A + M.responseNorm B := by
  have hle : ∀ (C : β → tracelessSubmodule n) (y : τ),
      max (M.topNorm y C) (M.seminorm y C) ≤ M.responseNorm C :=
    fun C y ↦ le_ciSup (f := fun y ↦ max (M.topNorm y C) (M.seminorm y C))
      (Set.finite_range _).bddAbove y
  refine Real.iSup_le (fun y ↦ max_le ?_ ?_)
    (add_nonneg (M.responseNorm_nonneg hξ A) (M.responseNorm_nonneg hξ B))
  · exact (M.topNorm_add_le (hξ y) A B).trans (add_le_add ((le_max_left _ _).trans (hle A y))
      ((le_max_left _ _).trans (hle B y)))
  · exact (map_add_le_add (M.seminorm y) A B).trans (add_le_add
      ((le_max_right _ _).trans (hle A y)) ((le_max_right _ _).trans (hle B y)))

omit [Finite β] in
@[simp]
theorem responseNorm_neg (A : β → tracelessSubmodule n) :
    M.responseNorm (-A) = M.responseNorm A := by
  simp only [responseNorm, topNorm_neg, map_neg_eq_map]

theorem responseNorm_sub_le [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A B : β → tracelessSubmodule n) :
    M.responseNorm (A - B) ≤ M.responseNorm A + M.responseNorm B := by
  rw [sub_eq_add_neg]
  exact (M.responseNorm_add_le hξ A (-B)).trans_eq (by rw [responseNorm_neg])

end ResponseMaps

end SupNorm

section Transpose

variable {n : Type*} [Fintype n] [DecidableEq n] {α β γ : Type*} [Fintype α] [Fintype β]
  [Fintype γ]

/-- **The transpose is characterised by the pairing identity**: a map `S` with
`(f, S g)_{wα} = (T f, g)_{wβ}` for all `f, g` is `Tᵀ` (`wα` nowhere zero; nondegeneracy). -/
theorem eq_pairingTranspose {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) (wβ : β → ℝ)
    (T : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (S : (β → tracelessSubmodule n) →ₗ[ℂ] α → tracelessSubmodule n)
    (h : ∀ f g, weightedPairing wα f (S g) = weightedPairing wβ (T f) g) :
    S = pairingTranspose wα wβ T := by
  refine LinearMap.ext fun g ↦ sub_eq_zero.1 ((nondegenerate_weightedPairing hα).2 _ fun f ↦ ?_)
  rw [map_sub, h, weightedPairing_pairingTranspose hα, sub_self]

/-- **The transpose of a composition** `(T S)ᵀ = Sᵀ Tᵀ`. -/
theorem pairingTranspose_comp {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) {wβ : β → ℝ}
    (hβ : ∀ b, wβ b ≠ 0) (wγ : γ → ℝ)
    (T : (β → tracelessSubmodule n) →ₗ[ℂ] γ → tracelessSubmodule n)
    (S : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    pairingTranspose wα wγ (T ∘ₗ S) = pairingTranspose wα wβ S ∘ₗ pairingTranspose wβ wγ T :=
  (eq_pairingTranspose hα wγ _ _ fun f g ↦ by
    simp only [LinearMap.comp_apply]
    rw [weightedPairing_pairingTranspose hα, weightedPairing_pairingTranspose hβ]).symm

/-- **The transpose of the identity** is the identity. -/
theorem pairingTranspose_one {w : α → ℝ} (hw : ∀ a, w a ≠ 0) :
    pairingTranspose w w (1 : Module.End ℂ (α → tracelessSubmodule n)) = 1 :=
  (eq_pairingTranspose hw w _ _ fun _ _ ↦ rfl).symm

/-- **The transpose is additive.** -/
theorem pairingTranspose_add {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) (wβ : β → ℝ)
    (T₁ T₂ : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    pairingTranspose wα wβ (T₁ + T₂) = pairingTranspose wα wβ T₁ + pairingTranspose wα wβ T₂ :=
  (eq_pairingTranspose hα wβ _ _ fun f g ↦ by
    simp only [LinearMap.add_apply, map_add, weightedPairing_pairingTranspose hα]).symm

/-- **The transpose of a unit is a unit**, `(Tᵀ)⁻¹ = (T⁻¹)ᵀ`. -/
theorem isUnit_pairingTranspose {w : α → ℝ} (hw : ∀ a, w a ≠ 0)
    {T : Module.End ℂ (α → tracelessSubmodule n)} (hT : IsUnit T) :
    IsUnit (pairingTranspose w w T) := by
  obtain ⟨u, rfl⟩ := hT
  refine isUnit_iff_exists.2 ⟨pairingTranspose w w (u⁻¹ : (Module.End ℂ _)ˣ), ?_, ?_⟩
  · rw [Module.End.mul_eq_comp, ← pairingTranspose_comp hw hw, ← Module.End.mul_eq_comp,
      Units.inv_mul, pairingTranspose_one hw]
  · rw [Module.End.mul_eq_comp, ← pairingTranspose_comp hw hw, ← Module.End.mul_eq_comp,
      Units.mul_inv, pairingTranspose_one hw]

end Transpose

section Constraint

open scoped Matrix.Norms.L2Operator

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Finite β] [Fintype ρ] [Finite τ]

/-- **The radius `c_W`** of (I-86-46) (YM3 L26305–26308):
`c_W = min {c₄/8, 1/(32 C₂ 𝖾), 1/(32 C₃ 𝖾), ρ₁/8}`; the constraint radius is `ε₃ = c_W / 𝖻̂`. -/
noncomputable def responseRadius (c₄ C₂ C₃ ρ₁ e : ℝ) : ℝ :=
  min (c₄ / 8) (min (1 / (32 * C₂ * e)) (min (1 / (32 * C₃ * e)) (ρ₁ / 8)))

theorem responseRadius_pos {c₄ C₂ C₃ ρ₁ e : ℝ} (hc₄ : 0 < c₄) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hρ₁ : 0 < ρ₁) (he : 0 < e) : 0 < responseRadius c₄ C₂ C₃ ρ₁ e :=
  lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

namespace ResponseMaps

variable (M : ResponseMaps n β ρ τ)

omit [Finite β] [Finite τ] in
/-- **On its domain `𝖣(A')` solves the constraint equation** in the ball. -/
theorem isConstraintCorrection_constraintCorrection
    {H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n} {r : ℝ}
    {A' : β → tracelessSubmodule n} (h : M.constraintCorrectionDefined H r A') :
    M.IsConstraintCorrection H r A' (M.constraintCorrection H r A') := by
  rw [constraintCorrection, dite_eq_left h]
  exact h.exists.choose_spec

omit [Finite β] [Finite τ] in
/-- **On its domain `𝖣(A')` is the only solution in the ball.** -/
theorem eq_constraintCorrection
    {H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n} {r : ℝ}
    {A' : β → tracelessSubmodule n} (h : M.constraintCorrectionDefined H r A')
    {X : ρ → tracelessSubmodule n} (hX : M.IsConstraintCorrection H r A' X) :
    X = M.constraintCorrection H r A' :=
  h.unique hX (M.isConstraintCorrection_constraintCorrection h)

omit [Finite β] [Finite τ] in
/-- **Witness of the hypotheses** of the constraint theorems below: for `𝖢 = 0` and `𝖧 = 0` the
`w = 1` forms of (ii) and (I-86-50) hold for every `C₂, 𝖻̂ ≥ 0` and `c₄`, and `𝖢` is
holomorphic. -/
theorem constraintHypotheses_of_meanRemainder_eq_zero (hC : M.meanRemainder = 0)
    (hξ₀ : ∀ y, 0 ≤ M.topSpacing y) {C₂ c₄ b : ℝ} (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b) :
    (∀ A, M.supNorm A < c₄ → ‖M.meanRemainder A‖ ≤ C₂ * M.supNorm A ^ 2) ∧
      (∀ r ≤ c₄ / 4, ∀ A₁ A₂, M.supNorm A₁ ≤ r → M.supNorm A₂ ≤ r →
        ‖M.meanRemainder A₁ - M.meanRemainder A₂‖ ≤ 4 * C₂ * r * M.supNorm (A₁ - A₂)) ∧
      (∀ X, M.responseNorm ((0 : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) X) ≤
        b * ‖X‖) ∧
      DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄} := by
  refine ⟨fun A _ ↦ ?_, fun r _ A₁ A₂ h₁ _ ↦ ?_, fun X ↦ ?_, ?_⟩
  · rw [hC, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC₂ (sq_nonneg _)
  · have hr : 0 ≤ r := (M.supNorm_nonneg hξ₀ A₁).trans h₁
    rw [hC, Pi.zero_apply, Pi.zero_apply, sub_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₂) hr) (M.supNorm_nonneg hξ₀ _)
  · rw [LinearMap.zero_apply, responseNorm_zero]
    exact mul_nonneg hb (norm_nonneg X)
  · rw [hC]
    exact differentiableOn_const 0

/- The hypotheses: the spacings are nonnegative; (ii) of YM3 L26250–26268 and (I-86-50) of
L26291–26303 at the weight `w = 1`, with `sup|X| = ‖X‖` on the rows. -/
variable (hξ : ∀ y, 0 ≤ M.topSpacing y)
  {H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n} {b C₂ c₄ : ℝ} (hb : 1 ≤ b)
  (hC₂ : 0 ≤ C₂) (hc₄ : 0 < c₄)
  (hCbd : ∀ A, M.supNorm A < c₄ → ‖M.meanRemainder A‖ ≤ C₂ * M.supNorm A ^ 2)
  (hClip : ∀ r ≤ c₄ / 4, ∀ A₁ A₂, M.supNorm A₁ ≤ r → M.supNorm A₂ ≤ r →
    ‖M.meanRemainder A₁ - M.meanRemainder A₂‖ ≤ 4 * C₂ * r * M.supNorm (A₁ - A₂))
  (hH : ∀ X, M.responseNorm (H X) ≤ b * ‖X‖)

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **The constraint map on the ball** (proof of YM3 Proposition I-86-52, L26425–26434): for
`sup|A'| ≤ ε`, `8ε ≤ c₄` and `32 C₂ 𝖻̂ ε ≤ 1`, on the ball `‖X‖ ≤ ε / 𝖻̂` one has
`sup|A' - 𝖧X| ≤ 2ε ≤ c₄/4`, `‖𝖢(A' - 𝖧X)‖ ≤ 4 C₂ ε² ≤ ε / 𝖻̂`, and `X ↦ 𝖢(A' - 𝖧X)` has
Lipschitz constant `8 C₂ 𝖻̂ ε ≤ 1/4`. -/
theorem constraintMap_bounds {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) {A' : β → tracelessSubmodule n} (hA' : M.supNorm A' ≤ ε) :
    (∀ X, ‖X‖ ≤ ε / b → M.supNorm (A' - H X) ≤ 2 * ε) ∧
      (∀ X, ‖X‖ ≤ ε / b → ‖M.meanRemainder (A' - H X)‖ ≤ 4 * C₂ * ε ^ 2) ∧
      4 * C₂ * ε ^ 2 ≤ ε / b ∧
      ∀ X₁ X₂, ‖X₁‖ ≤ ε / b → ‖X₂‖ ≤ ε / b →
        ‖M.meanRemainder (A' - H X₁) - M.meanRemainder (A' - H X₂)‖ ≤ 1 / 4 * ‖X₁ - X₂‖ := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hHs : ∀ X, M.supNorm (H X) ≤ b * ‖X‖ := fun X ↦ (M.supNorm_le_responseNorm _).trans (hH X)
  have hball : ∀ X : ρ → tracelessSubmodule n, ‖X‖ ≤ ε / b → b * ‖X‖ ≤ ε := fun X hX ↦ by
    rw [le_div_iff₀ hb0] at hX
    linarith
  have h1 : ∀ X, ‖X‖ ≤ ε / b → M.supNorm (A' - H X) ≤ 2 * ε := fun X hX ↦
    (M.supNorm_sub_le hξ _ _).trans (by linarith [hHs X, hball X hX])
  have hCbε : 0 ≤ C₂ * b * ε := mul_nonneg (mul_nonneg hC₂ hb0.le) hε
  refine ⟨h1, fun X hX ↦ ?_, ?_, fun X₁ X₂ hX₁ hX₂ ↦ ?_⟩
  · have hs := h1 X hX
    have hs0 := M.supNorm_nonneg hξ (A' - H X)
    calc ‖M.meanRemainder (A' - H X)‖ ≤ C₂ * M.supNorm (A' - H X) ^ 2 := hCbd _ (by linarith)
      _ ≤ C₂ * (2 * ε) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) hC₂
      _ = 4 * C₂ * ε ^ 2 := by ring
  · rw [le_div_iff₀ hb0]
    calc 4 * C₂ * ε ^ 2 * b = ε * (4 * (C₂ * b * ε)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε
      _ = ε := mul_one ε
  · have hd : (A' - H X₁) - (A' - H X₂) = H (X₂ - X₁) := by
      rw [sub_sub_sub_cancel_left, map_sub]
    calc ‖M.meanRemainder (A' - H X₁) - M.meanRemainder (A' - H X₂)‖
        ≤ 4 * C₂ * (2 * ε) * M.supNorm ((A' - H X₁) - (A' - H X₂)) :=
          hClip _ (by linarith) _ _ (h1 X₁ hX₁) (h1 X₂ hX₂)
      _ ≤ 4 * C₂ * (2 * ε) * (b * ‖X₁ - X₂‖) := by
          rw [hd, ← norm_neg (X₁ - X₂), neg_sub]
          exact mul_le_mul_of_nonneg_left (hHs _)
            (mul_nonneg (mul_nonneg (by norm_num) hC₂) (by linarith))
      _ = 8 * (C₂ * b * ε) * ‖X₁ - X₂‖ := by ring
      _ ≤ 1 / 4 * ‖X₁ - X₂‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **Existence and uniqueness of the constraint correction** (YM3 Proposition I-86-52, first
sentence, L26319–26322, under the `w = 1` consequences of its hypotheses): for `sup|A'| ≤ ε`,
`8ε ≤ c₄` and `32 C₂ 𝖻̂ ε ≤ 1` the equation `X = 𝖢(A' - 𝖧X)` (I-86-53) has exactly one solution
with `sup|X| ≤ ε / 𝖻̂` (Banach's theorem for the `1/4`-contraction of `constraintMap_bounds`). -/
theorem constraintCorrectionDefined_of_supNorm_le {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) {A' : β → tracelessSubmodule n} (hA' : M.supNorm A' ≤ ε) :
    M.constraintCorrectionDefined H (ε / b) A' := by
  have key := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hA'
  have hr : 0 ≤ ε / b := div_nonneg hε (zero_le_one.trans hb)
  obtain ⟨X, hX, hfix, huniq, -⟩ :=
    exists_unique_fixedPoint_closedBall (S := fun X ↦ M.meanRemainder (A' - H X)) hr
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (fun X hX ↦ mem_closedBall_zero_iff.2
        ((key.2.1 X (mem_closedBall_zero_iff.1 hX)).trans key.2.2.1))
      (fun X hX X' hX' ↦ key.2.2.2 X X' (mem_closedBall_zero_iff.1 hX)
        (mem_closedBall_zero_iff.1 hX'))
  exact ⟨X, ⟨mem_closedBall_zero_iff.1 hX, hfix.symm⟩,
    fun X' hX' ↦ huniq X' (mem_closedBall_zero_iff.2 hX'.1) hX'.2.symm⟩

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **The quadratic bound** `sup|𝖣(A')| ≤ 4 C₂ sup|A'|²` (YM3 Proposition I-86-52, L26323, "the
image estimate at `ε = sup|A'|`", L26435–26436): the fixed point in the ball of radius
`sup|A'| / 𝖻̂` is the one in the largest ball. -/
theorem norm_constraintCorrection_le {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) {A' : β → tracelessSubmodule n} (hA' : M.supNorm A' ≤ ε) :
    ‖M.constraintCorrection H (ε / b) A'‖ ≤ 4 * C₂ * M.supNorm A' ^ 2 := by
  have ha := M.supNorm_nonneg hξ A'
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hεC' : 32 * C₂ * b * M.supNorm A' ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hA' (mul_nonneg (mul_nonneg (by norm_num) hC₂) hb0.le)) hεC
  have hsmall := M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH ha
    (by linarith) hεC' le_rfl
  have hX := M.isConstraintCorrection_constraintCorrection hsmall
  have hX' : M.IsConstraintCorrection H (ε / b) A'
      (M.constraintCorrection H (M.supNorm A' / b) A') :=
    ⟨hX.1.trans (div_le_div_of_nonneg_right hA' hb0.le), hX.2⟩
  rw [← M.eq_constraintCorrection
    (M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hA') hX']
  have key := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH ha (by linarith) hεC' le_rfl
  rw [hX.2]
  exact key.2.1 _ hX.1

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **`𝖣(0) = 0`** (YM3 Proposition I-86-52, L26325). -/
theorem constraintCorrection_zero {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) : M.constraintCorrection H (ε / b) 0 = 0 := by
  have h := M.norm_constraintCorrection_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
    (A' := 0) (by rw [supNorm_zero]; exact hε)
  rw [supNorm_zero] at h
  exact norm_le_zero_iff.1 (h.trans_eq (by ring))

omit [Finite β] in
include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **`𝖣` is holomorphic on the open ball** `sup|A'| < ε` (YM3 Proposition I-86-52, L26323–26324;
"Iteration from zero has increments bounded by `4^{-n} ε₃/𝖻̂`, uniformly in `A'` on the open ball.
The iterates are holomorphic and remain in the domain of `𝖢`, so their limit is holomorphic",
L26436–26440), for `𝖢` holomorphic on `sup|A| < c₄`: `exists_analyticOnNhd_fixedPoint` (the
Picard iterates), `𝖢` being analytic by Osgood's lemma
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`). -/
theorem analyticOnNhd_constraintCorrection [Fintype β]
    (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄}) {ε : ℝ} (hε : 0 ≤ ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) :
    AnalyticOnNhd ℂ (M.constraintCorrection H (ε / b)) {A' | M.supNorm A' < ε} := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hP := M.isOpen_supNorm_lt hξ ε
  have hCa := hCd.analyticOnNhd_of_finiteDimensional (M.isOpen_supNorm_lt hξ c₄)
  have hr : 0 ≤ ε / b := div_nonneg hε hb0.le
  have hT : AnalyticOnNhd ℂ
      (fun p : (ρ → tracelessSubmodule n) × (β → tracelessSubmodule n) ↦
        M.meanRemainder (p.2 - H p.1))
      (closedBall (0 : ρ → tracelessSubmodule n) (ε / b) ×ˢ {A' | M.supNorm A' < ε}) := by
    intro p hp
    have hp1 : b * ‖p.1‖ ≤ ε := by
      have h := mem_closedBall_zero_iff.1 hp.1
      rw [le_div_iff₀ hb0] at h
      linarith
    have hp2 : M.supNorm p.2 < ε := hp.2
    have hmem : p.2 - H p.1 ∈ {A | M.supNorm A < c₄} := by
      have h1 : M.supNorm (p.2 - H p.1) ≤ M.supNorm p.2 + b * ‖p.1‖ :=
        (M.supNorm_sub_le hξ _ _).trans
          (add_le_add_right ((M.supNorm_le_responseNorm _).trans (hH _)) _)
      change M.supNorm (p.2 - H p.1) < c₄
      linarith
    have hin : AnalyticAt ℂ
        (fun q : (ρ → tracelessSubmodule n) × (β → tracelessSubmodule n) ↦ q.2 - H q.1) p := by
      have h := ((LinearMap.toContinuousLinearMap H).analyticAt p.1).comp
        (analyticAt_fst (p := p))
      rw [LinearMap.coe_toContinuousLinearMap'] at h
      exact analyticAt_snd.sub h
    have hg : AnalyticAt ℂ M.meanRemainder (p.2 - H p.1) := hCa _ hmem
    exact hg.comp_of_eq hin rfl
  obtain ⟨ξs, hfix, hana, -⟩ := exists_analyticOnNhd_fixedPoint hP hr
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hT
    (fun A' hA' X hX ↦ by
      have key := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC (le_of_lt hA')
      exact mem_closedBall_zero_iff.2
        ((key.2.1 X (mem_closedBall_zero_iff.1 hX)).trans key.2.2.1))
    (fun A' hA' X hX X' hX' ↦
      (M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC (le_of_lt hA')).2.2.2 X X'
        (mem_closedBall_zero_iff.1 hX) (mem_closedBall_zero_iff.1 hX'))
  refine hana.congr hP fun A' hA' ↦ M.eq_constraintCorrection
    (M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
      (le_of_lt hA')) ⟨mem_closedBall_zero_iff.1 (hfix A' hA').1, (hfix A' hA').2.1.symm⟩

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **`𝖣'(0) = 0`: the constraint correction has no linear term** (YM3 Proposition I-86-52,
L26325–26326): near `0`, `‖𝖣(A')‖ ≤ 4 C₂ sup|A'|² ≤ 4 C₂ (sup_y ξ_y)² ‖A'‖²`. -/
theorem hasFDerivAt_constraintCorrection_zero {ε : ℝ} (hε : 0 < ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) :
    HasFDerivAt (M.constraintCorrection H (ε / b))
      (0 : (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n) 0 := by
  have := Fintype.ofFinite β
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h0 := M.constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hε.le hεc hεC
  simp only [zero_add, h0, sub_zero, _root_.zero_apply]
  have hev : ∀ᶠ A' in 𝓝 (0 : β → tracelessSubmodule n), M.supNorm A' ≤ ε := by
    filter_upwards [(M.isOpen_supNorm_lt hξ ε).mem_nhds (show M.supNorm 0 < ε by simpa using hε)]
      with A' hA'
    exact le_of_lt hA'
  have hO : M.constraintCorrection H (ε / b) =O[𝓝 0] fun A' ↦ ‖A'‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (4 * C₂ * (⨆ y, M.topSpacing y) ^ 2) ?_
    filter_upwards [hev] with A' hA'
    rw [norm_pow, norm_norm]
    calc ‖M.constraintCorrection H (ε / b) A'‖ ≤ 4 * C₂ * M.supNorm A' ^ 2 :=
          M.norm_constraintCorrection_le hξ hb hC₂ hc₄ hCbd hClip hH hε.le hεc hεC hA'
      _ ≤ 4 * C₂ * ((⨆ y, M.topSpacing y) * ‖A'‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M.supNorm_nonneg hξ A')
            (M.supNorm_le_mul_norm hξ A') 2) (mul_nonneg (by norm_num) hC₂)
      _ = 4 * C₂ * (⨆ y, M.topSpacing y) ^ 2 * ‖A'‖ ^ 2 := by ring
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **The first difference of `𝖣`** at `w = 1` (YM3 eq:response-first-differences, first bound,
L26333–26334, with `16 C₂ ε` for the printed `16 C₂ 𝖾 ε`, `𝖾 ≥ 1`; proof L26442–26449): for
`sup|A_i'| ≤ ε' ≤ ε`, `sup|𝖣(A₁') - 𝖣(A₂')| ≤ 16 C₂ ε' sup|A₁' - A₂'|`. -/
theorem norm_constraintCorrection_sub_le {ε ε' : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) (hε' : ε' ≤ ε) {A₁ A₂ : β → tracelessSubmodule n}
    (h₁ : M.supNorm A₁ ≤ ε') (h₂ : M.supNorm A₂ ≤ ε') :
    ‖M.constraintCorrection H (ε / b) A₁ - M.constraintCorrection H (ε / b) A₂‖ ≤
      16 * C₂ * ε' * M.supNorm (A₁ - A₂) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hε'0 : 0 ≤ ε' := (M.supNorm_nonneg hξ A₁).trans h₁
  have hεC' : 32 * C₂ * b * ε' ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hε' (mul_nonneg (mul_nonneg (by norm_num) hC₂) hb0.le)) hεC
  have hεc' : 8 * ε' ≤ c₄ := by linarith
  have hD : ∀ A, M.supNorm A ≤ ε' →
      M.IsConstraintCorrection H (ε / b) A (M.constraintCorrection H (ε / b) A) := fun A hA ↦
    M.isConstraintCorrection_constraintCorrection
      (M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
        (hA.trans hε'))
  have hsmall : ∀ A, M.supNorm A ≤ ε' → ‖M.constraintCorrection H (ε / b) A‖ ≤ ε' / b :=
    fun A hA ↦ by
      have key := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε'0 hεc' hεC' hA
      refine (M.norm_constraintCorrection_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
        (hA.trans hε')).trans (le_trans ?_ key.2.2.1)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M.supNorm_nonneg hξ A) hA 2)
        (mul_nonneg (by norm_num) hC₂)
  set X₁ := M.constraintCorrection H (ε / b) A₁
  set X₂ := M.constraintCorrection H (ε / b) A₂
  have k₁ := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε'0 hεc' hεC' h₁
  have k₂ := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε'0 hεc' hεC' h₂
  have hd : (A₁ - H X₁) - (A₂ - H X₂) = (A₁ - A₂) - H (X₁ - X₂) := by
    rw [map_sub]; abel
  have hlip : ‖X₁ - X₂‖ ≤ 4 * C₂ * (2 * ε') * M.supNorm ((A₁ - H X₁) - (A₂ - H X₂)) := by
    have e₁ : X₁ = M.meanRemainder (A₁ - H X₁) := (hD A₁ h₁).2
    have e₂ : X₂ = M.meanRemainder (A₂ - H X₂) := (hD A₂ h₂).2
    calc ‖X₁ - X₂‖ = ‖M.meanRemainder (A₁ - H X₁) - M.meanRemainder (A₂ - H X₂)‖ := by
          rw [← e₁, ← e₂]
      _ ≤ _ := hClip _ (by linarith) _ _ (k₁.1 X₁ (hsmall A₁ h₁)) (k₂.1 X₂ (hsmall A₂ h₂))
  have hT : M.supNorm ((A₁ - H X₁) - (A₂ - H X₂)) ≤ M.supNorm (A₁ - A₂) + b * ‖X₁ - X₂‖ := by
    rw [hd]
    exact (M.supNorm_sub_le hξ _ _).trans
      (add_le_add_right ((M.supNorm_le_responseNorm _).trans (hH _)) _)
  have hx : ‖X₁ - X₂‖ ≤ 8 * C₂ * ε' * M.supNorm (A₁ - A₂) + 8 * (C₂ * b * ε') * ‖X₁ - X₂‖ :=
    hlip.trans ((mul_le_mul_of_nonneg_left hT
      (mul_nonneg (mul_nonneg (by norm_num) hC₂) (by linarith))).trans_eq (by ring))
  have hq : 8 * (C₂ * b * ε') * ‖X₁ - X₂‖ ≤ 1 / 4 * ‖X₁ - X₂‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hp : 0 ≤ C₂ * ε' * M.supNorm (A₁ - A₂) :=
    mul_nonneg (mul_nonneg hC₂ hε'0) (M.supNorm_nonneg hξ _)
  linarith

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- The correction `𝖧(𝖣(A₁') - 𝖣(A₂'))` of the response map is at most half the difference
(YM3 L26450–26455, at `w = 1`): `‖𝖧(X₁ - X₂)‖ ≤ 16 C₂ 𝖻̂ ε' sup|A₁' - A₂'| ≤ sup|A₁' - A₂'| / 2`. -/
theorem responseNorm_lift_constraintCorrection_sub_le {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) (hε' : ε' ≤ ε)
    {A₁ A₂ : β → tracelessSubmodule n} (h₁ : M.supNorm A₁ ≤ ε') (h₂ : M.supNorm A₂ ≤ ε') :
    M.responseNorm (H (M.constraintCorrection H (ε / b) A₁ -
      M.constraintCorrection H (ε / b) A₂)) ≤ 1 / 2 * M.supNorm (A₁ - A₂) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hε'0 : 0 ≤ ε' := (M.supNorm_nonneg hξ A₁).trans h₁
  have hεC' : 32 * C₂ * b * ε' ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hε' (mul_nonneg (mul_nonneg (by norm_num) hC₂) hb0.le)) hεC
  have h := M.norm_constraintCorrection_sub_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hε' h₁ h₂
  have hδ := M.supNorm_nonneg hξ (A₁ - A₂)
  refine (hH _).trans ?_
  calc b * ‖M.constraintCorrection H (ε / b) A₁ - M.constraintCorrection H (ε / b) A₂‖
      ≤ b * (16 * C₂ * ε' * M.supNorm (A₁ - A₂)) := mul_le_mul_of_nonneg_left h hb0.le
    _ = 16 * (C₂ * b * ε') * M.supNorm (A₁ - A₂) := by ring
    _ ≤ 1 / 2 * M.supNorm (A₁ - A₂) := mul_le_mul_of_nonneg_right (by linarith) hδ

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **The first differences of the response map** `𝓛(A') = A' - 𝖧𝖣(A')` at `w = 1` (YM3
eq:response-first-differences, second and third lines, L26335–26338; "The remaining bounds follow
by subtracting this correction from `A₁' - A₂'`", L26456–26457): for `sup|A_i'| ≤ ε' ≤ ε`,
`½ sup|A₁' - A₂'| ≤ sup|𝓛(A₁') - 𝓛(A₂')| ≤ 2 sup|A₁' - A₂'|` and
`‖𝓛(A₁') - 𝓛(A₂')‖ ≤ 2 ‖A₁' - A₂'‖`. -/
theorem responseMap_sub_bounds {ε ε' : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) (hε' : ε' ≤ ε) {A₁ A₂ : β → tracelessSubmodule n}
    (h₁ : M.supNorm A₁ ≤ ε') (h₂ : M.supNorm A₂ ≤ ε') :
    1 / 2 * M.supNorm (A₁ - A₂) ≤
        M.supNorm (M.responseMap H (ε / b) A₁ - M.responseMap H (ε / b) A₂) ∧
      M.supNorm (M.responseMap H (ε / b) A₁ - M.responseMap H (ε / b) A₂) ≤
        2 * M.supNorm (A₁ - A₂) ∧
      M.responseNorm (M.responseMap H (ε / b) A₁ - M.responseMap H (ε / b) A₂) ≤
        2 * M.responseNorm (A₁ - A₂) := by
  have hL := M.responseNorm_lift_constraintCorrection_sub_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc
    hεC hε' h₁ h₂
  have hd : M.responseMap H (ε / b) A₁ - M.responseMap H (ε / b) A₂ =
      (A₁ - A₂) -
        H (M.constraintCorrection H (ε / b) A₁ - M.constraintCorrection H (ε / b) A₂) := by
    simp only [responseMap, map_sub]
    abel
  have hLs := (M.supNorm_le_responseNorm _).trans hL
  have hδ := M.supNorm_nonneg hξ (A₁ - A₂)
  have hR := M.supNorm_le_responseNorm (A₁ - A₂)
  rw [hd]
  refine ⟨?_, ?_, ?_⟩
  · have h := M.supNorm_le_supNorm_add_supNorm_sub hξ (A₁ - A₂)
      ((A₁ - A₂) - H (M.constraintCorrection H (ε / b) A₁ - M.constraintCorrection H (ε / b) A₂))
    rw [sub_sub_cancel] at h
    linarith
  · linarith [M.supNorm_sub_le hξ (A₁ - A₂)
      (H (M.constraintCorrection H (ε / b) A₁ - M.constraintCorrection H (ε / b) A₂))]
  · linarith [M.responseNorm_sub_le hξ (A₁ - A₂)
      (H (M.constraintCorrection H (ε / b) A₁ - M.constraintCorrection H (ε / b) A₂))]

omit [Finite β] in
include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **Proposition I-86-52 at the printed radius, `w = 1`** (YM3 L26318–26338 with (I-86-46),
under the `w = 1` consequences of (ii) and (I-86-50), `C₂, C₃ ≥ 1`, `ρ₁ > 0`, `𝖾 ≥ 1`): at
`ε₃ = c_W / 𝖻̂`, for `sup|A'| ≤ ε₃` the equation (I-86-53) has exactly one solution `𝖣(A')` with
`sup|X| ≤ ε₃ / 𝖻̂`, and `sup|𝖣(A')| ≤ 4 C₂ sup|A'|²`; `𝖣` is holomorphic on `sup|A'| < ε₃`,
`𝖣(0) = 0`, `𝖣'(0) = 0`; for `sup|A_i'| ≤ ε ≤ ε₃` the first differences hold (the first with
`16 C₂ ε` for the printed `16 C₂ 𝖾 ε`). (I-86-59) is `pairingTranspose_constraintDeriv`; the
weighted bounds (`w ≠ 1`) are not here. -/
theorem constraintCorrection_source [Fintype β] {C₃ ρ₁ e : ℝ} (hC₂1 : 1 ≤ C₂) (hC₃ : 1 ≤ C₃)
    (hρ₁ : 0 < ρ₁) (he : 1 ≤ e) (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄})
    {ε₃ : ℝ} (hε₃ : ε₃ = responseRadius c₄ C₂ C₃ ρ₁ e / b) :
    (∀ A', M.supNorm A' ≤ ε₃ → M.constraintCorrectionDefined H (ε₃ / b) A' ∧
      ‖M.constraintCorrection H (ε₃ / b) A'‖ ≤ 4 * C₂ * M.supNorm A' ^ 2) ∧
    AnalyticOnNhd ℂ (M.constraintCorrection H (ε₃ / b)) {A' | M.supNorm A' < ε₃} ∧
    M.constraintCorrection H (ε₃ / b) 0 = 0 ∧
    HasFDerivAt (M.constraintCorrection H (ε₃ / b))
      (0 : (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n) 0 ∧
    ∀ ε ≤ ε₃, ∀ A₁ A₂, M.supNorm A₁ ≤ ε → M.supNorm A₂ ≤ ε →
      ‖M.constraintCorrection H (ε₃ / b) A₁ - M.constraintCorrection H (ε₃ / b) A₂‖ ≤
          16 * C₂ * ε * M.supNorm (A₁ - A₂) ∧
        1 / 2 * M.supNorm (A₁ - A₂) ≤
          M.supNorm (M.responseMap H (ε₃ / b) A₁ - M.responseMap H (ε₃ / b) A₂) ∧
        M.supNorm (M.responseMap H (ε₃ / b) A₁ - M.responseMap H (ε₃ / b) A₂) ≤
          2 * M.supNorm (A₁ - A₂) ∧
        M.responseNorm (M.responseMap H (ε₃ / b) A₁ - M.responseMap H (ε₃ / b) A₂) ≤
          2 * M.responseNorm (A₁ - A₂) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂1
  have he0 : 0 < e := zero_lt_one.trans_le he
  have hcW := responseRadius_pos hc₄ hC₂0 (zero_lt_one.trans_le hC₃) hρ₁ he0
  have hε₃0 : 0 < ε₃ := by rw [hε₃]; exact div_pos hcW hb0
  have hεc : 8 * ε₃ ≤ c₄ := by
    have h1 : ε₃ ≤ responseRadius c₄ C₂ C₃ ρ₁ e := by rw [hε₃]; exact div_le_self hcW.le hb
    have h2 : responseRadius c₄ C₂ C₃ ρ₁ e ≤ c₄ / 8 := min_le_left _ _
    linarith
  have hεC : 32 * C₂ * b * ε₃ ≤ 1 := by
    have h2 : responseRadius c₄ C₂ C₃ ρ₁ e ≤ 1 / (32 * C₂ * e) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hb1 := hb0.ne'
    have hC₂1 := hC₂0.ne'
    have he1 := he0.ne'
    calc 32 * C₂ * b * ε₃ = 32 * C₂ * responseRadius c₄ C₂ C₃ ρ₁ e := by
          rw [hε₃]; field_simp
      _ ≤ 32 * C₂ * (1 / (32 * C₂ * e)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 1 / e := by
          rw [mul_one_div, div_eq_div_iff (by positivity) he1]
          ring
      _ ≤ 1 := (div_le_one he0).2 he
  refine ⟨fun A' hA' ↦ ⟨M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH
      hε₃0.le hεc hεC hA', M.norm_constraintCorrection_le hξ hb hC₂ hc₄ hCbd hClip hH hε₃0.le
      hεc hεC hA'⟩,
    M.analyticOnNhd_constraintCorrection hξ hb hC₂ hc₄ hCbd hClip hH hCd hε₃0.le hεc hεC,
    M.constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hε₃0.le hεc hεC,
    M.hasFDerivAt_constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hε₃0 hεc hεC,
    fun ε hε A₁ A₂ h₁ h₂ ↦ ⟨M.norm_constraintCorrection_sub_le hξ hb hC₂ hc₄ hCbd hClip hH
      hε₃0.le hεc hεC hε h₁ h₂, M.responseMap_sub_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε₃0.le hεc
      hεC hε h₁ h₂⟩⟩

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **The differentiated constraint equation** (YM3 L26473–26474: "Differentiate
`𝖣(A') = 𝖢(A' - 𝖧𝖣(A'))`"): on the open ball `sup|A'| < ε`, with `T = 𝓛(A')`,
`𝔇(A') = 𝖢'_T (I - 𝖧 𝔇(A'))`. -/
theorem constraintDeriv_eq (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄})
    {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1)
    {A' : β → tracelessSubmodule n} (hA' : M.supNorm A' < ε) :
    M.constraintDeriv H (ε / b) A' =
      (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).comp
        (ContinuousLinearMap.id ℂ _ -
          (LinearMap.toContinuousLinearMap H).comp (M.constraintDeriv H (ε / b) A')) := by
  have := Fintype.ofFinite β
  have hP := M.isOpen_supNorm_lt hξ ε
  have hana := M.analyticOnNhd_constraintCorrection hξ hb hC₂ hc₄ hCbd hClip hH hCd hε hεc hεC
  have hDd : HasFDerivAt (M.constraintCorrection H (ε / b)) (M.constraintDeriv H (ε / b) A') A' :=
    (hana A' hA').differentiableAt.hasFDerivAt
  have hdef := M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc
    hεC hA'.le
  have hT : M.responseMap H (ε / b) A' ∈ {A | M.supNorm A < c₄} := by
    have key := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hA'.le
    have h := key.1 _ (M.isConstraintCorrection_constraintCorrection hdef).1
    change M.supNorm (A' - H (M.constraintCorrection H (ε / b) A')) < c₄
    linarith
  have hCT : HasFDerivAt M.meanRemainder (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A'))
      (M.responseMap H (ε / b) A') :=
    (hCd.differentiableAt ((M.isOpen_supNorm_lt hξ c₄).mem_nhds hT)).hasFDerivAt
  have hin : HasFDerivAt (fun A ↦ A - H (M.constraintCorrection H (ε / b) A))
      (ContinuousLinearMap.id ℂ _ -
        (LinearMap.toContinuousLinearMap H).comp (M.constraintDeriv H (ε / b) A')) A' := by
    have h := (LinearMap.toContinuousLinearMap H).hasFDerivAt.comp A' hDd
    rw [LinearMap.coe_toContinuousLinearMap'] at h
    exact (hasFDerivAt_id A').sub h
  have hev : M.constraintCorrection H (ε / b) =ᶠ[𝓝 A']
      (M.meanRemainder ∘ fun A ↦ A - H (M.constraintCorrection H (ε / b) A)) :=
    Filter.mem_of_superset (hP.mem_nhds hA') fun A hA ↦
      (M.isConstraintCorrection_constraintCorrection
        (M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC
          (le_of_lt hA))).2
  exact hDd.unique ((hCT.comp A' hin).congr_of_eventuallyEq hev)

include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **`‖𝖢'_T 𝖧 X‖ ≤ ‖X‖ / 4`** on the open ball (YM3 L26429–26431: the Lipschitz constant
`1/4` of `X ↦ 𝖢(A' - 𝖧X)`, read at its interior point `𝖣(A')`, `T = 𝓛(A')`). -/
theorem norm_fderiv_meanRemainder_lift_le
    (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄}) {ε : ℝ} (hε : 0 ≤ ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) {A' : β → tracelessSubmodule n}
    (hA' : M.supNorm A' < ε) (X : ρ → tracelessSubmodule n) :
    ‖fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A') (H X)‖ ≤ 1 / 4 * ‖X‖ := by
  have := Fintype.ofFinite β
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hs := M.supNorm_nonneg hξ A'
  have hdef := M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc
    hεC hA'.le
  have key := M.constraintMap_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hA'.le
  set X₀ := M.constraintCorrection H (ε / b) A'
  have hX₀ : ‖X₀‖ < ε / b := by
    refine (M.norm_constraintCorrection_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hA'.le).trans_lt
      ((lt_div_iff₀ hb0).2 ?_)
    have h1 : 4 * (C₂ * b * M.supNorm A') ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hA'.le (mul_nonneg hC₂ hb0.le)
      linarith
    calc 4 * C₂ * M.supNorm A' ^ 2 * b = M.supNorm A' * (4 * (C₂ * b * M.supNorm A')) := by ring
      _ ≤ M.supNorm A' * (1 / 8) := mul_le_mul_of_nonneg_left h1 hs
      _ < ε := by linarith
  have hT : M.responseMap H (ε / b) A' ∈ {A | M.supNorm A < c₄} := by
    have h := key.1 _ (M.isConstraintCorrection_constraintCorrection hdef).1
    change M.supNorm (A' - H X₀) < c₄
    linarith
  have hCT : HasFDerivAt M.meanRemainder (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A'))
      (A' - H X₀) :=
    (hCd.differentiableAt ((M.isOpen_supNorm_lt hξ c₄).mem_nhds hT)).hasFDerivAt
  have hin : HasFDerivAt (fun Y : ρ → tracelessSubmodule n ↦ A' - H Y)
      (0 - LinearMap.toContinuousLinearMap H) X₀ := by
    have h := (LinearMap.toContinuousLinearMap H).hasFDerivAt (x := X₀)
    rw [LinearMap.coe_toContinuousLinearMap'] at h
    exact (hasFDerivAt_const A' X₀).sub h
  have hφ := hCT.comp X₀ hin
  have hnorm : ‖fderiv ℂ (M.meanRemainder ∘ fun Y ↦ A' - H Y) X₀‖ ≤ 1 / 4 := by
    refine norm_fderiv_le_of_lip' ℂ (by norm_num) ?_
    filter_upwards [Metric.ball_mem_nhds X₀ (sub_pos.2 hX₀)] with Y hY
    have hY' : ‖Y‖ ≤ ε / b := by
      have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hY)
      linarith
    exact key.2.2.2 Y X₀ hY' hX₀.le
  rw [hφ.fderiv] at hnorm
  have h := (ContinuousLinearMap.le_opNorm _ X).trans (mul_le_mul_of_nonneg_right hnorm
    (norm_nonneg X))
  simpa [LinearMap.coe_toContinuousLinearMap'] using h

omit [Finite β] in
include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- **(I-86-59)** (YM3 Proposition I-86-52, L26342–26349; proof L26458–26475): on the open ball
`sup|A'| < ε`, with `T = 𝓛(A')` and `M_T = 𝖢'_Tᵀ`, `I + 𝖧ᵀ M_T` is invertible and
`𝔇(A')ᵀ = M_T (I + 𝖧ᵀ M_T)⁻¹`, transposes for the pairings (I-86-6) (nowhere-zero weights).
Invertibility: `‖𝖢'_T 𝖧 X‖ ≤ ‖X‖ / 4` makes `I + 𝖢'_T 𝖧` injective, and its transpose is
`I + 𝖧ᵀ M_T`; differentiating the constraint equation gives `(I + 𝖢'_T 𝖧) 𝔇 = 𝖢'_T`, whose
transpose is `𝔇ᵀ (I + 𝖧ᵀ M_T) = M_T`. -/
theorem pairingTranspose_constraintDeriv [Fintype β] (hβw : ∀ x, M.bondWeight x ≠ 0)
    (hρw : ∀ c, M.rowWeight c ≠ 0)
    (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄}) {ε : ℝ} (hε : 0 ≤ ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) {A' : β → tracelessSubmodule n}
    (hA' : M.supNorm A' < ε) :
    IsUnit (1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ pairingTranspose M.bondWeight
        M.rowWeight (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap) ∧
      pairingTranspose M.bondWeight M.rowWeight (M.constraintDeriv H (ε / b) A').toLinearMap =
        pairingTranspose M.bondWeight M.rowWeight
            (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap ∘ₗ
          Ring.inverse (1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ pairingTranspose
            M.bondWeight M.rowWeight
              (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap) := by
  have hdiff := M.constraintDeriv_eq hξ hb hC₂ hc₄ hCbd hClip hH hCd hε hεc hεC hA'
  have hb' := M.norm_fderiv_meanRemainder_lift_le hξ hb hC₂ hc₄ hCbd hClip hH hCd hε hεc hεC hA'
  set C' := fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A') with hC'
  set 𝔇 := M.constraintDeriv H (ε / b) A' with h𝔇
  have hlin : (1 + C'.toLinearMap ∘ₗ H) ∘ₗ 𝔇.toLinearMap = C'.toLinearMap := by
    refine LinearMap.ext fun A ↦ ?_
    have h1 : 𝔇 A = C' A - C' (H (𝔇 A)) := by
      conv_lhs => rw [hdiff]
      simp [LinearMap.coe_toContinuousLinearMap']
    rw [eq_sub_iff_add_eq] at h1
    simpa using h1
  have hinj : IsUnit (1 + C'.toLinearMap ∘ₗ H) := by
    refine (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun X hX ↦ ?_)
    have hX' : X = -C' (H X) := by
      rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe] at hX
      exact eq_neg_of_add_eq_zero_left hX
    have : ‖X‖ ≤ 1 / 4 * ‖X‖ := by
      calc ‖X‖ = ‖C' (H X)‖ := (congrArg norm hX').trans (norm_neg _)
        _ ≤ 1 / 4 * ‖X‖ := hb' X
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg X])
  have hPT : pairingTranspose M.rowWeight M.rowWeight (1 + C'.toLinearMap ∘ₗ H) =
      1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ
        pairingTranspose M.bondWeight M.rowWeight C'.toLinearMap := by
    rw [pairingTranspose_add hρw, pairingTranspose_one hρw, pairingTranspose_comp hρw hβw]
  have hP : IsUnit (1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ
      pairingTranspose M.bondWeight M.rowWeight C'.toLinearMap) :=
    by rw [← hPT]; exact isUnit_pairingTranspose hρw hinj
  have hT : pairingTranspose M.bondWeight M.rowWeight 𝔇.toLinearMap ∘ₗ
      (1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ
        pairingTranspose M.bondWeight M.rowWeight C'.toLinearMap) =
      pairingTranspose M.bondWeight M.rowWeight C'.toLinearMap := by
    rw [← hPT, ← pairingTranspose_comp hβw hρw, hlin]
  refine ⟨hP, ?_⟩
  calc pairingTranspose M.bondWeight M.rowWeight 𝔇.toLinearMap
      = pairingTranspose M.bondWeight M.rowWeight 𝔇.toLinearMap ∘ₗ
          ((1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ
            pairingTranspose M.bondWeight M.rowWeight C'.toLinearMap) *
          Ring.inverse (1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ
            pairingTranspose M.bondWeight M.rowWeight C'.toLinearMap)) := by
        rw [Ring.mul_inverse_cancel _ hP, Module.End.one_eq_id, LinearMap.comp_id]
    _ = _ := by rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hT]

end ResponseMaps

end Constraint

end LatticeGauge.LargeField
