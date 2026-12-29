/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import GibbsMeasure.Mathlib.Data.ENNReal.TsumPi
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Space
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PeriodicPi
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The photon crossing weight at a reflection plane

At a reflection plane of a torus, the plaquettes and cubes cut by the plane carry the Villain
weight of the integer fluxes `z` on the cut plaquettes `S`, with closedness `d z = 0` imposed at the
cut cubes `C`:
`crossingWeight r D t κ = ∑_{z : S → ℤ} [κ + D z = 0] ∏_σ exp (-(t σ + r z σ)² / 2)`,
`D` the incidence of the cut cubes on the cut plaquettes, `t` the real part of the field strength
on the cut plaquettes and `κ` the integer flux of the faces of the cut cubes off the cut
plaquettes. At a link plane the links `L` cut by the plane enter through `t + D₁ a`,
`a ∈ (-r/2, r/2]^L` their potentials and `D₁` the incidence of the cut plaquettes on them, and a
fermion crossing with charges `c : L → ℤ` on the cut links multiplies by `exp (2πi ⟨c, a⟩ / r)`:
`chargedCrossing r D₁ D₂ c t κ =`
`∫_{(-r/2, r/2]^L} exp (2πi ⟨c, a⟩ / r) crossingWeight r D₂ (t + D₁ a) κ da`.

## Main results

* `crossingWeight_sub`: **the crossing weight is a Gram kernel in the differences of the two
  halves**,
  `crossingWeight r D (t₁ - t₂) (κ₁ - κ₂) = (2/π)^{#S/2} ∫_{(0, r]^S} ∑_{w : C → ℤ} G₁ G₂`,
  `Gᵢ (s, w) = ∑_{z : S → ℤ} [κᵢ + D z = w] ∏_σ exp (-(tᵢ σ + r z σ - s σ)²)`.
* `posSemidef_crossingWeight`: for all maps `h : V → ℝ^S`, `k : V → ℤ^C`, the kernel
  `(x, y) ↦ crossingWeight r D (h x - h y) (k x - k y)` is positive semidefinite.
* `posSemidef_chargedCrossing`: if `D₂ D₁ = 0` (every plaquette containing a cut link and every
  cube containing a cut plaquette is cut), then for every charge `c` the kernel
  `(x, y) ↦ chargedCrossing r D₁ D₂ c (h x - h y) (k x - k y)` is positive semidefinite.
* `crossingWeight_le`: `crossingWeight ≤ (2 + √(2π) / r)^{#S}` ([Q] (2.5)).

These are the photon half of the positive Gram representation of the reflected functional in
[Q] Theorem 2.5 (resp. [M] Theorem 4.10): the reflected integral, once the variables of the cut
cells are integrated out, is `∫ conj (G (x₀, y)) G (x₀, x) W₀ W₊(x) W₊(y) K (x, y)`, and
positivity reduces to positive semidefiniteness of the crossing kernel `K`.

## The proof, compared with [Q]

[Q] (2.37)–(2.40) inserts Fourier multipliers `∫ e^{iα dz(Q)} dα / 2π` at the cut cubes, applies
Poisson summation (2.38) at each cut plaquette and integrates the cut links, which imposes Gauss'
law `d*k + 𝔮 = 0`; the result is an explicit positive measure on `(α, k)`. Here the same
positivity is reached without Fourier analysis:

* the Gaussian convolution `exp (-(a - b)² / 2) = √(2/π) ∫ exp (-(a - s)²) exp (-(b - s)²) ds`
  (`lintegral_ofReal_exp_neg_sq_sub_mul`) and the tiling of `ℝ` by the translates of `(0, r]`
  (`lintegral_eq_tsum_setLIntegral_Ioc`) write the periodized Gaussian of each cut plaquette as a
  Gram integral, and `[x = y] = ∑_w [x = w] [y = w]` does so for the integer constraint
  (`crossingWeight_sub`);
* a Gram integral is the Gram matrix of square-integrable functions
  (`Matrix.posSemidef_integral_mul`);
* the integrand of `chargedCrossing` is periodic in the cut-link potentials by `D₂ D₁ = 0`
  (`chargedCrossing_integrand_add`); the midpoint split `a = a₁ - a₂`
  (`integral_prod_sub_of_periodic`) gives one variable to each half, the charge character factors
  as `χ (a₁) conj χ (a₂)`, and integrating out the cut-link variables keeps the kernel positive
  semidefinite (`Matrix.PosSemidef.integral_prod`). Gauss' law is not needed as a separate
  statement: the charge enters only through the rank-one factor `χ (a₁) conj χ (a₂)`.

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.7–2.8.
* [M] its manuscript, Lemmas 4.7–4.8 and Theorem 4.10.
-/

@[expose] public section

open MeasureTheory Set Real Matrix
open scoped ENNReal ComplexOrder ComplexConjugate

/-! ### One-dimensional Gaussian facts -/

/-- **Gaussian convolution**: `∫ exp (-(a - s)²) exp (-(b - s)²) ds = √(π/2) exp (-(a - b)² / 2)`,
since `(a - s)² + (b - s)² = 2 (s - (a + b)/2)² + (a - b)²/2`. -/
theorem lintegral_ofReal_exp_neg_sq_sub_mul (a b : ℝ) :
    ∫⁻ s, ENNReal.ofReal (exp (-(a - s) ^ 2)) * ENNReal.ofReal (exp (-(b - s) ^ 2)) =
      ENNReal.ofReal (√(π / 2) * exp (-(a - b) ^ 2 / 2)) := by
  have h (s : ℝ) : ENNReal.ofReal (exp (-(a - s) ^ 2)) * ENNReal.ofReal (exp (-(b - s) ^ 2)) =
      ENNReal.ofReal (exp (-(a - b) ^ 2 / 2) * exp (-2 * (s - (a + b) / 2) ^ 2)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    congr 2
    ring
  simp_rw [h]
  have hi : Integrable fun s : ℝ ↦ exp (-(a - b) ^ 2 / 2) * exp (-2 * (s - (a + b) / 2) ^ 2) :=
    ((integrable_exp_neg_mul_sq two_pos).comp_sub_right _).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s ↦ by positivity),
    integral_const_mul, integral_sub_right_eq_self (fun s ↦ exp (-2 * s ^ 2)), integral_gaussian,
    mul_comm]

/-- **The translates of `(0, r]` tile `ℝ`**: `∫ f = ∑_{j ∈ ℤ} ∫_{(0, r]} f (r j + s) ds`. -/
theorem lintegral_eq_tsum_setLIntegral_Ioc {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s, f s = ∑' j : ℤ, ∫⁻ s in Ioc 0 r, f (r * j + s) := by
  have h := (isAddFundamentalDomain_Ioc hr 0).lintegral_eq_tsum'' f
  rw [zero_add] at h
  rw [h]
  have hinj : Function.Injective fun j : ℤ ↦ j • r := (zsmul_left_strictMono hr).injective
  let e : ℤ ≃ AddSubgroup.zmultiples r :=
    Equiv.ofBijective (fun j ↦ ⟨j • r, j, rfl⟩)
      ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun g ↦ by
        obtain ⟨j, hj⟩ := g.2
        exact ⟨j, Subtype.ext hj⟩⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp [e, AddSubgroup.vadd_def, vadd_eq_add, zsmul_eq_mul, mul_comm]

namespace AbelianGauge

variable {S C : Type*} [Fintype S] [Fintype C] {r : ℝ}

/-! ### The crossing weight and its Gram vectors -/

variable (r) in
/-- **The photon crossing weight** at a reflection plane: the Villain weight
`∑_{z : S → ℤ} [κ + D z = 0] ∏_σ exp (-(t σ + r z σ)² / 2)` of the integer fluxes on the cut
plaquettes `S`, closed at the cut cubes `C` (`D` their incidence matrix), at real background `t`
and integer background `κ`. -/
noncomputable def crossingWeight (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) : ℝ≥0∞ :=
  ∑' z : S → ℤ, if κ + D *ᵥ z = 0 then ∏ σ, ENNReal.ofReal (exp (-(t σ + r * z σ) ^ 2 / 2))
    else 0

variable (r) in
/-- The Gaussian of one flux configuration `z` at the auxiliary point `s ∈ ℝ^S`,
`∏_σ exp (-(t σ + r z σ - s σ)²)`. -/
noncomputable def gramTerm (t : S → ℝ) (z : S → ℤ) (s : S → ℝ) : ℝ≥0∞ :=
  ∏ σ, ENNReal.ofReal (exp (-(t σ + r * z σ - s σ) ^ 2))

variable (r) in
/-- **The Gram vector of one half** at the auxiliary point `(s, w) ∈ ℝ^S × ℤ^C`:
`∑_{z : S → ℤ} [κ + D z = w] ∏_σ exp (-(t σ + r z σ - s σ)²)`. -/
noncomputable def crossingGram (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) (s : S → ℝ)
    (w : C → ℤ) : ℝ≥0∞ :=
  ∑' z : S → ℤ, if κ + D *ᵥ z = w then gramTerm r t z s else 0

theorem measurable_gramTerm (t : S → ℝ) (z : S → ℤ) : Measurable (gramTerm r t z) :=
  Finset.measurable_prod _ fun σ _ ↦ ENNReal.measurable_ofReal.comp
    (measurable_exp.comp ((((measurable_const.sub (measurable_pi_apply σ)).pow_const 2)).neg))

theorem measurable_crossingGram (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) (w : C → ℤ) :
    Measurable fun s ↦ crossingGram r D t κ s w :=
  Measurable.tsum fun z ↦ Measurable.ite (MeasurableSet.const _) (measurable_gramTerm t z)
    measurable_const

/-- `∑_w [x = w] [y = w] c = [x = y] c`. -/
theorem tsum_ite_and_eq {α : Type*} [DecidableEq α] (x y : α) (c : ℝ≥0∞) :
    ∑' w, (if x = w ∧ y = w then c else 0) = if x = y then c else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp_rw [and_self, eq_comm (a := x)]
    simp
  · rw [ite_eq_right hxy]
    exact ENNReal.tsum_eq_zero.2 fun w ↦ ite_eq_right fun h ↦ hxy (h.1.trans h.2.symm)

/-- The integral over the box `(0, r]^S` of the product of two Gram terms factorizes over the
cut plaquettes. -/
theorem setLIntegral_gramTerm_mul (t₁ t₂ : S → ℝ) (z₁ z₂ : S → ℤ) :
    ∫⁻ s in univ.pi fun _ : S ↦ Ioc 0 r, gramTerm r t₁ z₁ s * gramTerm r t₂ z₂ s =
      ∏ σ, ∫⁻ s in Ioc 0 r, ENNReal.ofReal (exp (-(t₁ σ + r * z₁ σ - s) ^ 2)) *
        ENNReal.ofReal (exp (-(t₂ σ + r * z₂ σ - s) ^ 2)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  simp_rw [gramTerm, ← Finset.prod_mul_distrib]
  refine lintegral_pi_prod (fun _ : S ↦ volume.restrict (Ioc 0 r))
    (g := fun σ y ↦ ENNReal.ofReal (exp (-(t₁ σ + r * z₁ σ - y) ^ 2)) *
      ENNReal.ofReal (exp (-(t₂ σ + r * z₂ σ - y) ^ 2))) fun σ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp (measurable_exp.comp
    ((measurable_const.sub measurable_id).pow_const 2).neg)).mul
    (ENNReal.measurable_ofReal.comp (measurable_exp.comp
      ((measurable_const.sub measurable_id).pow_const 2).neg))

/-- The sum over the tiles of the cut plaquette `σ` is the Gaussian convolution. -/
theorem tsum_setLIntegral_Ioc (hr : 0 < r) (a b : ℝ) (j₀ : ℤ) :
    ∑' j : ℤ, ∫⁻ s in Ioc 0 r, ENNReal.ofReal (exp (-(a + r * ↑(j₀ + j) - s) ^ 2)) *
        ENNReal.ofReal (exp (-(b + r * j - s) ^ 2)) =
      ENNReal.ofReal (√(π / 2) * exp (-(a + r * j₀ - b) ^ 2 / 2)) := by
  rw [← lintegral_ofReal_exp_neg_sq_sub_mul, lintegral_eq_tsum_setLIntegral_Ioc hr]
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_add]
  congr 4 <;> ring

/-- **The crossing weight is a Gram kernel in the differences of the two halves**:
`crossingWeight r D (t₁ - t₂) (κ₁ - κ₂) = (2/π)^{#S/2} ∫_{(0, r]^S} ∑_w G₁ (s, w) G₂ (s, w)`. -/
theorem crossingWeight_sub (hr : 0 < r) (D : Matrix C S ℤ) (t₁ t₂ : S → ℝ)
    (κ₁ κ₂ : C → ℤ) :
    crossingWeight r D (t₁ - t₂) (κ₁ - κ₂) =
      ENNReal.ofReal √(2 / π) ^ Fintype.card S *
        ∫⁻ s in univ.pi fun _ : S ↦ Ioc 0 r,
          ∑' w, crossingGram r D t₁ κ₁ s w * crossingGram r D t₂ κ₂ s w := by
  classical
  set I : S → ℤ → ℤ → ℝ≥0∞ := fun σ j₁ j₂ ↦ ∫⁻ s in Ioc 0 r,
    ENNReal.ofReal (exp (-(t₁ σ + r * j₁ - s) ^ 2)) *
      ENNReal.ofReal (exp (-(t₂ σ + r * j₂ - s) ^ 2)) with hI
  -- the sum over `w` of the two Gram vectors pairs the fluxes with equal constraint values
  have hw (s : S → ℝ) : ∑' w, crossingGram r D t₁ κ₁ s w * crossingGram r D t₂ κ₂ s w =
      ∑' z₁, ∑' z₂, if κ₁ + D *ᵥ z₁ = κ₂ + D *ᵥ z₂ then
        gramTerm r t₁ z₁ s * gramTerm r t₂ z₂ s else 0 := by
    have hmul (w : C → ℤ) : crossingGram r D t₁ κ₁ s w * crossingGram r D t₂ κ₂ s w =
        ∑' z₁, ∑' z₂, (if κ₁ + D *ᵥ z₁ = w then gramTerm r t₁ z₁ s else 0) *
          (if κ₂ + D *ᵥ z₂ = w then gramTerm r t₂ z₂ s else 0) := by
      rw [crossingGram, crossingGram, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun z₁ ↦ ENNReal.tsum_mul_left.symm
    simp_rw [hmul]
    conv_lhs => rw [ENNReal.tsum_comm]
    refine tsum_congr fun z₁ ↦ ?_
    conv_lhs => rw [ENNReal.tsum_comm]
    refine tsum_congr fun z₂ ↦ ?_
    simp_rw [ite_zero_mul_ite_zero]
    exact tsum_ite_and_eq (κ₁ + D *ᵥ z₁) (κ₂ + D *ᵥ z₂) _
  have hm (z₁ z₂ : S → ℤ) : Measurable fun s ↦ if κ₁ + D *ᵥ z₁ = κ₂ + D *ᵥ z₂ then
      gramTerm r t₁ z₁ s * gramTerm r t₂ z₂ s else 0 :=
    Measurable.ite (MeasurableSet.const _)
      ((measurable_gramTerm t₁ z₁).mul (measurable_gramTerm t₂ z₂)) measurable_const
  -- integrate term by term; each term factorizes over the cut plaquettes
  have hint : ∫⁻ s in univ.pi fun _ : S ↦ Ioc 0 r,
      ∑' w, crossingGram r D t₁ κ₁ s w * crossingGram r D t₂ κ₂ s w =
      ∑' z₁, ∑' z₂, if κ₁ + D *ᵥ z₁ = κ₂ + D *ᵥ z₂ then ∏ σ, I σ (z₁ σ) (z₂ σ) else 0 := by
    simp_rw [hw]
    rw [lintegral_tsum fun z₁ ↦ (Measurable.tsum fun z₂ ↦ hm z₁ z₂).aemeasurable]
    refine tsum_congr fun z₁ ↦ ?_
    rw [lintegral_tsum fun z₂ ↦ (hm z₁ z₂).aemeasurable]
    refine tsum_congr fun z₂ ↦ ?_
    split_ifs
    · exact setLIntegral_gramTerm_mul t₁ t₂ z₁ z₂
    · exact lintegral_zero
  -- reindex `z₁ = z + z₂`
  have hre : (∑' z₁, ∑' z₂, if κ₁ + D *ᵥ z₁ = κ₂ + D *ᵥ z₂ then ∏ σ, I σ (z₁ σ) (z₂ σ) else 0) =
      ∑' z, if κ₁ - κ₂ + D *ᵥ z = 0 then ∏ σ, ∑' j, I σ (z σ + j) j else 0 := by
    set F : (S → ℤ) → (S → ℤ) → ℝ≥0∞ := fun z₁ z₂ ↦
      if κ₁ + D *ᵥ z₁ = κ₂ + D *ᵥ z₂ then ∏ σ, I σ (z₁ σ) (z₂ σ) else 0 with hF
    rw [ENNReal.tsum_comm,
      tsum_congr fun z₂ ↦ ((Equiv.addRight z₂).tsum_eq fun z₁ ↦ F z₁ z₂).symm,
      ENNReal.tsum_comm]
    refine tsum_congr fun z ↦ ?_
    have hc (z₂ : S → ℤ) : (κ₁ + D *ᵥ (z + z₂) = κ₂ + D *ᵥ z₂) ↔ κ₁ - κ₂ + D *ᵥ z = 0 := by
      rw [mulVec_add, ← add_assoc, add_left_inj, sub_add_eq_add_sub, sub_eq_zero]
    simp only [hF, Equiv.coe_addRight, hc, Pi.add_apply]
    split_ifs
    · exact ENNReal.tsum_pi_prod_eq_prod_tsum fun σ j ↦ I σ (z σ + j) j
    · exact ENNReal.tsum_eq_zero.2 fun _ ↦ rfl
  rw [hint, hre, crossingWeight, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  rw [mul_ite, mul_zero, sub_add_eq_add_sub]
  refine if_congr Iff.rfl ?_ rfl
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [hI, tsum_setLIntegral_Ioc hr, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
    ← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm 2 π,
    div_self (by positivity), Real.sqrt_one, one_mul, Pi.sub_apply]
  congr 4
  ring

/-! ### Finiteness, integer shifts and positive semidefiniteness -/

/-- **The crossing weight is finite**: `crossingWeight ≤ (2 + √(2π) / r)^{#S}`; drop the
constraint and sum each cut plaquette separately ([Q] (2.5)). -/
theorem crossingWeight_le (hr : 0 < r) (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) :
    crossingWeight r D t κ ≤ ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card S := by
  calc crossingWeight r D t κ
      ≤ ∑' z : S → ℤ, ∏ σ, ENNReal.ofReal (exp (-(t σ + r * z σ) ^ 2 / 2)) :=
        ENNReal.tsum_le_tsum fun z ↦ by split_ifs <;> simp
    _ = ∏ σ, ∑' j : ℤ, ENNReal.ofReal (exp (-(t σ + r * j) ^ 2 / 2)) :=
        ENNReal.tsum_pi_prod_eq_prod_tsum fun σ (j : ℤ) ↦
          ENNReal.ofReal (exp (-(t σ + r * j) ^ 2 / 2))
    _ ≤ ∏ _σ : S, ENNReal.ofReal (2 + √(2 * π) / r) := by
        refine Finset.prod_le_prod fun σ _ ↦ ?_
        have h := ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le one_half_pos hr (t σ)
        have h2 : π / (1 / 2) = 2 * π := by ring
        have h3 : ∀ j : ℤ, -(1 / 2) * (t σ + r * j) ^ 2 = -(t σ + r * j) ^ 2 / 2 :=
          fun j ↦ by ring
        simpa only [h2, h3] using h
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

theorem crossingWeight_lt_top (hr : 0 < r) (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) :
    crossingWeight r D t κ < ∞ :=
  (crossingWeight_le hr D t κ).trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-- **An integer shift of the real background moves the constraint**:
`crossingWeight r D (t + r m) κ = crossingWeight r D t (κ - D m)`, substituting `z ↦ z - m`. -/
theorem crossingWeight_add_mul_intCast (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ)
    (m : S → ℤ) :
    crossingWeight r D (t + fun σ ↦ r * m σ) κ = crossingWeight r D t (κ - D *ᵥ m) := by
  rw [crossingWeight, crossingWeight]
  conv_lhs => rw [← (Equiv.subRight m).tsum_eq]
  refine tsum_congr fun z ↦ ?_
  have hc : κ + D *ᵥ (z - m) = κ - D *ᵥ m + D *ᵥ z := by
    rw [mulVec_sub]
    abel
  have hp (σ : S) : t σ + r * m σ + r * ((z - m) σ : ℤ) = t σ + r * z σ := by
    push_cast [Pi.sub_apply]
    ring
  simp only [Equiv.subRight_apply, hc, Pi.add_apply, hp]

theorem measurable_crossingGram_uncurry (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) :
    Measurable fun p : (S → ℝ) × (C → ℤ) ↦ crossingGram r D t κ p.1 p.2 :=
  measurable_from_prod_countable_left fun w ↦ measurable_crossingGram D t κ w

/-- The crossing weight as a single integral over the auxiliary space `(0, r]^S × ℤ^C`. -/
theorem crossingWeight_sub_eq_lintegral (hr : 0 < r) (D : Matrix C S ℤ) (t₁ t₂ : S → ℝ)
    (κ₁ κ₂ : C → ℤ) :
    crossingWeight r D (t₁ - t₂) (κ₁ - κ₂) =
      ENNReal.ofReal √(2 / π) ^ Fintype.card S *
        ∫⁻ p, crossingGram r D t₁ κ₁ p.1 p.2 * crossingGram r D t₂ κ₂ p.1 p.2
          ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count := by
  rw [crossingWeight_sub hr, lintegral_prod (f := fun p : (S → ℝ) × (C → ℤ) ↦
    crossingGram r D t₁ κ₁ p.1 p.2 * crossingGram r D t₂ κ₂ p.1 p.2)
    (show Measurable fun p : (S → ℝ) × (C → ℤ) ↦
      crossingGram r D t₁ κ₁ p.1 p.2 * crossingGram r D t₂ κ₂ p.1 p.2 from
      (measurable_crossingGram_uncurry D t₁ κ₁).mul
        (measurable_crossingGram_uncurry D t₂ κ₂)).aemeasurable]
  simp_rw [lintegral_count]

/-- **The crossing weight is a positive semidefinite kernel in the differences of the two
halves** ([Q] (2.39), with the Gauss law at zero charge): for every pair of maps `h : V → ℝ^S`,
`k : V → ℤ^C`, the kernel `(x, y) ↦ crossingWeight r D (h x - h y) (k x - k y)` is the Gram
matrix in `L²((0, r]^S × ℤ^C)` of the vectors `√((2/π)^{#S}) crossingGram r D (h x) (k x)`. -/
theorem posSemidef_crossingWeight {𝕜 : Type*} [RCLike 𝕜] (hr : 0 < r) (D : Matrix C S ℤ)
    {V : Type*} (h : V → S → ℝ) (k : V → C → ℤ) :
    (of fun x y ↦ ((crossingWeight r D (h x - h y) (k x - k y)).toReal : 𝕜)).PosSemidef := by
  set ρ : Measure ((S → ℝ) × (C → ℤ)) :=
    (volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count
  set c : ℝ := √(2 / π) ^ Fintype.card S
  set G : V → (S → ℝ) × (C → ℤ) → ℝ≥0∞ := fun x p ↦ crossingGram r D (h x) (k x) p.1 p.2
  have hG (x : V) : Measurable (G x) := measurable_crossingGram_uncurry D (h x) (k x)
  have hc : ENNReal.ofReal √(2 / π) ^ Fintype.card S = ENNReal.ofReal c := by
    rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  have hc0 : 0 < c := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  -- the integral of `G x * G y` is the crossing weight up to the constant
  have hGG (x y : V) : ENNReal.ofReal c * ∫⁻ p, G x p * G y p ∂ρ =
      crossingWeight r D (h x - h y) (k x - k y) := by
    rw [crossingWeight_sub_eq_lintegral hr, hc]
  have hfin (x y : V) : ∫⁻ p, G x p * G y p ∂ρ ≠ ∞ := by
    intro htop
    have h' := hGG x y
    rw [htop, ENNReal.mul_top (by simpa using hc0)] at h'
    exact (crossingWeight_lt_top hr D _ _).ne h'.symm
  set g : V → (S → ℝ) × (C → ℤ) → ℝ := fun x p ↦ √c * (G x p).toReal
  have hGm (x y : V) : Measurable fun p ↦ G x p * G y p := (hG x).mul (hG y)
  have h1 (x y : V) : (fun p ↦ g x p * g y p) = fun p ↦ c * (G x p * G y p).toReal := by
    funext p
    rw [ENNReal.toReal_mul, show g x p * g y p = (√c * √c) * ((G x p).toReal * (G y p).toReal)
      by simp only [g]; ring, Real.mul_self_sqrt hc0.le]
  have hint (x y : V) : Integrable (fun p ↦ g x p * g y p) ρ := by
    rw [h1]
    exact (integrable_toReal_of_lintegral_ne_top (hGm x y).aemeasurable (hfin x y)).const_mul c
  have hgg (x y : V) :
      ∫ p, g x p * g y p ∂ρ = (crossingWeight r D (h x - h y) (k x - k y)).toReal := by
    rw [h1, integral_const_mul, integral_toReal (hGm x y).aemeasurable
      (ae_lt_top (hGm x y) (hfin x y)), ← hGG x y, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc0.le]
  have hmem (x : V) : MemLp (g x) 2 ρ := by
    refine (memLp_two_iff_integrable_sq
      ((((hG x).ennreal_toReal).const_mul _).aestronglyMeasurable)).2 ?_
    simpa only [sq] using hint x x
  convert Matrix.posSemidef_integral_mul (𝕜 := 𝕜) hmem using 1
  ext x y
  rw [of_apply, of_apply, hgg]

theorem measurable_crossingWeight (D : Matrix C S ℤ) (κ : C → ℤ) :
    Measurable fun t ↦ crossingWeight r D t κ :=
  Measurable.tsum fun _ ↦ Measurable.ite (MeasurableSet.const _)
    (Finset.measurable_prod _ fun σ _ ↦ ENNReal.measurable_ofReal.comp (measurable_exp.comp
      ((((measurable_pi_apply σ).add measurable_const).pow_const 2).neg.div_const 2)))
    measurable_const

/-! ### Cut links and charges -/

variable {L : Type*} [Fintype L]

variable (r) in
/-- **The photon crossing kernel with cut links and charges** ([Q] (2.39)–(2.40)): the potentials
`a ∈ (-r/2, r/2]^L` of the links cut by the plane enter the cut plaquettes through `D₁ a`, `D₁`
the incidence of the cut plaquettes on the cut links, and a charge `c : L → ℤ` on the cut links
weighs them with `exp (2πi ⟨c, a⟩ / r)`, the product of the link phases `u_b ^ c_b`. -/
noncomputable def chargedCrossing (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (c : L → ℤ)
    (t : S → ℝ) (κ : C → ℤ) : ℂ :=
  ∫ a in univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r),
    (Circle.exp (2 * π / r * ∑ b, c b * a b) : ℂ) *
      ((crossingWeight r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) κ).toReal : ℂ)

/-- The integrand of `chargedCrossing` is periodic in each cut-link potential when the cut cubes
are closed on the cut plaquettes of the cut links, `D₂ D₁ = 0`. -/
theorem chargedCrossing_integrand_add (hr : 0 < r) {D₁ : Matrix S L ℤ} {D₂ : Matrix C S ℤ}
    (hD : D₂ * D₁ = 0) (c : L → ℤ) (t : S → ℝ) (κ : C → ℤ) (a : L → ℝ) (n : L → ℤ) :
    (Circle.exp (2 * π / r * ∑ b, c b * (a + fun i ↦ r * n i) b) : ℂ) *
        ((crossingWeight r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ (a + fun i ↦ r * n i))
          κ).toReal : ℂ) =
      (Circle.exp (2 * π / r * ∑ b, c b * a b) : ℂ) *
        ((crossingWeight r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) κ).toReal : ℂ) := by
  have h1 : D₁.map (Int.cast : ℤ → ℝ) *ᵥ (fun i ↦ r * n i) = fun σ ↦ r * (D₁ *ᵥ n) σ := by
    ext σ
    simp only [mulVec, dotProduct, map_apply]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : D₂ *ᵥ (D₁ *ᵥ n) = 0 := by rw [mulVec_mulVec, hD, zero_mulVec]
  have h3 : 2 * π / r * ∑ b, c b * (a + fun i ↦ r * n i) b =
      2 * π / r * ∑ b, c b * a b + 2 * π * ((∑ b, c b * n b : ℤ) : ℝ) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    field_simp
  rw [mulVec_add, h1, ← add_assoc, crossingWeight_add_mul_intCast, h2, sub_zero, h3,
    Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

/-- **The crossing kernel with cut links and charges is positive semidefinite in the differences
of the two halves** ([Q] (2.39)–(2.40), [M] Lemmas 4.7–4.8): for `D₂ D₁ = 0` (every plaquette on
a cut link and every cube on a cut plaquette is cut), every charge `c`, and maps `h : V → ℝ^S`,
`k : V → ℤ^C`, the kernel `(x, y) ↦ chargedCrossing r D₁ D₂ c (h x - h y) (k x - k y)` is positive
semidefinite. The integrand is periodic in the cut-link potentials, so `a = a₁ - a₂` splits into
one variable for each half (`integral_prod_sub_of_periodic`); the resulting kernel on
`V × ℝ^L` is the Schur product of the rank-one kernel of the charge characters and the crossing
weight at the differences of `h x + D₁ a₁` (`posSemidef_crossingWeight`), and integrating out the
cut-link variables keeps it positive semidefinite (`Matrix.PosSemidef.integral_prod`). -/
theorem posSemidef_chargedCrossing (hr : 0 < r) {D₁ : Matrix S L ℤ} {D₂ : Matrix C S ℤ}
    (hD : D₂ * D₁ = 0) (c : L → ℤ) {V : Type*} (h : V → S → ℝ) (k : V → C → ℤ) :
    (of fun x y ↦ chargedCrossing r D₁ D₂ c (h x - h y) (k x - k y)).PosSemidef := by
  set D : Matrix S L ℝ := D₁.map (Int.cast : ℤ → ℝ)
  set χ : (L → ℝ) → ℂ := fun a ↦ (Circle.exp (2 * π / r * ∑ b, c b * a b) : ℂ)
  have hχ (a₁ a₂ : L → ℝ) : χ (a₁ - a₂) = χ a₁ * conj (χ a₂) := by
    have h : 2 * π / r * ∑ b, c b * (a₁ - a₂) b =
        2 * π / r * ∑ b, c b * a₁ b + -(2 * π / r * ∑ b, c b * a₂ b) := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    simp only [χ, h, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]
  set B : ℝ := (2 + √(2 * π) / r) ^ Fintype.card S
  have hB (t : S → ℝ) (κ : C → ℤ) : (crossingWeight r D₂ t κ).toReal ≤ B := by
    have h := ENNReal.toReal_mono (by simp) (crossingWeight_le hr D₂ t κ)
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h
  set f : (S → ℝ) → (C → ℤ) → (L → ℝ) → ℂ := fun T κ a ↦
    χ a * ((crossingWeight r D₂ (T + D *ᵥ a) κ).toReal : ℂ)
  have hfm (T : S → ℝ) (κ : C → ℤ) : StronglyMeasurable (f T κ) := by
    refine Measurable.stronglyMeasurable ?_
    refine (show Continuous χ by fun_prop).measurable.mul ?_
    exact Complex.measurable_ofReal.comp (((measurable_crossingWeight D₂ κ).comp
      (measurable_const.add (Continuous.measurable (by fun_prop)))).ennreal_toReal)
  have hfC (T : S → ℝ) (κ : C → ℤ) (a : L → ℝ) : ‖f T κ a‖ ≤ B := by
    simp only [f, χ, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact hB _ _
  have hfp (T : S → ℝ) (κ : C → ℤ) (a : L → ℝ) (n : L → ℤ) :
      f T κ (a + fun i ↦ r * n i) = f T κ a :=
    chargedCrossing_integrand_add hr hD c T κ a n
  -- the kernel on `V × ℝ^L` after splitting the cut-link potentials
  set M : V × (L → ℝ) → V × (L → ℝ) → ℂ := fun p q ↦
    χ p.2 * conj (χ q.2) * ((crossingWeight r D₂ ((h p.1 + D *ᵥ p.2) - (h q.1 + D *ᵥ q.2))
      (k p.1 - k q.1)).toReal : ℂ)
  have hM : (of M).PosSemidef := by
    have h1 := (posSemidef_vecMulVec_self_star' fun p : V × (L → ℝ) ↦ χ p.2).hadamard
      (posSemidef_crossingWeight
      (𝕜 := ℂ) hr D₂ (fun p : V × (L → ℝ) ↦ h p.1 + D *ᵥ p.2) fun p ↦ k p.1)
    convert h1 using 1
    ext p q
    simp [M, vecMulVec_apply, hadamard_apply, RCLike.star_def]
  have hMf (x y : V) (a₁ a₂ : L → ℝ) :
      M (x, a₁) (y, a₂) = f (h x - h y) (k x - k y) (a₁ - a₂) := by
    simp only [M, f, hχ, mulVec_sub]
    congr 4
    abel
  have hν : IsFiniteMeasure (volume.restrict
      (univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_pi_Ioc]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have h2 := hM.integral_prod
    (ν := volume.restrict (univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r)))
    (fun x y ↦ by
      simp_rw [hMf]
      exact ((hfm _ _).comp_measurable (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    (fun x y ↦ by
      simp_rw [hMf]
      exact ((hfm _ _).comp_measurable (measurable_id.sub measurable_id)).aestronglyMeasurable)
    (C := B) fun p q ↦ by
      rw [show M p q = f (h p.1 - h q.1) (k p.1 - k q.1) (p.2 - q.2) from hMf p.1 q.1 p.2 q.2]
      exact hfC _ _ _
  have hr' : 0 < r ^ Fintype.card L := pow_pos hr _
  convert h2.smul (a := ((r ^ Fintype.card L)⁻¹ : ℝ)) (inv_nonneg.2 hr'.le) using 1
  ext x y
  simp only [of_apply, Matrix.smul_apply]
  simp_rw [hMf]
  rw [integral_prod_sub_of_periodic hr (-(r / 2)) (hfm _ _) (hfp _ _) (hfC _ _), smul_smul,
    inv_mul_cancel₀ hr'.ne', one_smul]
  rfl

/-! ### The weight of the cut cells and its integral -/

variable (r) in
/-- **The weight of the cut cells with a charge on the cut links** ([Q] (2.35)) at the potentials
`a` of the cut links and the fluxes `z` of the cut plaquettes, at the real background `t` and the
integer background `κ`:
`exp (2πi ⟨c, a⟩ / r) [κ + D₂ z = 0] exp (-∑_σ ((t + D₁ a) σ + r z σ)² / 2)`. -/
noncomputable def crossingIntegrand (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (c : L → ℤ)
    (t : S → ℝ) (κ : C → ℤ) (ξ : (L → ℝ) × (S → ℤ)) : ℂ :=
  (Circle.exp (2 * π / r * ∑ b, c b * ξ.1 b) : ℂ) *
    ((if κ + D₂ *ᵥ ξ.2 = 0 then
      exp (-(∑ σ, ((t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ ξ.1) σ + r * ξ.2 σ) ^ 2) / 2) else 0 : ℝ) :
      ℂ)

/-- The weight of the cut cells as the charge character times a nonnegative real weight, whose
sum over the fluxes is the crossing weight. -/
theorem crossingIntegrand_eq (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (c : L → ℤ) (t : S → ℝ)
    (κ : C → ℤ) (ξ : (L → ℝ) × (S → ℤ)) :
    crossingIntegrand r D₁ D₂ c t κ ξ = (Circle.exp (2 * π / r * ∑ b, c b * ξ.1 b) : ℂ) *
      ((ENNReal.toReal (if κ + D₂ *ᵥ ξ.2 = 0 then ∏ σ, ENNReal.ofReal
        (exp (-((t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ ξ.1) σ + r * ξ.2 σ) ^ 2 / 2)) else 0) : ℝ) :
        ℂ) := by
  classical
  rw [crossingIntegrand]
  congr 2
  split_ifs
  · rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← Real.exp_sum,
      ENNReal.toReal_ofReal (exp_pos _).le]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    simp only [neg_div]
  · simp

/-- **Integrating out the cut cells** ([Q] (2.39)–(2.40), [M] Lemmas 4.7–4.8): over a period box
`(t₀, t₀ + r]^L` of the cut-link potentials and all fluxes of the cut plaquettes, the weight of the
cut cells integrates to the charged crossing kernel (the box does not matter when
`D₂ D₁ = 0`: `setIntegral_pi_Ioc_eq_of_periodic`). -/
theorem integral_crossingIntegrand (hr : 0 < r) (t₀ : ℝ) {D₁ : Matrix S L ℤ}
    {D₂ : Matrix C S ℤ} (hD : D₂ * D₁ = 0) (c : L → ℤ) (t : S → ℝ) (κ : C → ℤ) :
    ∫ ξ, crossingIntegrand r D₁ D₂ c t κ ξ
        ∂(volume.restrict (univ.pi fun _ : L ↦ Ioc t₀ (t₀ + r))).prod Measure.count =
      chargedCrossing r D₁ D₂ c t κ := by
  classical
  set ν : Measure (L → ℝ) := volume.restrict (univ.pi fun _ : L ↦ Ioc t₀ (t₀ + r)) with hν_def
  set D : Matrix S L ℝ := D₁.map (Int.cast : ℤ → ℝ)
  set χ : (L → ℝ) → ℂ := fun a ↦ (Circle.exp (2 * π / r * ∑ b, c b * a b) : ℂ)
  set g : (L → ℝ) × (S → ℤ) → ℝ≥0∞ := fun ξ ↦
    if κ + D₂ *ᵥ ξ.2 = 0 then ∏ σ, ENNReal.ofReal (exp (-((t + D *ᵥ ξ.1) σ +
      r * ξ.2 σ) ^ 2 / 2)) else 0 with hg
  have hcw (ξ : (L → ℝ) × (S → ℤ)) :
      crossingIntegrand r D₁ D₂ c t κ ξ = χ ξ.1 * ((g ξ).toReal : ℂ) :=
    crossingIntegrand_eq D₁ D₂ c t κ ξ
  have hgm : Measurable g := by
    refine measurable_from_prod_countable_left fun z ↦ ?_
    simp only [hg]
    refine Measurable.ite (MeasurableSet.const _) (Finset.measurable_prod _ fun σ _ ↦ ?_)
      measurable_const
    have hc : Continuous fun a : L → ℝ ↦ (t + D *ᵥ a) σ :=
      (continuous_apply σ).comp (continuous_const.add (continuous_const.matrix_mulVec
        continuous_id))
    exact ENNReal.measurable_ofReal.comp (measurable_exp.comp
      (((hc.measurable.add measurable_const).pow_const 2).neg.div_const 2))
  have hsum (a : L → ℝ) : ∑' z, g (a, z) = crossingWeight r D₂ (t + D *ᵥ a) κ := rfl
  have hν : ν univ < ∞ := by
    rw [Measure.restrict_apply_univ, Real.volume_pi_Ioc]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hfin : ∫⁻ ξ, g ξ ∂(ν.prod Measure.count) ≠ ∞ := by
    rw [lintegral_prod _ hgm.aemeasurable]
    simp_rw [lintegral_count, hsum]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card S * ν univ)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hν.ne) ?_
    calc ∫⁻ a, crossingWeight r D₂ (t + D *ᵥ a) κ ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card S ∂ν :=
          lintegral_mono fun a ↦ crossingWeight_le hr _ _ _
      _ = _ := by rw [lintegral_const]
  have hint : Integrable (fun ξ ↦ crossingIntegrand r D₁ D₂ c t κ ξ) (ν.prod Measure.count) := by
    refine (integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hfin).mono'
      ?_ (ae_of_all _ fun ξ ↦ ?_)
    · simp_rw [hcw]
      exact ((Continuous.measurable (by fun_prop : Continuous χ)).comp measurable_fst).mul
        (Complex.measurable_ofReal.comp hgm.ennreal_toReal) |>.aestronglyMeasurable
    · rw [hcw, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
  rw [integral_prod _ hint]
  have hin (a : L → ℝ) : ∫ z, crossingIntegrand r D₁ D₂ c t κ (a, z) ∂Measure.count =
      χ a * ((crossingWeight r D₂ (t + D *ᵥ a) κ).toReal : ℂ) := by
    simp_rw [hcw]
    rw [integral_const_mul, integral_complex_ofReal,
      integral_toReal (f := fun z ↦ g (a, z)) (hgm.comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ fun z ↦ ?_), lintegral_count, hsum]
    refine lt_of_le_of_lt (ENNReal.le_tsum (f := fun z ↦ g (a, z)) z) ?_
    rw [hsum]
    exact crossingWeight_lt_top hr _ _ _
  simp_rw [hin]
  have hm : StronglyMeasurable fun a : L → ℝ ↦
      χ a * ((crossingWeight r D₂ (t + D *ᵥ a) κ).toReal : ℂ) := by
    refine Measurable.stronglyMeasurable ((Continuous.measurable (by fun_prop)).mul ?_)
    exact Complex.measurable_ofReal.comp (((measurable_crossingWeight D₂ κ).comp
      (measurable_const.add (Continuous.measurable (by fun_prop)))).ennreal_toReal)
  rw [hν_def, setIntegral_pi_Ioc_eq_of_periodic hr (-(r / 2)) t₀ hm
    (chargedCrossing_integrand_add hr hD c t κ)]
  rfl

/-! ### The Gram vectors of the charged crossing -/

theorem measurable_gramTerm_prod (z : S → ℤ) :
    Measurable fun q : (S → ℝ) × (S → ℝ) ↦ gramTerm r q.1 z q.2 :=
  Finset.measurable_prod _ fun σ _ ↦ ENNReal.measurable_ofReal.comp (measurable_exp.comp
    (((((measurable_pi_apply σ).comp measurable_fst).add measurable_const).sub
      ((measurable_pi_apply σ).comp measurable_snd)).pow_const 2).neg)

/-- The Gram vector is jointly measurable in the real background and the auxiliary point. -/
theorem measurable_crossingGram_joint (D : Matrix C S ℤ) (κ : C → ℤ) :
    Measurable fun x : (S → ℝ) × ((S → ℝ) × (C → ℤ)) ↦ crossingGram r D x.1 κ x.2.1 x.2.2 := by
  have h : Measurable fun y : ((S → ℝ) × (S → ℝ)) × (C → ℤ) ↦
      crossingGram r D y.1.1 κ y.1.2 y.2 :=
    measurable_from_prod_countable_left fun w ↦ Measurable.tsum fun z ↦
      Measurable.ite (by exact MeasurableSet.const (κ + D *ᵥ z = w)) (measurable_gramTerm_prod z)
        measurable_const
  exact h.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

variable (r) in
/-- **The Gram vector of one half of the charged crossing** at `(s, w) ∈ ℝ^S × ℤ^C`: the Gram
vector of the crossing weight at the real background `t + D₁ a`, weighed by the charge character
`exp (2πi ⟨c, a⟩ / r)` and integrated over the cut-link potentials `a ∈ (-r/2, r/2]^L`. -/
noncomputable def chargedGram (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (c : L → ℤ) (t : S → ℝ)
    (κ : C → ℤ) (s : S → ℝ) (w : C → ℤ) : ℂ :=
  ∫ a in univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r),
    (Circle.exp (2 * π / r * ∑ b, c b * a b) : ℂ) *
      ((crossingGram r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) κ s w).toReal : ℂ)

/-- **The charged crossing is a Gram kernel in the differences of the two halves** ([LP1]
`eq:slab-photon-gluing`, in the auxiliary variables `(s, w)` of `crossingWeight_sub`):
`chargedCrossing r D₁ D₂ c (t₁ - t₂) (κ₁ - κ₂) =`
`r^{-#L} (2/π)^{#S/2} ∫_{(0, r]^S × ℤ^C} Γ₁ conj Γ₂`, `Γᵢ = chargedGram r D₁ D₂ c tᵢ κᵢ`. The
cut-link potential splits into one variable for each half (`integral_prod_sub_of_periodic`), the
charge character factors, and each half integrates its own variable. -/
theorem chargedCrossing_sub (hr : 0 < r) {D₁ : Matrix S L ℤ} {D₂ : Matrix C S ℤ}
    (hD : D₂ * D₁ = 0) (c : L → ℤ) (t₁ t₂ : S → ℝ) (κ₁ κ₂ : C → ℤ) :
    chargedCrossing r D₁ D₂ c (t₁ - t₂) (κ₁ - κ₂) =
      (((r ^ Fintype.card L)⁻¹ * √(2 / π) ^ Fintype.card S : ℝ) : ℂ) *
        ∫ p, chargedGram r D₁ D₂ c t₁ κ₁ p.1 p.2 * conj (chargedGram r D₁ D₂ c t₂ κ₂ p.1 p.2)
          ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count := by
  classical
  set ν : Measure (L → ℝ) :=
    volume.restrict (univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r)) with hν_def
  set ρ : Measure ((S → ℝ) × (C → ℤ)) :=
    (volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count
  set D : Matrix S L ℝ := D₁.map (Int.cast : ℤ → ℝ)
  set χ : (L → ℝ) → ℂ := fun a ↦ (Circle.exp (2 * π / r * ∑ b, c b * a b) : ℂ)
  set cS : ℝ := √(2 / π) ^ Fintype.card S
  have hcS : 0 < cS := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have hχ (a₁ a₂ : L → ℝ) : χ (a₁ - a₂) = χ a₁ * conj (χ a₂) := by
    have h : 2 * π / r * ∑ b, c b * (a₁ - a₂) b =
        2 * π / r * ∑ b, c b * a₁ b + -(2 * π / r * ∑ b, c b * a₂ b) := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    simp only [χ, h, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]
  have hχn (a : L → ℝ) : ‖χ a‖ = 1 := Circle.norm_coe _
  have hχm : Continuous χ := by fun_prop
  set B : ℝ := (2 + √(2 * π) / r) ^ Fintype.card S
  have hB (t : S → ℝ) (κ : C → ℤ) : (crossingWeight r D₂ t κ).toReal ≤ B := by
    have h := ENNReal.toReal_mono (by simp) (crossingWeight_le hr D₂ t κ)
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h
  -- the integrand of the charged crossing and its midpoint split
  set f : (L → ℝ) → ℂ := fun a ↦
    χ a * ((crossingWeight r D₂ ((t₁ - t₂) + D *ᵥ a) (κ₁ - κ₂)).toReal : ℂ)
  have hfm : StronglyMeasurable f := by
    refine Measurable.stronglyMeasurable (hχm.measurable.mul ?_)
    exact Complex.measurable_ofReal.comp (((measurable_crossingWeight D₂ (κ₁ - κ₂)).comp
      (measurable_const.add (Continuous.measurable (by fun_prop)))).ennreal_toReal)
  have hfC (a : L → ℝ) : ‖f a‖ ≤ B := by
    simp only [f, norm_mul, hχn, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact hB _ _
  have hr' : 0 < r ^ Fintype.card L := pow_pos hr _
  have h1 : chargedCrossing r D₁ D₂ c (t₁ - t₂) (κ₁ - κ₂) =
      ((r ^ Fintype.card L)⁻¹ : ℝ) • ∫ q, f (q.1 - q.2) ∂(ν.prod ν) := by
    rw [hν_def, integral_prod_sub_of_periodic hr (-(r / 2)) hfm
      (chargedCrossing_integrand_add hr hD c (t₁ - t₂) (κ₁ - κ₂)) hfC, smul_smul,
      inv_mul_cancel₀ hr'.ne', one_smul]
    rfl
  -- the Gram vectors of the two halves at the split potentials
  set G : (S → ℝ) → (C → ℤ) → (L → ℝ) → (S → ℝ) × (C → ℤ) → ℝ≥0∞ := fun T κ a p ↦
    crossingGram r D₂ (T + D *ᵥ a) κ p.1 p.2
  have hGm (T : S → ℝ) (κ : C → ℤ) :
      Measurable fun x : (L → ℝ) × ((S → ℝ) × (C → ℤ)) ↦ G T κ x.1 x.2 :=
    (measurable_crossingGram_joint D₂ κ).comp
      ((measurable_const.add ((continuous_const.matrix_mulVec continuous_id).measurable.comp
        measurable_fst)).prodMk measurable_snd)
  set F : (L → ℝ) × (L → ℝ) → (S → ℝ) × (C → ℤ) → ℂ := fun q p ↦
    (χ q.1 * ((G t₁ κ₁ q.1 p).toReal : ℂ)) * conj (χ q.2 * ((G t₂ κ₂ q.2 p).toReal : ℂ))
  have hGG (q : (L → ℝ) × (L → ℝ)) :
      crossingWeight r D₂ ((t₁ - t₂) + D *ᵥ (q.1 - q.2)) (κ₁ - κ₂) =
        ENNReal.ofReal cS * ∫⁻ p, G t₁ κ₁ q.1 p * G t₂ κ₂ q.2 p ∂ρ := by
    have := crossingWeight_sub_eq_lintegral hr D₂ (t₁ + D *ᵥ q.1) (t₂ + D *ᵥ q.2) κ₁ κ₂
    rw [show t₁ + D *ᵥ q.1 - (t₂ + D *ᵥ q.2) = (t₁ - t₂) + D *ᵥ (q.1 - q.2) by
      rw [mulVec_sub]; abel] at this
    rw [this, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  have hfin (q : (L → ℝ) × (L → ℝ)) :
      ∫⁻ p, G t₁ κ₁ q.1 p * G t₂ κ₂ q.2 p ∂ρ ≤ (ENNReal.ofReal cS)⁻¹ * ENNReal.ofReal B := by
    have hc0 : ENNReal.ofReal cS ≠ 0 := by simpa using hcS
    rw [← ENNReal.inv_mul_cancel_left hc0 ENNReal.ofReal_ne_top
      (b := ∫⁻ p, G t₁ κ₁ q.1 p * G t₂ κ₂ q.2 p ∂ρ), ← hGG q]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_toReal (crossingWeight_lt_top hr D₂ _ _).ne]
    exact ENNReal.ofReal_le_ofReal (hB _ _)
  have hfin' (q : (L → ℝ) × (L → ℝ)) : ∫⁻ p, G t₁ κ₁ q.1 p * G t₂ κ₂ q.2 p ∂ρ ≠ ∞ :=
    ((hfin q).trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hcS))
      ENNReal.ofReal_lt_top)).ne
  have hGp (T : S → ℝ) (κ : C → ℤ) (a : L → ℝ) : Measurable (G T κ a) :=
    (hGm T κ).comp (measurable_const.prodMk measurable_id)
  have h2 (q : (L → ℝ) × (L → ℝ)) : f (q.1 - q.2) = cS * ∫ p, F q p ∂ρ := by
    have hm := (hGp t₁ κ₁ q.1).mul (hGp t₂ κ₂ q.2)
    have hI : ∫ p, F q p ∂ρ = χ q.1 * conj (χ q.2) *
        ((∫⁻ p, G t₁ κ₁ q.1 p * G t₂ κ₂ q.2 p ∂ρ).toReal : ℂ) := by
      rw [← integral_toReal (f := fun p ↦ G t₁ κ₁ q.1 p * G t₂ κ₂ q.2 p) hm.aemeasurable
          (ae_lt_top hm (hfin' q)), ← integral_complex_ofReal,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      simp only [F, map_mul, Complex.conj_ofReal, ENNReal.toReal_mul, Complex.ofReal_mul]
      ring
    rw [hI]
    simp only [f, hχ, hGG q, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcS.le, Complex.ofReal_mul]
    ring
  -- the split integrand is integrable on the potentials of both halves and the auxiliary point
  have hν : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_pi_Ioc]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hFm : Measurable (Function.uncurry F) := by
    have h₁ : Measurable fun x : ((L → ℝ) × (L → ℝ)) × ((S → ℝ) × (C → ℤ)) ↦
        χ x.1.1 * ((G t₁ κ₁ x.1.1 x.2).toReal : ℂ) :=
      (hχm.measurable.comp measurable_fst.fst).mul (Complex.measurable_ofReal.comp
        ((hGm t₁ κ₁).comp (measurable_fst.fst.prodMk measurable_snd)).ennreal_toReal)
    have h₂ : Measurable fun x : ((L → ℝ) × (L → ℝ)) × ((S → ℝ) × (C → ℤ)) ↦
        χ x.1.2 * ((G t₂ κ₂ x.1.2 x.2).toReal : ℂ) :=
      (hχm.measurable.comp measurable_fst.snd).mul (Complex.measurable_ofReal.comp
        ((hGm t₂ κ₂).comp (measurable_fst.snd.prodMk measurable_snd)).ennreal_toReal)
    exact h₁.mul (Complex.continuous_conj.measurable.comp h₂)
  have hFi : Integrable (Function.uncurry F) ((ν.prod ν).prod ρ) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    have hle (x : ((L → ℝ) × (L → ℝ)) × ((S → ℝ) × (C → ℤ))) :
        ‖Function.uncurry F x‖ₑ ≤ G t₁ κ₁ x.1.1 x.2 * G t₂ κ₂ x.1.2 x.2 := by
      have hn : ‖Function.uncurry F x‖ =
          (G t₁ κ₁ x.1.1 x.2).toReal * (G t₂ κ₂ x.1.2 x.2).toReal := by
        simp only [Function.uncurry, F, norm_mul, RCLike.norm_conj, hχn, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      rw [← ofReal_norm, hn, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    have hGGm : Measurable fun x : ((L → ℝ) × (L → ℝ)) × ((S → ℝ) × (C → ℤ)) ↦
        G t₁ κ₁ x.1.1 x.2 * G t₂ κ₂ x.1.2 x.2 :=
      ((hGm t₁ κ₁).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hGm t₂ κ₂).comp (measurable_fst.snd.prodMk measurable_snd))
    calc ∫⁻ x, ‖Function.uncurry F x‖ₑ ∂((ν.prod ν).prod ρ)
        ≤ ∫⁻ x, G t₁ κ₁ x.1.1 x.2 * G t₂ κ₂ x.1.2 x.2 ∂((ν.prod ν).prod ρ) := lintegral_mono hle
      _ = ∫⁻ q, ∫⁻ p, G t₁ κ₁ q.1 p * G t₂ κ₂ q.2 p ∂ρ ∂(ν.prod ν) :=
          lintegral_prod _ hGGm.aemeasurable
      _ ≤ ∫⁻ _q, (ENNReal.ofReal cS)⁻¹ * ENNReal.ofReal B ∂(ν.prod ν) := lintegral_mono hfin
      _ < ∞ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
            (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hcS)) ENNReal.ofReal_lt_top)
            (measure_lt_top _ _)
  -- Fubini, and each half integrates its own potential
  have h3 (p : (S → ℝ) × (C → ℤ)) : ∫ q, F q p ∂(ν.prod ν) =
      chargedGram r D₁ D₂ c t₁ κ₁ p.1 p.2 * conj (chargedGram r D₁ D₂ c t₂ κ₂ p.1 p.2) := by
    rw [integral_prod_mul (fun a ↦ χ a * ((G t₁ κ₁ a p).toReal : ℂ))
      (fun a ↦ conj (χ a * ((G t₂ κ₂ a p).toReal : ℂ))), integral_conj]
    rfl
  rw [h1]
  simp_rw [h2]
  rw [integral_const_mul, integral_integral_swap hFi]
  simp_rw [h3]
  rw [Complex.real_smul]
  push_cast
  ring

/-! ### Bounds on the weight of the cut cells and on the Gram vectors -/

/-- **The weight of the cut cells integrates in norm to at most `(2 + √(2π)/r)^{#S} r^{#L}`**,
uniformly in the backgrounds and the charge, over a period box of the cut-link potentials and all
fluxes. -/
theorem lintegral_enorm_crossingIntegrand_le (hr : 0 < r) (t₀ : ℝ) (D₁ : Matrix S L ℤ)
    (D₂ : Matrix C S ℤ) (c : L → ℤ) (t : S → ℝ) (κ : C → ℤ) :
    ∫⁻ ξ, ‖crossingIntegrand r D₁ D₂ c t κ ξ‖ₑ
        ∂(volume.restrict (univ.pi fun _ : L ↦ Ioc t₀ (t₀ + r))).prod Measure.count ≤
      ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card S * ENNReal.ofReal r ^ Fintype.card L := by
  classical
  set ν : Measure (L → ℝ) := volume.restrict (univ.pi fun _ : L ↦ Ioc t₀ (t₀ + r)) with hν_def
  set D : Matrix S L ℝ := D₁.map (Int.cast : ℤ → ℝ)
  set g : (L → ℝ) × (S → ℤ) → ℝ≥0∞ := fun ξ ↦
    if κ + D₂ *ᵥ ξ.2 = 0 then ∏ σ, ENNReal.ofReal (exp (-((t + D *ᵥ ξ.1) σ +
      r * ξ.2 σ) ^ 2 / 2)) else 0 with hg
  have hgt (ξ : (L → ℝ) × (S → ℤ)) : g ξ ≠ ∞ := by
    simp only [hg]
    split_ifs
    · exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have hcw (ξ : (L → ℝ) × (S → ℤ)) : ‖crossingIntegrand r D₁ D₂ c t κ ξ‖ₑ = g ξ := by
    rw [crossingIntegrand_eq, ← ofReal_norm, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hgt ξ)]
  have hgm : Measurable g := by
    refine measurable_from_prod_countable_left fun z ↦ ?_
    simp only [hg]
    refine Measurable.ite (MeasurableSet.const _) (Finset.measurable_prod _ fun σ _ ↦ ?_)
      measurable_const
    have hc : Continuous fun a : L → ℝ ↦ (t + D *ᵥ a) σ :=
      (continuous_apply σ).comp (continuous_const.add (continuous_const.matrix_mulVec
        continuous_id))
    exact ENNReal.measurable_ofReal.comp (measurable_exp.comp
      (((hc.measurable.add measurable_const).pow_const 2).neg.div_const 2))
  have hsum (a : L → ℝ) : ∑' z, g (a, z) = crossingWeight r D₂ (t + D *ᵥ a) κ := rfl
  calc ∫⁻ ξ, ‖crossingIntegrand r D₁ D₂ c t κ ξ‖ₑ ∂(ν.prod Measure.count)
      = ∫⁻ a, crossingWeight r D₂ (t + D *ᵥ a) κ ∂ν := by
        simp_rw [hcw]
        rw [lintegral_prod _ hgm.aemeasurable]
        simp_rw [lintegral_count, hsum]
    _ ≤ ∫⁻ _, ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card S ∂ν :=
        lintegral_mono fun a ↦ crossingWeight_le hr _ _ _
    _ = _ := by
        rw [lintegral_const, hν_def, Measure.restrict_apply_univ, Real.volume_pi_Ioc]
        simp [Finset.prod_const, Finset.card_univ]

/-- **The Gaussians of the integer fluxes at an auxiliary point sum to at most
`(2 + √π / r)^{#S}`**, uniformly. -/
theorem tsum_gramTerm_le (hr : 0 < r) (t s : S → ℝ) :
    ∑' z : S → ℤ, gramTerm r t z s ≤ ENNReal.ofReal (2 + √π / r) ^ Fintype.card S := by
  calc ∑' z : S → ℤ, gramTerm r t z s
      = ∏ σ, ∑' j : ℤ, ENNReal.ofReal (exp (-(t σ + r * j - s σ) ^ 2)) :=
        ENNReal.tsum_pi_prod_eq_prod_tsum fun σ (j : ℤ) ↦
          ENNReal.ofReal (exp (-(t σ + r * j - s σ) ^ 2))
    _ ≤ ∏ _σ : S, ENNReal.ofReal (2 + √π / r) := by
        refine Finset.prod_le_prod fun σ _ ↦ ?_
        have h := ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le one_pos hr (t σ - s σ)
        have h3 : ∀ j : ℤ, -1 * (t σ - s σ + r * j) ^ 2 = -(t σ + r * j - s σ) ^ 2 :=
          fun j ↦ by ring
        simpa only [div_one, h3] using h
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-- **The Gram vectors of one half summed over the integer variable** are the Gaussians of all
the integer fluxes: each flux contributes to one value of `κ + D z`. -/
theorem tsum_crossingGram (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) (s : S → ℝ) :
    ∑' w, crossingGram r D t κ s w = ∑' z : S → ℤ, gramTerm r t z s := by
  classical
  simp only [crossingGram]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z ↦ (tsum_eq_single (κ + D *ᵥ z) fun w hw ↦ ?_).trans ?_
  · exact ite_eq_right (Ne.symm hw)
  · exact ite_eq_left rfl

/-- **The Gram vectors of the crossing weight are bounded**, uniformly. -/
theorem crossingGram_le (hr : 0 < r) (D : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ) (s : S → ℝ)
    (w : C → ℤ) : crossingGram r D t κ s w ≤ ENNReal.ofReal (2 + √π / r) ^ Fintype.card S :=
  (ENNReal.le_tsum w).trans ((tsum_crossingGram D t κ s).le.trans (tsum_gramTerm_le hr t s))

variable (r) in
/-- **The envelope of the Gram vectors of the charged crossing**: the integral over the cut-link
potentials of the Gram vectors of the crossing weight. It bounds the charged Gram vectors of every
charge (`enorm_chargedGram_le_gramEnvelope`). -/
noncomputable def gramEnvelope (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (t : S → ℝ) (κ : C → ℤ)
    (s : S → ℝ) (w : C → ℤ) : ℝ≥0∞ :=
  ∫⁻ a in univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r),
    crossingGram r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) κ s w

/-- **The envelope bounds the charged Gram vectors**, whatever the charge. -/
theorem enorm_chargedGram_le_gramEnvelope (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (c : L → ℤ)
    (t : S → ℝ) (κ : C → ℤ) (s : S → ℝ) (w : C → ℤ) :
    ‖chargedGram r D₁ D₂ c t κ s w‖ₑ ≤ gramEnvelope r D₁ D₂ t κ s w := by
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun a ↦ ?_)
  rw [← ofReal_norm, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- **The envelope of the Gram vectors is bounded**: `≤ (2 + √π / r)^{#S} r^{#L}`, uniformly in
the backgrounds. -/
theorem gramEnvelope_le (hr : 0 < r) (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (t : S → ℝ)
    (κ : C → ℤ) (s : S → ℝ) (w : C → ℤ) :
    gramEnvelope r D₁ D₂ t κ s w ≤
      ENNReal.ofReal (2 + √π / r) ^ Fintype.card S * ENNReal.ofReal r ^ Fintype.card L := by
  refine (setLIntegral_mono measurable_const fun a _ ↦ crossingGram_le hr _ _ _ _ _).trans ?_
  rw [setLIntegral_const, Real.volume_pi_Ioc]
  simp [Finset.prod_const, Finset.card_univ]

/-- **The envelope of the Gram vectors is integrable**:
`∫ Ψ ≤ r^{#S} (2 + √π / r)^{#S} r^{#L}` over `(0, r]^S × ℤ^C`, uniformly in the backgrounds. -/
theorem lintegral_gramEnvelope_le (hr : 0 < r) (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ)
    (t : S → ℝ) (κ : C → ℤ) :
    ∫⁻ p, gramEnvelope r D₁ D₂ t κ p.1 p.2
        ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count ≤
      ENNReal.ofReal r ^ Fintype.card S *
        (ENNReal.ofReal (2 + √π / r) ^ Fintype.card S * ENNReal.ofReal r ^ Fintype.card L) := by
  set ν : Measure (L → ℝ) := volume.restrict (univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r))
  set D : Matrix S L ℝ := D₁.map (Int.cast : ℤ → ℝ)
  set B := ENNReal.ofReal (2 + √π / r) ^ Fintype.card S
  have hm (s : S → ℝ) (w : C → ℤ) :
      Measurable fun a : L → ℝ ↦ crossingGram r D₂ (t + D *ᵥ a) κ s w :=
    (measurable_crossingGram_joint (r := r) D₂ κ).comp
      ((Continuous.measurable (by fun_prop : Continuous fun a : L → ℝ ↦ t + D *ᵥ a)).prodMk
        (measurable_const : Measurable fun _ : L → ℝ ↦ (s, w)))
  have hs (s : S → ℝ) : ∫⁻ w, gramEnvelope r D₁ D₂ t κ s w ∂Measure.count ≤
      B * ENNReal.ofReal r ^ Fintype.card L := by
    rw [lintegral_count]
    unfold gramEnvelope
    rw [← lintegral_tsum fun w ↦ (hm s w).aemeasurable]
    simp_rw [tsum_crossingGram]
    refine (lintegral_mono fun a ↦ tsum_gramTerm_le hr _ s).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_pi_Ioc]
    rw [show -(r / 2) + r - -(r / 2) = r by ring, Finset.prod_const, Finset.card_univ]
  calc ∫⁻ p, gramEnvelope r D₁ D₂ t κ p.1 p.2
        ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count
      ≤ ∫⁻ s, ∫⁻ w, gramEnvelope r D₁ D₂ t κ s w ∂Measure.count
          ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)) := lintegral_prod_le _
    _ ≤ ∫⁻ _, B * ENNReal.ofReal r ^ Fintype.card L
          ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)) := lintegral_mono hs
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_pi_Ioc, mul_comm]
        simp [Finset.prod_const, Finset.card_univ]

/-- **The envelope of the Gram vectors is square integrable**, uniformly in the backgrounds:
`∫ Ψ² ≤ M · r^{#S} M`, `M = (2 + √π / r)^{#S} r^{#L}` its bound (`gramEnvelope_le`). -/
theorem lintegral_gramEnvelope_sq_le (hr : 0 < r) (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ)
    (t : S → ℝ) (κ : C → ℤ) :
    ∫⁻ p, gramEnvelope r D₁ D₂ t κ p.1 p.2 ^ 2
        ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count ≤
      ENNReal.ofReal (2 + √π / r) ^ Fintype.card S * ENNReal.ofReal r ^ Fintype.card L *
        (ENNReal.ofReal r ^ Fintype.card S *
          (ENNReal.ofReal (2 + √π / r) ^ Fintype.card S * ENNReal.ofReal r ^ Fintype.card L)) := by
  set M := ENNReal.ofReal (2 + √π / r) ^ Fintype.card S * ENNReal.ofReal r ^ Fintype.card L
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  calc ∫⁻ p, gramEnvelope r D₁ D₂ t κ p.1 p.2 ^ 2
        ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count
      ≤ ∫⁻ p, M * gramEnvelope r D₁ D₂ t κ p.1 p.2
          ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count :=
        lintegral_mono fun p ↦ by
          rw [sq]
          exact mul_le_mul_left (gramEnvelope_le hr D₁ D₂ t κ p.1 p.2) _
    _ = M * ∫⁻ p, gramEnvelope r D₁ D₂ t κ p.1 p.2
          ∂(volume.restrict (univ.pi fun _ : S ↦ Ioc 0 r)).prod Measure.count :=
        lintegral_const_mul' _ _ hM
    _ ≤ _ := mul_le_mul_right (lintegral_gramEnvelope_le hr D₁ D₂ t κ) _

/-! ### Measurability -/

/-- **The weight of the cut cells is jointly measurable** in the backgrounds and the cut
variables. -/
theorem measurable_crossingIntegrand (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (c : L → ℤ) :
    Measurable fun x : ((S → ℝ) × (C → ℤ)) × ((L → ℝ) × (S → ℤ)) ↦
      crossingIntegrand r D₁ D₂ c x.1.1 x.1.2 x.2 := by
  classical
  have h : Measurable fun y : ((S → ℝ) × (L → ℝ)) × ((C → ℤ) × (S → ℤ)) ↦
      crossingIntegrand r D₁ D₂ c y.1.1 y.2.1 (y.1.2, y.2.2) := by
    refine measurable_from_prod_countable_left fun kz ↦ Continuous.measurable ?_
    have hχ : Continuous fun x : (S → ℝ) × (L → ℝ) ↦
        (Circle.exp (2 * π / r * ∑ b, c b * x.2 b) : ℂ) := by fun_prop
    by_cases hc : kz.1 + D₂ *ᵥ kz.2 = 0
    · have hσ (σ : S) : Continuous fun x : (S → ℝ) × (L → ℝ) ↦
          (x.1 + D₁.map (Int.cast : ℤ → ℝ) *ᵥ x.2) σ :=
        (continuous_apply σ).comp (continuous_fst.add (continuous_const.matrix_mulVec
          continuous_snd))
      simp only [crossingIntegrand, hc, ↓reduceIte]
      exact hχ.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_finsetSum _ fun σ _ ↦ ((hσ σ).add continuous_const).pow 2).neg.div_const
          2)))
    · simp only [crossingIntegrand, hc, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      exact continuous_const
  refine h.comp (f := fun x : ((S → ℝ) × (C → ℤ)) × ((L → ℝ) × (S → ℤ)) ↦
    ((x.1.1, x.2.1), (x.1.2, x.2.2))) ?_
  fun_prop

/-- **The Gram vectors of the charged crossing are jointly measurable** in the backgrounds and the
auxiliary point. -/
theorem measurable_chargedGram (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) (c : L → ℤ) :
    Measurable fun y : ((S → ℝ) × (S → ℝ)) × ((C → ℤ) × (C → ℤ)) ↦
      chargedGram r D₁ D₂ c y.1.1 y.2.1 y.1.2 y.2.2 := by
  set D : Matrix S L ℝ := D₁.map (Int.cast : ℤ → ℝ)
  refine measurable_from_prod_countable_left fun kw ↦ ?_
  have hf : Measurable fun x : ((S → ℝ) × (S → ℝ)) × (L → ℝ) ↦
      (Circle.exp (2 * π / r * ∑ b, c b * x.2 b) : ℂ) *
        ((crossingGram r D₂ (x.1.1 + D *ᵥ x.2) kw.1 x.1.2 kw.2).toReal : ℂ) := by
    have hg := (measurable_crossingGram_joint (r := r) D₂ kw.1).comp
      ((Continuous.measurable (by fun_prop : Continuous fun x : ((S → ℝ) × (S → ℝ)) × (L → ℝ) ↦
        x.1.1 + D *ᵥ x.2)).prodMk (measurable_fst.snd.prodMk
          (measurable_const : Measurable fun _ : ((S → ℝ) × (S → ℝ)) × (L → ℝ) ↦ kw.2)))
    exact (Continuous.measurable (by fun_prop)).mul (Complex.measurable_ofReal.comp
      hg.ennreal_toReal)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict
    (univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r)))).measurable

/-- **The envelope of the Gram vectors is jointly measurable** in the backgrounds and the
auxiliary point. -/
theorem measurable_gramEnvelope (D₁ : Matrix S L ℤ) (D₂ : Matrix C S ℤ) :
    Measurable fun y : ((S → ℝ) × (S → ℝ)) × ((C → ℤ) × (C → ℤ)) ↦
      gramEnvelope r D₁ D₂ y.1.1 y.2.1 y.1.2 y.2.2 := by
  set D : Matrix S L ℝ := D₁.map (Int.cast : ℤ → ℝ)
  refine measurable_from_prod_countable_left fun kw ↦ ?_
  have hf : Measurable fun x : ((S → ℝ) × (S → ℝ)) × (L → ℝ) ↦
      crossingGram r D₂ (x.1.1 + D *ᵥ x.2) kw.1 x.1.2 kw.2 :=
    (measurable_crossingGram_joint (r := r) D₂ kw.1).comp
      ((Continuous.measurable (by fun_prop : Continuous fun x : ((S → ℝ) × (S → ℝ)) × (L → ℝ) ↦
        x.1.1 + D *ᵥ x.2)).prodMk (measurable_fst.snd.prodMk
          (measurable_const : Measurable fun _ : ((S → ℝ) × (S → ℝ)) × (L → ℝ) ↦ kw.2)))
  exact hf.lintegral_prod_right'

end AbelianGauge
