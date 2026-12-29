/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimumGlobal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimumTaylor
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSecondJet
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimumPairing
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasisSpan

/-!
# The one-sided bound of the remainder `V` at the critical configuration

T. Bałaban, CMP 102 (1985), 277, (80), (87)–(89), (44), (55): at the objects of
`exists_linearizingMap_sub_regime_lift_of_rows`, the bounds that the one-sided bound of `V` reads.

* `separation_conditions_of_le`: the rate conditions of the current and kernel bounds through `H`;
* `exists_bounds_retainedLift_of_rows`: `‖D(x)‖ ≤ 4 C₂ ‖x‖²`, `‖H X‖ ≤ η ‖X‖`,
  `|𝒜′(0)(H X)| ≤ M α ∑_p s_p^{d-4} ‖X_p‖` and, from the kernel bound of `H` in the sum of squares
  (a premise), `∑_l ℓ⁻² ‖(H X)(l)‖² ≤ C_H ∑_p s_p^{d-4} ‖X_p‖²`, constants before the volume.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **The separation conditions of the current and kernel bounds through `H`**: for `d, λ ≥ 0`,
`δ > 0` and `ϱ ≥ 2 + (2 (d + 3) λ + 32 d λ) / δ`, the rate conditions at `ν = δ / 2` with the
exponent `d + 3` (current) and `d + 2` (kernel, with `b = δ`) hold. -/
theorem separation_conditions_of_le {d lg δ ϱ : ℝ} (hd : 0 ≤ d) (hlg : 0 ≤ lg) (hδ : 0 < δ)
    (hϱ : 2 + (2 * (d + 3) * lg + 32 * d * lg) / δ ≤ ϱ) :
    1 < ϱ ∧ δ / 2 + (d + 3) * (lg / (ϱ - 1)) ≤ δ ∧ δ / 2 + (d + 2) * (lg / (ϱ - 1)) ≤ δ ∧
      2 * d * lg ≤ δ / 2 / 2 * (ϱ - 1) ∧ lg / (ϱ - 1) ≤ δ / 2 ∧
      2 * d * lg ≤ δ / 2 / 4 / 2 * (ϱ - 1) := by
  have hq0 : 0 ≤ (2 * (d + 3) * lg + 32 * d * lg) / δ := div_nonneg (by positivity) hδ.le
  have ht : 0 < ϱ - 1 := by linarith
  have hXY : 2 * (d + 3) * lg + 32 * d * lg ≤ (ϱ - 2) * δ := by
    rw [← div_le_iff₀ hδ]; linarith
  have hmono : (ϱ - 2) * δ ≤ (ϱ - 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
  have hdl : 0 ≤ d * lg := mul_nonneg hd hlg
  have k3 : (d + 3) * (lg / (ϱ - 1)) ≤ δ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ht]; nlinarith
  have k2 : (d + 2) * (lg / (ϱ - 1)) ≤ δ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ht]; nlinarith
  have kθ : lg / (ϱ - 1) ≤ δ / 2 := by
    rw [div_le_iff₀ ht]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, ?_, kθ, ?_⟩ <;> nlinarith

/-- **The norm of `x - H D(x)`** (real inequality): `‖χ‖ ≤ ‖x‖ + ‖h‖`, `‖h‖ ≤ η ‖X‖`,
`‖X‖ ≤ 4 C₂ ‖x‖²` and `0 ≤ ‖x‖ ≤ 1` give `‖χ‖ ≤ (1 + 4 η C₂) ‖x‖`. -/
theorem le_one_add_mul_mul_of_le_add {χn xn hn Xn η C₂ : ℝ} (hxn0 : 0 ≤ xn) (hxn1 : xn ≤ 1)
    (hη : 0 ≤ η) (hC₂ : 0 ≤ C₂) (hχ : χn ≤ xn + hn) (hh : hn ≤ η * Xn)
    (hX : Xn ≤ 4 * C₂ * xn ^ 2) : χn ≤ (1 + 4 * η * C₂) * xn := by
  have h2 : xn ^ 2 ≤ xn := pow_le_of_le_one hxn0 hxn1 two_ne_zero
  have h1 : η * Xn ≤ η * (4 * C₂ * xn) :=
    mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hη
  linarith

/-- **The one-sided bound of the remainder from its five bounds** (real inequality): with
`Re V = V₀ + ½ P - J_h + ½ J_K` and `|V₀| ≤ C_τ ‖χ‖ n₂(χ)`, `P ≥ -a N₂ᵇ`, `N₂ᵇ ≤ C_c N₂`,
`|J_h| ≤ M α N₁`, `|J_K| ≤ M₂ α n₂ᵇ`, `N₁ ≤ C₁ n₂`, `n₂(h) ≤ C_H N₂`, `N₂ ≤ ‖X‖ N₁`,
`‖X‖ ≤ 4 C₂ ‖x‖²`, `‖χ‖ ≤ (1 + 4 η C₂) ‖x‖`, `n₂(χ) ≤ 2 n₂ + 2 n₂(h)`, `n₂ ≤ C_b n₂ᵇ ≤ C_b w` and
`‖x‖ ≤ 1`: `-(C_r ‖x‖ + C_α α) w ≤ Re V`, `C_r = C_τ (1 + 4 η C₂) (2 + 8 C_H C₂ C₁) C_b +
2 a C_c C₂ C₁ C_b`, `C_α = M C₁ C_b + M₂ / 2`. -/
theorem neg_mul_le_of_remainder_bounds
    {ReV V0 P Jh JK nx nbx w N1 N2 N2b Xn nh χn nχ xn α a Cτ Cc Cb C₁ C₂ CH M M₂ η : ℝ}
    (hxn0 : 0 ≤ xn) (hxn1 : xn ≤ 1) (hα : 0 ≤ α) (ha : 0 ≤ a) (hCτ : 0 ≤ Cτ) (hCc : 0 ≤ Cc)
    (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCH : 0 ≤ CH) (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂)
    (hη : 0 ≤ η) (hnχ0 : 0 ≤ nχ) (hnbx0 : 0 ≤ nbx) (hN10 : 0 ≤ N1)
    (hV : ReV = V0 + 1 / 2 * P - Jh + 1 / 2 * JK) (h1 : |V0| ≤ Cτ * χn * nχ)
    (h2 : -(a * N2b) ≤ P) (h3 : N2b ≤ Cc * N2) (h4 : |Jh| ≤ M * α * N1)
    (h5 : |JK| ≤ M₂ * α * nbx) (h6 : N1 ≤ C₁ * nx) (h7 : nh ≤ CH * N2) (h8 : N2 ≤ Xn * N1)
    (h9 : Xn ≤ 4 * C₂ * xn ^ 2) (h11 : χn ≤ (1 + 4 * η * C₂) * xn)
    (h12 : nχ ≤ 2 * nx + 2 * nh) (h13 : nx ≤ Cb * nbx) (h14 : nbx ≤ w) :
    -(((Cτ * (1 + 4 * η * C₂) * ((2 + 8 * CH * C₂ * C₁) * Cb) + 2 * a * Cc * C₂ * C₁ * Cb) * xn +
      (M * C₁ * Cb + M₂ / 2) * α) * w) ≤ ReV := by
  have hw0 : 0 ≤ w := hnbx0.trans h14
  have e1 : nx ≤ Cb * w := h13.trans (mul_le_mul_of_nonneg_left h14 hCb)
  have e2 : N1 ≤ C₁ * (Cb * w) := h6.trans (mul_le_mul_of_nonneg_left e1 hC₁)
  have e3 : Xn ≤ 4 * C₂ * xn :=
    h9.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hxn0 hxn1 two_ne_zero) (by positivity))
  have e4 : N2 ≤ (4 * C₂ * xn) * (C₁ * (Cb * w)) :=
    h8.trans (mul_le_mul e3 e2 hN10 (by positivity))
  have e5 : N2b ≤ Cc * ((4 * C₂ * xn) * (C₁ * (Cb * w))) :=
    h3.trans (mul_le_mul_of_nonneg_left e4 hCc)
  have e6 : -(a * (Cc * ((4 * C₂ * xn) * (C₁ * (Cb * w))))) ≤ P :=
    (neg_le_neg (mul_le_mul_of_nonneg_left e5 ha)).trans h2
  have e7 : Jh ≤ M * α * (C₁ * (Cb * w)) :=
    (le_abs_self Jh).trans (h4.trans (mul_le_mul_of_nonneg_left e2 (mul_nonneg hM hα)))
  have e8 : -(M₂ * α * w) ≤ JK :=
    (neg_le_neg (h5.trans (mul_le_mul_of_nonneg_left h14 (mul_nonneg hM₂ hα)))).trans
      (neg_abs_le JK)
  have e9 : nh ≤ CH * ((4 * C₂) * (C₁ * (Cb * w))) :=
    (h7.trans (mul_le_mul_of_nonneg_left e4 hCH)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hxn1) (by positivity))
      hCH)
  have e10 : nχ ≤ (2 + 8 * CH * C₂ * C₁) * Cb * w := by
    have k : 2 * nx + 2 * nh ≤ 2 * (Cb * w) + 2 * (CH * ((4 * C₂) * (C₁ * (Cb * w)))) := by
      linarith
    exact h12.trans (k.trans_eq (by ring))
  have e11 : |V0| ≤ Cτ * ((1 + 4 * η * C₂) * xn) * ((2 + 8 * CH * C₂ * C₁) * Cb * w) :=
    h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h11 hCτ) e10 hnχ0 (by positivity))
  have e12 := (neg_le_neg e11).trans (neg_abs_le V0)
  rw [hV]
  have k : -(((Cτ * (1 + 4 * η * C₂) * ((2 + 8 * CH * C₂ * C₁) * Cb) +
      2 * a * Cc * C₂ * C₁ * Cb) * xn + (M * C₁ * Cb + M₂ / 2) * α) * w) =
      -(Cτ * ((1 + 4 * η * C₂) * xn) * ((2 + 8 * CH * C₂ * C₁) * Cb * w)) +
        1 / 2 * -(a * (Cc * ((4 * C₂ * xn) * (C₁ * (Cb * w))))) -
        M * α * (C₁ * (Cb * w)) + 1 / 2 * -(M₂ * α * w) := by ring
  rw [k]
  linarith

/-- `∑ c ‖f - g‖² ≤ 2 ∑ c ‖f‖² + 2 ∑ c ‖g‖²` for weights `c ≥ 0`. -/
theorem sum_mul_sq_norm_sub_le {P V : Type*} [Fintype P] [SeminormedAddCommGroup V] (c : P → ℝ)
    (hc : ∀ p, 0 ≤ c p) (f g : P → V) :
    ∑ p, c p * ‖f p - g p‖ ^ 2 ≤ 2 * ∑ p, c p * ‖f p‖ ^ 2 + 2 * ∑ p, c p * ‖g p‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1 : ‖f p - g p‖ ^ 2 ≤ (‖f p‖ + ‖g p‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  have h2 : (‖f p‖ + ‖g p‖) ^ 2 ≤ 2 * ‖f p‖ ^ 2 + 2 * ‖g p‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f p‖ - ‖g p‖)]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (hc p)
  linarith

/-- `∑ₚ sₚ ‖Xₚ‖² ≤ ‖X‖ ∑ₚ sₚ ‖Xₚ‖` for weights `s ≥ 0` and the sup norm of `X`. -/
theorem sum_mul_sq_norm_le_norm_mul_sum {J E : Type*} [Fintype J] {R : J → Type*}
    [∀ j, Fintype (R j)] [SeminormedAddCommGroup E] (s : (Σ j, R j) → ℝ) (hs : ∀ p, 0 ≤ s p)
    (X : (j : J) → R j → E) :
    ∑ p : (Σ j, R j), s p * ‖X p.1 p.2‖ ^ 2 ≤ ‖X‖ * ∑ p : (Σ j, R j), s p * ‖X p.1 p.2‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h := (norm_le_pi_norm (X p.1) p.2).trans (norm_le_pi_norm X p.1)
  have h2 : ‖X p.1 p.2‖ ^ 2 ≤ ‖X‖ * ‖X p.1 p.2‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  calc s p * ‖X p.1 p.2‖ ^ 2 ≤ s p * (‖X‖ * ‖X p.1 p.2‖) := mul_le_mul_of_nonneg_left h2 (hs p)
    _ = ‖X‖ * (s p * ‖X p.1 p.2‖) := by ring

/-- **The coordinates in `b.ofSelfAdjoint` are bounded**: for weights `s ≥ 0`,
`∑ₚ sₚ ∑ᵢ ‖cᵢ(Yₚ)‖² ≤ #κ C_b² ∑ₚ sₚ ‖Yₚ‖²`, `C_b = ∑_c ‖coord c‖`. -/
theorem sum_mul_sum_sq_norm_ofSelfAdjoint_repr_le {A κ P : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Fintype κ] [Fintype P] (b : Module.Basis κ ℝ (selfAdjoint A))
    (s : P → ℝ) (hs : ∀ p, 0 ≤ s p) (Y : P → A) :
    ∑ p, s p * ∑ i, ‖b.ofSelfAdjoint.repr (Y p) i‖ ^ 2 ≤
      Fintype.card κ * (∑ c, ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c)‖) ^ 2 *
        ∑ p, s p * ‖Y p‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h : ∀ i, ‖b.ofSelfAdjoint.repr (Y p) i‖ ^ 2 ≤
      ((∑ c, ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c)‖) * ‖Y p‖) ^ 2 :=
    fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_ofSelfAdjoint_repr_le b (Y p) i) 2
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  calc s p * ∑ i, ‖b.ofSelfAdjoint.repr (Y p) i‖ ^ 2 ≤
        s p * (Fintype.card κ * ((∑ c, ‖LinearMap.toContinuousLinearMap
          (b.ofSelfAdjoint.coord c)‖) * ‖Y p‖) ^ 2) := mul_le_mul_of_nonneg_left h2 (hs p)
    _ = _ := by ring

/-- **The weighted norm on the real span of `b` by the coordinates**: if every value of `y` lies in
a submodule `𝔤` contained in the real span of `b`, then
`∑_l ℓ(l)⁻² ‖y(l)‖² ≤ (∑ᵢ ‖bᵢ‖²) ∑_{(x, μ, i)} ℓ(x)⁻² ‖cᵢ(y(x, μ))‖²`. -/
theorem sum_inv_layerScale_sq_mul_sq_norm_le_of_mem {ι A κ : Type*} [CStarAlgebra A] [Fintype κ]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis κ ℝ (selfAdjoint A)) {n L k : ℕ} [NeZero n]
    (Ω : ℕ → Finset (ι → ZMod n)) {𝔤 : Submodule ℝ A}
    (h𝔤 : 𝔤 ≤ Submodule.span ℝ (Set.range fun i ↦ (b i : A)))
    (y : LatticeLink (ι → ZMod n) ι → A) (hy : ∀ l, y l ∈ 𝔤) :
    ∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ * ‖y l‖ ^ 2 ≤ (∑ i, ‖(b i : A)‖ ^ 2) *
      ∑ r : ((ι → ZMod n) × ι) × κ, (layerScale L k Ω r.1.1 ^ 2)⁻¹ *
        ‖b.ofSelfAdjoint.repr (y ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 := by
  have hre : ∑ r : ((ι → ZMod n) × ι) × κ, (layerScale L k Ω r.1.1 ^ 2)⁻¹ *
        ‖b.ofSelfAdjoint.repr (y ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 =
      ∑ l : LatticeLink (ι → ZMod n) ι, (layerScale L k Ω l.site ^ 2)⁻¹ *
        ∑ i, ‖b.ofSelfAdjoint.repr (y l) i‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine (Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_).symm
    rw [Finset.mul_sum]
    rfl
  rw [hre, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have h := Module.Basis.sq_norm_le_mul_sum_sq_norm_ofSelfAdjoint_repr b (h𝔤 (hy l))
  calc (layerScale L k Ω l.site ^ 2)⁻¹ * ‖y l‖ ^ 2 ≤ (layerScale L k Ω l.site ^ 2)⁻¹ *
        ((∑ i, ‖(b i : A)‖ ^ 2) * ∑ i, ‖b.ofSelfAdjoint.repr (y l) i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 (sq_nonneg _))
    _ = _ := by ring

section Rows

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

include htr hb in
/-- **The bounds of the linearising map, of `H` and of the current through `H`** (T. Bałaban,
CMP 102 (1985), 277, (55), (44); CMP 99 (1985), 389, (3.126)): a REDUCTION to the kernel bound of
`H` in the sum of squares (`hN4`, the statement of
`sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay`). At the objects of
`exists_linearizingMap_sub_regime_lift_of_rows`, with constants before the volume: `4 L ≤ ϱ`,
`α ≤ 1`, `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `‖D(x)‖ ≤ 4 C₂ ‖x‖²` for `‖x‖ < r`, `‖H X‖ ≤ η ‖X‖`,
`|𝒜′(0)(H X)| ≤ M α ∑_p s_p^{d-4} ‖X_p‖` and `∑_l ℓ⁻² ‖(H X)(l)‖² ≤ C_H ∑_p s_p^{d-4} ‖X_p‖²`. -/
theorem exists_bounds_retainedLift_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (hN4 : ∀ (N K Mc : ℕ) [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K Mc ϱ Ω → 1 < ϱ →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A)
        (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ δ₀ : ℝ),
        0 ≤ B₀ →
        (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
        ∀ ν b' : ℝ, 0 < ν → ν + ((Fintype.card ι : ℝ) + 2) * (Real.log L / (ϱ - 1)) ≤ δ₀ →
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 0 < b' →
        Real.log L / (ϱ - 1) ≤ b' / 2 →
        2 * Fintype.card ι * Real.log L ≤ b' / 2 / 4 / 2 * (ϱ - 1) → b' ≤ δ₀ →
        ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2 ≤
            B₀ ^ 2 * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b' / 2)) *
                layerSumConst (Fintype.card ι) L (b' / 2 / 4)))) *
              (Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 2) *
                layerSumConst (Fintype.card ι) L ν) *
              ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
                ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ^ 2) :
    ∃ C₂ η M CH rs αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₂ ∧ 0 ≤ η ∧ 0 ≤ M ∧ 0 ≤ CH ∧ 0 < rs ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        4 * (L : ℝ) ≤ ϱ ∧ α ≤ 1 ∧
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
            α / layerScale L K Ω p.site ^ 2) ∧
        (∀ x : ScaledSup S, ‖x‖ < rs → ‖Dl x‖ ≤ 4 * C₂ * ‖x‖ ^ 2) ∧
        (∀ X, ‖retainedLift S b (retainedBonds L N K Ω) H₀ X‖ ≤ η * ‖X‖) ∧
        (∀ X, ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ X))‖ ≤
          M * α * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖) ∧
        (∀ X, ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, (layerScale L K Ω l.site ^ 2)⁻¹ *
            ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ X) l‖ ^ 2 ≤
          CH * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ^ 2) := by
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun C₂ h ↦ h.elim fun _C h ↦ h.elim fun rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨hμ, hB₀, hB₁, hη₀, hη₁, hC₂, -, hrc, hεc, hεJc, HC⟩ := HC
  have hδ0 : 0 < μ / 8 / 32 := div_pos (div_pos hμ (by norm_num)) (by norm_num)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  have hS2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2)
  have hS8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2 / 4)
  have hBJ : 0 ≤ B₀ + B₁ * εJc := add_nonneg hB₀ (mul_nonneg hB₁ hεJc.le)
  have hF1 : 0 ≤ (L : ℝ) * (2 * Fintype.card ι * (L * (1 + 2 / (μ / 8 / 32 / 2)) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 4))) := by positivity
  have hF2 : 0 ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 2) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) := by positivity
  have hF3 : 0 ≤ ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * (B₀ + B₁ * εJc) *
      Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) := by positivity
  refine ⟨C₂, η₀ + η₁ * εJc,
    ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * (B₀ + B₁ * εJc) *
      Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2),
    (B₀ + B₁ * εJc) ^ 2 * ((L : ℝ) * (2 * Fintype.card ι * (L * (1 + 2 / (μ / 8 / 32 / 2)) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 4)))) *
      ((Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2)),
    rc, min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)))),
    max ϱc (max (4 * L) (2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      32 * Fintype.card ι * Real.log L) / (μ / 8 / 32))), νc,
    hC₂, add_nonneg hη₀ (mul_nonneg hη₁ hεJc.le), hF3, by positivity, hrc,
    lt_min hεc (lt_min one_pos (div_pos hεJc hd1)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl
  have hαc : α ≤ εc := hαα.trans (min_le_left _ _)
  have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαJ : α ≤ εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱc : ϱc ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : 2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      32 * Fintype.card ι * Real.log L) / (μ / 8 / 32) ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  obtain ⟨hϱ1, hνδ3, hνδ2, hcond, hθ, hcondb⟩ :=
    separation_conditions_of_le (Nat.cast_nonneg (Fintype.card ι)) hlog hδ0 hϱ3
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJc := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) ≤ εJc := (le_div_iff₀ hd1).1 hαJ
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) := mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) := by ring
      _ ≤ εJc := h2
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα proj (C := ‖proj‖ + 1)
    (by linarith) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  have hsp := HC N K Mc hN ϱ Ω hΩ hϱc W α hα hαc hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS
  have hB₀' : 0 ≤ B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) :=
    add_nonneg hB₀ (mul_nonneg hB₁ hεJ0)
  have hBB : B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) ≤ B₀ + B₁ * εJc :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hJc hB₁)
  refine ⟨hϱ4, hαone, hWp, fun x hx ↦ (hsp.2.2.2.2.2.1 x (mem_ball_zero_iff.2 hx)).2.1,
    fun X ↦ ?_, fun X ↦ ?_, fun X ↦ ?_⟩
  · exact ((retainedLift S b (retainedBonds L N K Ω) H₀).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right (hsp.2.2.1.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hJc hη₁))) (norm_nonneg X))
  · rw [apply_toFun_eq_sum_apply_toFun_single S (retainedLift S b (retainedBonds L N K Ω) H₀) _ X,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    have hc :=
      norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet hΩ hϱ1
        S (retainedLift S b (retainedBonds L N K Ω) H₀) hB₀' hsp.2.2.2.1
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun x y ↦ htr x y) hα
        (fun _ _ ↦ le_rfl) hW (half_pos hδ0) hνδ3 hcond p (X p.1 p.2)
    have hK : 0 ≤ ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * α *
        Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
          layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) *
        (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖) := by
      positivity
    refine hc.trans ?_
    calc _ = (‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * α *
            Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
              layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) *
            (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖)) *
          (B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))) := by ring
      _ ≤ (‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * α *
            Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
              layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) *
            (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖)) *
          (B₀ + B₁ * εJc) := mul_le_mul_of_nonneg_left hBB hK
      _ = _ := by ring
  · have h4 := hN4 N K Mc hΩ hϱ1 S (retainedLift S b (retainedBonds L N K Ω) H₀) _ (μ / 8 / 32)
      hB₀' hsp.2.2.2.1 (μ / 8 / 32 / 2) (μ / 8 / 32) (half_pos hδ0) hνδ2 hcond hδ0 hθ hcondb
      le_rfl X
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun p _ ↦ by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB₀' hBB 2) hF1) hF2

include htr hb in
/-- **Reduction of the one-sided bound of `V` (80) at the critical configuration** (T. Bałaban,
CMP 102 (1985), 277, (80), (87)–(89), (44), (55); p. 299 states only a local minimum) **to the
kernel bound of `H` in the sum of squares (`hN4`), the bound `∑_p s_p^{d-4} ‖D(y)_p‖ ≤ C₁ n₂(y)`
of the linearising map (`hN5`) and the Taylor bound of the Wilson action by its plaquette
majorant (`hN6`)**: at the objects of `exists_linearizingMap_sub_regime_lift_of_rows`, with
constants before the volume, `-(C_r ‖x‖ + C_α α) w(x) ≤ Re V(x)` on the Hermitian points of the
kernel of the rows whose values lie in a submodule `𝔤` of the real span of `b`, `‖x‖ < r₁`.
Proof: `V = V₀(χ) + ½ P(h, h) - 𝒜′(0) h + ½ 𝒜′(0) K(x)` (the cross pairings vanish), and the
bounds `neg_mul_le_of_remainder_bounds` reads. -/
theorem exists_neg_le_re_remainder_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {𝔤 : Submodule ℝ A} (h𝔤 : 𝔤 ≤ Submodule.span ℝ (Set.range fun i ↦ (b i : A)))
    (hN4 : ∀ (N K Mc : ℕ) [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K Mc ϱ Ω → 1 < ϱ →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A)
        (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ δ₀ : ℝ),
        0 ≤ B₀ →
        (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
        ∀ ν b' : ℝ, 0 < ν → ν + ((Fintype.card ι : ℝ) + 2) * (Real.log L / (ϱ - 1)) ≤ δ₀ →
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 0 < b' →
        Real.log L / (ϱ - 1) ≤ b' / 2 →
        2 * Fintype.card ι * Real.log L ≤ b' / 2 / 4 / 2 * (ϱ - 1) → b' ≤ δ₀ →
        ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (H X) l‖ ^ 2 ≤
            B₀ ^ 2 * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b' / 2)) *
                layerSumConst (Fintype.card ι) L (b' / 2 / 4)))) *
              (Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 2) *
                layerSumConst (Fintype.card ι) L ν) *
              ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
                ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖X p.1 p.2‖ ^ 2)
    (hN5 : ∃ C₁ r₅ α₅ ϱ₅ : ℝ, ∃ ν₅ : ℕ, 0 ≤ C₁ ∧ 0 < r₅ ∧ 0 < α₅ ∧
    ∀ (N K Mc : ℕ) [NeZero N], ν₅ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₅ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₅ →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ y : ScaledSup S, ‖y‖ < r₅ →
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
              ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ ≤
            C₁ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun y l‖ ^ 2)
    (hN6 : ∀ (N K : ℕ) [NeZero N] (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      ‖weightedWilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
          (fun _ ↦ 1) W Z -
        weightedWilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
          (fun _ ↦ 1) W 0 -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 Z -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 Z Z‖ ≤
        ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ *
          ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            (‖(covPathGens (Pi.single · 1) W Z p.site (squareWord p)).sum‖ *
                ((covPathGens (Pi.single · 1) W Z p.site (squareWord p)).map (‖·‖)).sum ^ 2 +
              ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
                ((covPathGens (Pi.single · 1) W Z p.site (squareWord p)).map (‖·‖)).sum ^ 3 +
              ((covPathGens (Pi.single · 1) W Z p.site (squareWord p)).map (‖·‖)).sum ^ 4 *
                Real.exp ((covPathGens (Pi.single · 1) W Z p.site (squareWord p)).map
                  (‖·‖)).sum)) :
    ∃ Cr Cα r₁ α₁ ϱ₁ : ℝ, ∃ ν₁ : ℕ, 0 ≤ Cr ∧ 0 ≤ Cα ∧ 0 < r₁ ∧ 0 < α₁ ∧
    ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₁ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₁ →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          ∀ x : ScaledSup S, (∀ l, IsSelfAdjoint (T x l)) → (∀ l, T x l ∈ 𝔤) →
            (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ‖x‖ < r₁ → -((Cr * ‖x‖ + Cα * α) *
              (∑ r : ((ι → ZMod (towerSize L N K)) × ι) × κ, (layerScale L K Ω r.1.1 ^ 2)⁻¹ *
                ‖b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 +
              ∑ i, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)) *ᵥ
                fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) i‖ ^ 2)) ≤ (V x).re := by
  obtain ⟨C₁, r₅, α₅, ϱ₅, ν₅, hC₁, hr₅, hα₅, H5⟩ := hN5
  obtain ⟨C₂, η, M, CH, rs, αR, ϱR, νR, hC₂, hη, hM, hCH, hrs, hαR, HR⟩ :=
    exists_bounds_retainedLift_of_rows b τ htr hb hL ha proj hproj hN4
  obtain ⟨α₇, ϱ₇, ν₇, hα₇, H7⟩ :=
    exists_pairing_retainedLift_eq_zero_and_neg_le_re_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨r₈, α₈, ϱ₈, ν₈, hr₈, hα₈, H8⟩ :=
    exists_linearizingMap_retainedLift_star_covariantGrad b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  obtain ⟨M₂, α₃, ϱ₃, ν₃, hM₂, hα₃, H3⟩ :=
    exists_norm_star_dotProduct_secondJet_mulVec_le_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  obtain ⟨Cτ, hCτ⟩ : ∃ Cτ : ℝ, Cτ = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ *
      (4 * Fintype.card ι * (1408 * (L : ℝ) ^ 2 + 16384 * Real.exp 16)) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = Fintype.card κ *
      (∑ c, ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c)‖) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ i, ‖(b i : A)‖ ^ 2 := ⟨_, rfl⟩
  have hCτ0 : 0 ≤ Cτ := by rw [hCτ]; positivity
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  have h4η : 0 ≤ 4 * η * C₂ := mul_nonneg (mul_nonneg zero_le_four hη) hC₂
  have hden : 0 < 1 + 4 * η * C₂ := add_pos_of_pos_of_nonneg one_pos h4η
  have hCr0 : 0 ≤ Cτ * (1 + 4 * η * C₂) * ((2 + 8 * CH * C₂ * C₁) * Cb) +
      2 * a * Cc * C₂ * C₁ * Cb := by
    have h1 : 0 ≤ 2 + 8 * CH * C₂ * C₁ := by positivity
    have h2 : 0 ≤ 2 * a * Cc * C₂ * C₁ * Cb := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg hCτ0 hden.le) (mul_nonneg h1 hCb0)) h2
  have hCα0 : 0 ≤ M * C₁ * Cb + M₂ / 2 := by positivity
  refine ⟨Cτ * (1 + 4 * η * C₂) * ((2 + 8 * CH * C₂ * C₁) * Cb) + 2 * a * Cc * C₂ * C₁ * Cb,
    M * C₁ * Cb + M₂ / 2, min rs (min r₅ (min r₈ (1 / (1 + 4 * η * C₂)))),
    min αR (min α₅ (min α₇ (min α₈ α₃))), max ϱR (max ϱ₅ (max ϱ₇ (max ϱ₈ ϱ₃))),
    max νR (max ν₅ (max ν₇ (max ν₈ ν₃))), hCr0, hCα0,
    lt_min hrs (lt_min hr₅ (lt_min hr₈ (one_div_pos.2 hden))),
    lt_min hαR (lt_min hα₅ (lt_min hα₇ (lt_min hα₈ hα₃))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V x hx h𝔤x hQx hRx hxr
  obtain ⟨hνR, hν₅, hν₇, hν₈, hν₃⟩ : νR ≤ N ∧ ν₅ ≤ N ∧ ν₇ ≤ N ∧ ν₈ ≤ N ∧ ν₃ ≤ N := by
    simpa only [max_le_iff] using hN
  obtain ⟨hϱR, hϱ₅, hϱ₇, hϱ₈, hϱ₃⟩ : ϱR ≤ ϱ ∧ ϱ₅ ≤ ϱ ∧ ϱ₇ ≤ ϱ ∧ ϱ₈ ≤ ϱ ∧ ϱ₃ ≤ ϱ := by
    simpa only [max_le_iff] using hϱ
  obtain ⟨hαR', hα₅', hα₇', hα₈', hα₃'⟩ : α ≤ αR ∧ α ≤ α₅ ∧ α ≤ α₇ ∧ α ≤ α₈ ∧ α ≤ α₃ := by
    simpa only [le_min_iff] using hαα
  obtain ⟨hxrs, hxr5, hxr8, hxrd⟩ :
      ‖x‖ < rs ∧ ‖x‖ < r₅ ∧ ‖x‖ < r₈ ∧ ‖x‖ < 1 / (1 + 4 * η * C₂) := by
    simpa only [lt_min_iff] using hxr
  have hR := HR N K Mc hνR ϱ Ω hΩ hϱR W α hα hαR' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS
  have h5 := H5 N K Mc hν₅ ϱ Ω hΩ hϱ₅ W α hα hα₅' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS
  have h7 := H7 N K Mc hν₇ ϱ Ω hΩ hϱ₇ W α hα hα₇' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S P hP
  have h8 := H8 N K Mc hν₈ ϱ Ω hΩ hϱ₈ W α hα hα₈' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS
  have h3 := H3 N K Mc hν₃ ϱ Ω hΩ hϱ₃ W α hα hα₃' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS
  clear H5 HR H7 H8 H3
  subst hS
  have hxd : (1 + 4 * η * C₂) * ‖x‖ ≤ 1 := (le_div_iff₀' hden).1 hxrd.le
  have hxn1 : ‖x‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg x) (le_add_of_nonneg_right h4η)).trans hxd
  -- the coarse field `D(x)` is self-adjoint
  have hsx : star (ScaledSup.toFun x) = ScaledSup.toFun x := funext fun l ↦ (hx l).star_eq
  have hstar := h8.2.2 x hxr8
  rw [hsx, ScaledSup.ofFun_toFun] at hstar
  have hsa : ∀ j c, IsSelfAdjoint (Dl x j c) := fun j c ↦ (congrFun (congrFun hstar j) c).symm
  -- the cross pairings vanish and the form of `Δ_π` at `h`
  have hX7 := h7 (Dl x)
  have hcr := hX7.1 x hQx
  have hP2 := hX7.2 hsa
  -- the remainder in its four parts
  have hV := apply_eq_taylor_add_of_apply_apply_eq_zero (T := T) (Act := Act) (P := P)
    (h := fun B ↦ H (Dl B)) (K := fun B ↦ H (fderiv ℂ (fderiv ℂ Φ) 0 B B)) (V := V)
    (fun _ ↦ rfl) hcr.1 hcr.2
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = Act (T (x - H (Dl x))) - Act 0 -
      fderiv ℂ Act 0 (T (x - H (Dl x))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (x - H (Dl x))) (T (x - H (Dl x))) :=
    ⟨_, rfl⟩
  have h12 : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = 1 / 2 * z.re := fun z ↦ by simp [Complex.mul_re]
  have hReV : (V x).re = z₀.re + 1 / 2 * (P (T (H (Dl x))) (T (H (Dl x)))).re -
      (fderiv ℂ Act 0 (T (H (Dl x)))).re +
        1 / 2 * (fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re := by
    rw [hV, hz₀]
    simp only [Complex.add_re, Complex.sub_re, h12]
  -- the Taylor remainder `V₀(χ)`, `χ = x - H D(x)`
  have hχ1 := le_one_add_mul_mul_of_le_add (norm_nonneg x) hxn1 hη hC₂ (norm_sub_le x (H (Dl x)))
    (hR.2.2.2.2.1 (Dl x)) (hR.2.2.2.1 x hxrs)
  have hZ1 : ‖x - H (Dl x)‖ ≤ 1 := hχ1.trans hxd
  have h1 : |z₀.re| ≤ Cτ * ‖x - H (Dl x)‖ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (x - H (Dl x)) l‖ ^ 2 := by
    refine (Complex.abs_re_le_norm z₀).trans ?_
    rw [hz₀]
    refine (hN6 N K W (T (x - H (Dl x)))).trans ?_
    have h7' := sum_covPathGens_squareWord_terms_le hΩ hR.1 W hR.2.1 hR.2.2.1 (x - H (Dl x)) hZ1
    calc _ ≤ ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ *
          (4 * Fintype.card ι * (1408 * (L : ℝ) ^ 2 + 16384 * Real.exp 16) *
            ‖x - H (Dl x)‖ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun (x - H (Dl x)) l‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h7' (norm_nonneg _)
      _ = _ := by rw [hCτ]; ring
  -- the coordinates of `D(x)` and of `x`
  have hs0 : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      0 ≤ ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := fun p ↦
    zpow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _
  have h3' := sum_mul_sum_sq_norm_ofSelfAdjoint_repr_le b
    (fun p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4)) hs0 (fun p ↦ Dl x p.1 p.2)
  rw [← hCc] at h3'
  have h13 := sum_inv_layerScale_sq_mul_sq_norm_le_of_mem b (L := L) (k := K) Ω h𝔤
    (ScaledSup.toFun x) h𝔤x
  rw [← hCb] at h13
  -- the current part of `Δ₁`
  obtain ⟨Ξ, hΞ1, hΞ2⟩ := h3
  have h5' : |(fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re| ≤
      M₂ * α * ∑ r : ((ι → ZMod (towerSize L N K)) × ι) × κ, (layerScale L K Ω r.1.1 ^ 2)⁻¹ *
        ‖b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 := by
    rw [hΞ2 x hx]
    exact (Complex.abs_re_le_norm _).trans (hΞ1 _)
  exact neg_mul_le_of_remainder_bounds (norm_nonneg x) hxn1 hα ha.le hCτ0 hCc0 hCb0 hC₁ hC₂ hCH
    hM hM₂ hη (Finset.sum_nonneg fun l _ ↦ by positivity)
    (Finset.sum_nonneg fun r _ ↦ by positivity)
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hs0 p) (norm_nonneg (Dl x p.1 p.2))) hReV h1 hP2 h3'
    ((Complex.abs_re_le_norm _).trans (hR.2.2.2.2.2.1 (Dl x))) h5' (h5 x hxr5)
    (hR.2.2.2.2.2.2 (Dl x))
    (sum_mul_sq_norm_le_norm_mul_sum (fun p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4)) hs0 (Dl x))
    (hR.2.2.2.1 x hxrs) hχ1
    (sum_mul_sq_norm_sub_le (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      (layerScale L K Ω l.site ^ 2)⁻¹) (fun _ ↦ inv_nonneg.2 (sq_nonneg _))
      (ScaledSup.toFun x) (ScaledSup.toFun (H (Dl x)))) h13
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

end Rows

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.separation_conditions_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.separation_conditions_of_le

/-- info:
'LatticeGauge.Multiscale.le_one_add_mul_mul_of_le_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_one_add_mul_mul_of_le_add

/-- info:
'LatticeGauge.Multiscale.neg_mul_le_of_remainder_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.neg_mul_le_of_remainder_bounds

/-- info:
'LatticeGauge.Multiscale.sum_mul_sq_norm_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_mul_sq_norm_sub_le

/-- info:
'LatticeGauge.Multiscale.sum_mul_sq_norm_le_norm_mul_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_mul_sq_norm_le_norm_mul_sum

/-- info:
'LatticeGauge.Multiscale.sum_mul_sum_sq_norm_ofSelfAdjoint_repr_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_mul_sum_sq_norm_ofSelfAdjoint_repr_le

/-- info:
'LatticeGauge.Multiscale.sum_inv_layerScale_sq_mul_sq_norm_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_layerScale_sq_mul_sq_norm_le_of_mem

/-- info:
'LatticeGauge.Multiscale.exists_bounds_retainedLift_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_bounds_retainedLift_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_neg_le_re_remainder_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_neg_le_re_remainder_of_rows
