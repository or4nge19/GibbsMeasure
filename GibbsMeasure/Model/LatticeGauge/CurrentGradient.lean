/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl
public import GibbsMeasure.Model.LatticeGauge.PlaquetteCritical
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpDerivTrace

/-!
# The current is the gradient of the Wilson action

For a unitary gauge field `U`, a Lie-algebra-valued field `Y` (`Y(l)` self-adjoint) and a trace
`τ` (real, `τ (a b) = τ (b a)`, `τ (a⋆) = τ a`; `τ = re tr` on matrices, `reTrace`), the left
variation `exp (i t Y) U` (`twistField`) of Wilson's action `S(U) = ∑_p τ (1 - U_p)`
(`plaquetteAction` over all plaquettes) has derivative

  `d/dt S(exp (i t Y) U) |₀ = ξ³ ∑_l τ (Y(l) J_ξ(U)(l))`,

`J_ξ = current e proj ξ U` the current of T. Bałaban, CMP 109 (1987), (1.8), for any projection
`proj` with `τ (Y(l) proj z) = τ (Y(l) z)` (`proj = id`, or the trace-orthogonal projection onto
the Lie algebra containing `Y`): **the current is the gradient of the Wilson action** for the
trace pairing. This is research note rs19 (R5-3) at `A = 0` (where `E_0 = I`), and it is the
identification listed as owed in `RegularClass.lean`.

## Main statements

* `trace_mul_imaginaryPart`, `trace_I_smul_mul_star`: `τ (y ℑ w) = -τ (i y w)` and
  `τ (i y w⋆) = -τ (i y w)` for self-adjoint `y`.
* `hasDerivAt_coe_twistField`, `hasDerivAt_coe_twistField_inv`: the left variation of one link.
* `hasDerivAt_trace_one_sub_plaquetteHolonomy_twistField`: the derivative of one plaquette term
  is the sum, over its four links, of `τ (Y(l) ℑ W)` with `W` the plaquette loop started along `l`
  (a staple of `l`, `stapleWord`); positive and negative occurrences give the same form.
* `sum_plaquette_four_eq_sum_link_staple`: each link meets exactly two plaquettes per transverse
  direction, as the staples `±ν`; a reindexing for any summand vanishing on `ν = μ`.
* `hasDerivAt_plaquetteAction_twistField_current`: **the gradient identity**;
  `neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_current`: the same for the linearised-transport
  form of the first variation (`hasDerivAt_plaquetteAction_twistField`, `PlaquetteCritical.lean`);
  `hasDerivAt_plaquetteAction_twistField_current_reTrace`: its witness for `U(n)`, `τ = re tr`, with
  `reTrace_star` (`re tr (F⋆) = re tr F`) and `reTrace_mul_comm`.

**At a general increment and background** (rs19 (R5-3), `D S(A)[h] = ⟨E_A h, 𝒥_c(V_A)⟩`,
`∇ S(A) = E_Aᵀ 𝒥_c(V_A)`, `V_A = exp (i A) W`) for the holomorphic action `wilsonActionC e τ W` of
`exp (i Z) W` (`W` in a group `Γ` acting on `A`: unitary or units) and a complex trace:

* `hasDerivAt_coe_inv_of_hasDerivAt_coe`, `hasDerivAt_wilsonTerm_units`: one holomorphic plaquette
  term `τ 1 - (τ W + τ W⁻¹) / 2` under left variations `δV = i a V` of unit links;
  `hasDerivAt_sum_wilsonTerm_units_current`: the sum is `ξ³ ∑_l τ (a(l) 𝐉_ξ(V)(l))`,
  `𝐉_ξ = current` at `Aˣ`-valued configurations;
* `hasDerivAt_wilsonActionC_add_smul`:
  `d/dt S(Z + t h) |₀ = ξ³ ∑_l τ (E_Z h(l) 𝐉_ξ(exp (i Z) W)(l))`
  with `E_Z h = D exp(i Z)[h] e^{-i Z}` (the Dyson map `NormedSpace.expDeriv`);
  `fderiv_wilsonActionC_apply`: the complex derivative is
  `ξ³ ∑_l τ (h(l) E_{-Z} 𝐉_ξ(exp (i Z) W)(l))`
  (`E_Zᵀ = E_{-Z}`, `NormedSpace.trace_expDeriv_mul_exp_neg_mul`); witness
  `fderiv_wilsonActionC_apply_trace` (matrices, `τ = tr`).

The scaled cubic-force bound (R5-7) and its derivative (R5-8) at a background are
`norm_cubicWilsonForce_smul_le`, `norm_fderiv_cubicWilsonForce_smul_le` (`CubicWilsonForce.lean`).
-/

@[expose] public section

open Complex Finset ComplexStarModule

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Traces against imaginary parts -/

section Trace

variable (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
include hτ hτs

/-- `τ (i y w⋆) = -τ (i y w)` for self-adjoint `y`. -/
theorem trace_I_smul_mul_star {y : A} (hy : IsSelfAdjoint y) (w : A) :
    τ (I • (y * star w)) = -τ (I • (y * w)) := by
  rw [← hτs, star_smul, star_mul, star_star, hy.star_eq, Complex.star_def, Complex.conj_I,
    neg_smul, map_neg, ← smul_mul_assoc, hτ, mul_smul_comm]

/-- `τ (y ℑ w) = -τ (i y w)` for self-adjoint `y`, `ℑ w = (w - w⋆) / 2i`. -/
theorem trace_mul_imaginaryPart {y : A} (hy : IsSelfAdjoint y) (w : A) :
    τ (y * (ℑ w : A)) = -τ (I • (y * w)) := by
  rw [imaginaryPart_apply_coe, mul_smul_comm, mul_smul_comm, smul_comm, map_smul, mul_sub,
    smul_sub, map_sub, neg_smul, neg_smul, map_neg, map_neg,
    trace_I_smul_mul_star τ hτ hτs hy w]
  rw [smul_eq_mul]
  ring

end Trace

/-- `re tr (F⋆) = re tr F`: the witness of `τ ∘ star = τ` for `reTrace`. -/
theorem reTrace_star {n : Type*} [Fintype n] (F : Matrix n n ℂ) :
    reTrace n (star F) = reTrace n F := by
  rw [reTrace_apply, reTrace_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
    Complex.star_def, Complex.conj_re]

section Variation

variable [AddCommGroup X] (U : LatticeLink X ι → unitary A)
  (Y : LatticeLink X ι → selfAdjoint A)

/-- **The left variation of one link**: `d/dt exp (i t Y(l)) U(l) |₀ = i Y(l) U(l)`. -/
theorem hasDerivAt_coe_twistField (l : LatticeLink X ι) :
    HasDerivAt (fun t : ℝ ↦ ((twistField U (t • Y) l : unitary A) : A))
      ((I • (Y l : A)) * (U l : A)) 0 := by
  simpa [stepTransport, stepTransportDeriv] using
    hasDerivAt_stepTransport_twistField U (fun _ ↦ (0 : X)) Y l.site (l.dir, true)

/-- The left variation of the inverse of one link: `d/dt (exp (i t Y(l)) U(l))⁻¹ |₀ =
-U(l)⋆ i Y(l)`. -/
theorem hasDerivAt_coe_twistField_inv (l : LatticeLink X ι) :
    HasDerivAt (fun t : ℝ ↦ (((twistField U (t • Y) l)⁻¹ : unitary A) : A))
      (-(star (U l : A) * (I • (Y l : A)))) 0 := by
  have h := hasDerivAt_stepTransport_twistField U (fun _ ↦ (0 : X)) Y l.site (l.dir, false)
  simp only [stepTransport, stepTransportDeriv, Bool.false_eq_true, ↓reduceIte, sub_zero] at h
  refine h.congr_deriv ?_
  rw [unitaryConj_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
  have hu : (U l : A) * star (U l : A) = 1 := Unitary.mul_star_self_of_mem (U l).2
  simp only [smul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hu, mul_one]

/-- **The variation of one plaquette term**: for the plaquette `p = (x; μ < ν)` with links
`a = ⟨x, μ⟩`, `b = ⟨x + e μ, ν⟩`, `c = ⟨x + e ν, μ⟩`, `d = ⟨x, ν⟩`,
`d/dt τ (1 - U_p(exp (i t Y) U)) |₀ = ∑ τ (Y(l) ℑ W_l)` over the four links, `W_l` the plaquette
loop read from the start of `l` along `l` first: the staples `(μ, ν, +)` at `x`, `(ν, μ, -)` at
`x + e μ`, `(μ, ν, -)` at `x + e ν` and `(ν, μ, +)` at `x`. A negative occurrence gives
`τ (i Y W⁻¹) = τ (Y ℑ W)` as a positive one gives `-τ (i Y W) = τ (Y ℑ W)`. -/
theorem hasDerivAt_trace_one_sub_plaquetteHolonomy_twistField [LinearOrder ι] (e : ι → X)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (p : LatticePlaquette X ι) :
    HasDerivAt (fun t : ℝ ↦
        τ (1 - ((plaquetteHolonomy e (twistField U (t • Y)) p : unitary A) : A)))
      (τ ((Y ⟨p.site, p.dir1⟩ : A) *
          (ℑ ((pathHolonomy e U p.site (stapleWord p.dir1 p.dir2 true) : unitary A) : A) : A)) +
        τ ((Y ⟨p.site + e p.dir1, p.dir2⟩ : A) * (ℑ ((pathHolonomy e U (p.site + e p.dir1)
          (stapleWord p.dir2 p.dir1 false) : unitary A) : A) : A)) +
        τ ((Y ⟨p.site + e p.dir2, p.dir1⟩ : A) * (ℑ ((pathHolonomy e U (p.site + e p.dir2)
          (stapleWord p.dir1 p.dir2 false) : unitary A) : A) : A)) +
        τ ((Y ⟨p.site, p.dir2⟩ : A) *
          (ℑ ((pathHolonomy e U p.site (stapleWord p.dir2 p.dir1 true) : unitary A) : A) : A)))
      0 := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  dsimp only
  have hrot : ∀ u w : A, τ (I • (u * w)) = τ (I • (w * u)) := fun u w ↦ by
    rw [← smul_mul_assoc, hτ, mul_smul_comm]
  have hc (u : unitary A) : (((u⁻¹ : unitary A)) : A) = star (u : A) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have S1 : ((pathHolonomy e U x (stapleWord μ ν true) : unitary A) : A) =
      U ⟨x, μ⟩ * U ⟨x + e μ, ν⟩ * star (U ⟨x + e ν, μ⟩ : A) * star (U ⟨x, ν⟩ : A) := by
    rw [(pathHolonomy_stapleWord e U x μ ν).1, squareHolonomy]
    simp only [Submonoid.coe_mul, hc]
  have S2 : ((pathHolonomy e U (x + e μ) (stapleWord ν μ false) : unitary A) : A) =
      U ⟨x + e μ, ν⟩ * star (U ⟨x + e ν, μ⟩ : A) * star (U ⟨x, ν⟩ : A) * U ⟨x, μ⟩ := by
    rw [pathHolonomy_stapleWord_false_eq, show x + e μ + e ν - e μ = x + e ν by abel,
      add_sub_cancel_right]
    simp only [Submonoid.coe_mul, hc]
  have S3 : ((pathHolonomy e U (x + e ν) (stapleWord μ ν false) : unitary A) : A) =
      U ⟨x + e ν, μ⟩ * star (U ⟨x + e μ, ν⟩ : A) * star (U ⟨x, μ⟩ : A) * U ⟨x, ν⟩ := by
    rw [pathHolonomy_stapleWord_false_eq, show x + e ν + e μ - e ν = x + e μ by abel,
      add_sub_cancel_right]
    simp only [Submonoid.coe_mul, hc]
  have S4 : ((pathHolonomy e U x (stapleWord ν μ true) : unitary A) : A) =
      U ⟨x, ν⟩ * U ⟨x + e ν, μ⟩ * star (U ⟨x + e μ, ν⟩ : A) * star (U ⟨x, μ⟩ : A) := by
    rw [(pathHolonomy_stapleWord e U x ν μ).1, squareHolonomy]
    simp only [Submonoid.coe_mul, hc]
  have hf : (fun t : ℝ ↦ τ (1 - ((plaquetteHolonomy e (twistField U (t • Y)) ⟨x, μ, ν, hμν⟩ :
      unitary A) : A))) = fun t ↦ τ 1 - τ (((twistField U (t • Y) ⟨x, μ⟩ : unitary A) : A) *
        ((twistField U (t • Y) ⟨x + e μ, ν⟩ : unitary A) : A) *
        (((twistField U (t • Y) ⟨x + e ν, μ⟩)⁻¹ : unitary A) : A) *
        (((twistField U (t • Y) ⟨x, ν⟩)⁻¹ : unitary A) : A)) := by
    funext t
    simp only [plaquetteHolonomy, squareHolonomy, Submonoid.coe_mul, map_sub]
  rw [hf]
  have hD := (((hasDerivAt_coe_twistField U Y ⟨x, μ⟩).mul
    (hasDerivAt_coe_twistField U Y ⟨x + e μ, ν⟩)).mul
    (hasDerivAt_coe_twistField_inv U Y ⟨x + e ν, μ⟩)).mul
    (hasDerivAt_coe_twistField_inv U Y ⟨x, ν⟩)
  refine ((τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD).const_sub (τ 1)).congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, twistField_zero, hc]
  rw [S1, S2, S3, S4, trace_mul_imaginaryPart τ hτ hτs (Y ⟨x, μ⟩).2,
    trace_mul_imaginaryPart τ hτ hτs (Y ⟨x + e μ, ν⟩).2,
    trace_mul_imaginaryPart τ hτ hτs (Y ⟨x + e ν, μ⟩).2,
    trace_mul_imaginaryPart τ hτ hτs (Y ⟨x, ν⟩).2,
    ← trace_I_smul_mul_star τ hτ hτs (Y ⟨x + e ν, μ⟩).2,
    ← trace_I_smul_mul_star τ hτ hτs (Y ⟨x, ν⟩).2]
  set a : A := ((U ⟨x, μ⟩ : unitary A) : A)
  set b : A := ((U ⟨x + e μ, ν⟩ : unitary A) : A)
  set c : A := ((U ⟨x + e ν, μ⟩ : unitary A) : A)
  set d : A := ((U ⟨x, ν⟩ : unitary A) : A)
  set y₁ : A := ((Y ⟨x, μ⟩ : selfAdjoint A) : A)
  set y₂ : A := ((Y ⟨x + e μ, ν⟩ : selfAdjoint A) : A)
  set y₃ : A := ((Y ⟨x + e ν, μ⟩ : selfAdjoint A) : A)
  set y₄ : A := ((Y ⟨x, ν⟩ : selfAdjoint A) : A)
  simp only [add_mul, neg_mul, mul_neg, map_add, map_neg, smul_mul_assoc, mul_smul_comm,
    mul_assoc, star_mul, star_star]
  have h₂ : τ (I • (a * (y₂ * (b * (star c * star d))))) =
      τ (I • (y₂ * (b * (star c * (star d * a))))) := by
    rw [hrot]
    simp only [mul_assoc]
  have h₃ : τ (I • (a * (b * (star c * (y₃ * star d))))) =
      τ (I • (y₃ * (star d * (a * (b * star c))))) := by
    rw [show a * (b * (star c * (y₃ * star d))) = (a * (b * star c)) * (y₃ * star d) by
      simp only [mul_assoc], hrot]
    simp only [mul_assoc]
  have h₄ : τ (I • (a * (b * (star c * (star d * y₄))))) =
      τ (I • (y₄ * (a * (b * (star c * star d))))) := by
    rw [show a * (b * (star c * (star d * y₄))) = (a * (b * (star c * star d))) * y₄ by
      simp only [mul_assoc], hrot]
  rw [h₂, h₃, h₄]
  ring

end Variation

/-! ### The gradient of the holomorphic action at a general increment -/

section Increment

variable [AddCommGroup X] (e : ι → X)

omit [CStarAlgebra A] in
/-- **The inverse of a left variation**: if `d/dt V t |₀ = i a V₀` in a complex Banach algebra,
then `d/dt (V t)⁻¹ |₀ = -V₀⁻¹ i a` (`hasFDerivAt_ringInverse`). -/
theorem hasDerivAt_coe_inv_of_hasDerivAt_coe {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {V : ℝ → Bˣ} {a : B}
    (hV : HasDerivAt (fun t ↦ (V t : B)) (I • (a * V 0)) 0) :
    HasDerivAt (fun t ↦ (((V t)⁻¹ : Bˣ) : B)) (-((((V 0)⁻¹ : Bˣ) : B) * (I • a))) 0 := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (V 0)).comp_hasDerivAt (0 : ℝ) hV
  have hfun : (fun t ↦ (((V t)⁻¹ : Bˣ) : B)) = Ring.inverse ∘ fun t ↦ (V t : B) := by
    funext t
    simp
  rw [hfun]
  refine h.congr_deriv ?_
  rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- **The variation of one holomorphic plaquette term** under left variations: for unit
configurations `V t` with `d/dt V t l |₀ = i a(l) V₀(l)` and a trace `τ` (`τ (a b) = τ (b a)`),
`d/dt (τ 1 - (τ W + τ W⁻¹) / 2) |₀ = ∑ τ (a(l) ℑ_c W_l)` over the four links of the plaquette, `W_l`
its loop read from the start of `l` along `l` first (`stapleWord`) and `ℑ_c W = (W - W⁻¹) / 2i`
(`unitsImPart`). Positive and negative occurrences give the same form. -/
theorem hasDerivAt_wilsonTerm_units [LinearOrder ι] (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (V : ℝ → LatticeLink X ι → Aˣ) (a : LatticeLink X ι → A)
    (hV : ∀ l, HasDerivAt (fun t ↦ (V t l : A)) (I • (a l * V 0 l)) 0)
    (p : LatticePlaquette X ι) :
    HasDerivAt (fun t ↦ τ 1 - (τ ((plaquetteHolonomy e (V t) p : Aˣ) : A) +
        τ (((plaquetteHolonomy e (V t) p)⁻¹ : Aˣ) : A)) / 2)
      (τ (a ⟨p.site, p.dir1⟩ *
          unitsImPart (pathHolonomy e (V 0) p.site (stapleWord p.dir1 p.dir2 true))) +
        τ (a ⟨p.site + e p.dir1, p.dir2⟩ * unitsImPart
          (pathHolonomy e (V 0) (p.site + e p.dir1) (stapleWord p.dir2 p.dir1 false))) +
        τ (a ⟨p.site + e p.dir2, p.dir1⟩ * unitsImPart
          (pathHolonomy e (V 0) (p.site + e p.dir2) (stapleWord p.dir1 p.dir2 false))) +
        τ (a ⟨p.site, p.dir2⟩ *
          unitsImPart (pathHolonomy e (V 0) p.site (stapleWord p.dir2 p.dir1 true)))) 0 := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  dsimp only
  have hVi := fun l ↦ hasDerivAt_coe_inv_of_hasDerivAt_coe (V := fun t ↦ V t l) (hV l)
  set l₁ : LatticeLink X ι := ⟨x, μ⟩
  set l₂ : LatticeLink X ι := ⟨x + e μ, ν⟩
  set l₃ : LatticeLink X ι := ⟨x + e ν, μ⟩
  set l₄ : LatticeLink X ι := ⟨x, ν⟩
  have hf : (fun t ↦ τ 1 - (τ ((plaquetteHolonomy e (V t) ⟨x, μ, ν, hμν⟩ : Aˣ) : A) +
      τ (((plaquetteHolonomy e (V t) ⟨x, μ, ν, hμν⟩)⁻¹ : Aˣ) : A)) / 2) = fun t ↦ τ 1 -
      (τ ((V t l₁ : A) * (V t l₂ : A) * (((V t l₃)⁻¹ : Aˣ) : A) * (((V t l₄)⁻¹ : Aˣ) : A)) +
        τ ((V t l₄ : A) * (V t l₃ : A) * (((V t l₂)⁻¹ : Aˣ) : A) *
          (((V t l₁)⁻¹ : Aˣ) : A))) / 2 := by
    funext t
    simp only [plaquetteHolonomy, squareHolonomy, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc,
      l₁, l₂, l₃, l₄]
  rw [hf]
  have hD₁ := (((hV l₁).mul (hV l₂)).mul (hVi l₃)).mul (hVi l₄)
  have hD₂ := (((hV l₄).mul (hV l₃)).mul (hVi l₂)).mul (hVi l₁)
  refine ((((τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD₁).add
    ((τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD₂)).div_const 2).const_sub
    (τ 1) |>.congr_deriv ?_
  have S1 : (pathHolonomy e (V 0) x (stapleWord μ ν true) : Aˣ) =
      V 0 l₁ * V 0 l₂ * (V 0 l₃)⁻¹ * (V 0 l₄)⁻¹ := by
    rw [(pathHolonomy_stapleWord e (V 0) x μ ν).1, squareHolonomy]
  have S2 : (pathHolonomy e (V 0) (x + e μ) (stapleWord ν μ false) : Aˣ) =
      V 0 l₂ * (V 0 l₃)⁻¹ * (V 0 l₄)⁻¹ * V 0 l₁ := by
    rw [pathHolonomy_stapleWord_false_eq, show x + e μ + e ν - e μ = x + e ν by abel,
      add_sub_cancel_right]
  have S3 : (pathHolonomy e (V 0) (x + e ν) (stapleWord μ ν false) : Aˣ) =
      V 0 l₃ * (V 0 l₂)⁻¹ * (V 0 l₁)⁻¹ * V 0 l₄ := by
    rw [pathHolonomy_stapleWord_false_eq, show x + e ν + e μ - e ν = x + e μ by abel,
      add_sub_cancel_right]
  have S4 : (pathHolonomy e (V 0) x (stapleWord ν μ true) : Aˣ) =
      V 0 l₄ * V 0 l₃ * (V 0 l₂)⁻¹ * (V 0 l₁)⁻¹ := by
    rw [(pathHolonomy_stapleWord e (V 0) x ν μ).1, squareHolonomy]
  rw [S1, S2, S3, S4]
  simp only [unitsImPart_units, mul_inv_rev, inv_inv, Units.val_mul,
    ContinuousLinearMap.coe_restrictScalars', add_mul, neg_mul, mul_neg, smul_mul_assoc,
    mul_smul_comm, mul_sub, map_add, map_neg, map_sub, map_smul,
    smul_eq_mul, mul_assoc, Pi.mul_apply]
  set v₁ : A := (V 0 l₁ : A)
  set v₂ : A := (V 0 l₂ : A)
  set v₃ : A := (V 0 l₃ : A)
  set v₄ : A := (V 0 l₄ : A)
  set w₁ : A := (((V 0 l₁)⁻¹ : Aˣ) : A)
  set w₂ : A := (((V 0 l₂)⁻¹ : Aˣ) : A)
  set w₃ : A := (((V 0 l₃)⁻¹ : Aˣ) : A)
  set w₄ : A := (((V 0 l₄)⁻¹ : Aˣ) : A)
  have r : ∀ u w : A, τ (u * w) = τ (w * u) := hτ
  have r₂ : τ (v₁ * (a l₂ * (v₂ * (w₃ * w₄)))) = τ (a l₂ * (v₂ * (w₃ * (w₄ * v₁)))) := by
    rw [r]; simp only [mul_assoc]
  have r₃ : τ (v₁ * (v₂ * (w₃ * (a l₃ * w₄)))) = τ (a l₃ * (w₄ * (v₁ * (v₂ * w₃)))) := by
    rw [show v₁ * (v₂ * (w₃ * (a l₃ * w₄))) = (v₁ * (v₂ * w₃)) * (a l₃ * w₄) by
      simp only [mul_assoc], r]
    simp only [mul_assoc]
  have r₄ : τ (v₁ * (v₂ * (w₃ * (w₄ * a l₄)))) = τ (a l₄ * (v₁ * (v₂ * (w₃ * w₄)))) := by
    rw [show v₁ * (v₂ * (w₃ * (w₄ * a l₄))) = (v₁ * (v₂ * (w₃ * w₄))) * a l₄ by
      simp only [mul_assoc], r]
  have u₃ : τ (v₄ * (a l₃ * (v₃ * (w₂ * w₁)))) = τ (a l₃ * (v₃ * (w₂ * (w₁ * v₄)))) := by
    rw [r]; simp only [mul_assoc]
  have u₂ : τ (v₄ * (v₃ * (w₂ * (a l₂ * w₁)))) = τ (a l₂ * (w₁ * (v₄ * (v₃ * w₂)))) := by
    rw [show v₄ * (v₃ * (w₂ * (a l₂ * w₁))) = (v₄ * (v₃ * w₂)) * (a l₂ * w₁) by
      simp only [mul_assoc], r]
    simp only [mul_assoc]
  have u₁ : τ (v₄ * (v₃ * (w₂ * (w₁ * a l₁)))) = τ (a l₁ * (v₄ * (v₃ * (w₂ * w₁)))) := by
    rw [show v₄ * (v₃ * (w₂ * (w₁ * a l₁))) = (v₄ * (v₃ * (w₂ * w₁))) * a l₁ by
      simp only [mul_assoc], r]
  rw [r₂, r₃, r₄, u₃, u₂, u₁, Complex.inv_I]
  ring

end Increment

/-- A double sum vanishing on the diagonal is the sum over ordered pairs `i < j` of
`F i j + F j i`. -/
theorem sum_sum_eq_sum_lt_add_swap [Fintype ι] [LinearOrder ι] {M : Type*} [AddCommMonoid M]
    (F : ι → ι → M) (hF : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = ∑ q : {q : ι × ι // q.1 < q.2}, (F q.1.1 q.1.2 + F q.1.2 q.1.1) := by
  have h1 : ∀ i j, F i j = (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hF]
    · simp [h, h.not_gt]
  have h2 : ∑ i, ∑ j, F i j = ∑ i, ∑ j, if i < j then F i j + F j i else 0 := by
    rw [show ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if i < j then F i j else 0) +
        (if j < i then F i j else 0)) from sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ h1 i j]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ if j < i then F i j else 0), ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [h2, ← Finset.sum_subtype (univ.filter fun q : ι × ι ↦ q.1 < q.2) (by simp)
    (fun q ↦ F q.1 q.2 + F q.2 q.1), sum_filter, ← univ_product_univ, sum_product]

/-- **Each link meets two plaquettes per transverse direction, as its two staples**: for a
summand `G y μ ν b` (the staple `(μ, ν, b)` of the link `⟨y, μ⟩`) vanishing on `ν = μ`, the sum
over plaquettes of the four staple terms of `hasDerivAt_trace_one_sub_plaquetteHolonomy_twistField`
is the sum over links `l` and staples `(ν, b)` of `l`. -/
theorem sum_plaquette_four_eq_sum_link_staple [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] (e : ι → X) {M : Type*} [AddCommMonoid M] (G : X → ι → ι → Bool → M)
    (hG : ∀ y μ b, G y μ μ b = 0) :
    ∑ p : LatticePlaquette X ι, (G p.site p.dir1 p.dir2 true +
      G (p.site + e p.dir1) p.dir2 p.dir1 false + G (p.site + e p.dir2) p.dir1 p.dir2 false +
      G p.site p.dir2 p.dir1 true) =
      ∑ l : LatticeLink X ι, ∑ ν, ∑ b, G l.site l.dir ν b := by
  rw [← (LatticePlaquette.equivProd (X := X) (ι := ι)).symm.sum_comp,
    ← (LatticeLink.equivProd (X := X) (ι := ι)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type, sum_comm]
  simp only [LatticePlaquette.equivProd, LatticeLink.equivProd, Equiv.coe_fn_symm_mk,
    Fintype.sum_bool]
  have hshift : ∀ (c : X) (f : X → M), ∑ x, f (x + c) = ∑ x, f x := fun c f ↦
    Equiv.sum_comp (Equiv.addRight c) f
  rw [sum_congr rfl fun x _ ↦ sum_sum_eq_sum_lt_add_swap
    (fun μ ν ↦ G x μ ν true + G x μ ν false) fun μ ↦ by simp [hG]]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [sum_add_distrib, hshift (e q.1.1) (fun x ↦ G x q.1.2 q.1.1 false),
    hshift (e q.1.2) (fun x ↦ G x q.1.1 q.1.2 false)]
  abel


section Gradient

variable [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)

/-- **The current is the gradient of the Wilson action** (rs19 (R5-3) at the base point; T.
Bałaban, CMP 109 (1987), (1.8)): for a trace `τ` (`τ (a b) = τ (b a)`, `τ (a⋆) = τ a`), a
projection with `τ (Y(l) proj z) = τ (Y(l) z)`, `ξ ≠ 0`, a unitary field `U` and a Lie-algebra
field `Y`, `d/dt ∑_p τ (1 - U_p(exp (i t Y) U)) |₀ = ξ³ ∑_l τ (Y(l) J_ξ(U)(l))`,
`J_ξ = current e proj ξ U`. -/
theorem hasDerivAt_plaquetteAction_twistField_current (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a) (proj : A →L[ℂ] A)
    {ξ : ℝ} (hξ : ξ ≠ 0) (U : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (hproj : ∀ l z, τ ((Y l : A) * proj z) = τ ((Y l : A) * z)) :
    HasDerivAt (fun t : ℝ ↦ plaquetteAction e τ univ (twistField U (t • Y)))
      (ξ ^ 3 * ∑ l, τ ((Y l : A) * current e proj ξ U l)) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun p _ ↦
    hasDerivAt_trace_one_sub_plaquetteHolonomy_twistField U Y e τ hτ hτs p
  refine h.congr_deriv ?_
  rw [sum_plaquette_four_eq_sum_link_staple e (fun y μ ν b ↦ τ ((Y ⟨y, μ⟩ : A) *
      (ℑ ((pathHolonomy e U y (stapleWord μ ν b) : unitary A) : A) : A))) fun y μ b ↦ by
    simp [pathHolonomy_stapleWord_self, imaginaryPart_apply_coe]]
  simp only [current_unitary, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum,
    hproj, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hξ), one_mul]

/-- **The first variation is the current pairing**: the linearised-transport form of the first
variation (`hasDerivAt_plaquetteAction_twistField`) equals `ξ³ ∑_l τ (Y(l) J_ξ(U)(l))`. -/
theorem neg_sum_trace_pathHolonomyDeriv_eq_sum_trace_current (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a) (proj : A →L[ℂ] A)
    {ξ : ℝ} (hξ : ξ ≠ 0) (U : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (hproj : ∀ l z, τ ((Y l : A) * proj z) = τ ((Y l : A) * z)) :
    -∑ p, τ ((I • pathHolonomyDeriv U e Y p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e U p : unitary A) : A)) =
      ξ ^ 3 * ∑ l, τ ((Y l : A) * current e proj ξ U l) :=
  (hasDerivAt_plaquetteAction_twistField e τ univ U Y).unique
    (hasDerivAt_plaquetteAction_twistField_current e τ hτ hτs proj hξ U Y hproj)

open scoped Matrix.Norms.L2Operator in
/-- **Witness** of the hypotheses of `hasDerivAt_plaquetteAction_twistField_current`: for `U(n)`
and `τ = re tr` (`reTrace`), `proj = id`, `ξ = 1`,
`d/dt ∑_p re tr (1 - U_p(exp (i t Y) U)) |₀ = ∑_l re tr (Y(l) J(U)(l))`. -/
theorem hasDerivAt_plaquetteAction_twistField_current_reTrace {n : Type*} [Fintype n]
    [DecidableEq n] (U : LatticeLink X ι → unitary (Matrix n n ℂ))
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    HasDerivAt (fun t : ℝ ↦ plaquetteAction e (reTrace n) univ (twistField U (t • Y)))
      (∑ l, reTrace n ((Y l : Matrix n n ℂ) *
        current e (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1 U l)) 0 := by
  simpa using hasDerivAt_plaquetteAction_twistField_current e (reTrace n) reTrace_mul_comm
    reTrace_star (ContinuousLinearMap.id ℂ _) one_ne_zero U Y fun _ _ ↦ rfl

/-- **The current is the gradient of the holomorphic action of unit configurations** under left
variations: for unit configurations `V t` with `d/dt V t l |₀ = i a(l) V₀(l)`, a trace `τ`
(`τ (a b) = τ (b a)`), a projection with `τ (a(l) proj z) = τ (a(l) z)` and `ξ ≠ 0`,
`d/dt ∑_p (τ 1 - (τ U_p + τ U_p⁻¹) / 2)(V t) |₀ = ξ³ ∑_l τ (a(l) 𝐉_ξ(V₀)(l))`,
`𝐉_ξ = current e proj ξ` the holomorphic current. -/
theorem hasDerivAt_sum_wilsonTerm_units_current (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : ξ ≠ 0)
    (V : ℝ → LatticeLink X ι → Aˣ) (a : LatticeLink X ι → A)
    (hV : ∀ l, HasDerivAt (fun t ↦ (V t l : A)) (I • (a l * V 0 l)) 0)
    (hproj : ∀ l z, τ (a l * proj z) = τ (a l * z)) :
    HasDerivAt (fun t ↦ ∑ p : LatticePlaquette X ι, (τ 1 -
        (τ ((plaquetteHolonomy e (V t) p : Aˣ) : A) +
          τ (((plaquetteHolonomy e (V t) p)⁻¹ : Aˣ) : A)) / 2))
      ((ξ : ℂ) ^ 3 * ∑ l, τ (a l * current e proj ξ (V 0) l)) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun p _ ↦ hasDerivAt_wilsonTerm_units e τ hτ V a hV p
  refine h.congr_deriv ?_
  rw [sum_plaquette_four_eq_sum_link_staple e (fun y μ ν b ↦ τ (a ⟨y, μ⟩ *
      unitsImPart (pathHolonomy e (V 0) y (stapleWord μ ν b)))) fun y μ b ↦ by
    simp [pathHolonomy_stapleWord_self, unitsImPart]]
  have hξ3 : ((ξ : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.2 hξ)
  simp only [current, mul_smul_comm, ← Complex.coe_smul, map_smul, smul_eq_mul,
    Finset.mul_sum, map_sum, hproj, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_pow,
    mul_inv_cancel₀ hξ3, one_mul]

/-- **rs19 (R5-3) at a general increment and background**: for the holomorphic Wilson action
`S = wilsonActionC e τ W` of `exp (i Z) W` (`W` in a group `Γ` acting on `A`), a trace `τ`, a
projection with `τ (E(l) proj z) = τ (E(l) z)` and `ξ ≠ 0`,
`d/dt S(Z + t h) |₀ = ξ³ ∑_l τ (E_Z h(l) 𝐉_ξ(exp (i Z) W)(l))`, where
`E_Z h(l) = D exp(i Z(l))[h(l)] e^{-i Z(l)} = ∫₀¹ e^{i s Z(l)} h(l) e^{-i s Z(l)} ds`
(`NormedSpace.expDeriv_mul_exp_neg`) is rs19's `E_A`. -/
theorem hasDerivAt_wilsonActionC_add_smul [Nontrivial A] (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : ξ ≠ 0)
    {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)
    (Z h : LatticeLink X ι → A)
    (hproj : ∀ l z,
      τ (NormedSpace.expDeriv (I • Z l) (h l) * NormedSpace.exp (-(I • Z l)) * proj z) =
      τ (NormedSpace.expDeriv (I • Z l) (h l) * NormedSpace.exp (-(I • Z l)) * z)) :
    HasDerivAt (fun t : ℝ ↦ wilsonActionC e τ W (Z + t • h))
      ((ξ : ℂ) ^ 3 * ∑ l, τ (NormedSpace.expDeriv (I • Z l) (h l) * NormedSpace.exp (-(I • Z l)) *
        current e proj ξ (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l))
      0 := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  set B := (MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W
  have hV : ∀ l, HasDerivAt (fun t : ℝ ↦ ((expField (Z + t • h) * B) l : A))
      (I • (NormedSpace.expDeriv (I • Z l) (h l) * NormedSpace.exp (-(I • Z l)) *
        ((expField (fun l ↦ Z l + (0 : ℝ) • h l) * B) l : A))) 0 := fun l ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ I • (Z l + t • h l)) (I • h l) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const (h l)).const_add (Z l)).const_smul I).congr_deriv
        (by simp)
    have h₁ := ((NormedSpace.hasFDerivAt_exp_expDeriv
      (I • (Z l + (0 : ℝ) • h l))).comp_hasDerivAt (0 : ℝ) hline).mul_const ((B l : Aˣ) : A)
    simp only [zero_smul, add_zero] at h₁ ⊢
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Pi.add_apply, Pi.smul_apply]
    refine h₁.congr_deriv ?_
    rw [mul_assoc (NormedSpace.expDeriv _ _), ← mul_assoc (NormedSpace.exp _),
      ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
      NormedSpace.exp_zero, one_mul, NormedSpace.expDeriv_complex_smul, smul_mul_assoc]
  have h := hasDerivAt_sum_wilsonTerm_units_current e τ hτ proj hξ
    (fun t ↦ expField (Z + t • h) * B) (fun l ↦ NormedSpace.expDeriv (I • Z l) (h l) *
      NormedSpace.exp (-(I • Z l))) hV hproj
  simp only [zero_smul, add_zero] at h
  simp only [wilsonActionC_eq]
  exact h

/-- **rs19 (R5-3), the gradient form, at any background**:
`D S(Z)[h] = ξ³ ∑_l τ (h(l) E_{-Z} 𝐉_ξ(exp (i Z) W)(l))` with `E_{-Z} J = D exp(-i Z)[J] e^{i Z}`
the transpose of `E_Z` under the trace (`NormedSpace.trace_expDeriv_mul_exp_neg_mul`):
`∇ S(Z) = ξ³ E_Zᵀ 𝐉_ξ(exp (i Z) W)`, as the complex Fréchet derivative of the analytic action
(`analyticAt_wilsonActionC`). -/
theorem fderiv_wilsonActionC_apply [Nontrivial A] (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : ξ ≠ 0)
    {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)
    (Z h : LatticeLink X ι → A)
    (hproj : ∀ l z,
      τ (NormedSpace.expDeriv (I • Z l) (h l) * NormedSpace.exp (-(I • Z l)) * proj z) =
      τ (NormedSpace.expDeriv (I • Z l) (h l) * NormedSpace.exp (-(I • Z l)) * z)) :
    fderiv ℂ (wilsonActionC e τ W) Z h = (ξ : ℂ) ^ 3 * ∑ l, τ (h l *
      (NormedSpace.expDeriv (-(I • Z l))
        (current e proj ξ (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l) *
        NormedSpace.exp (I • Z l))) := by
  have hline : HasDerivAt (fun t : ℝ ↦ Z + t • h) h 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add Z).congr_deriv (one_smul ℝ h)
  have hF := ((analyticAt_wilsonActionC e τ W Z).differentiableAt.hasFDerivAt.restrictScalars
    ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hF
  rw [(hF.unique (hasDerivAt_wilsonActionC_add_smul e τ hτ proj hξ W Z h hproj))]
  simp only [NormedSpace.trace_expDeriv_mul_exp_neg_mul τ hτ]

open scoped Matrix.Norms.L2Operator in
/-- **Witness** of the hypotheses of `fderiv_wilsonActionC_apply`: for matrices, `τ = tr` and
`proj = id`, at any background `W` in the unitary group,
`D S(Z)[h] = ∑_l tr (h(l) E_{-Z} 𝐉_1(NormedSpace.exp (i Z) W)(l))`. -/
theorem fderiv_wilsonActionC_apply_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (W : LatticeLink X ι → unitary (Matrix n n ℂ)) (Z h : LatticeLink X ι → Matrix n n ℂ) :
    fderiv ℂ (wilsonActionC e (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap W) Z h =
      ∑ l, Matrix.trace (h l * (NormedSpace.expDeriv (-(I • Z l))
        (current e (ContinuousLinearMap.id ℂ _) 1 (expField Z *
          ((MonoidHom.smulOneHom : unitary (Matrix n n ℂ) →* Matrix n n ℂ).toHomUnits ∘ W)) l) *
          NormedSpace.exp (I • Z l))) := by
  simpa using fderiv_wilsonActionC_apply e (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
    (fun a b ↦ Matrix.trace_mul_comm a b) (ContinuousLinearMap.id ℂ _) one_ne_zero W Z h
    fun _ _ ↦ rfl

end Gradient

end LatticeGauge
