/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Basic

/-!
# The truncated magnetic symbol calculus

An operator on `ℤ^ι` covariant under the magnetic translations of a constant field has a
translation invariant *reduced kernel*; composition of operators becomes the twisted convolution
of reduced kernels, with the phase `e^{i θ(u, v)}` of a bilinear form `θ`
(`GibbsMeasure/Mathlib/Analysis/Fourier/MagneticKernel.lean`). On Fourier transforms (*symbols*,
functions of the momentum `κ ∈ ℝ^ι`) the Taylor expansion of the phase to second order in `θ` is
the **truncated product**

  `t ⋆ s = t s - i θ_{ab} ∂_a t ∂_b s - ½ θ_{ab} θ_{cd} ∂_a ∂_c t ∂_b ∂_d s  mod θ³`.

We write a symbol modulo `θ³` as a `Jet`, the coefficients `c₀, c₁, c₂` of `1, θ, θ²` along the
line `θ ↦ ε θ`, and `star θ` for the truncated product (`∂_a` is `pderiv a`, the derivative along
the coordinate `a`).

## The functional calculus

Let `H = ε + H₁ + H₂` with scalar part `ε` of degree zero. For a function `φ` given with its first
three derivatives (`Jet3`: `φ₀, …, φ₃`), put

  `φ(H)_⋆ = φ(ε) + φ'(ε) (H₁ + H₂) + ½ φ''(ε) H₁²`
    `- ½ θ_{ab} θ_{cd} ε_{ac} (⅓ φ'''(ε) ε_b ε_d + ½ φ''(ε) ε_{bd})`

(`funCalc`; `ε_a = ∂_a ε`, `ε_{ac} = ∂_c ∂_a ε`).

* `star_funCalc`: **the functional calculus is multiplicative**,
  `φ(H)_⋆ ⋆ ψ(H)_⋆ = (φψ)(H)_⋆`, the product `φψ` with its derivatives by the Leibniz rule
  (`Jet3.mul`), for antisymmetric `θ`. The proof is a direct computation: the terms of first
  order in `θ` cancel by antisymmetry, those of second order regroup by the Leibniz rule.
* `funCalc_addConst_zero`: `λ(H)_⋆ = H`; `funCalc_addConst`: `(λ + m)(H)_⋆ = H + m`;
  `funCalc_const`: constants go to constants.
* `star_funCalc_resolvent`: **the resolvent** `(λ + m)⁻¹(H)_⋆` is the `⋆`-inverse of `H + m`.
* `hasDerivAt_funCalc`: `φ(H)_⋆` is differentiable in a parameter of `φ`. Hence
  `hasDerivAt_funCalc_log`: the coefficients of `log(λ + m)(H)_⋆` have `m`-derivatives those
  of the resolvent, and `hasDerivAt_funCalc_expNeg`: the heat semigroup
  `U(σ) = e^{-σλ}(H)_⋆` solves `∂_σ U = -H ⋆ U`.

The functional calculus on second-order jets is the second-order magnetic calculus of the
one-loop computation on the lattice. Searched: Mathlib at the pin (`lineDeriv`; no Moyal or
twisted products, no magnetic pseudodifferential calculus), open Mathlib PRs ("Moyal",
"twisted convolution", "magnetic": none).
-/

@[expose] public section

open Complex Finset

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Partial derivatives -/

section Partial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative `∂_a F(κ)` of a function on `ℝ^ι` along the coordinate `a`. -/
noncomputable def pderiv (a : ι) (F : (ι → ℝ) → E) (κ : ι → ℝ) : E :=
  lineDeriv ℝ F κ (Pi.single a 1)

omit [Fintype ι] in
theorem pderiv_eq {a : ι} {F : (ι → ℝ) → E} {κ : ι → ℝ} {F' : E}
    (h : HasLineDerivAt ℝ F F' κ (Pi.single a 1)) : pderiv a F κ = F' :=
  h.lineDeriv

omit [Fintype ι] in
/-- The chain rule for a real function of a function on `ℝ^ι` along a coordinate. -/
theorem hasLineDerivAt_comp {a : ι} {g : ℝ → ℝ} {g' : ℝ} {ε : (ι → ℝ) → ℝ} {κ : ι → ℝ}
    (hg : HasDerivAt g g' (ε κ)) (hε : LineDifferentiableAt ℝ ε κ (Pi.single a 1)) :
    HasLineDerivAt ℝ (fun κ ↦ g (ε κ)) (g' * pderiv a ε κ) κ (Pi.single a 1) := by
  have h₁ : HasDerivAt g g' (ε (κ + (0 : ℝ) • Pi.single a 1)) := by simpa using hg
  exact h₁.comp (0 : ℝ) hε.hasLineDerivAt

end Partial

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-! ### Jets of symbols and the truncated product -/

/-- A symbol modulo the third power of the phase: the coefficients `c₀, c₁, c₂` of `1, θ, θ²`. -/
@[ext]
structure Jet (ι A : Type*) where
  /-- The coefficient of degree zero. -/
  c₀ : (ι → ℝ) → A
  /-- The coefficient of degree one. -/
  c₁ : (ι → ℝ) → A
  /-- The coefficient of degree two. -/
  c₂ : (ι → ℝ) → A

/-- The unit jet. -/
def Jet.one : Jet ι A :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- **The truncated product** of jets of symbols for the phase `θ`:
`t ⋆ s = t s - i θ_{ab} ∂_a t ∂_b s - ½ θ_{ab} θ_{cd} ∂_a ∂_c t ∂_b ∂_d s`, truncated at degree
two. -/
noncomputable def star (θ : ι → ι → ℝ) (t s : Jet ι A) : Jet ι A where
  c₀ κ := t.c₀ κ * s.c₀ κ
  c₁ κ := t.c₀ κ * s.c₁ κ + t.c₁ κ * s.c₀ κ -
    I • ∑ a, ∑ b, (θ a b : ℂ) • (pderiv a t.c₀ κ * pderiv b s.c₀ κ)
  c₂ κ := t.c₀ κ * s.c₂ κ + t.c₁ κ * s.c₁ κ + t.c₂ κ * s.c₀ κ -
    I • ∑ a, ∑ b, (θ a b : ℂ) •
      (pderiv a t.c₀ κ * pderiv b s.c₁ κ + pderiv a t.c₁ κ * pderiv b s.c₀ κ) -
    (1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
      (pderiv c (pderiv a t.c₀) κ * pderiv d (pderiv b s.c₀) κ)

/-! ### Functions with three derivatives -/

/-- A real function `f₀` together with functions `f₁, f₂, f₃` standing for its first three
derivatives (`Jet3.HasDerivs`). -/
@[ext]
structure Jet3 where
  /-- The function. -/
  f₀ : ℝ → ℝ
  /-- Its first derivative. -/
  f₁ : ℝ → ℝ
  /-- Its second derivative. -/
  f₂ : ℝ → ℝ
  /-- Its third derivative. -/
  f₃ : ℝ → ℝ

namespace Jet3

/-- `f₁, f₂, f₃` are the derivatives of `f₀, f₁, f₂` at every point of `s`. -/
def HasDerivs (φ : Jet3) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, HasDerivAt φ.f₀ (φ.f₁ x) x ∧ HasDerivAt φ.f₁ (φ.f₂ x) x ∧
    HasDerivAt φ.f₂ (φ.f₃ x) x

/-- The product, with its derivatives by the Leibniz rule. -/
def mul (φ ψ : Jet3) : Jet3 where
  f₀ x := φ.f₀ x * ψ.f₀ x
  f₁ x := φ.f₁ x * ψ.f₀ x + φ.f₀ x * ψ.f₁ x
  f₂ x := φ.f₂ x * ψ.f₀ x + 2 * (φ.f₁ x * ψ.f₁ x) + φ.f₀ x * ψ.f₂ x
  f₃ x := φ.f₃ x * ψ.f₀ x + 3 * (φ.f₂ x * ψ.f₁ x) + 3 * (φ.f₁ x * ψ.f₂ x) + φ.f₀ x * ψ.f₃ x

/-- The constant function `c`. -/
def const (c : ℝ) : Jet3 :=
  ⟨fun _ ↦ c, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The function `λ ↦ λ + m`. -/
def addConst (m : ℝ) : Jet3 :=
  ⟨fun x ↦ x + m, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The function `λ ↦ (λ + m)⁻¹`. -/
noncomputable def resolvent (m : ℝ) : Jet3 :=
  ⟨fun x ↦ (x + m)⁻¹, fun x ↦ -((x + m) ^ 2)⁻¹, fun x ↦ 2 * ((x + m) ^ 3)⁻¹,
    fun x ↦ -(6 * ((x + m) ^ 4)⁻¹)⟩

/-- The function `λ ↦ log (λ + m)`. -/
noncomputable def log (m : ℝ) : Jet3 :=
  ⟨fun x ↦ Real.log (x + m), fun x ↦ (x + m)⁻¹, fun x ↦ -((x + m) ^ 2)⁻¹,
    fun x ↦ 2 * ((x + m) ^ 3)⁻¹⟩

/-- The function `λ ↦ e^{-σλ}`. -/
noncomputable def expNeg (σ : ℝ) : Jet3 :=
  ⟨fun x ↦ Real.exp (-(σ * x)), fun x ↦ -σ * Real.exp (-(σ * x)),
    fun x ↦ σ ^ 2 * Real.exp (-(σ * x)), fun x ↦ -σ ^ 3 * Real.exp (-(σ * x))⟩

theorem hasDerivs_addConst (m : ℝ) (s : Set ℝ) : (addConst m).HasDerivs s := fun x _ ↦
  ⟨(hasDerivAt_id x).add_const m, hasDerivAt_const x _, hasDerivAt_const x _⟩

theorem hasDerivs_const (c : ℝ) (s : Set ℝ) : (const c).HasDerivs s := fun x _ ↦
  ⟨hasDerivAt_const x _, hasDerivAt_const x _, hasDerivAt_const x _⟩

theorem hasDerivAt_inv_add_pow {m x : ℝ} (hx : x + m ≠ 0) :
    HasDerivAt (fun y ↦ (y + m)⁻¹) (-((x + m) ^ 2)⁻¹) x ∧
      HasDerivAt (fun y ↦ ((y + m) ^ 2)⁻¹) (-(2 * ((x + m) ^ 3)⁻¹)) x ∧
      HasDerivAt (fun y ↦ ((y + m) ^ 3)⁻¹) (-(3 * ((x + m) ^ 4)⁻¹)) x := by
  have h₁ : HasDerivAt (fun y ↦ y + m) 1 x := (hasDerivAt_id x).add_const m
  refine ⟨(h₁.inv hx).congr_deriv ?_, ((h₁.pow 2).inv (pow_ne_zero 2 hx)).congr_deriv ?_,
    ((h₁.pow 3).inv (pow_ne_zero 3 hx)).congr_deriv ?_⟩
  · field_simp
  · field_simp
    norm_num
    ring
  · field_simp
    norm_num
    ring

theorem hasDerivs_resolvent (m : ℝ) : (resolvent m).HasDerivs {x | x + m ≠ 0} := by
  intro x (hx : x + m ≠ 0)
  obtain ⟨h₁, h₂, h₃⟩ := hasDerivAt_inv_add_pow hx
  refine ⟨h₁, h₂.neg.congr_deriv (by simp [resolvent]), (h₃.const_mul 2).congr_deriv ?_⟩
  simp only [resolvent]
  ring

theorem hasDerivs_log (m : ℝ) : (log m).HasDerivs {x | 0 < x + m} := by
  intro x (hx : 0 < x + m)
  have h₁ : HasDerivAt (fun y ↦ y + m) 1 x := (hasDerivAt_id x).add_const m
  have hr := (hasDerivs_resolvent m) x (ne_of_gt hx)
  exact ⟨(h₁.log (ne_of_gt hx)).congr_deriv (by simp [log]), hr.1, hr.2.1⟩

theorem hasDerivs_expNeg (σ : ℝ) (s : Set ℝ) : (expNeg σ).HasDerivs s := by
  intro x _
  have h₀ : HasDerivAt (fun x ↦ Real.exp (-(σ * x))) (-σ * Real.exp (-(σ * x))) x :=
    (((hasDerivAt_id x).const_mul σ).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id]; ring)
  refine ⟨h₀, (h₀.const_mul (-σ)).congr_deriv (by simp only [expNeg]; ring),
    (h₀.const_mul (σ ^ 2)).congr_deriv (by simp only [expNeg]; ring)⟩

end Jet3

/-! ### The functional calculus -/

variable (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ) (H₁ H₂ : (ι → ℝ) → A)

/-- The curvature form `S = θ_{ab} θ_{cd} ε_{ac} ε_b ε_d`. -/
noncomputable def curvS (κ : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * pderiv c (pderiv a ε) κ *
    (pderiv b ε κ * pderiv d ε κ)

/-- The curvature form `R = θ_{ab} θ_{cd} ε_{ac} ε_{bd}`. -/
noncomputable def curvR (κ : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * pderiv c (pderiv a ε) κ * pderiv d (pderiv b ε) κ

/-- The scalar second-order term `½ (⅓ φ'''(ε) S + ½ φ''(ε) R)` of the functional calculus. -/
noncomputable def curvatureTerm (φ : Jet3) (κ : ι → ℝ) : ℝ :=
  1 / 2 * (φ.f₃ (ε κ) / 3 * curvS θ ε κ + φ.f₂ (ε κ) / 2 * curvR θ ε κ)

/-- **The functional calculus** `φ(H)_⋆` of `H = ε + H₁ + H₂`, `ε` scalar:
`φ(ε) + φ'(ε) (H₁ + H₂) + ½ φ''(ε) H₁² - ½ θ_{ab} θ_{cd} ε_{ac} (⅓ φ''' ε_b ε_d + ½ φ'' ε_{bd})`,
split by degree. -/
noncomputable def funCalc (φ : Jet3) : Jet ι A where
  c₀ κ := (φ.f₀ (ε κ) : ℂ) • 1
  c₁ κ := (φ.f₁ (ε κ) : ℂ) • H₁ κ
  c₂ κ := (φ.f₁ (ε κ) : ℂ) • H₂ κ + ((φ.f₂ (ε κ) / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ) -
    (curvatureTerm θ ε φ κ : ℂ) • 1

/-- The jet `ε + H₁ + H₂` itself. -/
def ofScalar : Jet ι A :=
  ⟨fun κ ↦ (ε κ : ℂ) • 1, H₁, H₂⟩

/-- **`λ(H)_⋆ = H`.** -/
theorem funCalc_addConst_zero : funCalc θ ε H₁ H₂ (Jet3.addConst 0) = ofScalar ε H₁ H₂ := by
  ext κ <;> simp [funCalc, ofScalar, Jet3.addConst, curvatureTerm]

/-- **`(λ + m)(H)_⋆ = H + m`.** -/
theorem funCalc_addConst (m : ℝ) :
    funCalc θ ε H₁ H₂ (Jet3.addConst m) = ofScalar (fun κ ↦ ε κ + m) H₁ H₂ := by
  ext κ <;> simp [funCalc, ofScalar, Jet3.addConst, curvatureTerm]

/-- **Constants go to constants.** -/
theorem funCalc_const (c : ℝ) :
    funCalc θ ε H₁ H₂ (Jet3.const c) = ⟨fun _ ↦ (c : ℂ) • 1, fun _ ↦ 0, fun _ ↦ 0⟩ := by
  ext κ <;> simp [funCalc, Jet3.const, curvatureTerm]

/-- The functional calculus depends only on the values of the function and its derivatives on
the range of `ε`. -/
theorem funCalc_congr {φ ψ : Jet3}
    (h : ∀ κ, φ.f₀ (ε κ) = ψ.f₀ (ε κ) ∧ φ.f₁ (ε κ) = ψ.f₁ (ε κ) ∧ φ.f₂ (ε κ) = ψ.f₂ (ε κ) ∧
      φ.f₃ (ε κ) = ψ.f₃ (ε κ)) :
    funCalc θ ε H₁ H₂ φ = funCalc θ ε H₁ H₂ ψ := by
  ext κ <;> simp [funCalc, curvatureTerm, (h κ).1, (h κ).2.1, (h κ).2.2.1, (h κ).2.2.2]

/-! ### Multiplicativity -/

section Mul

variable {θ ε H₁ H₂}

/-- The partial derivative of the degree-zero part `φ(ε)` of `φ(H)_⋆`. -/
theorem hasLineDerivAt_funCalc_c₀ {φ : Jet3} {κ : ι → ℝ} {a : ι}
    (hφ : HasDerivAt φ.f₀ (φ.f₁ (ε κ)) (ε κ)) (hε : LineDifferentiableAt ℝ ε κ (Pi.single a 1)) :
    HasLineDerivAt ℝ (funCalc θ ε H₁ H₂ φ).c₀
      (((φ.f₁ (ε κ) * pderiv a ε κ : ℝ) : ℂ) • (1 : A)) κ (Pi.single a 1) := by
  have h := (hasLineDerivAt_comp hφ hε).ofReal_comp.smul_const (1 : A)
  simpa [funCalc, HasLineDerivAt] using h

/-- The partial derivative of the degree-one part `φ'(ε) H₁` of `φ(H)_⋆`. -/
theorem hasLineDerivAt_funCalc_c₁ {φ : Jet3} {κ : ι → ℝ} {a : ι}
    (hφ : HasDerivAt φ.f₁ (φ.f₂ (ε κ)) (ε κ)) (hε : LineDifferentiableAt ℝ ε κ (Pi.single a 1))
    (hH : LineDifferentiableAt ℝ H₁ κ (Pi.single a 1)) :
    HasLineDerivAt ℝ (funCalc θ ε H₁ H₂ φ).c₁
      ((φ.f₁ (ε κ) : ℂ) • pderiv a H₁ κ + ((φ.f₂ (ε κ) * pderiv a ε κ : ℝ) : ℂ) • H₁ κ) κ
      (Pi.single a 1) := by
  have hc : HasDerivAt (fun t : ℝ ↦ ((φ.f₁ (ε (κ + t • Pi.single a 1)) : ℝ) : ℂ))
      (((φ.f₂ (ε κ) * pderiv a ε κ : ℝ)) : ℂ) 0 :=
    (hasLineDerivAt_comp hφ hε).ofReal_comp
  exact (hc.smul hH.hasLineDerivAt).congr_deriv (by simp only [zero_smul, add_zero]; rfl)

/-- The second partial derivatives of the degree-zero part `φ(ε)` of `φ(H)_⋆`. -/
theorem partial_partial_funCalc_c₀ {φ : Jet3} (hφ : φ.HasDerivs (Set.range ε))
    (hε : ∀ κ a, LineDifferentiableAt ℝ ε κ (Pi.single a 1))
    (hε' : ∀ κ a c, LineDifferentiableAt ℝ (pderiv a ε) κ (Pi.single c 1)) (κ : ι → ℝ)
    (a c : ι) :
    pderiv c (pderiv a (funCalc θ ε H₁ H₂ φ).c₀) κ =
      (((φ.f₂ (ε κ) * pderiv c ε κ * pderiv a ε κ +
        φ.f₁ (ε κ) * pderiv c (pderiv a ε) κ : ℝ) : ℂ) • (1 : A)) := by
  have hfun : pderiv a (funCalc θ ε H₁ H₂ φ).c₀ =
      fun κ ↦ (((φ.f₁ (ε κ) * pderiv a ε κ : ℝ) : ℂ) • (1 : A)) := by
    funext κ
    exact pderiv_eq (hasLineDerivAt_funCalc_c₀ (hφ _ ⟨κ, rfl⟩).1 (hε κ a))
  rw [hfun]
  refine pderiv_eq ?_
  have h₁ := hasLineDerivAt_comp (hφ _ ⟨κ, rfl⟩).2.1 (hε κ c)
  have h₂ := (h₁.mul (hε' κ a c).hasLineDerivAt).ofReal_comp.smul_const (1 : A)
  change HasDerivAt _ _ 0
  refine h₂.congr_deriv ?_
  simp only [zero_smul, add_zero, pderiv]

omit [DecidableEq ι] in
/-- The first-order terms of `φ(H)_⋆ ⋆ ψ(H)_⋆` cancel by antisymmetry:
`∑_{ab} θ_{ab} ε_a ε_b = 0`. -/
theorem sum_antisymm_mul_mul (hθ : ∀ a b, θ b a = -θ a b) (v : ι → ℝ) :
    ∑ a, ∑ b, θ a b * (v a * v b) = 0 := by
  have h : ∑ a, ∑ b, θ a b * (v a * v b) = -∑ a, ∑ b, θ a b * (v a * v b) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hθ]
    ring
  linarith

omit [DecidableEq ι] in
theorem sum_antisymm_smul_add (hθ : ∀ a b, θ b a = -θ a b) (v : ι → ℝ) (w : ι → A) :
    ∑ a, ∑ b, (θ a b : ℂ) • ((v a : ℂ) • w b + (v b : ℂ) • w a) = 0 := by
  simp only [smul_add, Finset.sum_add_distrib]
  rw [add_eq_zero_iff_eq_neg, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hθ, ofReal_neg, neg_smul]

omit [DecidableEq ι] in
/-- The first-order terms of the product of two functional calculi vanish. -/
theorem sum_antisymm_smul_one (hθ : ∀ a b, θ b a = -θ a b) (p q : ℝ) (u : ι → ℝ) :
    ∑ a, ∑ b, (θ a b : ℂ) • ((((p * u a : ℝ) : ℂ) * ((q * u b : ℝ) : ℂ)) • (1 : A)) = 0 := by
  have h₂ : ∑ a, ∑ b, θ a b * ((p * u a) * (q * u b)) =
      p * q * ∑ a, ∑ b, θ a b * (u a * u b) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [sum_antisymm_mul_mul hθ, mul_zero] at h₂
  simp only [smul_smul, ← Finset.sum_smul]
  rw [← zero_smul ℂ (1 : A)]
  congr 1
  exact_mod_cast h₂

omit [DecidableEq ι] in
/-- The cross terms of degree two of the product of two functional calculi vanish. -/
theorem sum_cross_eq_zero (hθ : ∀ a b, θ b a = -θ a b) (p₁ p₂ q₁ q₂ : ℝ) (u : ι → ℝ)
    (w : ι → A) (h : A) :
    ∑ a, ∑ b, (θ a b : ℂ) • ((((p₁ * u a : ℝ) : ℂ) • (1 : A)) *
        ((q₁ : ℂ) • w b + ((q₂ * u b : ℝ) : ℂ) • h) +
      ((p₁ : ℂ) • w a + ((p₂ * u a : ℝ) : ℂ) • h) * (((q₁ * u b : ℝ) : ℂ) • (1 : A))) = 0 := by
  have hs (a b : ι) : (θ a b : ℂ) • ((((p₁ * u a : ℝ) : ℂ) • (1 : A)) *
        ((q₁ : ℂ) • w b + ((q₂ * u b : ℝ) : ℂ) • h) +
      ((p₁ : ℂ) • w a + ((p₂ * u a : ℝ) : ℂ) • h) * (((q₁ * u b : ℝ) : ℂ) • (1 : A))) =
      ((p₁ * q₁ : ℝ) : ℂ) • ((θ a b : ℂ) • ((u a : ℂ) • w b + (u b : ℂ) • w a)) +
        ((p₁ * q₂ + p₂ * q₁ : ℝ) : ℂ) • (((θ a b * (u a * u b) : ℝ) : ℂ) • h) := by
    simp only [smul_mul_assoc, one_mul, mul_add, mul_smul_comm, mul_one]
    push_cast
    module
  simp only [hs, Finset.sum_add_distrib, ← Finset.smul_sum, sum_antisymm_smul_add hθ, smul_zero,
    zero_add, ← Finset.sum_smul]
  have h₃ : ∑ a, ∑ b, ((θ a b * (u a * u b) : ℝ) : ℂ) = 0 := by
    exact_mod_cast sum_antisymm_mul_mul hθ u
  rw [h₃, zero_smul, smul_zero]

omit [DecidableEq ι] in
/-- The two mixed second-order forms agree:
`θ_{ab} θ_{cd} ε_c ε_a ε_{bd} = θ_{ab} θ_{cd} ε_{ac} ε_b ε_d`. -/
theorem sum_swap_curvS (hθ : ∀ a b, θ b a = -θ a b) (u : ι → ℝ) (w : ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * (u c * u a) * w b d =
      ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * w a c * (u b * u d) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hθ b a, hθ d c]
  ring

omit [DecidableEq ι] in
/-- The second-order scalar of the product: expanding
`θ_{ab} θ_{cd} (φ'' ε_c ε_a + φ' ε_{ac}) (ψ'' ε_d ε_b + ψ' ε_{bd})`. -/
theorem sum_second_order (hθ : ∀ a b, θ b a = -θ a b) (u : ι → ℝ) (w : ι → ι → ℝ)
    (p₁ p₂ q₁ q₂ : ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * ((p₂ * u c * u a + p₁ * w a c) *
      (q₂ * u d * u b + q₁ * w b d)) =
      (p₂ * q₁ + p₁ * q₂) * ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * w a c * (u b * u d) +
        p₁ * q₁ * ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * w a c * w b d := by
  have hsplit : ∀ a b c d, θ a b * θ c d * ((p₂ * u c * u a + p₁ * w a c) *
      (q₂ * u d * u b + q₁ * w b d)) =
      p₂ * q₂ * ((θ a b * (u a * u b)) * (θ c d * (u c * u d))) +
      p₂ * q₁ * (θ a b * θ c d * (u c * u a) * w b d) +
      p₁ * q₂ * (θ a b * θ c d * w a c * (u b * u d)) +
      p₁ * q₁ * (θ a b * θ c d * w a c * w b d) := fun a b c d ↦ by ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₀ : ∑ a, ∑ b, θ a b * (u a * u b) * ∑ c, ∑ d, θ c d * (u c * u d) = 0 := by
    simp only [← Finset.sum_mul, sum_antisymm_mul_mul hθ, zero_mul]
  rw [h₀, sum_swap_curvS hθ]
  ring

omit [DecidableEq ι] in
/-- The second-order scalar of the product of two functional calculi. -/
theorem sum_second_order_smul (hθ : ∀ a b, θ b a = -θ a b) (p₁ p₂ q₁ q₂ : ℝ) (u : ι → ℝ)
    (w : ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
      ((((p₂ * u c * u a + p₁ * w a c : ℝ) : ℂ) • (1 : A)) *
        (((q₂ * u d * u b + q₁ * w b d : ℝ) : ℂ) • (1 : A))) =
      (((p₂ * q₁ + p₁ * q₂) * ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * w a c * (u b * u d) +
        p₁ * q₁ * ∑ a, ∑ b, ∑ c, ∑ d, θ a b * θ c d * w a c * w b d : ℝ) : ℂ) • (1 : A) := by
  rw [← sum_second_order hθ]
  simp only [smul_mul_smul_comm, one_mul, smul_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  rfl

/-- **The functional calculus is multiplicative**: for antisymmetric `θ`,
`φ(H)_⋆ ⋆ ψ(H)_⋆ = (φψ)(H)_⋆`, when `φ, ψ` have three derivatives on the range of `ε`, `ε` two
partial derivatives and `H₁` one. -/
theorem star_funCalc (hθ : ∀ a b, θ b a = -θ a b)
    (hε : ∀ κ a, LineDifferentiableAt ℝ ε κ (Pi.single a 1))
    (hε' : ∀ κ a c, LineDifferentiableAt ℝ (pderiv a ε) κ (Pi.single c 1))
    (hH : ∀ κ a, LineDifferentiableAt ℝ H₁ κ (Pi.single a 1)) {φ ψ : Jet3}
    (hφ : φ.HasDerivs (Set.range ε)) (hψ : ψ.HasDerivs (Set.range ε)) :
    star θ (funCalc θ ε H₁ H₂ φ) (funCalc θ ε H₁ H₂ ψ) = funCalc θ ε H₁ H₂ (φ.mul ψ) := by
  have d₀ (χ : Jet3) (hχ : χ.HasDerivs (Set.range ε)) (κ : ι → ℝ) (a : ι) :
      pderiv a (funCalc θ ε H₁ H₂ χ).c₀ κ =
        (((χ.f₁ (ε κ) * pderiv a ε κ : ℝ) : ℂ) • (1 : A)) :=
    pderiv_eq (hasLineDerivAt_funCalc_c₀ (hχ _ ⟨κ, rfl⟩).1 (hε κ a))
  have d₁ (χ : Jet3) (hχ : χ.HasDerivs (Set.range ε)) (κ : ι → ℝ) (a : ι) :
      pderiv a (funCalc θ ε H₁ H₂ χ).c₁ κ =
        (χ.f₁ (ε κ) : ℂ) • pderiv a H₁ κ + ((χ.f₂ (ε κ) * pderiv a ε κ : ℝ) : ℂ) • H₁ κ :=
    pderiv_eq (hasLineDerivAt_funCalc_c₁ (hχ _ ⟨κ, rfl⟩).2.1 (hε κ a) (hH κ a))
  ext κ
  · simp only [star, funCalc, Jet3.mul, smul_mul_smul_comm, one_mul, ofReal_mul]
  · simp only [star, d₀ φ hφ, d₀ ψ hψ]
    simp only [funCalc, Jet3.mul, smul_mul_smul_comm, one_mul, mul_one]
    rw [sum_antisymm_smul_one hθ, smul_zero, sub_zero, ← add_smul]
    congr 1
    push_cast
    ring
  · have dd (χ : Jet3) (hχ : χ.HasDerivs (Set.range ε)) (a c : ι) :=
      partial_partial_funCalc_c₀ (θ := θ) (H₁ := H₁) (H₂ := H₂) hχ hε hε' κ a c
    simp only [star, d₀ φ hφ, d₀ ψ hψ, d₁ φ hφ, d₁ ψ hψ, dd φ hφ, dd ψ hψ]
    rw [sum_cross_eq_zero hθ, smul_zero, sub_zero, sum_second_order_smul hθ]
    simp only [funCalc, Jet3.mul, curvatureTerm, curvS, curvR, mul_add, add_mul, mul_sub,
      sub_mul, smul_mul_smul_comm, one_mul, mul_one]
    push_cast
    module

end Mul

/-! ### The resolvent, the logarithm and the heat semigroup -/

section Corollaries

variable {θ ε H₁ H₂}

/-- **The resolvent is the `⋆`-inverse of `H + m`**: for `ε ≥ 0` and `m > 0`,
`(H + m) ⋆ (λ + m)⁻¹(H)_⋆ = 1 = (λ + m)⁻¹(H)_⋆ ⋆ (H + m)`. -/
theorem star_funCalc_resolvent (hθ : ∀ a b, θ b a = -θ a b)
    (hε : ∀ κ a, LineDifferentiableAt ℝ ε κ (Pi.single a 1))
    (hε' : ∀ κ a c, LineDifferentiableAt ℝ (pderiv a ε) κ (Pi.single c 1))
    (hH : ∀ κ a, LineDifferentiableAt ℝ H₁ κ (Pi.single a 1)) {m : ℝ} (hm : 0 < m)
    (hε₀ : ∀ κ, 0 ≤ ε κ) :
    star θ (ofScalar (fun κ ↦ ε κ + m) H₁ H₂) (funCalc θ ε H₁ H₂ (Jet3.resolvent m)) =
        Jet.one ∧
      star θ (funCalc θ ε H₁ H₂ (Jet3.resolvent m)) (ofScalar (fun κ ↦ ε κ + m) H₁ H₂) =
        Jet.one := by
  have hpos (κ : ι → ℝ) : ε κ + m ≠ 0 := (add_pos_of_nonneg_of_pos (hε₀ κ) hm).ne'
  have hres : (Jet3.resolvent m).HasDerivs (Set.range ε) := fun x ⟨κ, hκ⟩ ↦
    Jet3.hasDerivs_resolvent m x (by rw [← hκ]; exact hpos κ)
  have hadd := Jet3.hasDerivs_addConst m (Set.range ε)
  have hone : funCalc θ ε H₁ H₂ (Jet3.const 1) = (Jet.one : Jet ι A) := by
    rw [funCalc_const]
    ext κ <;> simp [Jet.one]
  rw [← funCalc_addConst, star_funCalc hθ hε hε' hH hadd hres,
    star_funCalc hθ hε hε' hH hres hadd, ← hone]
  constructor <;> refine funCalc_congr _ _ _ _ fun κ ↦ ?_ <;>
    simp only [Jet3.mul, Jet3.addConst, Jet3.resolvent, Jet3.const] <;> have := hpos κ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The functional calculus is differentiable in a parameter** of the function: if the
function and its derivatives at `ε κ` have derivatives `ψ` in the parameter `s`, so does each
coefficient of `φ_s(H)_⋆`, with derivative that of `ψ(H)_⋆`. -/
theorem hasDerivAt_funCalc {φ : ℝ → Jet3} {ψ : Jet3} {s₀ : ℝ} {κ : ι → ℝ}
    (h₀ : HasDerivAt (fun s ↦ (φ s).f₀ (ε κ)) (ψ.f₀ (ε κ)) s₀)
    (h₁ : HasDerivAt (fun s ↦ (φ s).f₁ (ε κ)) (ψ.f₁ (ε κ)) s₀)
    (h₂ : HasDerivAt (fun s ↦ (φ s).f₂ (ε κ)) (ψ.f₂ (ε κ)) s₀)
    (h₃ : HasDerivAt (fun s ↦ (φ s).f₃ (ε κ)) (ψ.f₃ (ε κ)) s₀) :
    HasDerivAt (fun s ↦ (funCalc θ ε H₁ H₂ (φ s)).c₀ κ) ((funCalc θ ε H₁ H₂ ψ).c₀ κ) s₀ ∧
      HasDerivAt (fun s ↦ (funCalc θ ε H₁ H₂ (φ s)).c₁ κ) ((funCalc θ ε H₁ H₂ ψ).c₁ κ) s₀ ∧
      HasDerivAt (fun s ↦ (funCalc θ ε H₁ H₂ (φ s)).c₂ κ) ((funCalc θ ε H₁ H₂ ψ).c₂ κ) s₀ := by
  refine ⟨h₀.ofReal_comp.smul_const _, h₁.ofReal_comp.smul_const _, ?_⟩
  have hc : HasDerivAt (fun s ↦ curvatureTerm θ ε (φ s) κ) (curvatureTerm θ ε ψ κ) s₀ := by
    unfold curvatureTerm
    exact (((h₃.div_const 3).mul_const _).add ((h₂.div_const 2).mul_const _)).const_mul _
  exact ((h₁.ofReal_comp.smul_const _).add ((h₂.div_const 2).ofReal_comp.smul_const _)).sub
    (hc.ofReal_comp.smul_const _)

/-- **The logarithm is the primitive of the resolvent**: the coefficients of
`log(λ + m)(H)_⋆` have `m`-derivative those of `(λ + m)⁻¹(H)_⋆`, where `ε κ + m > 0`. -/
theorem hasDerivAt_funCalc_log {m : ℝ} {κ : ι → ℝ} (hm : 0 < ε κ + m) :
    HasDerivAt (fun m ↦ (funCalc θ ε H₁ H₂ (Jet3.log m)).c₀ κ)
        ((funCalc θ ε H₁ H₂ (Jet3.resolvent m)).c₀ κ) m ∧
      HasDerivAt (fun m ↦ (funCalc θ ε H₁ H₂ (Jet3.log m)).c₁ κ)
        ((funCalc θ ε H₁ H₂ (Jet3.resolvent m)).c₁ κ) m ∧
      HasDerivAt (fun m ↦ (funCalc θ ε H₁ H₂ (Jet3.log m)).c₂ κ)
        ((funCalc θ ε H₁ H₂ (Jet3.resolvent m)).c₂ κ) m := by
  have hx : m + ε κ ≠ 0 := by linarith
  obtain ⟨g₁, g₂, g₃⟩ := Jet3.hasDerivAt_inv_add_pow (m := ε κ) hx
  have g₀ : HasDerivAt (fun m ↦ Real.log (ε κ + m)) (ε κ + m)⁻¹ m :=
    (((hasDerivAt_id m).const_add (ε κ)).log hm.ne').congr_deriv (by simp)
  simp only [add_comm _ (ε κ)] at g₁ g₂ g₃
  refine hasDerivAt_funCalc (φ := Jet3.log) g₀ ?_ ?_ ?_
  · simpa [Jet3.log, Jet3.resolvent, add_comm] using g₁
  · have := g₂.neg
    simp only [Pi.neg_def] at this
    simpa [Jet3.log, Jet3.resolvent, add_comm] using this
  · have := g₃.const_mul 2
    simp only [Jet3.log, Jet3.resolvent] at this ⊢
    convert this using 1
    ring

/-- **The heat semigroup** `U(σ) = e^{-σλ}(H)_⋆` solves `∂_σ U = -H ⋆ U` (each coefficient), for
antisymmetric `θ`. -/
theorem hasDerivAt_funCalc_expNeg (hθ : ∀ a b, θ b a = -θ a b)
    (hε : ∀ κ a, LineDifferentiableAt ℝ ε κ (Pi.single a 1))
    (hε' : ∀ κ a c, LineDifferentiableAt ℝ (pderiv a ε) κ (Pi.single c 1))
    (hH : ∀ κ a, LineDifferentiableAt ℝ H₁ κ (Pi.single a 1)) (σ : ℝ) (κ : ι → ℝ) :
    HasDerivAt (fun σ ↦ (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₀ κ)
        (-(star θ (ofScalar ε H₁ H₂) (funCalc θ ε H₁ H₂ (Jet3.expNeg σ))).c₀ κ) σ ∧
      HasDerivAt (fun σ ↦ (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₁ κ)
        (-(star θ (ofScalar ε H₁ H₂) (funCalc θ ε H₁ H₂ (Jet3.expNeg σ))).c₁ κ) σ ∧
      HasDerivAt (fun σ ↦ (funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₂ κ)
        (-(star θ (ofScalar ε H₁ H₂) (funCalc θ ε H₁ H₂ (Jet3.expNeg σ))).c₂ κ) σ := by
  rw [← funCalc_addConst_zero,
    star_funCalc hθ hε hε' hH (Jet3.hasDerivs_addConst 0 _) (Jet3.hasDerivs_expNeg σ _)]
  set x := ε κ
  have e : HasDerivAt (fun σ ↦ Real.exp (-(σ * x))) (-x * Real.exp (-(σ * x))) σ :=
    (((hasDerivAt_id σ).mul_const x).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id]; ring)
  let ψ : Jet3 := ⟨fun x ↦ -((Jet3.addConst 0).mul (Jet3.expNeg σ)).f₀ x,
    fun x ↦ -((Jet3.addConst 0).mul (Jet3.expNeg σ)).f₁ x,
    fun x ↦ -((Jet3.addConst 0).mul (Jet3.expNeg σ)).f₂ x,
    fun x ↦ -((Jet3.addConst 0).mul (Jet3.expNeg σ)).f₃ x⟩
  obtain ⟨d₀, d₁, d₂⟩ := hasDerivAt_funCalc (θ := θ) (H₁ := H₁) (H₂ := H₂) (φ := Jet3.expNeg)
    (ψ := ψ) (κ := κ) (e.congr_deriv (by simp [ψ, Jet3.mul, Jet3.addConst, Jet3.expNeg]; ring))
    (((hasDerivAt_id σ).neg.mul e).congr_deriv
      (by simp [ψ, Jet3.mul, Jet3.addConst, Jet3.expNeg]; ring))
    ((((hasDerivAt_id σ).pow 2).mul e).congr_deriv
      (by simp [ψ, Jet3.mul, Jet3.addConst, Jet3.expNeg]; ring))
    ((((hasDerivAt_id σ).pow 3).neg.mul e).congr_deriv
      (by simp [ψ, Jet3.mul, Jet3.addConst, Jet3.expNeg]; ring))
  have hneg : funCalc θ ε H₁ H₂ ψ =
      ⟨fun κ ↦ -(funCalc θ ε H₁ H₂ ((Jet3.addConst 0).mul (Jet3.expNeg σ))).c₀ κ,
        fun κ ↦ -(funCalc θ ε H₁ H₂ ((Jet3.addConst 0).mul (Jet3.expNeg σ))).c₁ κ,
        fun κ ↦ -(funCalc θ ε H₁ H₂ ((Jet3.addConst 0).mul (Jet3.expNeg σ))).c₂ κ⟩ := by
    ext κ <;> simp only [funCalc, curvatureTerm, ψ] <;> push_cast <;> module
  rw [hneg] at d₀ d₁ d₂
  exact ⟨d₀, d₁, d₂⟩

end Corollaries

end MagneticSymbol
