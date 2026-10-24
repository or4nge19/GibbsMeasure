/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.LatticeHeat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The reduced symbols of the background Feynman operator

On a constant curvature background `U_f = exp (i a t₀)` (`ConstantCurvature.lean`), in the sector
of charge `q = τ_j - τ_k` and centre `c = (τ_j + τ_k)/2`, the Wilson Hessian plus the Feynman
gauge-fixing form has the reduced symbol `gluonSymbol q c f` (`φ_{ρσ} = q f_{ρσ}`): it is the
Hermitian part of the symbol of the sector operator of the Feynman-gauge form
(`feynmanForm_curvatureField`, `hermPart_feynmanKernelSymbol` in `FeynmanOperator.lean`).

* diagonal: `∑_{σ ≠ ρ} 2 cos(c f_{ρσ}) (cos(φ_{ρσ}/2) - cos(κ_σ + φ_{ρσ}/2)) + 2 - 2 cos κ_ρ`
  (`diagPlaneTerm`, the plaquettes through `ρ`, and the gauge fixing);
* off-diagonal: `cos(c f_{ρσ}) (e^{-iφ/2} e^{iκ_ρ} - e^{iφ/2} + e^{-iφ/2} e^{-iκ_σ}`
  `- e^{i(κ_ρ-κ_σ)}) + 1 - e^{-iκ_σ} - e^{iκ_ρ} + e^{i(κ_ρ-κ_σ)} e^{-iφ/2}`
  (`offPlaneTerm`, `offGaugeTerm`).

Along `f ↦ s f`:

* `gluonSymbol_zero`: **at zero curvature the symbol is `ε · 1`** (Feynman gauge);
* `hasDerivAt_gluonSymbol_apply`, `hasDerivAt_gluonSymbolDeriv_apply`: the first and second
  derivatives at `s = 0` are `gluonH1 q f` and `2 gluonH2 q c f`, the reduced symbols of degree
  one and two;
* `gluonH1_zero`: **at zero momentum `H⁽¹⁾(0) = -2iq f`**: `3/2` from the plaquettes and `1/2`
  from the gauge fixing.
* `hasDerivAt_offPlaneTerm`, `hasDerivAt_offGaugeTerm`, `offTermDeriv_eq_deriv_add_deriv`: the
  split of the off-diagonal derivative `offTermDeriv` into its plaquette and gauge-fixing parts.
-/

@[expose] public section

open Complex

namespace LatticeGauge

/-! ### The entries -/

section Entries

variable (q c F : ℝ)

/-- The contribution of a plane to a diagonal entry:
`2 cos(cF) (cos(qF/2) - cos(κ' + qF/2))`. -/
noncomputable def diagPlaneTerm (κ' : ℝ) : ℝ :=
  2 * Real.cos (c * F) * (Real.cos (q * F / 2) - Real.cos (κ' + q * F / 2))

/-- The `s`-derivative of `diagPlaneTerm q c (s F) κ'`. -/
noncomputable def diagPlaneTermDeriv (κ' s : ℝ) : ℝ :=
  2 * (-(c * F) * Real.sin (s * (c * F)) *
      (Real.cos (s * (q * F / 2)) - Real.cos (κ' + s * (q * F / 2))) +
    Real.cos (s * (c * F)) * (-(q * F / 2) * Real.sin (s * (q * F / 2)) +
      q * F / 2 * Real.sin (κ' + s * (q * F / 2))))

/-- The plaquette contribution to an off-diagonal entry. -/
noncomputable def offPlaneTerm (κρ κσ : ℝ) : ℂ :=
  (Real.cos (c * F) : ℂ) * (exp (-((q * F / 2 : ℝ) : ℂ) * I) * exp ((κρ : ℂ) * I) -
    exp (((q * F / 2 : ℝ) : ℂ) * I) + exp (-((q * F / 2 : ℝ) : ℂ) * I) * exp (-(κσ : ℂ) * I) -
      exp (((κρ - κσ : ℝ) : ℂ) * I))

/-- The gauge-fixing contribution to an off-diagonal entry. -/
noncomputable def offGaugeTerm (κρ κσ : ℝ) : ℂ :=
  1 - exp (-(κσ : ℂ) * I) - exp ((κρ : ℂ) * I) +
    exp (((κρ - κσ : ℝ) : ℂ) * I) * exp (-((q * F / 2 : ℝ) : ℂ) * I)

/-- The `s`-derivative of `offPlaneTerm q c (s F) κρ κσ + offGaugeTerm q (s F) κρ κσ`. -/
noncomputable def offTermDeriv (κρ κσ s : ℝ) : ℂ :=
  ((-(c * F) * Real.sin (s * (c * F)) : ℝ) : ℂ) *
      (exp (-((s * (q * F / 2) : ℝ) : ℂ) * I) * exp ((κρ : ℂ) * I) -
        exp (((s * (q * F / 2) : ℝ) : ℂ) * I) +
        exp (-((s * (q * F / 2) : ℝ) : ℂ) * I) * exp (-(κσ : ℂ) * I) -
          exp (((κρ - κσ : ℝ) : ℂ) * I)) +
    (Real.cos (s * (c * F)) : ℂ) *
      (-((q * F / 2 : ℝ) : ℂ) * I * exp (-((s * (q * F / 2) : ℝ) : ℂ) * I) * exp ((κρ : ℂ) * I) -
        ((q * F / 2 : ℝ) : ℂ) * I * exp (((s * (q * F / 2) : ℝ) : ℂ) * I) +
        -((q * F / 2 : ℝ) : ℂ) * I * exp (-((s * (q * F / 2) : ℝ) : ℂ) * I) *
          exp (-(κσ : ℂ) * I)) +
    exp (((κρ - κσ : ℝ) : ℂ) * I) *
      (-((q * F / 2 : ℝ) : ℂ) * I * exp (-((s * (q * F / 2) : ℝ) : ℂ) * I))

theorem hasDerivAt_cos_mul (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (t * a)) (-a * Real.sin (s * a)) s :=
  (((hasDerivAt_id' s).mul_const a).cos).congr_deriv (by ring)

theorem hasDerivAt_sin_mul (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t * a)) (a * Real.cos (s * a)) s :=
  (((hasDerivAt_id' s).mul_const a).sin).congr_deriv (by ring)

theorem hasDerivAt_cos_add_mul (b a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (b + t * a)) (-a * Real.sin (b + s * a)) s :=
  ((((hasDerivAt_id' s).mul_const a).const_add b).cos).congr_deriv (by ring)

theorem hasDerivAt_sin_add_mul (b a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (b + t * a)) (a * Real.cos (b + s * a)) s :=
  ((((hasDerivAt_id' s).mul_const a).const_add b).sin).congr_deriv (by ring)

theorem hasDerivAt_cexp_mul_I (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (((t * a : ℝ) : ℂ) * I))
      ((a : ℂ) * I * exp (((s * a : ℝ) : ℂ) * I)) s := by
  have := ((((hasDerivAt_id' s).mul_const a).ofReal_comp).mul_const I).cexp
  refine this.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_diagPlaneTerm (κ' s : ℝ) :
    HasDerivAt (fun t ↦ diagPlaneTerm q c (t * F) κ') (diagPlaneTermDeriv q c F κ' s) s := by
  have hfun : (fun t ↦ diagPlaneTerm q c (t * F) κ') = fun t ↦ 2 * Real.cos (t * (c * F)) *
      (Real.cos (t * (q * F / 2)) - Real.cos (κ' + t * (q * F / 2))) := by
    funext t
    simp only [diagPlaneTerm]
    ring_nf
  rw [hfun]
  have h := ((hasDerivAt_cos_mul (c * F) s).const_mul 2).mul
    ((hasDerivAt_cos_mul (q * F / 2) s).sub (hasDerivAt_cos_add_mul κ' (q * F / 2) s))
  refine h.congr_deriv ?_
  simp only [diagPlaneTermDeriv, Pi.sub_apply]
  ring

theorem hasDerivAt_offTerm (κρ κσ s : ℝ) :
    HasDerivAt (fun t ↦ offPlaneTerm q c (t * F) κρ κσ + offGaugeTerm q (t * F) κρ κσ)
      (offTermDeriv q c F κρ κσ s) s := by
  set a := q * F / 2
  have hfun : (fun t ↦ offPlaneTerm q c (t * F) κρ κσ + offGaugeTerm q (t * F) κρ κσ) =
      fun t ↦ (Real.cos (t * (c * F)) : ℂ) * (exp (((t * (-a) : ℝ) : ℂ) * I) *
        exp ((κρ : ℂ) * I) - exp (((t * a : ℝ) : ℂ) * I) +
        exp (((t * (-a) : ℝ) : ℂ) * I) * exp (-(κσ : ℂ) * I) - exp (((κρ - κσ : ℝ) : ℂ) * I)) +
        (1 - exp (-(κσ : ℂ) * I) - exp ((κρ : ℂ) * I) +
          exp (((κρ - κσ : ℝ) : ℂ) * I) * exp (((t * (-a) : ℝ) : ℂ) * I)) := by
    funext t
    simp only [offPlaneTerm, offGaugeTerm, a]
    push_cast
    ring_nf
  rw [hfun]
  have hc := (hasDerivAt_cos_mul (c * F) s).ofReal_comp
  have hm := hasDerivAt_cexp_mul_I (-a) s
  have hp := hasDerivAt_cexp_mul_I a s
  have h := (hc.mul ((((hm.mul_const (exp ((κρ : ℂ) * I))).sub hp).add
      (hm.mul_const (exp (-(κσ : ℂ) * I)))).sub_const (exp (((κρ - κσ : ℝ) : ℂ) * I)))).add
    ((hm.const_mul (exp (((κρ - κσ : ℝ) : ℂ) * I))).const_add
      (1 - exp (-(κσ : ℂ) * I) - exp ((κρ : ℂ) * I)))
  refine h.congr_deriv ?_
  simp only [offTermDeriv, Pi.sub_apply, Pi.add_apply, a]
  push_cast
  ring_nf

/-- **The gauge-fixing part of `offTermDeriv`**: the `s`-derivative of `offGaugeTerm q (s F)` is
`e^{i(κ_ρ - κ_σ)} (-i qF/2) e^{-isqF/2}`. -/
theorem hasDerivAt_offGaugeTerm (κρ κσ s : ℝ) :
    HasDerivAt (fun t ↦ offGaugeTerm q (t * F) κρ κσ)
      (exp (((κρ - κσ : ℝ) : ℂ) * I) *
        (-((q * F / 2 : ℝ) : ℂ) * I * exp (-((s * (q * F / 2) : ℝ) : ℂ) * I))) s := by
  set a := q * F / 2
  have hfun : (fun t ↦ offGaugeTerm q (t * F) κρ κσ) = fun t ↦
      (1 - exp (-(κσ : ℂ) * I) - exp ((κρ : ℂ) * I)) +
        exp (((κρ - κσ : ℝ) : ℂ) * I) * exp (((t * (-a) : ℝ) : ℂ) * I) := by
    funext t
    simp only [offGaugeTerm, a]
    push_cast
    ring_nf
  rw [hfun]
  have h := ((hasDerivAt_cexp_mul_I (-a) s).const_mul (exp (((κρ - κσ : ℝ) : ℂ) * I))).const_add
    (1 - exp (-(κσ : ℂ) * I) - exp ((κρ : ℂ) * I))
  refine h.congr_deriv ?_
  simp only [a]
  push_cast
  ring_nf

/-- **The plaquette part of `offTermDeriv`**: the `s`-derivative of `offPlaneTerm q c (s F)` is
`offTermDeriv` less the gauge-fixing part (`hasDerivAt_offGaugeTerm`). -/
theorem hasDerivAt_offPlaneTerm (κρ κσ s : ℝ) :
    HasDerivAt (fun t ↦ offPlaneTerm q c (t * F) κρ κσ)
      (offTermDeriv q c F κρ κσ s - exp (((κρ - κσ : ℝ) : ℂ) * I) *
        (-((q * F / 2 : ℝ) : ℂ) * I * exp (-((s * (q * F / 2) : ℝ) : ℂ) * I))) s := by
  have h := (hasDerivAt_offTerm q c F κρ κσ s).sub (hasDerivAt_offGaugeTerm q F κρ κσ s)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, add_sub_cancel_right]

/-- **The split of `offTermDeriv`** into its plaquette and gauge-fixing parts: the derivatives of
`offPlaneTerm q c (s F)` and of `offGaugeTerm q (s F)` add up to `offTermDeriv q c F`. -/
theorem offTermDeriv_eq_deriv_add_deriv (κρ κσ s : ℝ) :
    offTermDeriv q c F κρ κσ s = deriv (fun t ↦ offPlaneTerm q c (t * F) κρ κσ) s +
      deriv (fun t ↦ offGaugeTerm q (t * F) κρ κσ) s := by
  rw [(hasDerivAt_offPlaneTerm q c F κρ κσ s).deriv, (hasDerivAt_offGaugeTerm q F κρ κσ s).deriv,
    sub_add_cancel]

/-- The second derivative at `0` of a diagonal plane term:
`-2 (c² + q²/4) F² (1 - cos κ')`. -/
theorem hasDerivAt_diagPlaneTermDeriv_zero (κ' : ℝ) :
    HasDerivAt (fun t ↦ diagPlaneTermDeriv q c F κ' t)
      (-(2 * ((c ^ 2 + q ^ 2 / 4) * F ^ 2 * (1 - Real.cos κ')))) 0 := by
  have h₁ := hasDerivAt_sin_mul (c * F) 0
  have h₂ := hasDerivAt_cos_mul (q * F / 2) 0
  have h₃ := hasDerivAt_cos_add_mul κ' (q * F / 2) 0
  have h₄ := hasDerivAt_cos_mul (c * F) 0
  have h₅ := hasDerivAt_sin_mul (q * F / 2) 0
  have h₆ := hasDerivAt_sin_add_mul κ' (q * F / 2) 0
  have h := (((h₁.const_mul (-(c * F))).mul (h₂.sub h₃)).add
    (h₄.mul ((h₅.const_mul (-(q * F / 2))).add (h₆.const_mul (q * F / 2))))).const_mul 2
  have hfun : (fun t ↦ diagPlaneTermDeriv q c F κ' t) = fun t ↦ 2 * (-(c * F) *
      Real.sin (t * (c * F)) * (Real.cos (t * (q * F / 2)) - Real.cos (κ' + t * (q * F / 2))) +
      Real.cos (t * (c * F)) * (-(q * F / 2) * Real.sin (t * (q * F / 2)) +
        q * F / 2 * Real.sin (κ' + t * (q * F / 2)))) := by
    funext t
    simp only [diagPlaneTermDeriv]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, zero_mul, Real.sin_zero, Real.cos_zero,
    add_zero, mul_zero, zero_add]
  ring

/-- The second derivative at `0` of an off-diagonal term. -/
theorem hasDerivAt_offTermDeriv_zero (κρ κσ : ℝ) :
    HasDerivAt (fun t ↦ offTermDeriv q c F κρ κσ t)
      (-((c ^ 2 * F ^ 2 : ℝ) : ℂ) * (exp ((κρ : ℂ) * I) - 1 + exp (-(κσ : ℂ) * I) -
        exp (((κρ - κσ : ℝ) : ℂ) * I)) -
        ((q ^ 2 * F ^ 2 / 4 : ℝ) : ℂ) * (exp ((κρ : ℂ) * I) - 1 + exp (-(κσ : ℂ) * I)) -
        ((q ^ 2 * F ^ 2 / 4 : ℝ) : ℂ) * exp (((κρ - κσ : ℝ) : ℂ) * I)) 0 := by
  set a := q * F / 2
  have hfun : (fun t ↦ offTermDeriv q c F κρ κσ t) = fun t ↦
      ((-(c * F) * Real.sin (t * (c * F)) : ℝ) : ℂ) *
        (exp (((t * (-a) : ℝ) : ℂ) * I) * exp ((κρ : ℂ) * I) - exp (((t * a : ℝ) : ℂ) * I) +
          exp (((t * (-a) : ℝ) : ℂ) * I) * exp (-(κσ : ℂ) * I) -
            exp (((κρ - κσ : ℝ) : ℂ) * I)) +
      (Real.cos (t * (c * F)) : ℂ) *
        ((-a : ℂ) * I * exp (((t * (-a) : ℝ) : ℂ) * I) * exp ((κρ : ℂ) * I) -
          (a : ℂ) * I * exp (((t * a : ℝ) : ℂ) * I) +
          (-a : ℂ) * I * exp (((t * (-a) : ℝ) : ℂ) * I) * exp (-(κσ : ℂ) * I)) +
      exp (((κρ - κσ : ℝ) : ℂ) * I) * ((-a : ℂ) * I * exp (((t * (-a) : ℝ) : ℂ) * I)) := by
    funext t
    simp only [offTermDeriv, a]
    push_cast
    ring_nf
  rw [hfun]
  have hs := ((hasDerivAt_sin_mul (c * F) 0).const_mul (-(c * F))).ofReal_comp
  have hc := (hasDerivAt_cos_mul (c * F) 0).ofReal_comp
  have hm := hasDerivAt_cexp_mul_I (-a) 0
  have hp := hasDerivAt_cexp_mul_I a 0
  have h := ((hs.mul ((((hm.mul_const (exp ((κρ : ℂ) * I))).sub hp).add
      (hm.mul_const (exp (-(κσ : ℂ) * I)))).sub_const (exp (((κρ - κσ : ℝ) : ℂ) * I)))).add
    (hc.mul ((((hm.const_mul ((-a : ℂ) * I)).mul_const (exp ((κρ : ℂ) * I))).sub
      (hp.const_mul ((a : ℂ) * I))).add
      ((hm.const_mul ((-a : ℂ) * I)).mul_const (exp (-(κσ : ℂ) * I)))))).add
    ((hm.const_mul ((-a : ℂ) * I)).const_mul (exp (((κρ - κσ : ℝ) : ℂ) * I)))
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, zero_mul, Real.sin_zero, Real.cos_zero,
    mul_zero, Complex.ofReal_zero, Complex.exp_zero, Complex.ofReal_one, a]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

end Entries

/-! ### The symbol and its jets -/

section Symbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (q c : ℝ)

/-- **The reduced symbol of the background Feynman operator** in the sector of charge `q` and
centre `c`, on the constant curvature `f`. -/
noncomputable def gluonSymbol (f : ι → ι → ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  fun ρ σ ↦ if ρ = σ then
      (((∑ σ' ∈ Finset.univ.erase ρ, diagPlaneTerm q c (f ρ σ') (κ σ')) +
        (2 - 2 * Real.cos (κ ρ)) : ℝ) : ℂ)
    else offPlaneTerm q c (f ρ σ) (κ ρ) (κ σ) + offGaugeTerm q (f ρ σ) (κ ρ) (κ σ)

/-- The derivative of `s ↦ gluonSymbol q c (s f)`. -/
noncomputable def gluonSymbolDeriv (f : ι → ι → ℝ) (s : ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  fun ρ σ ↦ if ρ = σ then
      ((∑ σ' ∈ Finset.univ.erase ρ, diagPlaneTermDeriv q c (f ρ σ') (κ σ') s : ℝ) : ℂ)
    else offTermDeriv q c (f ρ σ) (κ ρ) (κ σ) s

/-- **The reduced symbol of degree one** of the background Feynman operator. -/
noncomputable def gluonH1 (f : ι → ι → ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  fun ρ σ ↦ if ρ = σ then
      (((∑ σ' ∈ Finset.univ.erase ρ, q * f ρ σ' * Real.sin (κ σ')) : ℝ) : ℂ)
    else
      -((q * f ρ σ / 2 : ℝ) : ℂ) * I * (exp ((κ ρ : ℂ) * I) + 1 + exp (-(κ σ : ℂ) * I) +
        exp (((κ ρ - κ σ : ℝ) : ℂ) * I))

/-- **The reduced symbol of degree two** of the background Feynman operator. -/
noncomputable def gluonH2 (f : ι → ι → ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  fun ρ σ ↦ if ρ = σ then
      (((∑ σ' ∈ Finset.univ.erase ρ, -((c ^ 2 + q ^ 2 / 4) * f ρ σ' ^ 2 *
        (1 - Real.cos (κ σ')))) : ℝ) : ℂ)
    else
      (1 / 2 : ℂ) * (-((c ^ 2 * f ρ σ ^ 2 : ℝ) : ℂ) * (exp ((κ ρ : ℂ) * I) - 1 +
        exp (-(κ σ : ℂ) * I) - exp (((κ ρ - κ σ : ℝ) : ℂ) * I)) -
        ((q ^ 2 * f ρ σ ^ 2 / 4 : ℝ) : ℂ) * (exp ((κ ρ : ℂ) * I) - 1 + exp (-(κ σ : ℂ) * I)) -
        ((q ^ 2 * f ρ σ ^ 2 / 4 : ℝ) : ℂ) * exp (((κ ρ - κ σ : ℝ) : ℂ) * I))

/-- **The first jet**: `s ↦ gluonSymbol q c (s f)` has derivative `gluonSymbolDeriv q c f s`. -/
theorem hasDerivAt_gluonSymbol_apply (f : ι → ι → ℝ) (κ : ι → ℝ) (ρ σ : ι) (s : ℝ) :
    HasDerivAt (fun t ↦ gluonSymbol q c (t • f) κ ρ σ) (gluonSymbolDeriv q c f s κ ρ σ) s := by
  by_cases h : ρ = σ
  · simp only [gluonSymbol, gluonSymbolDeriv, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have := (HasDerivAt.fun_sum (u := Finset.univ.erase σ) fun σ' _ ↦
      hasDerivAt_diagPlaneTerm q c (f σ σ') (κ σ') s).add_const (2 - 2 * Real.cos (κ σ))
    exact this.ofReal_comp.congr_deriv (by simp)
  · simp only [gluonSymbol, gluonSymbolDeriv, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    exact hasDerivAt_offTerm q c (f ρ σ) (κ ρ) (κ σ) s

/-- **The second jet**: the derivative of `gluonSymbolDeriv q c f` at `0` is `2 gluonH2 q c f`. -/
theorem hasDerivAt_gluonSymbolDeriv_apply (f : ι → ι → ℝ) (κ : ι → ℝ) (ρ σ : ι) :
    HasDerivAt (fun t ↦ gluonSymbolDeriv q c f t κ ρ σ) (2 * gluonH2 q c f κ ρ σ) 0 := by
  by_cases h : ρ = σ
  · simp only [gluonSymbolDeriv, gluonH2, h, ↓reduceIte]
    have := HasDerivAt.fun_sum (u := Finset.univ.erase σ) fun σ' _ ↦
      hasDerivAt_diagPlaneTermDeriv_zero q c (f σ σ') (κ σ')
    refine this.ofReal_comp.congr_deriv ?_
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ by ring
  · simp only [gluonSymbolDeriv, gluonH2, h, ↓reduceIte]
    refine (hasDerivAt_offTermDeriv_zero q c (f ρ σ) (κ ρ) (κ σ)).congr_deriv ?_
    ring

theorem gluonSymbolDeriv_zero (f : ι → ι → ℝ) (κ : ι → ℝ) :
    gluonSymbolDeriv q c f 0 κ = gluonH1 q f κ := by
  ext ρ σ
  by_cases h : ρ = σ
  · simp only [gluonSymbolDeriv, gluonH1, h, ↓reduceIte, diagPlaneTermDeriv, zero_mul,
      Real.sin_zero, Real.cos_zero, mul_zero, zero_add, add_zero, one_mul]
    push_cast
    refine Finset.sum_congr rfl fun σ' _ ↦ by ring
  · simp only [gluonSymbolDeriv, gluonH1, h, ↓reduceIte, offTermDeriv, zero_mul, Real.sin_zero,
      Real.cos_zero, mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, zero_add,
      Complex.ofReal_one, one_mul, mul_one]
    ring

omit [DecidableEq ι] in
/-- `ε(κ) = ∑_μ (2 - 2 cos κ_μ)`. -/
theorem latticeLaplaceSymbol_eq_sum_cos (κ : ι → ℝ) :
    latticeLaplaceSymbol κ = ∑ μ, (2 - 2 * Real.cos (κ μ)) := by
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have := Real.sin_sq_eq_half_sub (κ μ / 2)
  rw [show 2 * (κ μ / 2) = κ μ by ring] at this
  rw [this]
  ring

/-- **At zero curvature the symbol of the background Feynman operator is `ε · 1`.** -/
theorem gluonSymbol_zero (κ : ι → ℝ) :
    gluonSymbol q c 0 κ = (latticeLaplaceSymbol κ : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext ρ σ
  by_cases h : ρ = σ
  · subst h
    simp only [gluonSymbol, ↓reduceIte, Pi.zero_apply, diagPlaneTerm, mul_zero, zero_div,
      Real.cos_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [latticeLaplaceSymbol_eq_sum_cos, ← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    ring_nf
  · simp only [gluonSymbol, h, ↓reduceIte, Pi.zero_apply, offPlaneTerm, offGaugeTerm, mul_zero,
      zero_div, Real.cos_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
      Complex.ofReal_one, mul_one, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]
    ring

/-- **At zero momentum the symbol of degree one is `-2iq f`**, for antisymmetric `f`: `3/2` from
the plaquettes and `1/2` from the gauge fixing. -/
theorem gluonH1_zero_apply {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (ρ σ : ι) :
    gluonH1 q f 0 ρ σ = -(2 * (q * f ρ σ : ℝ) : ℂ) * I := by
  by_cases h : ρ = σ
  · subst h
    have : f ρ ρ = 0 := by linarith [hf ρ ρ]
    simp [gluonH1, this]
  · simp only [gluonH1, h, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, neg_zero, sub_self]
    push_cast
    ring

/-- `Re tr (H⁽¹⁾(0)²) = 4 q² ∑_{ab} f_{ab}²` for antisymmetric `f`. -/
theorem re_trace_gluonH1_zero_sq {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) :
    (Matrix.trace (gluonH1 q f 0 * gluonH1 q f 0)).re = 4 * q ^ 2 * ∑ a, ∑ b, f a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gluonH1_zero_apply q hf,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hf a b]
  have : -(2 * ((q * f a b : ℝ) : ℂ)) * I * (-(2 * ((q * -f a b : ℝ) : ℂ)) * I) =
      ((4 * q ^ 2 * f a b ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  rw [this, Complex.ofReal_re]

end Symbol

/-! ### The symbols of degree one and two as polynomials in the curvature -/

section Coefficients

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (q c : ℝ)

/-- The coefficient of `f_{ab}` (`i = (a, b)`) in the symbol of degree one. -/
noncomputable def gluonH1Coeff (i : ι × ι) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  fun ρ σ ↦ if ρ = σ then (if i.1 = ρ ∧ i.2 ≠ ρ then ((q * Real.sin (κ i.2) : ℝ) : ℂ) else 0)
    else if i = (ρ, σ) then -((q / 2 : ℝ) : ℂ) * I * (exp ((κ ρ : ℂ) * I) + 1 +
      exp (-(κ σ : ℂ) * I) + exp (((κ ρ - κ σ : ℝ) : ℂ) * I)) else 0

/-- The coefficient of `f_{ab} f_{a'b'}` (`i = (a, b)`, `j = (a', b')`) in the symbol of degree
two; only the squares occur. -/
noncomputable def gluonH2Coeff (i j : ι × ι) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  if i = j then fun ρ σ ↦ if ρ = σ then
      (if i.1 = ρ ∧ i.2 ≠ ρ then ((-((c ^ 2 + q ^ 2 / 4) * (1 - Real.cos (κ i.2))) : ℝ) : ℂ)
        else 0)
    else if i = (ρ, σ) then (1 / 2 : ℂ) * (-((c ^ 2 : ℝ) : ℂ) * (exp ((κ ρ : ℂ) * I) - 1 +
        exp (-(κ σ : ℂ) * I) - exp (((κ ρ - κ σ : ℝ) : ℂ) * I)) -
        ((q ^ 2 / 4 : ℝ) : ℂ) * (exp ((κ ρ : ℂ) * I) - 1 + exp (-(κ σ : ℂ) * I)) -
        ((q ^ 2 / 4 : ℝ) : ℂ) * exp (((κ ρ - κ σ : ℝ) : ℂ) * I))
      else 0
  else 0

theorem sum_erase_eq_sum_prod (ρ : ι) (g : ι → ℂ) (x : ι × ι → ℝ) :
    ∑ σ' ∈ Finset.univ.erase ρ, (x (ρ, σ') : ℂ) * g σ' =
      ∑ i : ι × ι, (x i : ℂ) * (if i.1 = ρ ∧ i.2 ≠ ρ then g i.2 else 0) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single ρ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
    (by simp)]
  simp only [true_and]
  rw [← Finset.sum_filter, Finset.filter_ne' Finset.univ ρ]

/-- **The symbol of degree one is linear in the curvature.** -/
theorem gluonH1_eq_sum (f : ι → ι → ℝ) (κ : ι → ℝ) :
    gluonH1 q f κ = ∑ i : ι × ι, ((f i.1 i.2 : ℝ) : ℂ) • gluonH1Coeff q i κ := by
  ext ρ σ
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gluonH1Coeff, gluonH1]
  by_cases h : ρ = σ
  · simp only [h, ↓reduceIte]
    rw [← sum_erase_eq_sum_prod σ (fun σ' ↦ ((q * Real.sin (κ σ') : ℝ) : ℂ))
      (fun i ↦ f i.1 i.2)]
    push_cast
    exact Finset.sum_congr rfl fun σ' _ ↦ by ring
  · simp only [h, ↓reduceIte, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    push_cast
    ring

omit [Fintype ι] in
theorem gluonH2Coeff_self_apply (i : ι × ι) (κ : ι → ℝ) (ρ σ : ι) :
    gluonH2Coeff q c i i κ ρ σ = if ρ = σ then
      (if i.1 = ρ ∧ i.2 ≠ ρ then ((-((c ^ 2 + q ^ 2 / 4) * (1 - Real.cos (κ i.2))) : ℝ) : ℂ)
        else 0)
    else if i = (ρ, σ) then (1 / 2 : ℂ) * (-((c ^ 2 : ℝ) : ℂ) * (exp ((κ ρ : ℂ) * I) - 1 +
        exp (-(κ σ : ℂ) * I) - exp (((κ ρ - κ σ : ℝ) : ℂ) * I)) -
        ((q ^ 2 / 4 : ℝ) : ℂ) * (exp ((κ ρ : ℂ) * I) - 1 + exp (-(κ σ : ℂ) * I)) -
        ((q ^ 2 / 4 : ℝ) : ℂ) * exp (((κ ρ - κ σ : ℝ) : ℂ) * I))
      else 0 := by
  simp only [gluonH2Coeff, ↓reduceIte]

/-- **The symbol of degree two is quadratic in the curvature.** -/
theorem gluonH2_eq_sum (f : ι → ι → ℝ) (κ : ι → ℝ) :
    gluonH2 q c f κ =
      ∑ i : ι × ι, ∑ j : ι × ι, ((f i.1 i.2 * f j.1 j.2 : ℝ) : ℂ) • gluonH2Coeff q c i j κ := by
  have hdiag : ∀ i : ι × ι, ∑ j : ι × ι, ((f i.1 i.2 * f j.1 j.2 : ℝ) : ℂ) •
      gluonH2Coeff q c i j κ = ((f i.1 i.2 ^ 2 : ℝ) : ℂ) • gluonH2Coeff q c i i κ := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [gluonH2Coeff, Ne.symm hj]) (by simp)]
    congr 2
    ring
  simp only [hdiag]
  ext ρ σ
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gluonH2Coeff_self_apply,
    gluonH2]
  by_cases h : ρ = σ
  · simp only [h, ↓reduceIte]
    rw [← sum_erase_eq_sum_prod σ (fun σ' ↦ ((-((c ^ 2 + q ^ 2 / 4) * (1 - Real.cos (κ σ'))) :
      ℝ) : ℂ)) (fun i ↦ f i.1 i.2 ^ 2)]
    push_cast
    exact Finset.sum_congr rfl fun σ' _ ↦ by ring
  · simp only [h, ↓reduceIte, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    push_cast
    ring

/-- The coercion `ℝ → ℂ` is smooth. -/
@[fun_prop]
theorem contDiff_complex_ofReal {n : WithTop ℕ∞} : ContDiff ℝ n fun x : ℝ ↦ (x : ℂ) :=
  Complex.ofRealCLM.contDiff

theorem contDiff_gluonH1Coeff_apply {m : WithTop ℕ∞} (i : ι × ι) (ρ σ : ι) :
    ContDiff ℝ m fun κ : ι → ℝ ↦ gluonH1Coeff q i κ ρ σ := by
  unfold gluonH1Coeff
  split_ifs <;> fun_prop

theorem contDiff_gluonH2Coeff_apply {m : WithTop ℕ∞} (i j : ι × ι) (ρ σ : ι) :
    ContDiff ℝ m fun κ : ι → ℝ ↦ gluonH2Coeff q c i j κ ρ σ := by
  by_cases hij : i = j
  · subst hij
    simp only [gluonH2Coeff_self_apply]
    split_ifs <;> fun_prop
  · simp only [gluonH2Coeff, hij, ↓reduceIte, Matrix.zero_apply]
    exact contDiff_const

/-- The products of the coefficients of degree one have `C¹` traces. -/
theorem contDiff_re_trace_gluonH1Coeff (i j : ι × ι) :
    ContDiff ℝ 1 fun κ : ι → ℝ ↦
      (Matrix.trace (gluonH1Coeff q i κ * gluonH1Coeff q j κ)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine ContDiff.sum fun ρ _ ↦ ContDiff.sum fun σ _ ↦ ?_
  exact Complex.reCLM.contDiff.comp ((contDiff_gluonH1Coeff_apply q i ρ σ).mul
    (contDiff_gluonH1Coeff_apply q j σ ρ))

/-- The coefficients of degree two have continuous traces. -/
theorem continuous_re_trace_gluonH2Coeff (i j : ι × ι) :
    Continuous fun κ : ι → ℝ ↦ (Matrix.trace (gluonH2Coeff q c i j κ)).re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact continuous_finsetSum _ fun ρ _ ↦
    Complex.continuous_re.comp (contDiff_gluonH2Coeff_apply q c i j ρ ρ (m := 0)).continuous

end Coefficients

end LatticeGauge
