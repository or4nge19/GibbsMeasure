/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage

/-!
# The weighted holomorphic Wilson action at the flat field

The counterterm family `A³(c, U) = ∑_p c(p) (1 - Re tr U(∂p))` of a plaquette weight `c` ([CA]
Definition 10.4:def-typed-families, (10.4:eq-typed-families-3)) in the holomorphic form of the
carrier is `weightedWilsonActionC e τ c W Z` (`BackgroundField.lean`, at any background `W`; the
unit weight is `wilsonActionC`, `weightedWilsonActionC_one`). This file works at the flat field,
`∑_p c(p) (τ 1 - (τ U(∂p) + τ U(∂p)⁻¹) / 2)` at `U = exp (i Z)` (`weightedWilsonActionC_flat`).

* **The small-curvature expansion at second order** (`fderiv_weightedWilsonActionC_zero`,
  `fderiv_fderiv_weightedWilsonActionC_zero_apply`): the flat field is critical, and the Hessian is
  `∑_p c(p) τ (curl h (p)²)`. This is the quadratic part `a_p = ½ |F_p|² + …` of [CA]'s proof of
  Lemma 10.4 (iii), from the carrier's computation for the Wilson action (`wilsonSecond_eq`: the
  commutators drop out under a trace).
* **Through any background map** (`fderiv_fderiv_weightedWilsonActionC_comp_apply_self`): for
  `Z` analytic at `0` with `Z 0 = 0`, the Hessian at `0` of `A³(c, exp (i Z(·)))` in a direction
  `u` is `∑_p c(p) τ (curl (Z′(0) u) (p)²)`. The flat field being critical, the second-order part
  of `Z` drops out: the coefficient of the counterterm family read through the background
  `U_k = exp (i Z)` depends on `U_k` only through its linearisation.
* **Colour-diagonal directions** (`curlC_smul_const`, `sum_mul_trace_curlC_sq_smul_const`): for a
  field `r(l) T` with a real `r` and a fixed colour `T`, `curl (r T) = (curl r) T`, and the
  Hessian is `τ (T²) ∑_p c(p) (curl r)(p)²`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
  [LinearOrder ι] (e : ι → X) (τ : A →L[ℂ] ℂ) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A]

/-- The unit weight gives the holomorphic Wilson action, at any background. -/
theorem weightedWilsonActionC_one (W : LatticeLink X ι → Γ) (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ (fun _ ↦ 1) W Z = wilsonActionC e τ W Z :=
  rfl

theorem weightedWilsonActionC_smul (c : LatticePlaquette X ι → ℂ) (h : LatticeLink X ι → A)
    (t : ℝ) :
    weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) (t • h) =
      ∑ p : LatticePlaquette X ι, c p *
      (τ 1 - (τ (List.expProd (pathGens e h p.site (plaquetteWord p)) t) +
        τ (List.expProd (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)) / 2) := by
  simp only [weightedWilsonActionC_flat, plaquetteHolonomy_inv_eq_pathHolonomy]
  simp only [plaquetteHolonomy_eq_pathHolonomy, coe_pathHolonomy_expField_smul]

/-- The derivative of the weighted Wilson action along the line `t h`. -/
def weightedWilsonLineDeriv (c : LatticePlaquette X ι → ℂ) (h : LatticeLink X ι → A) (t : ℝ) :
    ℂ :=
  ∑ p : LatticePlaquette X ι, c p *
    -((τ (List.expProdDeriv (pathGens e h p.site (plaquetteWord p)) t) +
      τ (List.expProdDeriv (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)) / 2)

theorem hasDerivAt_weightedWilsonActionC_smul (c : LatticePlaquette X ι → ℂ)
    (h : LatticeLink X ι → A) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) (t • h))
      (weightedWilsonLineDeriv e τ c h t) t := by
  simp only [weightedWilsonActionC_smul (Γ := Γ), weightedWilsonLineDeriv]
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h₁ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (List.hasDerivAt_expProd (pathGens e h p.site (plaquetteWord p)) t)
  have h₂ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (List.hasDerivAt_expProd
    (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)
  have := (((h₁.add h₂).div_const 2).const_sub (τ 1)).const_mul (c p)
  simpa [neg_div] using this

theorem hasDerivAt_weightedWilsonLineDeriv_zero (c : LatticePlaquette X ι → ℂ)
    (h : LatticeLink X ι → A) :
    HasDerivAt (weightedWilsonLineDeriv e τ c h) (∑ p : LatticePlaquette X ι, c p *
      -((τ (List.expProdDeriv₂ (pathGens e h p.site (plaquetteWord p))) +
        τ (List.expProdDeriv₂ (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))) / 2))
      0 := by
  unfold weightedWilsonLineDeriv
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h₁ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (List.hasDerivAt_expProdDeriv_zero (pathGens e h p.site (plaquetteWord p)))
  have h₂ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (List.hasDerivAt_expProdDeriv_zero (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))
  exact (((h₁.add h₂).div_const 2).neg).const_mul (c p)

/-- **The flat field is a critical point of the weighted Wilson action.** -/
theorem fderiv_weightedWilsonActionC_zero (c : LatticePlaquette X ι → ℂ) :
    fderiv ℂ (weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)) 0 = 0 := by
  ext1 h
  rw [zero_apply]
  refine fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_weightedWilsonActionC e τ c 1 0).differentiableAt ?_
  have h₁ := hasDerivAt_weightedWilsonActionC_smul e τ (Γ := Γ) c h 0
  simp only [zero_add]
  refine h₁.congr_deriv ?_
  simp [weightedWilsonLineDeriv, sum_pathGens_invRev_plaquetteWord]

/-- **The Hessian of the weighted Wilson action at the flat field**:
`f″(0) h h = ∑_p c(p) τ (curl h (p)²)`, for a trace `τ`. -/
theorem fderiv_fderiv_weightedWilsonActionC_zero_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : LatticePlaquette X ι → ℂ) (h : LatticeLink X ι → A) :
    fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ))) 0 h h =
      ∑ p : LatticePlaquette X ι, c p * τ (curlC e h p * curlC e h p) := by
  rw [fderiv_fderiv_apply_eq_of_hasDerivAt_real_line (analyticAt_weightedWilsonActionC e τ c 1 0)
    (Eventually.of_forall fun t ↦ by
      simpa using hasDerivAt_weightedWilsonActionC_smul e τ (Γ := Γ) c h t)
    (hasDerivAt_weightedWilsonLineDeriv_zero e τ c h)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [wilsonSecond_eq e τ hτ h p]

/-- **The Hessian through a background map**: for `Z` analytic at `0` with `Z 0 = 0`, the second
derivative at `0` of `A³(c, exp (i Z(·)))` in a direction `u` is `∑_p c(p) τ (curl (Z′(0) u)²)`;
the second-order part of `Z` drops out, the flat field being critical. -/
theorem fderiv_fderiv_weightedWilsonActionC_comp_apply_self {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (hτ : ∀ a b, τ (a * b) = τ (b * a)) (c : LatticePlaquette X ι → ℂ)
    {Z : Y → LatticeLink X ι → A} (hZ : AnalyticAt ℂ Z 0) (hZ0 : Z 0 = 0) (u : Y) :
    fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) ∘ Z)) 0 u u =
      ∑ p : LatticePlaquette X ι, c p *
        τ (curlC e (fderiv ℂ Z 0 u) p * curlC e (fderiv ℂ Z 0 u) p) := by
  have hf : AnalyticAt ℂ (weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)) (Z 0) :=
    analyticAt_weightedWilsonActionC e τ c 1 _
  rw [fderiv_fderiv_comp_apply hf hZ u u, hZ0, fderiv_weightedWilsonActionC_zero,
    zero_apply, add_zero, fderiv_fderiv_weightedWilsonActionC_zero_apply e τ hτ]

/-! ### Colour-diagonal directions -/

omit [Fintype X] [Fintype ι] in
/-- **The curl of a colour-diagonal field** `r(l) T` is `(curl r) T`. -/
theorem curlC_smul_const (r : LatticeLink X ι → ℝ) (T : A) (p : LatticePlaquette X ι) :
    curlC e (fun l ↦ (r l : ℂ) • T) p = ((Abelian.curl e r p : ℝ) : ℂ) • T := by
  simp only [curlC_eq_pathGens, plaquetteWord, pathGens, stepGen, stepTarget, Abelian.curl_apply,
    List.sum_cons, List.sum_nil, ite_true, Bool.false_eq_true, ite_false]
  have h1 : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  have h2 : p.site + e p.dir2 - e p.dir2 = p.site := by abel
  simp only [h1, h2, smul_add, smul_neg, add_zero, smul_smul, ← mul_assoc, I_mul_I, neg_one_mul,
    neg_smul, neg_neg]
  push_cast
  module

/-- **The Hessian in a colour-diagonal direction** is `τ (T²) ∑_p c(p) (curl r)(p)²`. -/
theorem sum_mul_trace_curlC_sq_smul_const (c : LatticePlaquette X ι → ℂ)
    (r : LatticeLink X ι → ℝ) (T : A) :
    ∑ p : LatticePlaquette X ι, c p * τ (curlC e (fun l ↦ (r l : ℂ) • T) p *
        curlC e (fun l ↦ (r l : ℂ) • T) p) =
      τ (T * T) * ∑ p : LatticePlaquette X ι, c p * ((Abelian.curl e r p ^ 2 : ℝ) : ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [curlC_smul_const, smul_mul_smul_comm, map_smul, smul_eq_mul]
  push_cast
  ring

end LatticeGauge
