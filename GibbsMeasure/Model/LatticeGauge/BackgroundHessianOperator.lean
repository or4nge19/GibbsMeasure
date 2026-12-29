/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.Gradient.Hessian
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianClose
public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMajorant

/-!
# The Hessian operator of the plaquette action at a background

Let `E` be a real inner product space of fluctuations with coordinates
`φ : E →L[ℝ] (LatticeLink X ι → selfAdjoint A)`. The plaquette action in the twist chart at the
background `W`, `u ↦ ∑_p τ (1 - U_p (exp (i φ u) W))`, is analytic
(`analyticAt_plaquetteAction_twistField` of `TowerFluctuation`). Its Hessian operator at `0`
(`backgroundHessianOp`, the derivative of the gradient, `Gradient/Hessian`) is symmetric
(`isSymmetric_backgroundHessianOp`) and its form is the Hessian along lines of
`BackgroundHessian` (`inner_backgroundHessianOp_self`):

  `⟪H_W u, u⟫ = backgroundHessian W (φ u) = (d/dt)² S(exp (i t φ u) W) |₀`.

**The zero-flux sector** (`norm_backgroundHessianOp_sub_le`): on the torus `(ℤ/M)^ι`, for
coordinates dominated by the norm, `∑_l ‖φ u (l)‖² ≤ κ ‖u‖²`, and a background with **every link**
within `δ` of `1`, `‖H_W - H_1‖ ≤ ‖τ‖ (16 δ (2 + 8 δ) + 4 δ) 16 d² (d + 1) κ`, uniformly in the
volume (from `abs_backgroundHessian_sub_le_sum_sq`). Global link closeness forces zero flux (the
plaquette angles are coboundaries of small link angles and telescope): this does not cover a
nonzero-flux small-field background such as the constant curvature `U_s`. The gauge-invariant
statement, under plaquette smallness, is the covariant decomposition `Δ(U) = D_U⋆D_U + Δ′(U)` of
CMP 99b (3.10) (`abs_backgroundHessian_sub_sum_covariantCurlC_le`, `BackgroundHessianClose`); its
plaquette hypothesis holds at nonzero flux, at the constant curvature torus fields
(`norm_plaquetteHolonomy_lineField_torusCurvatureField_sub_one_le`).

The domination hypothesis holds for the scalar fields `u ↦ (u_l • 1)_l` on
`EuclideanSpace ℝ (LatticeLink X ι)` with `κ = ‖1‖²` (`sum_norm_scalarField_sq`), which are all
the fields for `A = ℂ`.

**Not here.** The coercivity of `D_U⋆D_U` on the constraint space `ker Q(U) ∩ ker R(U) D⋆(U)`
(owed, O1-EST), hence the constrained Green operator of the actual Hessian; the weighted norms of
RS17 (9.8); a change of `Q` or of the gauge slice with the background (CHART-X); Hilbert–Schmidt
coordinates of `su(n)`.
-/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace Gradient

namespace LatticeGauge

section Operator

variable {X ι A E : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (e : ι → X) (W : LatticeLink X ι → unitary A) (τ : A →L[ℝ] ℝ)
  (P : Finset (LatticePlaquette X ι)) (φ : E →L[ℝ] (LatticeLink X ι → selfAdjoint A))

omit [CompleteSpace E] in
/-- The plaquette action in the coordinates `φ` is smooth (it is analytic:
`analyticAt_plaquetteAction_twistField`). -/
theorem contDiffAt_plaquetteAction_twistField_comp [Finite X] [Finite ι] (u₀ : E)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun u ↦ plaquetteAction e τ P (twistField W (φ u))) u₀ := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite ι
  exact ((analyticAt_plaquetteAction_twistField e τ P W (φ u₀)).comp
    (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := E)
      (F := LatticeLink X ι → selfAdjoint A) φ u₀)).contDiffAt

/-- **The Hessian operator of the plaquette action at the background `W`** in the coordinates
`φ`: the derivative at `0` of the gradient of `u ↦ ∑_p τ (1 - U_p (exp (i φ u) W))`. -/
noncomputable def backgroundHessianOp : E →L[ℝ] E :=
  fderiv ℝ (∇ fun u ↦ plaquetteAction e τ P (twistField W (φ u))) 0

/-- **The form of the Hessian operator is the Hessian along lines**:
`⟪H_W u, u⟫ = (d/dt)² S(exp (i t φ u) W) |₀`. -/
theorem inner_backgroundHessianOp_self [Finite X] [Finite ι] (u : E) :
    ⟪backgroundHessianOp e W τ P φ u, u⟫_ℝ = backgroundHessian e W τ P (φ u) := by
  rw [backgroundHessianOp,
    inner_fderiv_gradient_self (contDiffAt_plaquetteAction_twistField_comp e W τ P φ 0)]
  simp only [zero_add, map_smul]
  rfl

/-- **The Hessian operator is symmetric.** -/
theorem isSymmetric_backgroundHessianOp [Finite X] [Finite ι] :
    (backgroundHessianOp e W τ P φ : E →ₗ[ℝ] E).IsSymmetric :=
  isSymmetric_fderiv_gradient (contDiffAt_plaquetteAction_twistField_comp e W τ P φ 0)

end Operator

/-! ### The perturbation on the torus, uniformly in the volume -/

section Torus

variable {ι A E : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {M : ℕ} [NeZero M] (τ : A →L[ℝ] ℝ)
  (φ : E →L[ℝ] (LatticeLink (ι → ZMod M) ι → selfAdjoint A))

/-- **The zero-flux sector: the Hessian operator at a background with every link near `1` is the
flat one plus a perturbation small in norm, uniformly in the volume**: on the torus, for a
background with every link within `δ` of `1` (hence of zero flux) and coordinates with
`∑_l ‖φ u (l)‖² ≤ κ ‖u‖²`, `‖H_W - H_1‖ ≤ ‖τ‖ (16 δ (2 + 8 δ) + 4 δ) 16 d² (d + 1) κ`. The
gauge-invariant form, under plaquette smallness, is
`abs_backgroundHessian_sub_sum_covariantCurlC_le`. -/
theorem norm_backgroundHessianOp_sub_le {W : LatticeLink (ι → ZMod M) ι → unitary A} {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hW : ∀ l, ‖(W l : A) - 1‖ ≤ δ) (hκ : 0 ≤ κ)
    (hφ : ∀ u, ∑ l, ‖((φ u l : selfAdjoint A) : A)‖ ^ 2 ≤ κ * ‖u‖ ^ 2) :
    ‖backgroundHessianOp (Pi.single · 1) W τ Finset.univ φ -
        backgroundHessianOp (Pi.single · 1) 1 τ Finset.univ φ‖ ≤
      ‖τ‖ * (16 * δ * (2 + 8 * δ) + 4 * δ) *
        (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) * κ := by
  have hc0 : 0 ≤ ‖τ‖ * (16 * δ * (2 + 8 * δ) + 4 * δ) *
      (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1) : ℝ)) := by positivity
  refine ContinuousLinearMap.opNorm_le_of_abs_inner_self_le ?_ (mul_nonneg hc0 hκ) fun u ↦ ?_
  · rw [ContinuousLinearMap.toLinearMap_sub]
    exact (isSymmetric_backgroundHessianOp _ _ _ _ φ).sub
      (isSymmetric_backgroundHessianOp _ _ _ _ φ)
  · rw [sub_apply, inner_sub_left, inner_backgroundHessianOp_self,
      inner_backgroundHessianOp_self]
    refine (abs_backgroundHessian_sub_le_sum_sq hδ hW τ (φ u)).trans ?_
    rw [mul_assoc _ κ]
    exact mul_le_mul_of_nonneg_left (hφ u) hc0

end Torus

/-! ### A witness of the domination hypothesis: the scalar fields -/

section Scalar

variable {X ι A : Type*} [CStarAlgebra A] [Fintype X] [Fintype ι]

/-- **The scalar fields are dominated by the norm**: for `φ u = (u_l • 1)_l` on
`EuclideanSpace ℝ (LatticeLink X ι)`, `∑_l ‖φ u (l)‖² = ‖1‖² ‖u‖²` (the hypothesis of
`norm_backgroundHessianOp_sub_le` with `κ = ‖1‖²`; all the fields for `A = ℂ`). -/
theorem sum_norm_scalarField_sq (u : EuclideanSpace ℝ (LatticeLink X ι)) :
    ∑ l, ‖(((ContinuousLinearMap.pi fun l ↦
        (EuclideanSpace.proj l : EuclideanSpace ℝ (LatticeLink X ι) →L[ℝ] ℝ).smulRight
          (1 : selfAdjoint A)) u l : selfAdjoint A) : A)‖ ^ 2 = ‖(1 : A)‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [norm_smul, mul_pow, mul_comm]

end Scalar

/-! ### The plaquette hypothesis at nonzero flux -/

section Flux

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

omit [Fintype ι] in
/-- **Plaquette smallness at nonzero flux** (the hypothesis of
`abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq`): the constant curvature torus field
`exp (i T t₀)`, `T = torusCurvatureField M θ c κ`, `θ` flux quantized along `t₀` (of nonzero flux
for `θ = intPhase Θ` with `M² Θ ∈ 2πℤ` not symmetric, `isFluxQuantizedAlong_intPhase`), has every
plaquette within `exp (|θ(e_μ, e_ν) - θ(e_ν, e_μ)| ‖t₀‖) - 1` of `1`, although its links are not
all near `1`. -/
theorem norm_plaquetteHolonomy_lineField_torusCurvatureField_sub_one_le {M : ℕ} [NeZero M]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} (hq : IsFluxQuantizedAlong M θ t₀)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) (p : LatticePlaquette (ι → ZMod M) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (lineField t₀ (torusCurvatureField M θ c κ)) p :
        unitary A) : A) - 1‖ ≤
      Real.exp (|θ (Pi.single p.dir1 1) (Pi.single p.dir2 1) -
        θ (Pi.single p.dir2 1) (Pi.single p.dir1 1)| * ‖(t₀ : A)‖) - 1 := by
  rw [plaquetteHolonomy_lineField_torusCurvatureField hq c κ p, selfAdjoint.expUnitary_coe]
  refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs]

end Flux

end LatticeGauge
