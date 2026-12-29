/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSplit
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianOperator

/-!
# The centraliser part of the gauge-fixed form at the constant curvature backgrounds

On the fields with values in the centraliser of `exp (i ℝ t₀)` the linear objects of the regulated
identity at `U_s = curvatureBackground L N K t₀ θ c s` are those of the flat background
(`CurvatureTowerSplit`, (C1)–(C3)), except the Hessian, whose plaquettes carry the phases
`W_p = exp (i F_p t₀)`:

* `abs_backgroundHessian_sub_one_le_sum_sq_of_commute` (C4): **at a background whose links commute
  with the values of `Y` and whose plaquettes are within `δ` of `1`, the Hessian is the flat one up
  to `2 ‖τ‖ δ 16 d² (d + 1) ∑_l ‖Y(l)‖²`**: the covariant curls of `Y` are its flat curls
  (`pathHolonomyDeriv_eq_one_of_commute`), and the covariant decomposition
  (`abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq`) is exact at `1`;
* `dotProduct_towerHessianMatrix_mulVec`: the quadratic form of the Hessian matrix of the tower
  with zero multipliers is the Hessian `backgroundHessian` along the lines `t Y`
  (`deriv_deriv_comp_add_smul`);
* `sum_norm_sq_levelBasis_equivFun_symm_le`: `∑_l ‖Y(l)‖² ≤ (∑_a ‖b_a‖²) |x|²` in the coordinates
  `x` of `levelBasis b`;
* `abs_dotProduct_towerHessianMatrix_curvatureBackground_sub_one_le` (C4 at `U_s`): on the
  centraliser-valued fields, `|xᵀ H(U_s) x - xᵀ H(1) x| ≤ C_H |s| Θ ‖t₀‖ |x|²`, the plaquettes of
  `U_s` being within `|s| Θ ‖t₀‖` of `1` (`norm_plaquetteHolonomy_curvatureBackground_sub_one_le`),
  `C_H = 2 ‖τ‖ 16 d² (d + 1) ∑_a ‖b_a‖²`.

The remaining flat pieces in coordinates and the assembly:

* `of_repr_gaugeDirection_curvatureBackground_mulVec_eq_one`,
  `transpose_of_repr_gaugeDirection_curvatureBackground_mulVec_eq_one`: `X(U_s) μ = X(1) μ` and
  `X(U_s)ᵀ y = X(1)ᵀ y` on the fixed coordinates ((C3), `Matrix.transpose_mulVec_eq_of_fix`);
* `projection_mulVec_curvatureBackground_eq_one` (C5): an equivariant orthogonal projection onto
  `XᵀX (ker Q'(U_s))` agrees on the fixed gauge functions with any orthogonal projection onto
  `X₁ᵀX₁ (ker Q'(1))` (`Matrix.projection_laplacian_mulVec_eq_of_fix`);
* `exists_forall_le_gaugeFixed_curvatureBackground_of_one`: **the centraliser part of the
  gauge-fixed bound at `U_s` follows from the flat one**, with `γ` lowered by
  `K' C_H |s| Θ ‖t₀‖ ≤ K' C_H κ₀ L^{-2K}` (rs18 (R6.20) with vanishing constraint and gauge
  defects, (C1)–(C5)). The flat bound is the tower form of the multiscale coercivity at `U = 1`.

The multiplier term of the regulated identity vanishes at `U_s`: `U_s` is a critical point of the
plaquette action for quantized flux
(`fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero`), so the Hessian matrix carries
zero multipliers.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LatticeGauge

/-! ### The Hessian on fields commuting with the background -/

section Hessian

variable {X ι A : Type*} [CStarAlgebra A]

/-- **The covariant curl of a field commuting with the background is its flat curl**: every
transport of the background acts trivially on its values (`pathHolonomyDeriv_eq_one_of_commute`). -/
theorem covariantCurlC_eq_one_of_commute [AddCommGroup X] [LinearOrder ι] (e : ι → X)
    {W : LatticeLink X ι → unitary A} {Y : LatticeLink X ι → selfAdjoint A}
    (hWY : ∀ l l', Commute (W l : A) (Y l')) (p : LatticePlaquette X ι) :
    covariantCurlC e W (fun l ↦ (Y l : A)) p =
      covariantCurlC e (1 : LatticeLink X ι → unitary A) (fun l ↦ (Y l : A)) p := by
  rw [covariantCurlC_coe, covariantCurlC_coe, pathHolonomyDeriv_eq_one_of_commute _ hWY]

variable [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

/-- **The Hessian at a background is flat on the fields commuting with it, up to the curvature of
its plaquettes** (step (C4) of exit (ii)): on the torus `(ℤ/M)^ι`, if the links of `W` commute with
the values of `Y` and every plaquette of `W` is within `δ` of `1`,
`|H_W(Y) - H_1(Y)| ≤ 2 ‖τ‖ δ 16 d² (d + 1) ∑_l ‖Y(l)‖²`. The covariant curls of `Y` at `W` are its
curls at `1` (`pathHolonomyDeriv_eq_one_of_commute`); at `1` the covariant decomposition is exact.
No condition on the links: this holds at nonzero flux. -/
theorem abs_backgroundHessian_sub_one_le_sum_sq_of_commute
    {W : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A} (hWY : ∀ l l', Commute (W l : A) (Y l')) :
    |backgroundHessian (Pi.single · 1) W τ Finset.univ Y -
        backgroundHessian (Pi.single · 1) 1 τ Finset.univ Y| ≤
      2 * ‖τ‖ * δ * (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
        ∑ l, ‖(Y l : A)‖ ^ 2 := by
  have hC := covariantCurlC_eq_one_of_commute (Pi.single · (1 : ZMod M)) hWY
  have h1 := abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq hδ hW τ hτ Y
  simp only [hC] at h1
  have h0 := abs_backgroundHessian_sub_sum_covariantCurlC_le (Pi.single · (1 : ZMod M)) 1 τ hτ
    Finset.univ Y
  simp only [plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_one, OneMemClass.coe_one, sub_self,
    norm_zero, zero_mul, Finset.sum_const_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
  rwa [h0]

end Hessian

/-! ### The Hessian matrix of the tower -/

section Tower

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))

/-- **The quadratic form of the Hessian matrix of the tower is the Hessian along the lines**: with
zero multipliers, `xᵀ A x = (d/dt)² S(exp (i t Y) U) |₀` for the field `Y` with coordinates `x`
(the Lagrangian is the plaquette action, analytic, `deriv_deriv_comp_add_smul`). -/
theorem dotProduct_towerHessianMatrix_mulVec (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (x : levelCoordIndex ι κ L N K → ℝ) :
    x ⬝ᵥ (towerHessianMatrix b τ P U m 0 *ᵥ x) =
      backgroundHessian (Pi.single · 1) U τ P ((levelBasis b K).equivFun.symm x) := by
  classical
  set Y := (levelBasis b K).equivFun.symm x
  have hf : towerLagrangian τ P U m 0 =
      fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y) := by
    funext Y
    simp [towerLagrangian]
  obtain ⟨β, hβ⟩ : ∃ β : FineField ι A L N K →ₗ[ℝ] FineField ι A L N K →ₗ[ℝ] ℝ,
      ∀ u v, β u v = fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0 u v :=
    ⟨ContinuousLinearMap.coeLM ℝ ∘ₗ
      (fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0).toLinearMap, fun _ _ ↦ rfl⟩
  have hH : towerHessianMatrix b τ P U m 0 =
      LinearMap.toMatrix₂ (levelBasis b K) (levelBasis b K) β := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, hβ]
    rfl
  have hrepr (i : levelCoordIndex ι κ L N K) : (levelBasis b K).repr Y i = x i := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hC2 : ContDiffAt ℝ 2 (towerLagrangian τ P U m 0) 0 := by
    rw [hf]
    exact (analyticAt_plaquetteAction_twistField _ τ P U 0).contDiffAt
  have hline := deriv_deriv_comp_add_smul hC2 Y
  simp only [zero_add] at hline
  calc x ⬝ᵥ (towerHessianMatrix b τ P U m 0 *ᵥ x)
      = Matrix.toLinearMap₂' ℝ (LinearMap.toMatrix₂ (levelBasis b K) (levelBasis b K) β) x x := by
        rw [hH, Matrix.toLinearMap₂'_apply']
    _ = Matrix.toLinearMap₂ (levelBasis b K) (levelBasis b K)
          (LinearMap.toMatrix₂ (levelBasis b K) (levelBasis b K) β) Y Y := by
        rw [Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂_apply]
        simp only [hrepr]
    _ = fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0 Y Y := by
        rw [Matrix.toLinearMap₂_toMatrix₂, hβ]
    _ = backgroundHessian (Pi.single · 1) U τ P Y := by
        rw [← hline, hf]
        rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The operator norm is at most the coordinate norm** up to `∑_a ‖b_a‖²`:
`‖y‖² ≤ (∑_a ‖b_a‖²) |b y|²` (Cauchy–Schwarz on `y = ∑_a (b y)_a b_a`). -/
theorem norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun (y : selfAdjoint A) :
    ‖(y : A)‖ ^ 2 ≤ (∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun y ⬝ᵥ b.equivFun y) := by
  have hy : (y : A) = ∑ a, b.equivFun y a • (b a : A) := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul,
      Module.Basis.equivFun_apply]
  have h1 : ‖(y : A)‖ ≤ ∑ a, ‖(b a : A)‖ * |b.equivFun y a| := by
    rw [hy]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ‖(b a : A)‖)
    (fun a ↦ |b.equivFun y a|)
  simp only [sq_abs] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans_eq ?_)
  simp only [dotProduct, sq]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The coordinate norm is at most `‖τ‖` times the square of the operator norm** in a
trace-orthonormal basis: `|b y|² = τ (y²) ≤ ‖τ‖ ‖y‖²`. -/
theorem dotProduct_equivFun_le_norm_sq [DecidableEq κ] {τ : A →L[ℝ] ℝ}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (y : selfAdjoint A) :
    b.equivFun y ⬝ᵥ b.equivFun y ≤ ‖τ‖ * ‖(y : A)‖ ^ 2 := by
  have h : b.equivFun y ⬝ᵥ b.equivFun y = τ ((y : A) * y) := by
    rw [selfAdjoint.trace_mul_eq_sum_repr_mul hb]
    simp [dotProduct, Module.Basis.equivFun_apply]
  rw [h, sq]
  calc τ ((y : A) * y) ≤ ‖τ ((y : A) * y)‖ := Real.le_norm_self _
    _ ≤ ‖τ‖ * ‖(y : A) * y‖ := τ.le_opNorm _
    _ ≤ ‖τ‖ * (‖(y : A)‖ * ‖(y : A)‖) := by gcongr; exact norm_mul_le _ _

/-- **The fields in coordinates**: `∑_l ‖Y(l)‖² ≤ (∑_a ‖b_a‖²) |x|²` for the field `Y` with the
coordinates `x` in `levelBasis b` (`norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun` on every
link). -/
theorem sum_norm_sq_levelBasis_equivFun_symm_le {i : ℕ} (x : levelCoordIndex ι κ L N i → ℝ) :
    ∑ l, ‖((levelBasis b i).equivFun.symm x l : A)‖ ^ 2 ≤ (∑ a, ‖(b a : A)‖ ^ 2) * (x ⬝ᵥ x) := by
  set Y := (levelBasis b i).equivFun.symm x
  have hr (l : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : κ) :
      b.equivFun (Y l) a = x (l, a) := by
    rw [Module.Basis.equivFun_apply, ← levelBasis_repr_apply b Y (l, a),
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  calc ∑ l, ‖(Y l : A)‖ ^ 2 ≤ ∑ l, (∑ a, ‖(b a : A)‖ ^ 2) * ∑ a, x (l, a) * x (l, a) :=
        Finset.sum_le_sum fun l _ ↦ (norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (Y l)).trans
          (le_of_eq (by simp only [dotProduct, hr]))
    _ = (∑ a, ‖(b a : A)‖ ^ 2) * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum, dotProduct, Fintype.sum_prod_type]

end Tower

/-! ### The Hessian at `U_s` on the centraliser -/

section Curvature

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [Nonempty ι] [Fintype κ] in
/-- **The plaquettes of `U_s` are within `|s| Θ ‖t₀‖` of `1`**: they are
`exp (i s (θ(e_μ, e_ν) - θ(e_ν, e_μ)) t₀)` under flux quantization
(`plaquetteHolonomy_lineField_torusCurvatureField`). -/
theorem norm_plaquetteHolonomy_curvatureBackground_sub_one_le {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (curvatureBackground L N K t₀ θ c s) p : unitary A) :
        A) - 1‖ ≤ |s| * Θ * ‖t₀‖ := by
  rw [curvatureBackground, plaquetteHolonomy_lineField_torusCurvatureField hq]
  refine (Unitary.norm_expUnitary_smul_sub_one_le _ _).trans ?_
  simp only [AddMonoidHom.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  gcongr
  exact hΘ p.dir1 p.dir2

/-- **The Hessian at `U_s` on the centraliser is flat up to the plaquette phases** (step (C4) of
exit (ii)): for every field `Y` with values commuting with `t₀`, in the coordinates `x` of
`levelBasis b`, `|xᵀ H(U_s) x - xᵀ H(1) x| ≤ 2 ‖τ‖ 16 d² (d + 1) (∑_a ‖b_a‖²) |s| Θ ‖t₀‖ |x|²`,
`H` the Hessian matrix of the tower with zero multipliers. No smallness of `s` is needed. -/
theorem abs_dotProduct_towerHessianMatrix_curvatureBackground_sub_one_le
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (m : ℕ) {Y : FineField ι A L N K} (hY : ∀ l, Commute (t₀ : A) (Y l)) :
    |(levelBasis b K).equivFun Y ⬝ᵥ (towerHessianMatrix b τ Finset.univ
          (curvatureBackground L N K t₀ θ c s) m 0 *ᵥ (levelBasis b K).equivFun Y) -
        (levelBasis b K).equivFun Y ⬝ᵥ
          (towerHessianMatrix b τ Finset.univ 1 m 0 *ᵥ (levelBasis b K).equivFun Y)| ≤
      2 * ‖τ‖ * (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
        (∑ a, ‖(b a : A)‖ ^ 2) * (|s| * Θ * ‖t₀‖) *
          ((levelBasis b K).equivFun Y ⬝ᵥ (levelBasis b K).equivFun Y) := by
  rw [dotProduct_towerHessianMatrix_mulVec, dotProduct_towerHessianMatrix_mulVec,
    LinearEquiv.symm_apply_apply]
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hδ : 0 ≤ |s| * Θ * ‖t₀‖ := by positivity
  have h := abs_backgroundHessian_sub_one_le_sum_sq_of_commute hδ
    (norm_plaquetteHolonomy_curvatureBackground_sub_one_le (c := c) hq hΘ) τ hτ
    (Y := Y) fun l l' ↦ commute_coe_expUnitary_smul (hY l') _
  have hY2 := sum_norm_sq_levelBasis_equivFun_symm_le b ((levelBasis b K).equivFun Y)
  rw [LinearEquiv.symm_apply_apply] at hY2
  refine h.trans ?_
  calc 2 * ‖τ‖ * (|s| * Θ * ‖t₀‖) *
        (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) * ∑ l, ‖(Y l : A)‖ ^ 2 ≤
      2 * ‖τ‖ * (|s| * Θ * ‖t₀‖) *
        (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
          ((∑ a, ‖(b a : A)‖ ^ 2) *
            ((levelBasis b K).equivFun Y ⬝ᵥ (levelBasis b K).equivFun Y)) := by gcongr
    _ = _ := by ring

end Curvature

/-! ### The projection at `U_s` on the centraliser and the assembly -/

section Assembly

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

open selfAdjoint

omit [Nonempty ι] [DecidableEq κ] in
/-- The matrix of the gauge directions acts by `D(W)` on the gauge function of coordinates `μ`. -/
theorem of_repr_gaugeDirection_mulVec (b : Module.Basis κ ℝ (selfAdjoint A))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
    Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) W (Pi.single g.1 (b g.2))) r) *ᵥ μ =
      (levelBasis b K).equivFun
        (gaugeDirection (Pi.single · 1) W ((levelSiteBasis b K).equivFun.symm μ)) := by
  classical
  rw [of_repr_gaugeDirection_eq_toMatrix, toMatrix_mulVec_eq_equivFun]
  rfl

omit [Nonempty ι] in
/-- **The gauge directions at `U_s` are flat on the fixed gauge functions** ((C3) in coordinates):
a gauge function fixed by every `1 ⊗ M_{g_φ}` takes values in the commutant of `t₀`. -/
theorem of_repr_gaugeDirection_curvatureBackground_mulVec_eq_one
    (b : Module.Basis κ ℝ (selfAdjoint A)) (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (s : ℝ) {μ : (ι → ZMod (towerSize L N K)) × κ → ℝ}
    (hμ : ∀ φ : ℝ, ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
        LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) *ᵥ μ = μ) :
    Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
        (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ μ =
      Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) 1 (Pi.single g.1 (b g.2))) r) *ᵥ μ := by
  rw [of_repr_gaugeDirection_mulVec, of_repr_gaugeDirection_mulVec,
    gaugeDirection_curvatureBackground_eq_one t₀ θ c s fun x ↦
      (forall_commute_expUnitary_smul_iff ((levelSiteBasis b K).equivFun.symm μ x).2).1 fun φ ↦
        (forall_one_kronecker_mulVec_eq_iff b t₀ (levelSiteBasis b K) rfl μ).1 hμ φ x]

omit [Nonempty ι] in
/-- **The adjoint gauge directions at `U_s` are flat on the fixed fields**: `X(U_s)ᵀ y = X(1)ᵀ y`
for every field `y` fixed by every `1 ⊗ M_{g_φ}` (`Matrix.transpose_mulVec_eq_of_fix`). -/
theorem transpose_of_repr_gaugeDirection_curvatureBackground_mulVec_eq_one
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ) {y : levelCoordIndex ι κ L N K → ℝ}
    (hy : ∀ φ : ℝ, ((1 : Matrix (LatticeLink (ι → ZMod (towerSize L N K)) ι)
        (LatticeLink (ι → ZMod (towerSize L N K)) ι) ℝ) ⊗ₖ
        LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) *ᵥ y = y) :
    (Matrix.of fun (r : levelCoordIndex ι κ L N K) (g : (ι → ZMod (towerSize L N K)) × κ) ↦
        (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r)ᵀ *ᵥ y =
      (Matrix.of fun (r : levelCoordIndex ι κ L N K) (g : (ι → ZMod (towerSize L N K)) × κ) ↦
        (levelBasis b K).repr (gaugeDirection (Pi.single · 1) 1 (Pi.single g.1 (b g.2))) r)ᵀ *ᵥ
        y := by
  have hM (φ : ℝ) := selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self hτ hb
    (expUnitary (φ • t₀))
  have hg (φ : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      Commute (expUnitary (φ • t₀) : A) (curvatureBackground L N K t₀ θ c s l) :=
    commute_coe_expUnitary_smul (commute_coe_expUnitary_smul (Commute.refl _) _).symm φ
  have hg₁ (φ : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      Commute (expUnitary (φ • t₀) : A)
        ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l) := by
    simp
  exact Matrix.transpose_mulVec_eq_of_fix (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ of_repr_gaugeDirection_mul_one_kronecker b (hg φ))
    (fun φ ↦ of_repr_gaugeDirection_mul_one_kronecker b (hg₁ φ))
    (fun μ hμ ↦ of_repr_gaugeDirection_curvatureBackground_mulVec_eq_one b t₀ θ c s hμ) hy

omit [Nonempty ι] in
/-- **The projection at `U_s` is the flat one on the centraliser** (step (C5) of exit (ii)): for
`|s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (C_l + 1))`, an equivariant orthogonal projection `R` onto
`XᵀX (ker Q'_{K-k}(U_s))` and an orthogonal projection `R₁` onto `X₁ᵀX₁ (ker Q'_{K-k}(1))` agree on
the centraliser-valued gauge functions: `D` and `Q'` are flat there ((C2), (C3)), and the
orthogonal projections are determined on the fixed vectors by the data on the fixed vectors
(`Matrix.projection_laplacian_mulVec_eq_of_fix`). -/
theorem projection_mulVec_curvatureBackground_eq_one (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ)
    {X X₁ : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    (hX : X = Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
      (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r))
    (hX₁ : X₁ = Matrix.of (fun r g ↦ (levelBasis b K).repr
      (gaugeDirection (Pi.single · 1) 1 (Pi.single g.1 (b g.2))) r))
    {R R₁ : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ}
    (hRN : ∀ μ, towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
      (fun x ↦ ∑ a, μ (x, a) • b a) = 0 → R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ))
    (hsol : ∀ f, ∃ μ, towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
      (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧ Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f)
    (hkill : ∀ v, (∀ μ, towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
      (fun x ↦ ∑ a, μ (x, a) • b a) = 0 → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0)
    (hRc : ∀ φ : ℝ, R * ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
        LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) =
      ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
        LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) * R)
    (hRN₁ : ∀ μ, towerGaugeAverage F 1 (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
      R₁ *ᵥ (X₁ᵀ *ᵥ (X₁ *ᵥ μ)) = X₁ᵀ *ᵥ (X₁ *ᵥ μ))
    (hkill₁ : ∀ v, (∀ μ, towerGaugeAverage F 1 (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
      v ⬝ᵥ (X₁ᵀ *ᵥ (X₁ *ᵥ μ)) = 0) → R₁ *ᵥ v = 0)
    {f : (ι → ZMod (towerSize L N K)) × κ → ℝ}
    (hf : ∀ φ : ℝ, ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
        LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) *ᵥ f = f) :
    R *ᵥ f = R₁ *ᵥ f := by
  subst hX hX₁
  have hM (φ : ℝ) := selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self hτ hb
    (expUnitary (φ • t₀))
  have hg (φ : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      Commute (expUnitary (φ • t₀) : A) (curvatureBackground L N K t₀ θ c s l) :=
    commute_coe_expUnitary_smul (commute_coe_expUnitary_smul (Commute.refl _) _).symm φ
  have hg₁ (φ : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      Commute (expUnitary (φ • t₀) : A)
        ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l) := by
    simp
  have hl₁ (φ : ℝ) (j : ℕ) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      Commute (expUnitary (φ • t₀) : A)
        (levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j l) := by
    rw [levelFieldN_one]
    simp
  have hker (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
      LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
          (towerGaugeAverage F V (K - k)) *ᵥ μ = 0 ↔
        towerGaugeAverage F V (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 := by
    rw [toMatrix_mulVec_eq_equivFun, levelSiteBasis_equivFun_symm_apply,
      LinearEquiv.map_eq_zero_iff]
  have hω (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ)
      (hμ : ∀ φ : ℝ, ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
        LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) *ᵥ μ = μ)
      (x : ι → ZMod (towerSize L N K)) :
      Commute (t₀ : A) ((levelSiteBasis b K).equivFun.symm μ x) :=
    (forall_commute_expUnitary_smul_iff ((levelSiteBasis b K).equivFun.symm μ x).2).1 fun φ ↦
      (forall_one_kronecker_mulVec_eq_iff b t₀ (levelSiteBasis b K) rfl μ).1 hμ φ x
  refine Matrix.projection_laplacian_mulVec_eq_of_fix
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ transpose_one_kronecker_mul_self (hM φ))
    (fun φ ↦ of_repr_gaugeDirection_mul_one_kronecker b (hg φ))
    (fun φ ↦ toMatrix_towerGaugeAverage_mul_one_kronecker b F
      (commute_levelFieldN_curvatureBackground (c := c) hq hΘ hκπ φ) (Nat.sub_le K k))
    (fun φ ↦ of_repr_gaugeDirection_mul_one_kronecker b (hg₁ φ))
    (fun φ ↦ toMatrix_towerGaugeAverage_mul_one_kronecker b F (hl₁ φ) (Nat.sub_le K k))
    (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_) (fun μ hμ ↦ hRN μ ((hker _ μ).1 hμ)) (fun f ↦ ?_)
    (fun v hv ↦ hkill v fun μ hμ ↦ hv μ ((hker _ μ).2 hμ)) hRc
    (fun μ hμ ↦ hRN₁ μ ((hker _ μ).1 hμ))
    (fun v hv ↦ hkill₁ v fun μ hμ ↦ hv μ ((hker _ μ).2 hμ)) hf
  · exact of_repr_gaugeDirection_curvatureBackground_mulVec_eq_one b t₀ θ c s hμ
  · rw [toMatrix_mulVec_eq_equivFun, toMatrix_mulVec_eq_equivFun,
      towerGaugeAverage_curvatureBackground_eq_one hq hΘ hκπ F (Nat.sub_le K k) _ (hω μ hμ)]
  · obtain ⟨μ, hμ, he⟩ := hsol f
    exact ⟨μ, (hker _ μ).2 hμ, he⟩


/-- **The centraliser part of the gauge-fixed bound at `U_s` follows from the flat one** (the
assembly of exit (ii); rs18 (R6.20) with vanishing constraint and gauge defects): there is
`κ₀ > 0` such that on every tower, at every `U_s` with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every equivariant orthogonal projection `R` onto
`XᵀX (ker Q'_{K-k}(U_s))` (as given by
`exists_forall_le_gaugeFixed_curvatureBackground_of_centraliser`) and every orthogonal projection
`R₁` onto `X₁ᵀX₁ (ker Q'_{K-k}(1))`: if `γ |x|² ≤ K' (xᵀ H(1) x + |R₁ X₁ᵀ x|² + w |Q^B(1) x|²)` on
the centraliser-valued fields, then on them
`(γ - K' C_H |s| Θ ‖t₀‖) |x|² ≤ K' (xᵀ H(U_s) x + |R Xᵀ x|² + w |Q^B(U_s) x|²)`,
`C_H = 2 ‖τ‖ 16 d² (d + 1) ∑_a ‖b_a‖²`. `Q^B`, `Xᵀ` and `R` are flat there ((C1), (C3), (C5)), the
Hessian up to the plaquette phases (C4). -/
theorem exists_forall_le_gaugeFixed_curvatureBackground_of_one (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ), k ≤ K →
      ∀ X X₁ : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
        (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) →
      X₁ = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) 1 (Pi.single g.1 (b g.2))) r) →
      ∀ QB QB₁, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage F (curvatureBackground L N K t₀ θ c s) (K - k)) →
      QB₁ = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage F 1 (K - k)) →
      ∀ R R₁ : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      (∀ μ, towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
        (fun x ↦ ∑ a, μ (x, a) • b a) = 0 → R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) →
      (∀ f, ∃ μ, towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
        (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧ Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) →
      (∀ v, (∀ μ, towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
        (fun x ↦ ∑ a, μ (x, a) • b a) = 0 → v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) →
      (∀ φ : ℝ, R * ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) =
        ((1 : Matrix (ι → ZMod (towerSize L N K)) (ι → ZMod (towerSize L N K)) ℝ) ⊗ₖ
          LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) * R) →
      (∀ μ, towerGaugeAverage F 1 (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
        R₁ *ᵥ (X₁ᵀ *ᵥ (X₁ *ᵥ μ)) = X₁ᵀ *ᵥ (X₁ *ᵥ μ)) →
      (∀ v, (∀ μ, towerGaugeAverage F 1 (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
        v ⬝ᵥ (X₁ᵀ *ᵥ (X₁ *ᵥ μ)) = 0) → R₁ *ᵥ v = 0) →
      ∀ γ w K' : ℝ, 0 ≤ K' →
      (∀ Y : FineField ι A L N K, (∀ (φ : ℝ) l, Commute (expUnitary (φ • t₀) : A) (Y l)) →
        γ * ((levelBasis b K).equivFun Y ⬝ᵥ (levelBasis b K).equivFun Y) ≤
          K' * ((levelBasis b K).equivFun Y ⬝ᵥ (towerHessianMatrix b τ Finset.univ 1 k 0 *ᵥ
              (levelBasis b K).equivFun Y) +
            (R₁ *ᵥ (X₁ᵀ *ᵥ (levelBasis b K).equivFun Y)) ⬝ᵥ
              (R₁ *ᵥ (X₁ᵀ *ᵥ (levelBasis b K).equivFun Y)) +
            w * ((QB₁ *ᵥ (levelBasis b K).equivFun Y) ⬝ᵥ (QB₁ *ᵥ (levelBasis b K).equivFun Y)))) →
      ∀ Y : FineField ι A L N K, (∀ (φ : ℝ) l, Commute (expUnitary (φ • t₀) : A) (Y l)) →
        (γ - K' * (2 * ‖τ‖ * (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
            (∑ a, ‖(b a : A)‖ ^ 2) * (|s| * Θ * ‖t₀‖))) *
            ((levelBasis b K).equivFun Y ⬝ᵥ (levelBasis b K).equivFun Y) ≤
          K' * ((levelBasis b K).equivFun Y ⬝ᵥ (towerHessianMatrix b τ Finset.univ
              (curvatureBackground L N K t₀ θ c s) k 0 *ᵥ (levelBasis b K).equivFun Y) +
            (R *ᵥ (Xᵀ *ᵥ (levelBasis b K).equivFun Y)) ⬝ᵥ
              (R *ᵥ (Xᵀ *ᵥ (levelBasis b K).equivFun Y)) +
            w * ((QB *ᵥ (levelBasis b K).equivFun Y) ⬝ᵥ (QB *ᵥ (levelBasis b K).equivFun Y))) := by
  obtain ⟨κ₁, hκ₁, H1⟩ := exists_towerBlockSumAverage_curvatureBackground_eq_one (ι := ι) (A := A) L
  have hCl : 0 < Real.pi / (2 * (loopFluxConst ι L + 1)) := by
    have := loopFluxConst_nonneg (ι := ι) L
    positivity
  refine ⟨min κ₁ (Real.pi / (2 * (loopFluxConst ι L + 1))), lt_min hκ₁ hCl,
    fun N K _ t₀ θ c s Θ hq hΘ hκ F k hk X X₁ hX hX₁ QB QB₁ hQB hQB₁ R R₁ hRN hsol hkill hRc hRN₁
      hkill₁ γ w K' hK' hflat Y hY ↦ ?_⟩
  have hκπ := hκ.trans (min_le_right _ _)
  have hYc (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : Commute (t₀ : A) (Y l) :=
    (forall_commute_expUnitary_smul_iff (Y l).2).1 fun φ ↦ hY φ l
  have hM (φ : ℝ) := selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self hτ hb
    (expUnitary (φ • t₀))
  have hxfix : ∀ φ : ℝ, ((1 : Matrix (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticeLink (ι → ZMod (towerSize L N K)) ι) ℝ) ⊗ₖ
      LinearMap.toMatrix b b (unitaryConjLinear (expUnitary (φ • t₀)))) *ᵥ
        (levelBasis b K).equivFun Y = (levelBasis b K).equivFun Y :=
    (forall_one_kronecker_mulVec_eq_iff b t₀ (levelBasis b K) rfl _).2 fun φ l ↦ by
      rw [LinearEquiv.symm_apply_apply]
      exact hY φ l
  -- `Q^B` (C1)
  have hQ : QB *ᵥ (levelBasis b K).equivFun Y = QB₁ *ᵥ (levelBasis b K).equivFun Y := by
    rw [hQB, hQB₁, toMatrix_mulVec_eq_equivFun, toMatrix_mulVec_eq_equivFun,
      LinearEquiv.symm_apply_apply,
      H1 N K t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _)) F (Nat.sub_le K k) Y hYc]
  -- `Xᵀ` (C3) and `R` (C5)
  have hXt : Xᵀ *ᵥ (levelBasis b K).equivFun Y = X₁ᵀ *ᵥ (levelBasis b K).equivFun Y := by
    rw [hX, hX₁]
    exact transpose_of_repr_gaugeDirection_curvatureBackground_mulVec_eq_one b τ hτ hb t₀ θ c s
      hxfix
  have hg₁ (φ : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      Commute (expUnitary (φ • t₀) : A)
        ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l) := by
    simp
  have hX₁' (φ : ℝ) := hX₁ ▸ of_repr_gaugeDirection_mul_one_kronecker b (hg₁ φ)
  have hR : R *ᵥ (X₁ᵀ *ᵥ (levelBasis b K).equivFun Y) =
      R₁ *ᵥ (X₁ᵀ *ᵥ (levelBasis b K).equivFun Y) :=
    projection_mulVec_curvatureBackground_eq_one b τ hτ hb hq hΘ hκπ F k hX hX₁ hRN hsol hkill hRc
      hRN₁ hkill₁ (Matrix.mulVec_eq_of_mul_eq (fun φ ↦ Matrix.transpose_mul_eq_of_mul_eq
        (transpose_one_kronecker_mul_self (hM φ)) (transpose_one_kronecker_mul_self (hM φ))
        (hX₁' φ)) hxfix)
  -- the Hessian (C4)
  have hH := (abs_le.1 (abs_dotProduct_towerHessianMatrix_curvatureBackground_sub_one_le b τ hτ
    (c := c) hq hΘ k hYc)).1
  rw [hXt, hR, hQ]
  linarith [mul_le_mul_of_nonneg_left hH hK', hflat Y hY]

end Assembly

end LatticeGauge
