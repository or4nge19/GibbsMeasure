/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Uniform
public import GibbsMeasure.Mathlib.Analysis.Matrix.SaddlePoint

/-!
# Background fields for local constraints, uniformly in the volume

The contraction argument of `BackgroundField/Uniform.lean` (T. Bałaban, CMP 102 (1985),
Theorem 1 with the bounds (7)–(10)) for an arbitrary local constraint `G` on the fields of
`(ℤ/LN)^ι`, with values on a finite set of rows `Y` placed at positions `pos`, in the axial
coordinates of the finest blocks. The one-step block average is the instance of
`BackgroundField/Uniform.lean`; the `(K + 1)`-step average with the gauge rows of the tower is
`exists_uniform_towerBackgroundField` (`BackgroundField/TowerUniform.lean`).

**Objects.** The multiplier pairing `m_μ w = ∑_y τ (μ(y) w(y))` (`rowPairing`). For a real matrix
`C` from the axial links to the rows: the linearised equations
`(x, μ) ↦ (C x, Dᵀ D x - Cᵀ μ)`, `D` the curl in axial coordinates (`constraintSaddleOp`), and,
when the saddle form and the propagator are invertible, its two-sided inverse
`(B, ρ) ↦ (H B + G ρ, Λ B + G' ρ)` by the saddle-point matrices of
`Mathlib/Analysis/Matrix/SaddlePoint.lean` (`constraintSaddleInv`, from `Matrix.saddle_iff`).
The equations (`IsConstraintCriticalEq`): `G(E Y) = b` and criticality of the holomorphic Wilson
action along every axial link with the multiplier pairing; with `G′(0) ∘ E = C` they read
`K x + N x = (b, 0)` (`constraintSaddleOp_add_constraintRemainder_eq_iff`), `N` the nonlinear part
(`constraintRemainder`, analytic: `analyticOnNhd_constraintRemainder`).

**The Lipschitz bound** (`norm_constraintRemainder_sub_le`). If every component of `G` is analytic
and bounded by `1` on the ball of radius `R` and blind to the links farther than `rG` from its
position, then on the ball of radius `R / 8`, `‖N x - N x'‖ ≤ C_N max (‖x‖, ‖x'‖) ‖x - x'‖` with
`C_N = max (8 / R²) (‖traceRiesz τ‖ (8 (2 M_W / R) / (R / 2)² + C_nt ‖τ‖ 16 / R²))`, `M_W` a
bound of the local Wilson actions on the ball and `C_nt` a bound of the number of rows within
`rG` of a site:
only those rows and the local Wilson action of the link enter, each controlled by the
dimension-free Cauchy estimates.

**Theorem** (`exists_constraintCritical_of_local`). With `‖K⁻¹‖ ≤ C_K` and
`ε = min (R / 4 / (4 C_K)) (1 / (4 C_K² (C_N + 1)))`: an analytic solution `ξ B` of the equations
for `‖B‖ < ε`, `‖ξ B‖ ≤ 2 C_K ‖B‖`, `‖ξ B - K⁻¹ (B, 0)‖ ≤ 4 C_K³ C_N ‖B‖²`, unique in the ball of
radius `2 C_K ε` (`exists_analyticOnNhd_solution_add`). The constants depend only on `R`, `M_W`,
`C_nt`, `C_K` and `τ`, hence are independent of the volume whenever these are.
-/

@[expose] public section

open Filter Topology Metric Matrix

namespace LatticeGauge

/-! ### The pairing of the multipliers -/

section RowPairing

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] (Y : Type*) [Fintype Y]
  (τ : A →L[ℂ] ℂ)

/-- **The multiplier pairing on the rows `Y`**: `μ ↦ (w ↦ ∑_y τ (μ(y) w(y)))`. -/
noncomputable def rowPairing : (Y → A) →L[ℂ] StrongDual ℂ (Y → A) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ ∑ y, (traceDual τ (μ y)).comp (ContinuousLinearMap.proj y)
      map_add' := fun μ μ' ↦ by
        simp only [Pi.add_apply, map_add, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]
      map_smul' := fun z μ ↦ by
        simp only [Pi.smul_apply, map_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply,
          Finset.smul_sum] }

variable {Y τ}

theorem rowPairing_apply (μ w : Y → A) : rowPairing Y τ μ w = ∑ y, τ (μ y * w y) := by
  simp [rowPairing]

end RowPairing

/-! ### The saddle-point operator of a constraint matrix -/

section SaddleOp

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} {Y : Type*} [Fintype Y] [DecidableEq Y]

variable (A L N o) in
/-- **The linearised equations of a constraint matrix `C`**: `(x, μ) ↦ (C x, Dᵀ D x - Cᵀ μ)`,
`D` the curl in axial coordinates. -/
noncomputable def constraintSaddleOp (C : Matrix Y (Abelian.AxialLink L N o) ℝ) :
    ((Abelian.AxialLink L N o → A) × (Y → A)) →L[ℂ] ((Y → A) × (Abelian.AxialLink L N o → A)) :=
  ContinuousLinearMap.prod (matrixActCLM ℂ C ∘L ContinuousLinearMap.fst ℂ _ _)
    (matrixActCLM ℂ ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) ∘L
        ContinuousLinearMap.fst ℂ _ _ - matrixActCLM ℂ Cᵀ ∘L ContinuousLinearMap.snd ℂ _ _)

variable (A L N o) in
/-- **The inverse of the linearised equations**: `(B, ρ) ↦ (H B + G ρ, Λ B + G' ρ)`, the
matrices of the saddle-point problem (`Matrix.saddleMinimizer`, …). -/
noncomputable def constraintSaddleInv (C : Matrix Y (Abelian.AxialLink L N o) ℝ) :
    ((Y → A) × (Abelian.AxialLink L N o → A)) →L[ℂ] ((Abelian.AxialLink L N o → A) × (Y → A)) :=
  ContinuousLinearMap.prod
    (matrixActCLM ℂ (saddleMinimizer ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C) ∘L
        ContinuousLinearMap.fst ℂ _ _ +
      matrixActCLM ℂ (saddleGreen ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C) ∘L
        ContinuousLinearMap.snd ℂ _ _)
    (matrixActCLM ℂ (saddleMultiplier ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C) ∘L
        ContinuousLinearMap.fst ℂ _ _ +
      matrixActCLM ℂ (saddleGreenMultiplier ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o)
        C) ∘L ContinuousLinearMap.snd ℂ _ _)

omit [DecidableEq Y] in
theorem constraintSaddleOp_apply (C : Matrix Y (Abelian.AxialLink L N o) ℝ)
    (x : (Abelian.AxialLink L N o → A) × (Y → A)) :
    constraintSaddleOp A L N o C x = (matrixAct C x.1,
      matrixAct ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) x.1 - matrixAct Cᵀ x.2) :=
  rfl

theorem constraintSaddleInv_apply (C : Matrix Y (Abelian.AxialLink L N o) ℝ)
    (z : (Y → A) × (Abelian.AxialLink L N o → A)) :
    constraintSaddleInv A L N o C z =
      (matrixAct (saddleMinimizer ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C) z.1 +
        matrixAct (saddleGreen ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C) z.2,
      matrixAct (saddleMultiplier ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C) z.1 +
        matrixAct (saddleGreenMultiplier ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C)
          z.2) :=
  rfl

variable {C : Matrix Y (Abelian.AxialLink L N o) ℝ}
  (hM : IsUnit (saddleForm ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
  (hS : IsUnit (saddlePropagator ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
include hM hS

theorem constraintSaddleOp_constraintSaddleInv (z : (Y → A) × (Abelian.AxialLink L N o → A)) :
    constraintSaddleOp A L N o C (constraintSaddleInv A L N o C z) = z := by
  obtain ⟨h₁, h₂⟩ := (saddle_iff hM hS (B := z.1) (ρ := z.2)).2 ⟨rfl, rfl⟩
  exact Prod.ext h₁ h₂

theorem constraintSaddleInv_constraintSaddleOp (x : (Abelian.AxialLink L N o → A) × (Y → A)) :
    constraintSaddleInv A L N o C (constraintSaddleOp A L N o C x) = x := by
  obtain ⟨h₁, h₂⟩ := (saddle_iff hM hS (x := x.1) (μ := x.2)).1 ⟨rfl, rfl⟩
  exact Prod.ext h₁.symm h₂.symm

end SaddleOp

/-! ### The nonlinear part of the equations of a local constraint -/

section Remainder

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} [FiniteDimensional ℂ A] {Y : Type*} [Fintype Y]
  {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → (Y → A)} {C : Matrix Y (Abelian.AxialLink L N o) ℝ}
  {pos : Y → (ι → ZMod (L * N))} {rG : ℝ}

/-- **The linear part of the multiplier term is `Cᵀ`**: `m_μ (G′(0) (δ_a v)) = τ ((Cᵀ μ)(a) v)` for
a constraint with linearisation `G′(0) ∘ E = C`. -/
theorem traceRiesz_rowPairing_fderiv_zero {τ : A →L[ℂ] ℂ}
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (μ : Y → A) (a : Abelian.AxialLink L N o) :
    traceRiesz τ (rowPairing Y τ μ ∘L fderiv ℂ G 0 ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1) = matrixAct Cᵀ μ a := by
  refine traceRiesz_eq_of_forall hfaith fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, ← axialEmbed_single, hGl, rowPairing_apply,
    matrixAct_single]
  simp only [map_real_smul_mul, matrixAct_apply, Finset.sum_mul, map_sum, map_real_smul_mul',
    transpose_apply]

variable (A L N o G C) in
/-- **The nonlinear part of the background-field equations** in axial coordinates
`x = (Y, μ)`: the constraint minus its linearisation, `-i log M(exp (i E Y)) - T Y`, and along
every axial link `a` the Riesz representative of `(f′(E Y) - f″(0) (E Y)) δ_a - m_μ
(Q′(E Y) - Q′(0)) δ_a`, `f` the holomorphic Wilson action, `Q` the constraint and `m_μ` the
multiplier pairing. -/
noncomputable def constraintRemainder (τ : A →L[ℂ] ℂ)
    (x : (Abelian.AxialLink L N o → A) × (Y → A)) :
    (Y → A) × (Abelian.AxialLink L N o → A) :=
  (G (axialEmbed A L N o x.1) - matrixAct C x.1,
    fun a ↦ traceRiesz τ
      ((fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) (axialEmbed A L N o x.1) -
          fderiv ℂ (fderiv ℂ
              (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 (axialEmbed A L N o x.1)) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
      rowPairing Y τ x.2 ∘L (fderiv ℂ (G) (axialEmbed A L N o x.1) -
          fderiv ℂ (G) 0) ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1))

variable (A L N o G) in
/-- **The background-field equations** in axial coordinates `x = (Y, μ)` for coarse data `b`:
the constraint `-i log M(exp (i E Y)) = b`, and criticality of the holomorphic Wilson action
along every axial link with the multiplier pairing `m_μ`. -/
def IsConstraintCriticalEq (τ : A →L[ℂ] ℂ) (b : Y → A)
    (x : (Abelian.AxialLink L N o → A) × (Y → A)) : Prop :=
  G (axialEmbed A L N o x.1) = b ∧ ∀ a : Abelian.AxialLink L N o,
    fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) (axialEmbed A L N o x.1) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 =
      rowPairing Y τ x.2 ∘L fderiv ℂ (G) (axialEmbed A L N o x.1) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1

variable {τ : A →L[ℂ] ℂ}

/-- **The background-field equations are `K x + N x = (b, 0)`**, `K` the bordered operator. -/
theorem constraintSaddleOp_add_constraintRemainder_eq_iff
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (b : Y → A)
    (x : (Abelian.AxialLink L N o → A) × (Y → A)) :
    constraintSaddleOp A L N o C x + constraintRemainder A L N o G C τ x = (b, 0) ↔
      IsConstraintCriticalEq A L N o G τ b x := by
  have e₁ : (constraintSaddleOp A L N o C x + constraintRemainder A L N o G C τ x).1 =
      G (axialEmbed A L N o x.1) := by
    simp [constraintSaddleOp_apply, constraintRemainder]
  have e₂ (a : Abelian.AxialLink L N o) :
      (constraintSaddleOp A L N o C x + constraintRemainder A L N o G C τ x).2 a = traceRiesz τ
        (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1) (axialEmbed A L N o x.1) ∘L
            ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
          rowPairing Y τ x.2 ∘L fderiv ℂ (G) (axialEmbed A L N o x.1) ∘L
            ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1) := by
    simp only [Prod.snd_add, Pi.add_apply, constraintSaddleOp_apply, constraintRemainder,
      Pi.sub_apply]
    rw [← traceRiesz_hessian_axialEmbed hτ hfaith x.1 a,
      ← traceRiesz_rowPairing_fderiv_zero hGl hfaith x.2 a, ← map_sub, ← map_add]
    congr 1
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  constructor
  · intro h
    refine ⟨e₁.symm.trans (congrArg Prod.fst h), fun a ↦ ?_⟩
    have h₂ := congrFun (congrArg Prod.snd h) a
    rw [e₂] at h₂
    exact sub_eq_zero.1 ((traceRiesz_eq_zero_iff hfaith).1 h₂)
  · rintro ⟨h₁, h₂⟩
    refine Prod.ext (e₁.trans h₁) (funext fun a ↦ ?_)
    rw [e₂, h₂ a, sub_self, map_zero]
    rfl

theorem constraintRemainder_zero (hG0 : G 0 = 0) : constraintRemainder A L N o G C τ 0 = 0 := by
  refine Prod.ext ?_ (funext fun a ↦ ?_) <;>
  simp [constraintRemainder, hG0, matrixAct_zero,
    fderiv_wilsonActionC_zero (Pi.single · (1 : ZMod (L * N))) τ]

/-- **The nonlinear part is analytic** on every ball on which the constraint is. -/
theorem analyticOnNhd_constraintRemainder {R : ℝ}
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ G Z c) (ball 0 R)) :
    AnalyticOnNhd ℂ (constraintRemainder A L N o G C τ) (ball 0 R) := by
  have hCpi : AnalyticOnNhd ℂ (G) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ hC c Z hZ
  have hC' := hCpi.fderiv
  intro x hx
  have hE : axialEmbed A L N o x.1 ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R := by
    rw [mem_ball_zero_iff] at hx ⊢
    exact ((norm_axialEmbed_le _).trans (norm_fst_le x)).trans_lt hx
  set E := axialEmbed A L N o ∘L
    ContinuousLinearMap.fst ℂ (Abelian.AxialLink L N o → A) (Y → A)
  have hEa : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
      (Y → A) ↦ axialEmbed A L N o x.1) x := E.analyticAt x
  refine AnalyticAt.prod ?_ (analyticAt_pi_iff.2 fun a ↦ ?_)
  · exact (AnalyticAt.comp (g := G) (f := fun x : (Abelian.AxialLink L N o → A) ×
      (Y → A) ↦ axialEmbed A L N o x.1) (hCpi _ hE) hEa).sub
      ((matrixActCLM ℂ C ∘L
        ContinuousLinearMap.fst ℂ _ _).analyticAt x)
  · set S := ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ A) a.1
    have h₁ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (Y → A) ↦
          fderiv ℂ (wilsonActionC (Γ := unitary A)
              (Pi.single · 1) τ 1) (axialEmbed A L N o x.1)) x :=
      AnalyticAt.comp (g := fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1))
        (f := fun x : (Abelian.AxialLink L N o → A) × (Y → A) ↦
          axialEmbed A L N o x.1) (analyticAt_wilsonActionC (Γ := unitary A) _ τ 1 _).fderiv hEa
    have h₂ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (Y → A) ↦ fderiv ℂ (fderiv ℂ
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 (axialEmbed A L N o x.1)) x :=
      (fderiv ℂ (fderiv ℂ (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1)) 0 ∘L E).analyticAt x
    have h₃ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (Y → A) ↦ (fderiv ℂ (G)
          (axialEmbed A L N o x.1) - fderiv ℂ (G) 0) ∘L S) x :=
      (((ContinuousLinearMap.compL ℂ A (LatticeLink (ι → ZMod (L * N)) ι → A)
        (Y → A)).flip S).analyticAt _).comp
        ((AnalyticAt.comp (g := fderiv ℂ (G)) (f := fun x : (Abelian.AxialLink L N o →
          A) × (Y → A) ↦ axialEmbed A L N o x.1) (hC' _ hE) hEa).sub
            (analyticAt_const (v := fderiv ℂ (G) 0)))
    have h₄ : AnalyticAt ℂ (fun x : (Abelian.AxialLink L N o → A) ×
        (Y → A) ↦ rowPairing Y τ x.2) x :=
      (rowPairing Y τ ∘L ContinuousLinearMap.snd ℂ _ _).analyticAt x
    have hW := (((ContinuousLinearMap.compL ℂ A (LatticeLink (ι → ZMod (L * N)) ι → A) ℂ).flip
      S).analyticAt _).comp (h₁.sub h₂)
    have hM := (ContinuousLinearMap.analyticAt_bilinear
      (ContinuousLinearMap.compL ℂ A (Y → A) ℂ) _).comp (h₄.prod h₃)
    exact ((traceRiesz τ).analyticAt _).comp (hW.sub hM)

section Bounds

variable {R : ℝ}
  (hC : ∀ c, AnalyticOnNhd ℂ
    (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ G Z c) (ball 0 R))
  (hCb : ∀ c, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
    ‖G Z c‖ ≤ 1)
  (hGloc : ∀ Z c l a, rG < torusDist l.site (pos c) → G (Z + Pi.single l a) c = G Z c)

omit [FiniteDimensional ℂ A] [Fintype Y] in
include hC in
theorem fderiv_constraint_apply_apply {W : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hW : W ∈ ball 0 R) (h : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : Y) :
    fderiv ℂ (G) W h c = fderiv ℂ (fun Z ↦ G Z c) W h := by
  rw [fderiv_apply (differentiableAt_pi.2 fun c ↦ (hC c W hW).differentiableAt) c]
  rfl

include hC hCb in
/-- **The constraint component of the remainder**: `‖N₁ x - N₁ x'‖ ≤ 8 / R² ρ ‖E Y - E Y'‖`. -/
theorem norm_constraintRemainder_fst_sub_le
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y) (hR : 0 < R)
    {x x' : (Abelian.AxialLink L N o → A) × (Y → A)} {ρ : ℝ}
    (hρ : ρ ≤ R / 4) (hZ : ‖axialEmbed A L N o x.1‖ ≤ ρ) (hZ' : ‖axialEmbed A L N o x'.1‖ ≤ ρ) :
    ‖(constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x').1‖ ≤
      8 / R ^ 2 * ρ * ‖axialEmbed A L N o x.1 - axialEmbed A L N o x'.1‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hZ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
  have h0 : (0 : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ ball 0 R := mem_ball_self (by linarith)
  have hlin : fderiv ℂ (fun Z ↦ G Z c) 0
      (axialEmbed A L N o x.1 - axialEmbed A L N o x'.1) =
        matrixAct C x.1 c -
          matrixAct C x'.1 c := by
    rw [← fderiv_constraint_apply_apply hC h0, ← map_sub, hGl, matrixAct_sub, Pi.sub_apply]
  have hrem := norm_sub_sub_fderiv_zero_le hR (hC c) (hCb c) hρ hZ hZ'
  rw [mul_one] at hrem
  refine le_of_eq_of_le ?_ hrem
  rw [hlin]
  simp only [constraintRemainder, Prod.fst_sub, Pi.sub_apply]
  congr 1
  abel

include hC hGloc in
/-- **The multiplier term near a link**: outside the rows within `rG` of the link the derivative
of the constraint along the link vanishes, and on them it is `O(‖Z‖)`. -/
theorem rowPairing_comp_fderiv_constraint_apply (hR : 0 < R)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : ‖Z‖ ≤ R / 4) (μ : Y → A)
    (l : LatticeLink (ι → ZMod (L * N)) ι) (v : A) :
    (rowPairing Y τ μ ∘L (fderiv ℂ (G) Z - fderiv ℂ (G) 0) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l) v =
      ∑ c ∈ Finset.univ.filter (fun c : Y ↦
        torusDist l.site (pos c) ≤ rG),
        τ (μ c * (fderiv ℂ (fun Z ↦ G Z c) Z (Pi.single l v) -
          fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v))) := by
  have hZb : Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R :=
    mem_ball_zero_iff.2 (by linarith)
  have h0 : (0 : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ ball 0 R := mem_ball_self hR
  have hloc (c : Y)
      (hc : ¬ torusDist l.site (pos c) ≤ rG)
      {W : LatticeLink (ι → ZMod (L * N)) ι → A} (hW : W ∈ ball 0 R) :
      fderiv ℂ (fun Z ↦ G Z c) W (Pi.single l v) = 0 := by
    have := fderiv_comp_single_eq_zero (hC c W hW).differentiableAt
      (fun b ↦ hGloc W c _ b (not_le.1 hc))
    exact congrArg (fun φ ↦ φ v) this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, rowPairing_apply,
    _root_.sub_apply, Pi.sub_apply, fderiv_constraint_apply_apply hC hZb,
    fderiv_constraint_apply_apply hC h0]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rw [hloc c hc hZb, hloc c hc h0, sub_self, mul_zero, map_zero]

include hC hCb hGloc in
/-- **The multiplier term of the remainder**: `‖m_μ (Q′(Z) - Q′(0)) δ_l - m_μ' (Q′(Z') - Q′(0)) δ_l‖
≤ Cnt ‖τ‖ 16 / R² ρ δ` for `‖Z‖, ‖Z'‖, ‖μ'‖ ≤ ρ ≤ R / 4` and `‖μ - μ'‖, ‖Z - Z'‖ ≤ δ`. -/
theorem norm_rowPairing_comp_fderiv_constraint_sub_le (hR : 0 < R) {Cnt : ℝ}
    (hCnt : ∀ y : ι → ZMod (L * N), ((Finset.univ.filter fun c : Y ↦
      torusDist y (pos c) ≤ rG).card : ℝ) ≤
        Cnt)
    {ρ δ : ℝ} (hρ : ρ ≤ R / 4) {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A} (hZ : ‖Z‖ ≤ ρ)
    (hZ' : ‖Z'‖ ≤ ρ) (hZZ : ‖Z - Z'‖ ≤ δ) {μ μ' : Y → A}
    (hμ' : ‖μ'‖ ≤ ρ) (hμμ : ‖μ - μ'‖ ≤ δ) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖rowPairing Y τ μ ∘L (fderiv ℂ (G) Z - fderiv ℂ (G) 0) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l -
      rowPairing Y τ μ' ∘L (fderiv ℂ (G) Z' - fderiv ℂ (G) 0) ∘L
        ContinuousLinearMap.single ℂ (fun _ ↦ A) l‖ ≤
      Cnt * ‖τ‖ * (16 / R ^ 2) * ρ * δ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hZ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hZZ
  have hCnt0 : 0 ≤ Cnt := (Nat.cast_nonneg _).trans (hCnt 0)
  have hZ4 : ‖Z‖ ≤ R / 4 := hZ.trans hρ
  have hZ4' : ‖Z'‖ ≤ R / 4 := hZ'.trans hρ
  have h04 : ‖(0 : LatticeLink (ι → ZMod (L * N)) ι → A)‖ ≤ R / 4 := by
    rw [norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [_root_.sub_apply, rowPairing_comp_fderiv_constraint_apply hC hGloc hR hZ4,
    rowPairing_comp_fderiv_constraint_apply hC hGloc hR hZ4', ← Finset.sum_sub_distrib]
  set T := Finset.univ.filter fun c : Y ↦
    torusDist l.site (pos c) ≤ rG
  have hterm (c : Y) :
      ‖τ (μ c * (fderiv ℂ (fun Z ↦ G Z c) Z (Pi.single l v) -
          fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v))) -
        τ (μ' c * (fderiv ℂ (fun Z ↦ G Z c) Z' (Pi.single l v) -
          fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v)))‖ ≤
        ‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖ := by
    have hu := norm_fderiv_sub_fderiv_le_of_ball_zero hR (hC c) (hCb c) hZ4 h04
    have huu := norm_fderiv_sub_fderiv_le_of_ball_zero hR (hC c) (hCb c) hZ4 hZ4'
    rw [sub_zero, mul_one] at hu
    rw [mul_one] at huu
    have hu' : ‖fderiv ℂ (fun Z ↦ G Z c) Z (Pi.single l v) -
        fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v)‖ ≤ 8 / R ^ 2 * ρ * ‖v‖ := by
      rw [← _root_.sub_apply]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg _))).trans ?_
      rw [Pi.norm_single]
      gcongr
    have huu' : ‖(fderiv ℂ (fun Z ↦ G Z c) Z (Pi.single l v) -
        fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v)) -
          (fderiv ℂ (fun Z ↦ G Z c) Z' (Pi.single l v) -
            fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v))‖ ≤
        8 / R ^ 2 * δ * ‖v‖ := by
      rw [sub_sub_sub_cancel_right, ← _root_.sub_apply]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right huu (norm_nonneg _))).trans ?_
      rw [Pi.norm_single]
      gcongr
    have h₁ : ‖μ c - μ' c‖ ≤ δ := (norm_le_pi_norm (μ - μ') c).trans hμμ
    have h₂ : ‖μ' c‖ ≤ ρ := (norm_le_pi_norm μ' c).trans hμ'
    refine (norm_traceDual_mul_sub_mul_le τ _ _ _ _).trans ?_
    calc ‖τ‖ * (‖μ c - μ' c‖ * ‖fderiv ℂ (fun Z ↦ G Z c) Z (Pi.single l v) -
          fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v)‖ + ‖μ' c‖ *
          ‖(fderiv ℂ (fun Z ↦ G Z c) Z (Pi.single l v) -
            fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v)) -
          (fderiv ℂ (fun Z ↦ G Z c) Z' (Pi.single l v) -
            fderiv ℂ (fun Z ↦ G Z c) 0 (Pi.single l v))‖)
        ≤ ‖τ‖ * (δ * (8 / R ^ 2 * ρ * ‖v‖) + ρ * (8 / R ^ 2 * δ * ‖v‖)) := by
          gcongr
      _ = ‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖ := by ring
  calc _ ≤ T.card • (‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hterm c)
    _ = T.card * (‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖) := nsmul_eq_mul _ _
    _ ≤ Cnt * (‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖) := by
        gcongr
        exact hCnt l.site
    _ = Cnt * ‖τ‖ * (16 / R ^ 2) * ρ * δ * ‖v‖ := by ring

end Bounds

/-- The Euler–Lagrange component of the difference of the remainders. -/
theorem constraintRemainder_snd_sub_apply
    (x x' : (Abelian.AxialLink L N o → A) × (Y → A))
    (a : Abelian.AxialLink L N o) :
    (constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x').2 a =
      traceRiesz τ ((fderiv ℂ (localWilson (Pi.single · 1) τ a.1) (axialEmbed A L N o x.1) -
          fderiv ℂ (localWilson (Pi.single · 1) τ a.1) (axialEmbed A L N o x'.1) -
          fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ a.1)) 0
            (axialEmbed A L N o x.1 - axialEmbed A L N o x'.1)) ∘L
            ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
        (rowPairing Y τ x.2 ∘L (fderiv ℂ (G) (axialEmbed A L N o x.1) -
            fderiv ℂ (G) 0) ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1 -
          rowPairing Y τ x'.2 ∘L (fderiv ℂ (G) (axialEmbed A L N o x'.1) -
            fderiv ℂ (G) 0) ∘L ContinuousLinearMap.single ℂ (fun _ ↦ A) a.1)) := by
  simp only [constraintRemainder, Prod.snd_sub, Pi.sub_apply, ← map_sub]
  congr 1
  simp only [ContinuousLinearMap.sub_comp, map_sub, fderiv_wilsonActionC_comp_single,
    fderiv_fderiv_wilsonActionC_apply_comp_single]
  abel

/-- **The quadratic Lipschitz bound of the nonlinear part**, in sup norms: on the ball of radius
`R / 8`, `‖N x - N x'‖ ≤ C max (‖x‖, ‖x'‖) ‖x - x'‖` with `C` depending only on the radius `R` of
a ball on which every constraint component is analytic and bounded by `1`, on a bound `MW` of
the local Wilson actions there, on a bound `Cnt` of the number of blocks within `2 d L + 2 L` of
a site, and on `τ`. The proof is local: by `coarseLogC_add_single_of_lt` and
`fderiv_wilsonActionC_comp_single` only those blocks and the local Wilson action of the link
enter, and each is controlled by the dimension-free Cauchy estimates
(`norm_sub_sub_fderiv_zero_le`, `norm_fderiv_sub_fderiv_le_of_ball_zero`). -/
theorem norm_constraintRemainder_sub_le {R MW Cnt : ℝ} (hR : 0 < R)
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
    (hGloc : ∀ Z c l a, rG < torusDist l.site (pos c) → G (Z + Pi.single l a) c = G Z c)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ G Z c) (ball 0 R))
    (hCb : ∀ c, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖G Z c‖ ≤ 1)
    (hMW : 0 ≤ MW) (hW : ∀ l, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖localWilson (Pi.single · 1) τ l Z‖ ≤ MW)
    (hCnt : ∀ y : ι → ZMod (L * N), ((Finset.univ.filter fun c : Y ↦
      torusDist y (pos c) ≤ rG).card : ℝ) ≤
        Cnt)
    {x x' : (Abelian.AxialLink L N o → A) × (Y → A)}
    (hx : ‖x‖ ≤ R / 8) (hx' : ‖x'‖ ≤ R / 8) :
    ‖constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x'‖ ≤
      max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
        Cnt * ‖τ‖ * (16 / R ^ 2))) * max ‖x‖ ‖x'‖ * ‖x - x'‖ := by
  set ρ := max ‖x‖ ‖x'‖
  have hρ : ρ ≤ R / 8 := max_le hx hx'
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans (le_max_left _ _)
  have hZ : ‖axialEmbed A L N o x.1‖ ≤ ρ :=
    ((norm_axialEmbed_le _).trans (norm_fst_le x)).trans (le_max_left _ _)
  have hZ' : ‖axialEmbed A L N o x'.1‖ ≤ ρ :=
    ((norm_axialEmbed_le _).trans (norm_fst_le x')).trans (le_max_right _ _)
  have hZZ : ‖axialEmbed A L N o x.1 - axialEmbed A L N o x'.1‖ ≤ ‖x - x'‖ := by
    rw [← map_sub]
    exact (norm_axialEmbed_le _).trans (norm_fst_le (x - x'))
  have hμ : ‖x.2 - x'.2‖ ≤ ‖x - x'‖ := norm_snd_le (x - x')
  have hμ' : ‖x'.2‖ ≤ ρ := (norm_snd_le x').trans (le_max_right _ _)
  have hxx : 0 ≤ ‖x - x'‖ := norm_nonneg _
  have hcW : 0 ≤ 8 * (2 * MW / R) / (R / 2) ^ 2 * ρ :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg zero_le_two hMW)
      hR.le)) (sq_nonneg _)) hρ0
  have hK0 : 0 ≤ max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
      Cnt * ‖τ‖ * (16 / R ^ 2))) * ρ * ‖x - x'‖ :=
    mul_nonneg (mul_nonneg (le_max_of_le_left (by positivity)) hρ0) hxx
  rw [Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg hK0).2 fun a ↦ ?_)
  · refine (norm_constraintRemainder_fst_sub_le hC hCb hGl hR (by linarith) hZ hZ').trans ?_
    calc 8 / R ^ 2 * ρ * ‖axialEmbed A L N o x.1 - axialEmbed A L N o x'.1‖
        ≤ 8 / R ^ 2 * ρ * ‖x - x'‖ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [constraintRemainder_snd_sub_apply]
    have hWd := norm_fderiv_localWilson_remainder_le (Pi.single · 1) τ a.1 hR (hW a.1) hρ hZ hZ'
    have hMd := norm_rowPairing_comp_fderiv_constraint_sub_le (τ := τ) hC hCb hGloc hR hCnt
      (by linarith) hZ hZ' hZZ hμ' hμ a.1
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hWd.trans (mul_le_mul_of_nonneg_left hZZ hcW)) hMd))
        (norm_nonneg _))).trans ?_
    calc ‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 * ρ * ‖x - x'‖ +
          Cnt * ‖τ‖ * (16 / R ^ 2) * ρ * ‖x - x'‖)
        = ‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 + Cnt * ‖τ‖ * (16 / R ^ 2)) * ρ *
            ‖x - x'‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _


end Remainder

/-! ### The quantitative implicit function theorem for a local constraint -/

section Main

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} [FiniteDimensional ℂ A] {Y : Type*} [Fintype Y] [DecidableEq Y]
  {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → (Y → A)} {C : Matrix Y (Abelian.AxialLink L N o) ℝ}
  {pos : Y → (ι → ZMod (L * N))} {rG : ℝ} {τ : A →L[ℂ] ℂ}

/-- **The background field of a local constraint, with explicit constants.** Let the constraint
`G` vanish at `0`, have linearisation `C` on the axial fields, have every component analytic and
bounded by `1` on the ball of radius `R` and local (blind to the links farther than `rG` from its
position), let at most `Cnt` rows sit within `rG` of a site, let the local Wilson actions be
bounded by `MW` on the ball, and let the inverse of the linearised equations be bounded by
`CK`. Then for `CN` at least the Lipschitz constant of `norm_constraintRemainder_sub_le`, on the
ball of radius `ε = min (R / 4 / (4 C_K)) (1 / (4 C_K² (C_N + 1)))` of the data `B` there is an
analytic solution `ξ B` of the equations (`IsConstraintCriticalEq`), `‖ξ B‖ ≤ 2 C_K ‖B‖`,
`‖ξ B - K⁻¹ (B, 0)‖ ≤ 4 C_K³ C_N ‖B‖²`, unique in the ball of radius `2 C_K ε`. -/
theorem exists_constraintCritical_of_local (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) {R MW Cnt CK CN : ℝ} (hR : 0 < R)
    (hCK : 0 < CK) (hMW : 0 ≤ MW) (hG0 : G 0 = 0)
    (hGl : ∀ y, fderiv ℂ G 0 (axialEmbed A L N o y) = matrixAct C y)
    (hGloc : ∀ Z c l a, rG < torusDist l.site (pos c) → G (Z + Pi.single l a) c = G Z c)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ G Z c) (ball 0 R))
    (hCb : ∀ c, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R, ‖G Z c‖ ≤ 1)
    (hW : ∀ l, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖localWilson (Pi.single · 1) τ l Z‖ ≤ MW)
    (hCnt : ∀ y : ι → ZMod (L * N),
      ((Finset.univ.filter fun c : Y ↦ torusDist y (pos c) ≤ rG).card : ℝ) ≤ Cnt)
    (hM : IsUnit (saddleForm ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
    (hS : IsUnit (saddlePropagator ((axialCurlMatrix L N o)ᵀ * axialCurlMatrix L N o) C).det)
    (hK : ‖constraintSaddleInv A L N o C‖ ≤ CK)
    (hCN : max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
      Cnt * ‖τ‖ * (16 / R ^ 2))) ≤ CN) :
    ∃ ξ : (Y → A) → (Abelian.AxialLink L N o → A) × (Y → A),
      AnalyticOnNhd ℂ ξ (ball 0 (min (R / 4 / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1))))) ∧
      ∀ B ∈ ball (0 : Y → A) (min (R / 4 / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1)))),
        IsConstraintCriticalEq A L N o G τ B (ξ B) ∧ ‖ξ B‖ ≤ 2 * CK * ‖B‖ ∧
        ‖ξ B - constraintSaddleInv A L N o C (B, 0)‖ ≤ 4 * CK ^ 3 * CN * ‖B‖ ^ 2 ∧
        ∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → A) × (Y → A))
            (2 * CK * min (R / 4 / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1)))),
          IsConstraintCriticalEq A L N o G τ B x → x = ξ B := by
  have hCN0 : 0 ≤ CN := (le_max_left _ _).trans' (by positivity) |>.trans hCN
  set ε := min (R / 4 / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1)))
  have hNan : AnalyticOnNhd ℂ (constraintRemainder A L N o G C τ) (ball 0 (R / 4)) :=
    (analyticOnNhd_constraintRemainder hC).mono (ball_subset_ball (by linarith))
  have hNlip : ∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → A) × (Y → A)) (R / 4 / 2),
      ∀ x' ∈ closedBall (0 : (Abelian.AxialLink L N o → A) × (Y → A)) (R / 4 / 2),
      ‖constraintRemainder A L N o G C τ x - constraintRemainder A L N o G C τ x'‖ ≤
        CN * max ‖x‖ ‖x'‖ * ‖x - x'‖ := fun x hx x' hx' ↦ by
    rw [mem_closedBall_zero_iff] at hx hx'
    refine (norm_constraintRemainder_sub_le hR hGl hGloc hC hCb hMW hW hCnt (by linarith)
      (by linarith)).trans ?_
    gcongr
  obtain ⟨ξ, hξan, hξ⟩ := exists_analyticOnNhd_solution_add (constraintSaddleOp A L N o C)
    (constraintSaddleInv A L N o C) (constraintSaddleOp_constraintSaddleInv hM hS)
    (constraintSaddleInv_constraintSaddleOp hM hS) hCK hCN0 (by positivity : 0 < R / 4) hK
    (constraintRemainder_zero hG0) hNan hNlip
  have hnorm (B : Y → A) : ‖((B, 0) : (Y → A) × (Abelian.AxialLink L N o → A))‖ = ‖B‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have hmaps : Set.MapsTo (fun B : Y → A ↦ ((B, 0) : (Y → A) × (Abelian.AxialLink L N o → A)))
      (ball 0 ε) (ball 0 ε) := fun B hB ↦ by
    rw [mem_ball_zero_iff] at hB ⊢
    rw [hnorm]
    exact hB
  have hinl : AnalyticOnNhd ℂ (fun B : Y → A ↦
      ((B, 0) : (Y → A) × (Abelian.AxialLink L N o → A))) (ball 0 ε) :=
    analyticOnNhd_id.prod analyticOnNhd_const
  refine ⟨fun B ↦ ξ (B, 0), hξan.comp hinl hmaps, fun B hB ↦ ?_⟩
  have hB' : ((B, 0) : (Y → A) × (Abelian.AxialLink L N o → A)) ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, hnorm]
    exact mem_ball_zero_iff.1 hB
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hξ _ hB'
  rw [hnorm] at h₂ h₃
  exact ⟨(constraintSaddleOp_add_constraintRemainder_eq_iff hGl hτ hfaith B _).1 h₁, h₂, h₃,
    fun x hx hxB ↦ h₄ x hx ((constraintSaddleOp_add_constraintRemainder_eq_iff hGl hτ hfaith B
      x).2 hxB)⟩

end Main

end LatticeGauge
