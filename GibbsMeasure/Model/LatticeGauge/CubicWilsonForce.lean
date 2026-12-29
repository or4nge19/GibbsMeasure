/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurrentGradient
public import GibbsMeasure.Model.LatticeGauge.CurrentRemainder
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogLie
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.TraceNorm
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.LieAlgebra

/-!
# The cubic Wilson-action force at a background

Research note rs19 §§33–34. At a background `W` (in a group `Γ` acting on `A`: unitary or units)
the holomorphic Wilson action `S(Z) = wilsonActionC e τ W Z` of `V_Z = exp (i Z) W` has the
gradient `∇ S(Z) = ξ³ E_Zᵀ 𝐉(V_Z)` for the trace pairing (rs19 (R5-3),
`fderiv_wilsonActionC_apply`), with `E_Zᵀ J = D exp(-i Z)[J] e^{i Z}` the conjugation average.
Writing `J₀ = 𝐉(W)`, `B = D⋆T` (`curlAdjointCurl`) and `F` the current remainder
(`currentRemainder`, `𝐉(V_Z) = J₀ + B Z + F(Z)`), with `F₁ = D F(0)`:

* `hasDerivAt_current_expField_smul_mul`: the current along `s ↦ s Z` has derivative
  `B Z + F₁ Z` at `0`;
* `fderiv_fderiv_wilsonActionC_zero_apply_eq` (rs19 (R5-4)): the Hessian of the action at the
  background is `D² S(0)[Z, h] = ξ³ ∑_l τ (h(l) (B Z + F₁ Z + E₁ J₀)(l))`,
  `E₁ J = -(i / 2) [Z, J]` the linear part of `E_Zᵀ`
  (`NormedSpace.hasFDerivAt_expDeriv_mul_exp_neg_zero`):
  the derivative of the current differs from the Hessian by `E₁ J₀`, which vanishes at a
  critical background only;
* `cubicWilsonForce`: rs19's `∇ V₀(Z)`, `E_Zᵀ 𝐉(V_Z) - J₀ - (B Z + F₁ Z + E₁ J₀)`, the gradient of
  the order-at-least-three Taylor remainder `V₀` of the action (rs19 (R5-6)):
  `fderiv_wilsonActionC_sub_apply_eq` gives
  `(D S(Z) - D S(0) - D² S(0) Z) h = ξ³ ∑_l τ (h(l) ∇ V₀(Z)(l))` (the convention of
  `BackgroundField/WilsonRemainder.lean`), on the directions of a submodule `𝔥` on which the
  conjugation averages pair through `π` (`τ (E h π z) = τ (E h z)`; for `π = id` every field,
  `fderiv_wilsonActionC_sub_apply_eq_trace`; for the `𝔤`-valued fields of a closed complex Lie
  subalgebra `𝔤` with `π` self-transpose on it, `fderiv_wilsonActionC_sub_apply_eq_of_lie`);
* `cubicWilsonForce_eq` (rs19 (R5-13)): the exact identity
  `∇ V₀(Z) = (F(Z) - F₁ Z) + (E - I) B Z + (E - I) F(Z) + (E - I - E₁) J₀`, `E = E_Zᵀ`;
* `norm_cubicWilsonForce_smul_le` (rs19 (R5-7)): on the full staple read of `l`, with
  `‖W^{±1} • 1‖ ≤ R`, staple defects `c (η/ℓ)²` (`c ≤ 1`), `0 < η ≤ ℓ` and read norm
  `a = max (ℓ sup ‖Y‖, ℓ² sup ‖∇_W Y‖) ≤ 1/4`, `ℓ³ ‖∇ V₀(η Y)(l)‖ ≤ C₀ a²`,
  `C₀ = 9 K + 4 ν R² + 2 n_d`, `K = n_d R²⁰ (37 + 32 e⁴ / 3)`, `n_d = ν ‖π‖`, `ν = 2 (d - 1)`
  (rs19 (R5-5)): the four terms cost `6 K a²` (R5-10), `4 ν R² a²`, `(5/2) K a²`, `(4/3) n_d a²`
  ((R5-11) `NormedSpace.norm_expDeriv_mul_exp_neg_sub_le_of_le`, (R5-12), (R4-40));
* `norm_fderiv_cubicWilsonForce_smul_le` (rs19 (R5-8)): for `a ≤ 1/8` and a direction of read
  norm `b`, `ℓ³ ‖D ∇ V₀(η Y)[η H](l)‖ ≤ 4 C₀ a b` (Cauchy on `|z| = a / b`;
  `analyticAt_cubicWilsonForce`), and the difference bound
  `ℓ³ ‖∇ V₀(η Y₂)(l) - ∇ V₀(η Y₁)(l)‖ ≤ 4 C₀ a b` (`norm_cubicWilsonForce_smul_sub_le`).

**Norms.** `‖·‖` is the C⋆-norm of `A` (the operator norm on matrices), as in rs19 §34.
-/

@[expose] public section

open Complex NormedSpace
open scoped ComplexOrder

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section Hessian

variable [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (proj : A →L[ℂ] A) {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
  (W : LatticeLink X ι → Γ)

omit [Fintype X] [LinearOrder ι] in
/-- At `Z = 0` the current of `exp (i Z) W` is the current of `W`. -/
theorem current_expField_zero_mul (ξ : ℝ) :
    current e proj ξ (expField (0 : LatticeLink X ι → A) *
      ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) = current e proj ξ W := by
  rw [expField_zero, one_mul]
  exact current_map proj ξ _ (fun g ↦ by simp [Units.smul_def]) W

omit [Fintype X] in
/-- **The current along a line**: `s ↦ 𝐉(exp (i s Z) W)(l)` has derivative `B Z + F₁ Z` at `0`,
`B = D⋆T` (`curlAdjointCurl`) and `F₁ = D F(0)` the derivative of the current remainder. -/
theorem hasDerivAt_current_expField_smul_mul [Finite X] (ξ : ℝ) (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    HasDerivAt (fun s : ℂ ↦ current e proj ξ
        (expField (s • Z) * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l)
      (curlAdjointCurl e W ξ Z l + fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0 Z) 0 := by
  have := Fintype.ofFinite X
  have hF := ((analyticAt_currentRemainder e W proj ξ l 0).differentiableAt.hasFDerivAt
    ).comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).smul_const Z) (by simp)
  have hB : HasDerivAt (fun s : ℂ ↦ curlAdjointCurl e W ξ (s • Z) l)
      (curlAdjointCurl e W ξ Z l) 0 := by
    simp only [curlAdjointCurl_smul]
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (curlAdjointCurl e W ξ Z l)
  have h := (hB.add hF).const_add (current e proj ξ W l)
  simp only [id_eq, one_smul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Function.comp_apply, currentRemainder]
  abel

omit [Fintype X] in
/-- **The conjugation average of the current along a line**: with `X = -(i Z(l))`,
`s ↦ E_{s Z}ᵀ 𝐉(exp (i s Z) W)(l) = D exp(s X)[𝐉] e^{-s X}` has derivative
`B Z + F₁ Z - (i / 2) [Z(l), J₀(l)]` at `0`
(`NormedSpace.hasFDerivAt_expDeriv_mul_exp_neg_zero`). -/
theorem hasDerivAt_expDeriv_current_expField_smul_mul [Nontrivial A] [Finite X] (ξ : ℝ)
    (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    HasDerivAt (fun s : ℂ ↦ expDeriv (-(I • (s • Z) l)) (current e proj ξ
        (expField (s • Z) * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l) *
          exp (I • (s • Z) l))
      (curlAdjointCurl e W ξ Z l + fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0 Z -
        (I / 2) • (Z l * current e proj ξ W l - current e proj ξ W l * Z l)) 0 := by
  set J₀ := current e proj ξ W l
  have hX : HasDerivAt (fun s : ℂ ↦ -(I • (s • Z) l)) (-(I • Z l)) 0 := by
    have := (hasDerivAt_id (0 : ℂ)).smul_const (-(I • Z l))
    simp only [id_eq, one_smul] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [smul_comm s I]
  have hp := hX.prodMk (hasDerivAt_current_expField_smul_mul e proj W ξ Z l)
  have h₀ : ((fun s : ℂ ↦ (-(I • (s • Z) l), current e proj ξ
      (expField (s • Z) * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l)) 0) = (0, J₀) := by
    simp only [zero_smul, Pi.zero_apply, smul_zero, neg_zero, Prod.mk.injEq, true_and, J₀]
    exact congrFun (current_expField_zero_mul e proj W ξ) l
  have h := (hasFDerivAt_expDeriv_mul_exp_neg_zero J₀).comp_hasDerivAt_of_eq (0 : ℂ) hp h₀.symm
  simp only [Function.comp_def, neg_neg] at h
  refine h.congr_deriv ?_
  simp only [add_apply, ContinuousLinearMap.coe_snd', FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst', sub_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  rw [sub_eq_add_neg _ ((I / 2) • _)]
  congr 1
  simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_neg_eq_add]
  module

open PositiveContinuousLinearMap in
/-- **rs19 (R5-4), the Hessian of the Wilson action at a background**: for a trace `τ`,
`ξ ≠ 0`, and directions `Z, h` in a submodule `𝔥` on which the conjugation averages pair through
`π` (`hP`), `D² S(0)[Z, h] = ξ³ ∑_l τ (h(l) (B Z + F₁ Z - (i / 2) [Z, J₀])(l))`: the derivative
`B + F₁` of the current plus the linear part `E₁ J₀ = -(i / 2) [Z, J₀]` of `E_Zᵀ` at `J₀ = 𝐉(W)`.
Proof: differentiate the gradient identity (R5-3) along `s ↦ s Z`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply_eq [Nontrivial A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {ξ : ℝ} (hξ : ξ ≠ 0)
    (𝔥 : Submodule ℂ (LatticeLink X ι → A))
    (hP : ∀ Z ∈ 𝔥, ∀ h ∈ 𝔥, ∀ l z,
      τ (expDeriv (I • Z l) (h l) * exp (-(I • Z l)) * proj z) =
        τ (expDeriv (I • Z l) (h l) * exp (-(I • Z l)) * z))
    {Z h : LatticeLink X ι → A} (hZ : Z ∈ 𝔥) (hh : h ∈ 𝔥) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W)) 0 Z h =
      (ξ : ℂ) ^ 3 * ∑ l, τ (h l *
      (curlAdjointCurl e W ξ Z l + fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0 Z -
        (I / 2) • (Z l * current e proj ξ W l - current e proj ξ W l * Z l))) := by
  have hS := analyticAt_wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W (0 : LatticeLink X ι → A)
  have hφ : HasDerivAt
      (fun s : ℂ ↦ fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W) (s • Z) h)
      (fderiv ℂ (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W)) 0 Z h) 0 := by
    have h₁ := (hS.fderiv.differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).smul_const Z) (by simp)
    simpa using h₁.clm_apply (hasDerivAt_const (0 : ℂ) h)
  have hψ : HasDerivAt (fun s : ℂ ↦ (ξ : ℂ) ^ 3 * ∑ l, τ (h l *
      (expDeriv (-(I • (s • Z) l)) (current e proj ξ
        (expField (s • Z) * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l) *
          exp (I • (s • Z) l))))
      ((ξ : ℂ) ^ 3 * ∑ l, τ (h l *
      (curlAdjointCurl e W ξ Z l + fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0 Z -
        (I / 2) • (Z l * current e proj ξ W l - current e proj ξ W l * Z l)))) 0 := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun l _ ↦ ?_)
    exact (((ofClass τ : A →L[ℂ] ℂ)).comp
      (ContinuousLinearMap.mul ℂ A (h l))).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hasDerivAt_expDeriv_current_expField_smul_mul e proj W ξ Z l)
  refine hφ.unique (hψ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_))
  exact fderiv_wilsonActionC_apply e (ofClass τ : A →L[ℂ] ℂ) hτ proj hξ W (s • Z) h
    (hP _ (𝔥.smul_mem s hZ) h hh)

/-- **The cubic Wilson-action force** at a background `W` (rs19's `∇ V₀(Z)`, (R5-6), (R5-13)):
`E_Zᵀ 𝐉(exp (i Z) W) - J₀ - (B Z + F₁ Z - (i / 2) [Z, J₀])`, `E_Zᵀ J = D exp(-i Z)[J] e^{i Z}`,
`J₀ = 𝐉(W)`, `B = D⋆T` (`curlAdjointCurl`), `F₁ = D F(0)` (`currentRemainder`): the gradient of
the action minus its value and its linearisation at `0` (`fderiv_wilsonActionC_sub_apply_eq`),
i.e. the gradient of the order-at-least-three Taylor remainder `V₀` of the action. -/
noncomputable def cubicWilsonForce [Nontrivial A] (ξ : ℝ) (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) : A :=
  expDeriv (-(I • Z l)) (current e proj ξ
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l) * exp (I • Z l) -
    current e proj ξ W l -
    (curlAdjointCurl e W ξ Z l + fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0 Z -
      (I / 2) • (Z l * current e proj ξ W l - current e proj ξ W l * Z l))

open PositiveContinuousLinearMap in
/-- **The cubic force is the gradient of the cubic remainder of the action** (rs19 (R5-6),
(R5-13)): for directions `Z, h` in `𝔥` (`hP`),
`(D S(Z) - D S(0) - D² S(0) Z) h = ξ³ ∑_l τ (h(l) ∇ V₀(Z)(l))`, `∇ V₀ = cubicWilsonForce`, from
(R5-3) at `Z` and at `0` and (R5-4). -/
theorem fderiv_wilsonActionC_sub_apply_eq [Nontrivial A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {ξ : ℝ} (hξ : ξ ≠ 0)
    (𝔥 : Submodule ℂ (LatticeLink X ι → A))
    (hP : ∀ Z ∈ 𝔥, ∀ h ∈ 𝔥, ∀ l z,
      τ (expDeriv (I • Z l) (h l) * exp (-(I • Z l)) * proj z) =
        τ (expDeriv (I • Z l) (h l) * exp (-(I • Z l)) * z))
    {Z h : LatticeLink X ι → A} (hZ : Z ∈ 𝔥) (hh : h ∈ 𝔥) :
    (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W) Z -
      fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W) 0 -
      fderiv ℂ (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W)) 0 Z) h =
      (ξ : ℂ) ^ 3 * ∑ l, τ (h l * cubicWilsonForce e proj W ξ Z l) := by
  rw [sub_apply, sub_apply,
    fderiv_wilsonActionC_apply e (ofClass τ : A →L[ℂ] ℂ) hτ proj hξ W Z h (hP Z hZ h hh),
    fderiv_wilsonActionC_apply e (ofClass τ : A →L[ℂ] ℂ) hτ proj hξ W 0 h (hP 0 𝔥.zero_mem h hh),
    fderiv_fderiv_wilsonActionC_zero_apply_eq e proj W τ hτ hξ 𝔥 hP hZ hh,
    ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [current_expField_zero_mul, cubicWilsonForce]
  simp only [Pi.zero_apply, smul_zero, neg_zero, expDeriv_zero_apply, NormedSpace.exp_zero, mul_one,
    mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul, coe_toContinuousLinearMap, coe_ofClass]

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- **Witness** of the hypotheses of `fderiv_wilsonActionC_sub_apply_eq`: for matrices, `τ = tr`
(`Matrix.tracePositiveLinearMap`), `proj = id` and `𝔥` all fields, at any unitary background,
`(D S(Z) - D S(0) - D² S(0) Z) h = ∑_l tr (h(l) ∇ V₀(Z)(l))`. -/
theorem fderiv_wilsonActionC_sub_apply_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (U : LatticeLink X ι → unitary (Matrix n n ℂ))
    (Z h : LatticeLink X ι → Matrix n n ℂ) :
    (fderiv ℂ (wilsonActionC e (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap U) Z -
      fderiv ℂ (wilsonActionC e (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap U) 0 -
      fderiv ℂ (fderiv ℂ
        (wilsonActionC e (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap U)) 0 Z) h =
      ∑ l, Matrix.trace (h l * cubicWilsonForce e (ContinuousLinearMap.id ℂ _) U 1 Z l) := by
  have hτ : (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap n ℂ ℂ) :
      Matrix n n ℂ →L[ℂ] ℂ) = (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap := by
    ext; rfl
  rw [← hτ]
  simpa using fderiv_wilsonActionC_sub_apply_eq e (ContinuousLinearMap.id ℂ _) U
    (Matrix.tracePositiveLinearMap n ℂ ℂ) Matrix.tracePositiveLinearMap_mul_comm
    one_ne_zero ⊤ (fun _ _ _ _ _ _ ↦ rfl) Submodule.mem_top Submodule.mem_top

omit [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The hypothesis `hP` for a Lie algebra** (rs19 §33's setting): if `𝔤` is a closed complex
Lie subalgebra of `A` (commutator bracket) and `π` is self-transpose on it
(`τ (x π z) = τ (x z)` for `x ∈ 𝔤`), the conjugation averages of `𝔤`-valued fields pair through
`π`: `D exp(i Z)[h] e^{-i Z} ∈ 𝔤` (`NormedSpace.expDeriv_mul_exp_neg_mem`). -/
theorem trace_expDeriv_mul_exp_neg_mul_proj_of_mem [Nontrivial A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    {𝔤 : LieSubalgebra ℂ A} (h𝔤 : IsClosed (𝔤 : Set A))
    (hτπ : ∀ x ∈ 𝔤, ∀ z, τ (x * proj z) = τ (x * z)) {Z h : LatticeLink X ι → A}
    (hZ : Z ∈ Submodule.pi Set.univ fun _ ↦ 𝔤.toSubmodule)
    (hh : h ∈ Submodule.pi Set.univ fun _ ↦ 𝔤.toSubmodule)
    (l : LatticeLink X ι) (z : A) :
    τ (expDeriv (I • Z l) (h l) * exp (-(I • Z l)) * proj z) =
      τ (expDeriv (I • Z l) (h l) * exp (-(I • Z l)) * z) :=
  hτπ _ (expDeriv_mul_exp_neg_mem h𝔤 (𝔤.smul_mem I (hZ l (Set.mem_univ l)))
    (hh l (Set.mem_univ l))) z

attribute [local instance 100] LieRing.ofAssociativeRing in
open PositiveContinuousLinearMap in
/-- **The cubic force is the gradient of the cubic remainder on `𝔤`-valued fields**, for a closed
complex Lie subalgebra `𝔤` of `A` and a projection `π` self-transpose on it (rs19 §33):
`(D S(Z) - D S(0) - D² S(0) Z) h = ξ³ ∑_l τ (h(l) ∇ V₀(Z)(l))` for `𝔤`-valued `Z`, `h`. -/
theorem fderiv_wilsonActionC_sub_apply_eq_of_lie [Nontrivial A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {ξ : ℝ} (hξ : ξ ≠ 0) {𝔤 : LieSubalgebra ℂ A}
    (h𝔤 : IsClosed (𝔤 : Set A)) (hτπ : ∀ x ∈ 𝔤, ∀ z, τ (x * proj z) = τ (x * z))
    {Z h : LatticeLink X ι → A}
    (hZ : ∀ l, Z l ∈ 𝔤) (hh : ∀ l, h l ∈ 𝔤) :
    (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W) Z -
      fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W) 0 -
      fderiv ℂ (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W)) 0 Z) h =
      (ξ : ℂ) ^ 3 * ∑ l, τ (h l * cubicWilsonForce e proj W ξ Z l) :=
  fderiv_wilsonActionC_sub_apply_eq e proj W τ hτ hξ (Submodule.pi Set.univ fun _ ↦ 𝔤.toSubmodule)
    (fun _ hZ' _ hh' l z ↦
      trace_expDeriv_mul_exp_neg_mul_proj_of_mem proj τ h𝔤 hτπ hZ' hh' l z)
    (fun l _ ↦ hZ l) (fun l _ ↦ hh l)

attribute [local instance 100] LieRing.ofAssociativeRing in
open PositiveContinuousLinearMap in
/-- **The cubic force is the gradient of the cubic remainder on `𝔤^c`-valued fields** (rs19 §33 at
its objects): for a closed subgroup `G` of the unitaries, `𝔤^c = Unitary.complexLieAlgebra G hG`
and `π` the `τ`-orthogonal projection onto it (`PositiveLinearMap.starProjection`, faithful trace
`τ`, finite dimension), `(D S(Z) - D S(0) - D² S(0) Z) h = ξ³ ∑_l τ (h(l) ∇ V₀(Z)(l))` for
`𝔤^c`-valued `Z`, `h`: `𝔤^c` is closed and `π` is self-transpose on it
(`Unitary.isClosed_complexLieAlgebra`, `PositiveLinearMap.map_mul_starProjection`). -/
theorem fderiv_wilsonActionC_sub_apply_eq_of_complexLieAlgebra [Nontrivial A] [PartialOrder A]
    [StarOrderedRing A] [FiniteDimensional ℂ A] (τ : A →ₚ[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hf : ∀ a, τ (star a * a) = 0 → a = 0) {ξ : ℝ}
    (hξ : ξ ≠ 0) (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    {Z h : LatticeLink X ι → A} (hZ : ∀ l, Z l ∈ Unitary.complexLieAlgebra G hG)
    (hh : ∀ l, h l ∈ Unitary.complexLieAlgebra G hG) :
    (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W) Z -
      fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W) 0 -
      fderiv ℂ (fderiv ℂ (wilsonActionC e (ofClass τ : A →L[ℂ] ℂ) W)) 0 Z) h =
      (ξ : ℂ) ^ 3 * ∑ l, τ (h l * cubicWilsonForce e
        (τ.starProjection hf (Unitary.complexLieAlgebra G hG).toSubmodule) W ξ Z l) :=
  fderiv_wilsonActionC_sub_apply_eq_of_lie e _ W τ hτ hξ Unitary.isClosed_complexLieAlgebra
    (fun _ hx z ↦ PositiveLinearMap.map_mul_starProjection hf _
      (fun _ hy ↦ Unitary.star_mem_complexLieAlgebra hy) hx z) hZ hh

omit [Fintype X] in
/-- **rs19 (R5-13), the exact decomposition of the cubic force**: with `E = E_Zᵀ`,
`∇ V₀(Z) = (F(Z) - F₁ Z) + (E - I) B Z + (E - I) F(Z) + (E - I - E₁) J₀`,
`E₁ J = -(i / 2) [Z, J]`; no noncommutative product is omitted. -/
theorem cubicWilsonForce_eq [Nontrivial A] (ξ : ℝ) (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    cubicWilsonForce e proj W ξ Z l =
      (currentRemainder e proj W ξ Z l -
          fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0 Z) +
        (expDeriv (-(I • Z l)) (curlAdjointCurl e W ξ Z l) * exp (I • Z l) -
          curlAdjointCurl e W ξ Z l) +
        (expDeriv (-(I • Z l)) (currentRemainder e proj W ξ Z l) * exp (I • Z l) -
          currentRemainder e proj W ξ Z l) +
        (expDeriv (-(I • Z l)) (current e proj ξ W l) * exp (I • Z l) - current e proj ξ W l +
          (I / 2) • (Z l * current e proj ξ W l - current e proj ξ W l * Z l)) := by
  have hJ : current e proj ξ (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l =
      current e proj ξ W l + curlAdjointCurl e W ξ Z l + currentRemainder e proj W ξ Z l := by
    rw [currentRemainder]
    abel
  rw [cubicWilsonForce, hJ, map_add, map_add, add_mul, add_mul]
  abel

/-- **The cubic force is analytic in the increment** (`NormedSpace.analyticAt_expDeriv_apply`,
`analyticAt_current_expField_mul`, `analyticAt_curlAdjointCurl`). -/
theorem analyticAt_cubicWilsonForce [Nontrivial A] (ξ : ℝ) (l : LatticeLink X ι)
    (Z₀ : LatticeLink X ι → A) : AnalyticAt ℂ (fun Z ↦ cubicWilsonForce e proj W ξ Z l) Z₀ := by
  have hX : AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ -(I • Z l)) Z₀ :=
    (analyticAt_apply_link l Z₀).fun_const_smul.neg
  have hE : AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ expDeriv (-(I • Z l)) (current e proj ξ
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) l) * exp (I • Z l)) Z₀ :=
    ((analyticAt_expDeriv_apply _).comp₂ hX (analyticAt_current_expField_mul e proj ξ W l Z₀)).mul
      ((exp_analytic (𝕂 := ℂ) _).comp (analyticAt_apply_link l Z₀).fun_const_smul)
  have hJ₀ : AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦
      (I / 2) • (Z l * current e proj ξ W l - current e proj ξ W l * Z l)) Z₀ :=
    (((analyticAt_apply_link l Z₀).mul analyticAt_const).sub
      (analyticAt_const.mul (analyticAt_apply_link l Z₀))).fun_const_smul
  unfold cubicWilsonForce
  exact (hE.sub analyticAt_const).sub (((analyticAt_curlAdjointCurl e W ξ l Z₀).add
    ((fderiv ℂ (fun Z ↦ currentRemainder e proj W ξ Z l) 0).analyticAt Z₀)).sub hJ₀)

end Hessian

/-! ### (R5-7): the cubic force in the source norm -/

section Force

variable [AddCommGroup X] [Finite X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (proj : A →L[ℂ] A) {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
  (W : LatticeLink X ι → Γ)

/-- **rs19 (R5-7), the cubic Wilson-action force at a background** (rs19 §34.1): on the full
staple read `Ξ` of `l`, with `‖W^{±1} • 1‖ ≤ R` (`1 ≤ R`), staple transports within
`c (η/ℓ)²` of `1` (`c ≤ 1`), `0 < η ≤ ℓ`, `π` commuting with the adjoint action and fixing `Y`,
and `max (ℓ sup ‖Y‖, ℓ² sup ‖∇_W Y‖) ≤ a ≤ 1/4` on the read,
`ℓ³ ‖∇ V₀(η Y)(l)‖ ≤ C₀ a²`, `C₀ = 9 K + 4 ν R² + 2 n_d`, `ν = 2 (d - 1)`, `n_d = ν ‖π‖`,
`K = n_d R²⁰ (37 + 32 e⁴ / 3)` (rs19 (R5-5)). The four terms of (R5-13) cost `6 K a²` (R5-10),
`4 ν R² a²` (R5-11), (R5-12), `(5/2) K a²` (R5-11), (R4-40) and `(4/3) n_d a²` (R5-11), (R5-12).
The constants do not depend on the spacing or the volume. -/
theorem norm_cubicWilsonForce_smul_le [Nontrivial A]
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y l') = Y l')
    {R a c : ℝ} (hR : 1 ≤ R) (hc1 : c ≤ 1) (ha : a ≤ 1 / 4)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y l'‖ ≤ a)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y ν l'‖ ≤ a)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖cubicWilsonForce e proj W η (η • Y) l‖ ≤
      (9 * (R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))) +
        4 * (2 * (Fintype.card ι - 1)) * R ^ 2 + 2 * (2 * (Fintype.card ι - 1) * ‖proj‖)) *
        a ^ 2 := by
  have := Fintype.ofFinite X
  set K := R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3)) with hKdef
  set ν : ℝ := 2 * (Fintype.card ι - 1) with hνdef
  set nd : ℝ := 2 * (Fintype.card ι - 1) * ‖proj‖ with hnddef
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have hYl : ℓ * ‖Y l‖ ≤ a := hh l (hΞ l.dir).1
  have ha0 : 0 ≤ a := (mul_nonneg hℓ.le (norm_nonneg _)).trans hYl
  have hc0 : 0 ≤ c := by
    have h0 := (norm_nonneg _).trans (hS l.dir true).1
    exact le_of_mul_le_mul_right (by simpa using h0) (by positivity : 0 < (η / ℓ) ^ 2)
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
  have hν0 : 0 ≤ ν := by rw [hνdef]; linarith
  have hnd0 : 0 ≤ nd := mul_nonneg hν0 (norm_nonneg _)
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ 37 + 32 * Real.exp 4 / 3 := by positivity
    have : 0 ≤ R := zero_le_one.trans hR
    positivity
  set X₀ : A := -(I • (η • Y) l) with hX₀
  have hX : ‖X₀‖ = η * ‖Y l‖ := by
    rw [hX₀, norm_neg, norm_smul, Complex.norm_I, one_mul, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hη.le]
  have hηY : η * ‖Y l‖ ≤ a := (mul_le_mul_of_nonneg_right hηℓ (norm_nonneg _)).trans hYl
  have hX4 : ‖X₀‖ ≤ 1 / 4 := hX ▸ hηY.trans ha
  have hexp : exp (I • (η • Y) l) = exp (-X₀) := by rw [hX₀, neg_neg]
  set F := currentRemainder e proj W η (η • Y) l
  set F₁ := fderiv ℂ (fun Z ↦ currentRemainder e proj W η Z l) 0 (η • Y)
  set BZ := curlAdjointCurl e W η (η • Y) l
  set J₀ := current e proj η W l
  -- (R5-10)
  have T1 : ℓ ^ 3 * ‖F - F₁‖ ≤ 6 * K * a ^ 2 :=
    norm_currentRemainder_smul_sub_fderiv_le e proj W hproj hη hηℓ Y l hΞ hπ hR hc1 ha hW hh hg hS
  -- (R5-11), (R5-12): `‖(E - I) B Z‖ ≤ 2 ‖X₀‖ ‖B Z‖`
  have hB : ‖BZ‖ ≤ 2 * ν * R ^ 2 * (a / ℓ ^ 2) / η :=
    norm_curlAdjointCurl_smul_le e W hη Y l hΞ hR hW fun ν l' hl' ↦
      (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hg ν l' hl')
  have T2 : ℓ ^ 3 * ‖expDeriv X₀ BZ * exp (-X₀) - BZ‖ ≤ 4 * ν * R ^ 2 * a ^ 2 := by
    have h₁ := (norm_expDeriv_mul_exp_neg_sub_le_of_le hX4 BZ).1
    calc ℓ ^ 3 * ‖expDeriv X₀ BZ * exp (-X₀) - BZ‖
        ≤ ℓ ^ 3 * (2 * (η * ‖Y l‖) * (2 * ν * R ^ 2 * (a / ℓ ^ 2) / η)) := by
          rw [← hX]; gcongr; exact h₁.trans (by gcongr)
      _ = 4 * ν * R ^ 2 * (ℓ * ‖Y l‖) * a := by field_simp; ring
      _ ≤ 4 * ν * R ^ 2 * a * a := by gcongr
      _ = 4 * ν * R ^ 2 * a ^ 2 := by ring
  -- (R5-11), (R4-40): `‖(E - I) F‖ ≤ 2 ‖X₀‖ ‖F‖`
  have hF : ℓ ^ 3 * ‖F‖ ≤ K * ((c + a) * a) :=
    norm_currentRemainder_smul_le_scaled e proj W hproj hη hηℓ Y l hΞ hπ hR
      (ha.trans (by norm_num)) hW hh hg hS
  have T3 : ℓ ^ 3 * ‖expDeriv X₀ F * exp (-X₀) - F‖ ≤ 5 / 2 * K * a ^ 2 := by
    have h₁ := (norm_expDeriv_mul_exp_neg_sub_le_of_le hX4 F).1
    rw [hX] at h₁
    have hca : c + a ≤ 5 / 4 := by linarith
    calc ℓ ^ 3 * ‖expDeriv X₀ F * exp (-X₀) - F‖ ≤ 2 * (η * ‖Y l‖) * (ℓ ^ 3 * ‖F‖) := by
          nlinarith [pow_pos hℓ 3]
      _ ≤ 2 * a * (K * ((c + a) * a)) := by gcongr
      _ ≤ 2 * a * (K * (5 / 4 * a)) := by gcongr
      _ = 5 / 2 * K * a ^ 2 := by ring
  -- (R5-11), (R5-12): `‖(E - I - E₁) J₀‖ ≤ (4/3) ‖X₀‖² ‖J₀‖`
  have hJ : ‖J₀‖ ≤ nd * c / (η * ℓ ^ 2) := by
    have := norm_current_smul_le_scaled e proj W hη hℓ l hS
    rw [hnddef]; convert this using 1
  have e4 : expDeriv X₀ J₀ * exp (-X₀) - J₀ +
      (I / 2) • ((η • Y) l * J₀ - J₀ * (η • Y) l) =
      expDeriv X₀ J₀ * exp (-X₀) - J₀ - (2⁻¹ : ℝ) • (X₀ * J₀ - J₀ * X₀) := by
    rw [hX₀, ← Complex.coe_smul]
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_neg_eq_add]
    module
  have T4 : ℓ ^ 3 * ‖expDeriv X₀ J₀ * exp (-X₀) - J₀ +
      (I / 2) • ((η • Y) l * J₀ - J₀ * (η • Y) l)‖ ≤ 4 / 3 * nd * a ^ 2 := by
    rw [e4]
    have h₁ := (norm_expDeriv_mul_exp_neg_sub_le_of_le hX4 J₀).2
    rw [hX] at h₁
    calc ℓ ^ 3 * ‖expDeriv X₀ J₀ * exp (-X₀) - J₀ - (2⁻¹ : ℝ) • (X₀ * J₀ - J₀ * X₀)‖
        ≤ ℓ ^ 3 * (4 / 3 * (η * ‖Y l‖) ^ 2 * (nd * c / (η * ℓ ^ 2))) := by
          gcongr; exact h₁.trans (by gcongr)
      _ = 4 / 3 * nd * c * (η / ℓ) * (ℓ * ‖Y l‖) ^ 2 := by field_simp
      _ ≤ 4 / 3 * nd * 1 * 1 * a ^ 2 := by
          gcongr
          exact (div_le_one hℓ).2 hηℓ
      _ = 4 / 3 * nd * a ^ 2 := by ring
  rw [cubicWilsonForce_eq, hexp]
  refine (mul_le_mul_of_nonneg_left norm_add₄_le (by positivity)).trans ?_
  rw [mul_add, mul_add, mul_add]
  nlinarith [mul_nonneg hK0 (sq_nonneg a), mul_nonneg hnd0 (sq_nonneg a)]

/-- **rs19 (R5-8), the derivative of the cubic force** (rs19 §34.1): with the hypotheses of (R5-7)
for `Y` with read norm at most `a ≤ 1/8`, and a direction `H` fixed by `π` on the read with
`max (ℓ sup ‖H‖, ℓ² sup ‖∇_W H‖) ≤ b`, `ℓ³ ‖D ∇ V₀(η Y)[η H](l)‖ ≤ 4 C₀ a b`, `C₀` of (R5-7).
Proof: the one-variable Cauchy estimate for `z ↦ ∇ V₀(η (Y + z H))(l)` on `|z| = a / b`, where
(R5-7) gives `C₀ (2a)²`; the cases `a = 0`, `b = 0` by letting the radius run. -/
theorem norm_fderiv_cubicWilsonForce_smul_le [Nontrivial A]
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y H : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y l') = Y l')
    (hπH : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (H l') = H l')
    {R a b c : ℝ} (hR : 1 ≤ R) (hc1 : c ≤ 1) (ha : a ≤ 1 / 8)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hhY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y l'‖ ≤ a)
    (hgY : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y ν l'‖ ≤ a)
    (hhH : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖H l'‖ ≤ b)
    (hgH : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W H ν l'‖ ≤ b)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖fderiv ℂ (fun Z ↦ cubicWilsonForce e proj W η Z l) (η • Y) (η • H)‖ ≤
      4 * (9 * (R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))) +
        4 * (2 * (Fintype.card ι - 1)) * R ^ 2 + 2 * (2 * (Fintype.card ι - 1) * ‖proj‖)) *
        a * b := by
  have := Fintype.ofFinite X
  set C₀ := 9 * (R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))) +
    4 * (2 * (Fintype.card ι - 1)) * R ^ 2 + 2 * (2 * (Fintype.card ι - 1) * ‖proj‖) with hC₀
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have ha0 : 0 ≤ a := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hhY l (hΞ l.dir).1)
  have hb0 : 0 ≤ b := (mul_nonneg hℓ.le (norm_nonneg _)).trans (hhH l (hΞ l.dir).1)
  have hC₀0 : 0 ≤ C₀ := by
    have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : (0 : ℝ) ≤ 37 + 32 * Real.exp 4 / 3 := by positivity
    have : 0 ≤ R := zero_le_one.trans hR
    have : (0 : ℝ) ≤ Fintype.card ι - 1 := by linarith
    positivity
  set f : ℂ → A := fun z ↦ cubicWilsonForce e proj W η (η • Y + z • (η • H)) l with hfdef
  have hline (z : ℂ) : HasDerivAt (fun z : ℂ ↦ η • Y + z • (η • H)) (η • H) z := by
    simpa using ((hasDerivAt_id z).smul_const (η • H)).const_add (η • Y)
  have hf : Differentiable ℂ f := fun z ↦
    ((analyticAt_cubicWilsonForce e proj W η l _).differentiableAt.hasFDerivAt.comp_hasDerivAt
      z (hline z)).differentiableAt
  have hderiv : deriv f 0 = fderiv ℂ (fun Z ↦ cubicWilsonForce e proj W η Z l) (η • Y) (η • H) :=
    ((analyticAt_cubicWilsonForce e proj W η l _).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℂ) (hline 0) (by simp)).deriv
  have key : ∀ r : ℝ, 0 < r → a + r * b ≤ 1 / 4 →
      ℓ ^ 3 * ‖deriv f 0‖ ≤ C₀ * (a + r * b) ^ 2 / r := by
    intro r hr har
    have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ C₀ * (a + r * b) ^ 2 / ℓ ^ 3 := by
      intro z hz
      have hzr : ‖z‖ = r := by simpa using hz
      have heq : η • Y + z • (η • H) = η • (Y + z • H) := by
        rw [smul_add, smul_comm z η]
      have hcg (ν : ι) (l' : LatticeLink X ι) : covariantGrad e η W (Y + z • H) ν l' =
          covariantGrad e η W Y ν l' + z • covariantGrad e η W H ν l' := by
        have h1 := covariantGrad_add_smul_sub e η W Y (Y + H) z ν l'
        have h2 := covariantGrad_sub_field e W η Y (Y + H) ν l'
        rw [add_sub_cancel_left] at h1 h2
        rw [h1, ← h2]
      have hR57 := norm_cubicWilsonForce_smul_le e proj W hproj hη hηℓ (Y + z • H) l hΞ
        (fun l' hl' ↦ by simp [hπY l' hl', hπH l' hl']) hR hc1 har hW
        (fun l' hl' ↦ by
          rw [Pi.add_apply, Pi.smul_apply]
          have h₁ := norm_add_le (Y l') (z • H l')
          rw [norm_smul, hzr] at h₁
          nlinarith [hhY l' hl', hhH l' hl'])
        (fun ν l' hl' ↦ by
          rw [hcg]
          have h₁ := norm_add_le (covariantGrad e η W Y ν l') (z • covariantGrad e η W H ν l')
          rw [norm_smul, hzr] at h₁
          nlinarith [hgY ν l' hl', hgH ν l' hl', pow_pos hℓ 2]) hS
      rw [le_div_iff₀ (by positivity), mul_comm]
      simpa only [hfdef, heq] using hR57
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf.diffContOnCl hsph
    calc ℓ ^ 3 * ‖deriv f 0‖ ≤ ℓ ^ 3 * (C₀ * (a + r * b) ^ 2 / ℓ ^ 3 / r) := by gcongr
      _ = C₀ * (a + r * b) ^ 2 / r := by field_simp
  rw [← hderiv]
  rcases ha0.eq_or_lt with rfl | hapos
  · have h0 : ℓ ^ 3 * ‖deriv f 0‖ ≤ 0 := by
      refine le_zero_of_forall_le_div (mul_nonneg hC₀0 (sq_nonneg b)) fun S hS0 ↦ ?_
      have hm : 0 < max S (4 * b + 1) := lt_max_of_lt_right (by linarith)
      have hr : 0 < 1 / max S (4 * b + 1) := by positivity
      have hrb : 1 / max S (4 * b + 1) * b ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm]
        nlinarith [le_max_right S (4 * b + 1)]
      refine (key _ hr (by linarith)).trans ?_
      rw [zero_add, mul_pow, div_pow, one_pow]
      rw [show C₀ * (1 / max S (4 * b + 1) ^ 2 * b ^ 2) / (1 / max S (4 * b + 1)) =
        C₀ * b ^ 2 / max S (4 * b + 1) by field_simp]
      exact div_le_div_of_nonneg_left (mul_nonneg hC₀0 (sq_nonneg b)) hS0 (le_max_left _ _)
    simpa using h0
  · rcases hb0.eq_or_lt with rfl | hbpos
    · have h0 : ℓ ^ 3 * ‖deriv f 0‖ ≤ 0 :=
        le_zero_of_forall_le_div (mul_nonneg hC₀0 (sq_nonneg a)) fun S hS0 ↦ by
          simpa using key S hS0 (by simp; linarith)
      simpa using h0
    · have h := key (a / b) (div_pos hapos hbpos)
        (by rw [div_mul_cancel₀ _ hbpos.ne']; linarith)
      rw [div_mul_cancel₀ _ hbpos.ne'] at h
      refine h.trans (le_of_eq ?_)
      field_simp
      ring

/-- **rs19 (R5-8), the difference bound**: for two increments `Y₁`, `Y₂` with the hypotheses of
(R5-7) at read norm at most `a ≤ 1/8` and `max (ℓ sup ‖Y₂ - Y₁‖, ℓ² sup ‖∇_W (Y₂ - Y₁)‖) ≤ b` on
the read, `ℓ³ ‖∇ V₀(η Y₂)(l) - ∇ V₀(η Y₁)(l)‖ ≤ 4 C₀ a b`: integrate (R5-8) along the segment, on
which the read norm stays at most `a`. -/
theorem norm_cubicWilsonForce_smul_sub_le [Nontrivial A]
    (hproj : ∀ (g : Γ) (a : A),
      proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y₁ Y₂ : LatticeLink X ι → A) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y₁ l') = Y₁ l')
    (hπ₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y₂ l') = Y₂ l')
    {R a b c : ℝ} (hR : 1 ≤ R) (hc1 : c ≤ 1) (ha : a ≤ 1 / 8)
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖W l' • (1 : A)‖ ≤ R ∧ ‖(W l')⁻¹ • (1 : A)‖ ≤ R)
    (hh₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y₁ l'‖ ≤ a)
    (hg₁ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y₁ ν l'‖ ≤ a)
    (hh₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖Y₂ l'‖ ≤ a)
    (hg₂ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W Y₂ ν l'‖ ≤ a)
    (hhd : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ℓ * ‖(Y₂ - Y₁) l'‖ ≤ b)
    (hgd : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      ℓ ^ 2 * ‖covariantGrad e η W (Y₂ - Y₁) ν l'‖ ≤ b)
    (hS : ∀ ν b, ‖pathHolonomy e W l.site (stapleWord l.dir ν b) • (1 : A) - 1‖ ≤
        c * (η / ℓ) ^ 2 ∧
      ‖(pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ • (1 : A) - 1‖ ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * ‖cubicWilsonForce e proj W η (η • Y₂) l - cubicWilsonForce e proj W η (η • Y₁) l‖ ≤
      4 * (9 * (R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))) +
        4 * (2 * (Fintype.card ι - 1)) * R ^ 2 + 2 * (2 * (Fintype.card ι - 1) * ‖proj‖)) *
        a * b := by
  have := Fintype.ofFinite X
  set C := 4 * (9 * (R ^ 20 * (2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3))) +
    4 * (2 * (Fintype.card ι - 1)) * R ^ 2 + 2 * (2 * (Fintype.card ι - 1) * ‖proj‖)) * a * b
    with hC
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  set Yt : ℝ → LatticeLink X ι → A := fun t ↦ Y₁ + (t : ℂ) • (Y₂ - Y₁) with hYt
  have hcvx (u t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : A) (hx : u * ‖x‖ ≤ a)
      (hy : u * ‖y‖ ≤ a) (hu : 0 ≤ u) : u * ‖x + (t : ℂ) • (y - x)‖ ≤ a := by
    have e : x + (t : ℂ) • (y - x) = (1 - t : ℝ) • x + t • y := by
      rw [Complex.coe_smul, smul_sub, sub_smul, one_smul]; abel
    rw [e]
    have h₁ := norm_add_le ((1 - t : ℝ) • x) (t • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0] at h₁
    nlinarith
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ η • Yt t) (η • (Y₂ - Y₁)) t := by
    have h := ((hasDerivAt_id t).smul_const (η • (Y₂ - Y₁))).const_add (η • Y₁)
    simp only [id_eq, one_smul] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [hYt, smul_add, Complex.coe_smul, smul_comm s η]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ cubicWilsonForce e proj W η (η • Yt t) l)
      (fderiv ℂ (fun Z ↦ cubicWilsonForce e proj W η Z l) (η • Yt t) (η • (Y₂ - Y₁))) t :=
    ((analyticAt_cubicWilsonForce e proj W η l _).differentiableAt.hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t (hline t)
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖fderiv ℂ (fun Z ↦ cubicWilsonForce e proj W η Z l) (η • Yt t) (η • (Y₂ - Y₁))‖ ≤
        C / ℓ ^ 3 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine norm_fderiv_cubicWilsonForce_smul_le e proj W hproj hη hηℓ (Yt t) (Y₂ - Y₁) l hΞ
      (fun l' hl' ↦ by simp [hYt, hπ₁ l' hl', hπ₂ l' hl'])
      (fun l' hl' ↦ by simp [hπ₁ l' hl', hπ₂ l' hl']) hR hc1 ha hW
      (fun l' hl' ↦ hcvx ℓ t ht.1 ht.2.le _ _ (hh₁ l' hl') (hh₂ l' hl') hℓ.le)
      (fun ν l' hl' ↦ by
        rw [hYt, covariantGrad_add_smul_sub]
        exact hcvx (ℓ ^ 2) t ht.1 ht.2.le _ _ (hg₁ ν l' hl') (hg₂ ν l' hl')
          (by positivity))
      hhd hgd hS
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ ↦ cubicWilsonForce e proj W η (η • Yt t) l)
    (fun t _ ↦ (hd t).hasDerivWithinAt) hbound 1 (Set.right_mem_Icc.2 zero_le_one)
  simp only [hYt, Complex.ofReal_one, one_smul, add_sub_cancel, Complex.ofReal_zero, zero_smul,
    add_zero, sub_zero, mul_one] at hmv
  rw [le_div_iff₀ (by positivity), mul_comm] at hmv
  exact hmv

end Force

end LatticeGauge
