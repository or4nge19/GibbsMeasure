/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# Multiplication operators on `Lp`

A bounded continuous field `T : α →ᵇ (F →L[𝕜] F)` of operators acts on `Lp F p μ` pointwise,
`(T f)(x) = T x (f x)`. This is `ContinuousLinearMap.holderL` for the Hölder triple `(∞, p, p)`
and the evaluation pairing, applied to the class of `T` in `L∞`.

## Main definitions

* `MeasureTheory.Lp.mulL T`: the multiplication operator, of norm at most `‖T‖`
  (`norm_mulL_le`).
* `MeasureTheory.Lp.mulAlgHom`: `T ↦ mulL T` as an algebra homomorphism
  `(α →ᵇ (F →L[𝕜] F)) →ₐ[𝕜] (Lp F p μ →L[𝕜] Lp F p μ)`.
* `MeasureTheory.Lp.mulStarAlgHom`: for `p = 2` and a Hilbert space `F`, a star-algebra
  homomorphism: the adjoint of `mulL T` is `mulL (star T)` (`adjoint_mulL`).

## Main results

* `coeFn_mulL`: `mulL T f =ᵐ[μ] fun x ↦ T x (f x)`.
* `mulL_comp_compMeasurePreserving`: multiplication operators are transported by a
  measure-preserving change of variables, `M_{T ∘ φ} ∘ (· ∘ φ) = (· ∘ φ) ∘ M_T`.
-/

@[expose] public section

open MeasureTheory BoundedContinuousFunction Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α} [TopologicalSpace α]
  [BorelSpace α] [SecondCountableTopology α]

section Basic

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [Fact (1 ≤ p)]

variable (p μ) in
/-- The multiplication operator of a bounded continuous field of operators on `Lp F p μ`:
`(mulL T f) x = T x (f x)`. -/
noncomputable def mulL (T : α →ᵇ (F →L[𝕜] F)) : Lp F p μ →L[𝕜] Lp F p μ :=
  (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F)).holderL μ ∞ p p ((memLp_top T).toLp T)

theorem coeFn_mulL (T : α →ᵇ (F →L[𝕜] F)) (f : Lp F p μ) :
    mulL p μ T f =ᵐ[μ] fun x ↦ T x (f x) := by
  have h := (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F)).coeFn_holder (μ := μ) (p := ∞) (q := p)
    (r := p) ((memLp_top T).toLp T) f
  filter_upwards [h, (memLp_top (μ := μ) T).coeFn_toLp] with x hx hT
  refine hx.trans ?_
  rw [ContinuousLinearMap.id_apply, hT]

theorem norm_mulL_apply_le (T : α →ᵇ (F →L[𝕜] F)) (f : Lp F p μ) :
    ‖mulL p μ T f‖ ≤ ‖T‖ * ‖f‖ := by
  refine norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulL T f] with x hx
  rw [hx]
  exact (T x).le_opNorm (f x) |>.trans
    (mul_le_mul_of_nonneg_right (T.norm_coe_le_norm x) (norm_nonneg _))

theorem norm_mulL_le (T : α →ᵇ (F →L[𝕜] F)) : ‖mulL p μ T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (norm_mulL_apply_le T)

theorem mulL_apply_eq_iff (T : α →ᵇ (F →L[𝕜] F)) (f g : Lp F p μ) :
    mulL p μ T f = g ↔ (fun x ↦ T x (f x)) =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ (coeFn_mulL T f).symm, fun h ↦ Lp.ext ((coeFn_mulL T f).trans h)⟩

@[simp]
theorem mulL_one : mulL p μ (1 : α →ᵇ (F →L[𝕜] F)) = ContinuousLinearMap.id 𝕜 _ := by
  ext1 f
  refine (mulL_apply_eq_iff _ _ _).2 (ae_of_all _ fun x ↦ ?_)
  rfl

theorem mulL_mul (S T : α →ᵇ (F →L[𝕜] F)) :
    mulL p μ (S * T) = mulL p μ S ∘L mulL p μ T := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL (S * T) f, coeFn_mulL S (mulL p μ T f), coeFn_mulL T f]
    with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃]
  rfl

@[simp]
theorem mulL_zero : mulL p μ (0 : α →ᵇ (F →L[𝕜] F)) = 0 := by
  ext1 f
  rw [_root_.zero_apply]
  refine (mulL_apply_eq_iff _ _ _).2 ?_
  filter_upwards [Lp.coeFn_zero F p μ] with x hx
  rw [hx]
  rfl

theorem mulL_add (S T : α →ᵇ (F →L[𝕜] F)) :
    mulL p μ (S + T) = mulL p μ S + mulL p μ T := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL (S + T) f, coeFn_mulL S f, coeFn_mulL T f,
    Lp.coeFn_add (mulL p μ S f) (mulL p μ T f)] with x h₁ h₂ h₃ h₄
  rw [_root_.add_apply, h₄, h₁, Pi.add_apply, h₂, h₃]
  rfl

theorem mulL_smul (c : 𝕜) (T : α →ᵇ (F →L[𝕜] F)) :
    mulL p μ (c • T) = c • mulL p μ T := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL (c • T) f, coeFn_mulL T f, Lp.coeFn_smul c (mulL p μ T f)]
    with x h₁ h₂ h₃
  rw [_root_.smul_apply, h₃, h₁, Pi.smul_apply, h₂]
  rfl

variable (p μ) in
/-- Multiplication operators as an algebra homomorphism into the bounded operators on
`Lp F p μ`. -/
noncomputable def mulAlgHom : (α →ᵇ (F →L[𝕜] F)) →ₐ[𝕜] (Lp F p μ →L[𝕜] Lp F p μ) where
  toFun := mulL p μ
  map_one' := mulL_one
  map_mul' := mulL_mul
  map_zero' := mulL_zero
  map_add' := mulL_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mulL_smul, mulL_one, Algebra.algebraMap_eq_smul_one]
    rfl

@[simp]
theorem mulAlgHom_apply (T : α →ᵇ (F →L[𝕜] F)) : mulAlgHom p μ T = mulL p μ T := rfl

/-- **Change of variables.** For a measure-preserving continuous `φ`,
`M_{T ∘ φ} ∘ (· ∘ φ) = (· ∘ φ) ∘ M_T`. -/
theorem mulL_comp_compMeasurePreserving (T : α →ᵇ (F →L[𝕜] F)) {φ : C(α, α)}
    (hφ : MeasurePreserving φ μ μ) (f : Lp F p μ) :
    mulL p μ (T.compContinuous φ) (compMeasurePreserving φ hφ f) =
      compMeasurePreserving φ hφ (mulL p μ T f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL (T.compContinuous φ) (compMeasurePreserving φ hφ f),
    coeFn_compMeasurePreserving f hφ, coeFn_compMeasurePreserving (mulL p μ T f) hφ,
    hφ.quasiMeasurePreserving.ae_eq_comp (coeFn_mulL T f)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂]
  exact h₄.symm

end Basic

/-! ### Adjoints on `L²` -/

section Adjoint

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]

theorem adjoint_mulL (T : α →ᵇ (F →L[𝕜] F)) :
    ContinuousLinearMap.adjoint (mulL 2 μ T) = mulL 2 μ (star T) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL (star T) f, coeFn_mulL T g] with x h₁ h₂
  rw [h₁, h₂, star_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

variable (μ) in
/-- Multiplication operators on `L²` as a star-algebra homomorphism. -/
noncomputable def mulStarAlgHom :
    (α →ᵇ (F →L[𝕜] F)) →⋆ₐ[𝕜] (Lp F 2 μ →L[𝕜] Lp F 2 μ) where
  toAlgHom := mulAlgHom 2 μ
  map_star' T := by
    change mulL 2 μ (star T) = star (mulL 2 μ T)
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_mulL]

@[simp]
theorem mulStarAlgHom_apply (T : α →ᵇ (F →L[𝕜] F)) : mulStarAlgHom μ T = mulL 2 μ T := rfl

end Adjoint

end MeasureTheory.Lp
