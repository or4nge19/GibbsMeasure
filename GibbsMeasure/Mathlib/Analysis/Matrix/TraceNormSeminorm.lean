/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormChain
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The trace norm as a continuous ideal seminorm

`Matrix.traceNormSeminorm` is the trace norm `‖M‖₁ = tr |M|` (`Matrix.traceNorm`) of a square
complex matrix bundled as a `Seminorm ℂ (Matrix n n ℂ)`. With the `L²` operator norm it is

* continuous (`Matrix.continuous_traceNorm`, from `‖M‖₁ ≤ (card n) ‖M‖`,
  `Matrix.traceNorm_le_card_mul_norm`), `Matrix.continuous_traceNormSeminorm`;
* a two-sided ideal seminorm, `‖A B‖₁ ≤ ‖A‖ ‖B‖₁` and `‖A B‖₁ ≤ ‖A‖₁ ‖B‖`
  (`Matrix.traceNorm_mul_le_norm_mul`, `Matrix.traceNorm_mul_le_mul_norm`);
* dual to the operator norm under the trace, `|re tr M| ≤ ‖M‖₁`
  (`Matrix.abs_re_trace_le_traceNorm`), so `|re tr (H M)| ≤ ‖H‖₁ ‖M‖`; conversely, on Hermitian
  matrices the operator norm is the dual norm of the trace norm
  (`Matrix.IsHermitian.norm_le_of_abs_re_trace_mul_le`, rank-one `v v*`, `‖v v*‖ ≤ ‖v‖²`).

The traceless part `M - (re tr M / n) 1` (`Matrix.tracelessPart` on self-adjoint matrices) has
operator norm at most `2 ‖M‖` (`Matrix.norm_sub_re_trace_div_smul_one_le`).

The real trace form `Matrix.reTraceForm`, `(G, z) ↦ re tr (G z)` on Hermitian matrices, is
symmetric and nondegenerate (`Matrix.reTraceForm_nondegenerate`); its Riesz map
`Matrix.reTraceRiesz` (`LinearMap.BilinForm.toDual` inverted) sends a real functional `ℓ` to its
Hermitian density, so `ℓ z = re tr (G z)` for a unique Hermitian `G`
(`Matrix.existsUnique_re_trace_mul_eq`), and `|ℓ z| ≤ C ‖z‖₁` gives `‖G‖ ≤ C` and `2 C` for the
traceless part (`Matrix.norm_le_of_forall_re_trace_mul_eq`, `Matrix.norm_reTraceRiesz_le`;
research note rs33 (N4)–(N5), duality step). The complex trace pairing on a C⋆-algebra has its
own Riesz map `LatticeGauge.traceRiesz` (`BackgroundField/Uniform`, a model file).

The **trace-dual gradient** of a functional `ℓ` on Hermitian fields `I → selfAdjoint (Matrix n n ℂ)`
(a derivative) is the field `Matrix.reTraceGradient ℓ`, `(G ℓ)(x) = reTraceRiesz (z ↦ ℓ (δ_x z))`
(`Matrix.re_trace_reTraceGradient_apply_mul`), continuous linear in `ℓ`. The **trace-dual force**
of a bilinear form `B` (a Hessian) is its composite with `B`, the continuous linear map
`Matrix.reTraceForce B = reTraceGradient ∘L B`, `(F k)(x) = reTraceRiesz (z ↦ B k (δ_x z))`
(`Matrix.re_trace_reTraceForce_apply_mul`), with `‖(F k)(x)‖ ≤ C` when
`|B k (δ_x z)| ≤ C ‖z‖₁` (`Matrix.norm_reTraceForce_apply_le`). The force of the Hessian of `V` is
the derivative of the gradient of `V`: `D (reTraceGradient ∘ DV)(a) = reTraceForce (D²V(a))`.

Searched: Mathlib at the pin (no Frobenius inner product space on matrices, no
`FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ))` instance: `finiteDimensional_submodule` of
`selfAdjoint.submodule` as in the carrier's `Haar/SpecialUnitaryDensity`); the carrier
(`Matrix.hermitianBasis`, orthonormal for the trace form, needs a linear order on `n`).
-/

@[expose] public section

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {n : Type*} [Fintype n]

section DecidableEq

variable [DecidableEq n]

/-- The trace norm `‖M‖₁ = tr |M|` as a seminorm. -/
noncomputable def traceNormSeminorm : Seminorm ℂ (Matrix n n ℂ) :=
  Seminorm.of traceNorm traceNorm_add_le traceNorm_smul

@[simp]
theorem coe_traceNormSeminorm :
    ⇑(traceNormSeminorm : Seminorm ℂ (Matrix n n ℂ)) = traceNorm :=
  rfl

theorem continuous_traceNormSeminorm :
    Continuous (traceNormSeminorm : Seminorm ℂ (Matrix n n ℂ)) :=
  continuous_traceNorm continuous_id

/-- `|re tr M| ≤ ‖M‖₁`. -/
theorem abs_re_trace_le_traceNorm (M : Matrix n n ℂ) : |M.trace.re| ≤ traceNorm M :=
  (Complex.abs_re_le_norm _).trans (norm_trace_le_traceNorm M)

/-- **A rank-one matrix has operator norm at most the product of the norms**:
`‖x w*‖ ≤ ‖x‖ ‖w‖`. -/
theorem norm_vecMulVec_star_le_mul (x w : EuclideanSpace ℂ n) :
    ‖vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp w))‖ ≤ ‖x‖ * ‖w‖ := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hy : toEuclideanCLM (n := n) (𝕜 := ℂ)
      (vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp w))) y = ⟪w, y⟫_ℂ • x := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM, vecMulVec_mulVec, WithLp.ofLp_smul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, op_smul_eq_smul]
  rw [hy, norm_smul]
  calc ‖⟪w, y⟫_ℂ‖ * ‖x‖ ≤ ‖w‖ * ‖y‖ * ‖x‖ := by gcongr; exact norm_inner_le_norm w y
    _ = ‖x‖ * ‖w‖ * ‖y‖ := by ring

/-- **A rank-one projection has operator norm at most `‖v‖²`**: `‖v v*‖ ≤ ‖v‖²`
(`norm_vecMulVec_star_le_mul` at `w = v`). -/
theorem norm_vecMulVec_star_le (x : EuclideanSpace ℂ n) :
    ‖vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp x))‖ ≤ ‖x‖ ^ 2 :=
  (norm_vecMulVec_star_le_mul x x).trans_eq (sq ‖x‖).symm

/-- **On Hermitian matrices the operator norm is dual to the trace norm**: if
`|re tr (H M)| ≤ C ‖H‖₁` for every Hermitian `H` (`0 ≤ C`), then `‖M‖ ≤ C`. The rank-one
`H = v v*` give `|⟨v, M v⟩| ≤ C ‖v‖²`, and the Rayleigh quotient attains `‖M‖`. -/
theorem IsHermitian.norm_le_of_abs_re_trace_mul_le {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ H : Matrix n n ℂ, H.IsHermitian → |(H * M).trace.re| ≤ C * traceNorm H) :
    ‖M‖ ≤ C := by
  set T := toEuclideanCLM (n := n) (𝕜 := ℂ) M
  have hT : T.toLinearMap.IsSymmetric := by
    rw [show T.toLinearMap = toEuclideanLin M from coe_toEuclideanCLM_eq_toEuclideanLin M]
    exact isSymmetric_toEuclideanLin_iff.2 hM
  rw [cstar_norm_def, T.norm_eq_iSup_rayleighQuotient hT]
  refine ciSup_le fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hC0
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hx2, div_le_iff₀ hx2]
  set v : n → ℂ := WithLp.ofLp x
  have hH : (vecMulVec v (star v)).IsHermitian := by
    rw [IsHermitian, conjTranspose_vecMulVec, star_star]
  have htr : (vecMulVec v (star v) * M).trace = ⟪x, T x⟫_ℂ := by
    rw [vecMulVec_mul, trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
      ofLp_toEuclideanCLM, dotProduct_comm v, ← dotProduct_mulVec, dotProduct_comm]
  have hre : T.reApplyInnerSelf x = (vecMulVec v (star v) * M).trace.re := by
    rw [htr, ContinuousLinearMap.reApplyInnerSelf, inner_re_symm]; rfl
  have hN : traceNorm (vecMulVec v (star v)) ≤ ‖x‖ ^ 2 := by
    refine (traceNorm_le_rank_mul_norm _).trans ?_
    have hr : ((vecMulVec v (star v)).rank : ℝ) ≤ 1 := by exact_mod_cast rank_vecMulVec_le _ _
    calc ((vecMulVec v (star v)).rank : ℝ) * ‖vecMulVec v (star v)‖ ≤ 1 * ‖x‖ ^ 2 :=
          mul_le_mul hr (norm_vecMulVec_star_le x) (norm_nonneg _) zero_le_one
      _ = ‖x‖ ^ 2 := one_mul _
  rw [hre]
  exact (hC _ hH).trans (mul_le_mul_of_nonneg_left hN hC0)

/-- **The traceless part costs at most a factor two** (rs33 §10 (N5)):
`‖M - (re tr M / n) 1‖ ≤ 2 ‖M‖`, from `|re tr M| ≤ ‖M‖₁ ≤ n ‖M‖`. For a self-adjoint `X` the left
side is `‖tracelessPart n X‖` (`coe_tracelessPart`). -/
theorem norm_sub_re_trace_div_smul_one_le (M : Matrix n n ℂ) :
    ‖M - (M.trace.re / Fintype.card n) • (1 : Matrix n n ℂ)‖ ≤ 2 * ‖M‖ := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have htr : |M.trace.re / Fintype.card n| ≤ ‖M‖ := by
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
    · rw [h, Nat.cast_zero, div_zero, abs_zero]
      exact norm_nonneg _
    · rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast h), mul_comm]
      exact (abs_re_trace_le_traceNorm M).trans (traceNorm_le_card_mul_norm M)
  have hs : ‖(M.trace.re / Fintype.card n) • (1 : Matrix n n ℂ)‖ ≤ ‖M‖ := by
    rw [← Complex.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul htr h1 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  calc ‖M - (M.trace.re / Fintype.card n) • (1 : Matrix n n ℂ)‖
      ≤ ‖M‖ + ‖(M.trace.re / Fintype.card n) • (1 : Matrix n n ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖M‖ := by linarith

end DecidableEq

/-- **The real trace form on Hermitian matrices**, `(G, z) ↦ re tr (G z)`: the pairing in which a
real functional on the Lie algebra of `U(n)` is represented by a Hermitian density. -/
noncomputable def reTraceForm : LinearMap.BilinForm ℝ (selfAdjoint (Matrix n n ℂ)) :=
  LinearMap.mk₂ ℝ (fun G z ↦ ((G : Matrix n n ℂ) * z).trace.re)
    (fun G G' z ↦ by simp [Matrix.add_mul])
    (fun c G z ↦ by simp [selfAdjoint.val_smul])
    (fun G z z' ↦ by simp [Matrix.mul_add])
    (fun c G z ↦ by simp [selfAdjoint.val_smul])

@[simp]
theorem reTraceForm_apply (G z : selfAdjoint (Matrix n n ℂ)) :
    reTraceForm G z = ((G : Matrix n n ℂ) * z).trace.re :=
  rfl

theorem reTraceForm_comm (G z : selfAdjoint (Matrix n n ℂ)) :
    reTraceForm G z = reTraceForm z G := by
  rw [reTraceForm_apply, reTraceForm_apply, trace_mul_comm]

/-- The real trace form separates Hermitian matrices: `re tr (G z) = 0` for every Hermitian `z`
forces `G = 0` (test against the rank-one projections, `IsHermitian.norm_le_of_abs_re_trace_mul_le`
at `C = 0`). -/
theorem eq_zero_of_forall_reTraceForm_eq_zero {G : selfAdjoint (Matrix n n ℂ)}
    (hG : ∀ z, reTraceForm G z = 0) : G = 0 := by
  classical
  have h := IsHermitian.norm_le_of_abs_re_trace_mul_le
    (isHermitian_iff_isSelfAdjoint.2 G.2) le_rfl fun H hH ↦ by
      have h0 : ((G : Matrix n n ℂ) * H).trace.re = 0 :=
        hG ⟨H, isHermitian_iff_isSelfAdjoint.1 hH⟩
      rw [trace_mul_comm, h0, abs_zero, zero_mul]
  exact Subtype.ext (norm_le_zero_iff.1 h)

theorem reTraceForm_nondegenerate : (reTraceForm (n := n)).Nondegenerate :=
  ⟨fun _ hG ↦ eq_zero_of_forall_reTraceForm_eq_zero hG, fun z hz ↦
    eq_zero_of_forall_reTraceForm_eq_zero fun G ↦ (reTraceForm_comm z G).trans (hz G)⟩

/-- **The Riesz map of the real trace form**: a real functional `ℓ` on Hermitian matrices goes to
its unique Hermitian density, `re tr (reTraceRiesz ℓ z) = ℓ z` (`re_trace_reTraceRiesz_mul`); the
inverse of `LinearMap.BilinForm.toDual` at the nondegenerate `reTraceForm`. -/
noncomputable def reTraceRiesz :
    Module.Dual ℝ (selfAdjoint (Matrix n n ℂ)) ≃ₗ[ℝ] selfAdjoint (Matrix n n ℂ) :=
  haveI : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
    FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ (Matrix n n ℂ))
  (reTraceForm.toDual reTraceForm_nondegenerate).symm

@[simp]
theorem reTraceForm_reTraceRiesz (ℓ : Module.Dual ℝ (selfAdjoint (Matrix n n ℂ)))
    (z : selfAdjoint (Matrix n n ℂ)) : reTraceForm (reTraceRiesz ℓ) z = ℓ z :=
  haveI : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
    FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ (Matrix n n ℂ))
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := reTraceForm_nondegenerate) ℓ z

theorem re_trace_reTraceRiesz_mul (ℓ : Module.Dual ℝ (selfAdjoint (Matrix n n ℂ)))
    (z : selfAdjoint (Matrix n n ℂ)) :
    (((reTraceRiesz ℓ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) * z).trace.re = ℓ z :=
  reTraceForm_reTraceRiesz ℓ z

/-- A Hermitian `G` with `re tr (G z) = ℓ z` for every Hermitian `z` is `reTraceRiesz ℓ`. -/
theorem reTraceRiesz_eq_of_forall {ℓ : Module.Dual ℝ (selfAdjoint (Matrix n n ℂ))}
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z, ((G : Matrix n n ℂ) * z).trace.re = ℓ z) :
    reTraceRiesz ℓ = G := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_reTraceForm_eq_zero fun z ↦ ?_
  rw [map_sub, LinearMap.sub_apply, reTraceForm_reTraceRiesz, reTraceForm_apply, hG, sub_self]

/-- **The trace-pairing representative of a real functional on Hermitian matrices**: every
`ℓ : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ` is `z ↦ re tr (G z)` for a unique Hermitian `G`,
namely `G = reTraceRiesz ℓ`: the gradient of a function on the Lie algebra of `U(n)` in the
trace pairing. -/
theorem existsUnique_re_trace_mul_eq (ℓ : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ) :
    ∃! G : selfAdjoint (Matrix n n ℂ), ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re = ℓ z :=
  ⟨reTraceRiesz ℓ, re_trace_reTraceRiesz_mul ℓ, fun _ hG ↦ (reTraceRiesz_eq_of_forall hG).symm⟩

variable [DecidableEq n]

/-- **The operator norm of a trace-pairing representative is the trace-norm dual bound**
(research note rs33 (N4)–(N5), duality step): if `re tr (G z) = ℓ z` for all Hermitian `z` and
`|ℓ z| ≤ C ‖z‖₁` (any function `ℓ`; it is then linear), then `‖G‖ ≤ C` and the traceless part
has `‖G - (re tr G / n) 1‖ ≤ 2 C`. -/
theorem norm_le_of_forall_re_trace_mul_eq {ℓ : selfAdjoint (Matrix n n ℂ) → ℝ}
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re = ℓ z) {C : ℝ} (hC : 0 ≤ C)
    (hℓ : ∀ z : selfAdjoint (Matrix n n ℂ), |ℓ z| ≤ C * traceNorm (z : Matrix n n ℂ)) :
    ‖(G : Matrix n n ℂ)‖ ≤ C ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤ 2 * C := by
  have h := IsHermitian.norm_le_of_abs_re_trace_mul_le (isHermitian_iff_isSelfAdjoint.2 G.2) hC
    fun H hH ↦ by
      rw [trace_mul_comm, hG ⟨H, isHermitian_iff_isSelfAdjoint.1 hH⟩]
      exact hℓ _
  exact ⟨h, (norm_sub_re_trace_div_smul_one_le _).trans (by linarith)⟩

/-- **The Riesz density is bounded by the trace-norm dual bound**: `|ℓ z| ≤ C ‖z‖₁` for every
Hermitian `z` gives `‖reTraceRiesz ℓ‖ ≤ C` in operator norm. -/
theorem norm_reTraceRiesz_le {ℓ : Module.Dual ℝ (selfAdjoint (Matrix n n ℂ))} {C : ℝ}
    (hC : 0 ≤ C) (hℓ : ∀ z : selfAdjoint (Matrix n n ℂ), |ℓ z| ≤ C * traceNorm (z : Matrix n n ℂ)) :
    ‖((reTraceRiesz ℓ : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ C :=
  (norm_le_of_forall_re_trace_mul_eq (re_trace_reTraceRiesz_mul ℓ) hC hℓ).1

/-! ### The trace-dual force of a bilinear form on Hermitian fields -/

section Force

variable {E I : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [DecidableEq I]

/-- **The trace-dual gradient of a functional on Hermitian fields**: for
`ℓ : (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ` (a derivative; `I` the tested links),
`(reTraceGradient ℓ)(x)` is the Hermitian density of `z ↦ ℓ (δ_x z)` in the real trace pairing
(`reTraceRiesz`), `re tr ((reTraceGradient ℓ)(x) z) = ℓ (δ_x z)`
(`Matrix.re_trace_reTraceGradient_apply_mul`); continuous linear in `ℓ`, since the Hermitian
matrices are finite-dimensional. -/
noncomputable def reTraceGradient :
    ((I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ) →L[ℝ] (I → selfAdjoint (Matrix n n ℂ)) :=
  haveI : FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
    FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ (Matrix n n ℂ))
  ContinuousLinearMap.pi fun x ↦
    LinearMap.toContinuousLinearMap (reTraceRiesz.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ) ∘L
      ContinuousLinearMap.precomp ℝ
        (ContinuousLinearMap.single ℝ (fun _ : I ↦ selfAdjoint (Matrix n n ℂ)) x)

theorem reTraceGradient_apply (ℓ : (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ) (x : I) :
    reTraceGradient ℓ x = reTraceRiesz
      (ℓ.comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ selfAdjoint (Matrix n n ℂ)) x) :
        selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ) :=
  rfl

theorem re_trace_reTraceGradient_apply_mul (ℓ : (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ)
    (x : I) (z : selfAdjoint (Matrix n n ℂ)) :
    (((reTraceGradient ℓ x : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) * z).trace.re =
      ℓ (Pi.single x z) :=
  re_trace_reTraceRiesz_mul _ z

/-- **The trace-dual force of a bilinear form on Hermitian fields**: for
`B : E →L[ℝ] (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ` (a Hessian; `E` the directions, `I` the
tested links), `reTraceForce B = reTraceGradient ∘L B`: `(reTraceForce B k)(x)` is the Hermitian
density of `z ↦ B k (δ_x z)` in the real trace pairing (`reTraceRiesz`),
`re tr ((reTraceForce B k)(x) z) = B k (δ_x z)` (`Matrix.re_trace_reTraceForce_apply_mul`): the
force operator of the Hessian. -/
noncomputable def reTraceForce (B : E →L[ℝ] (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ) :
    E →L[ℝ] (I → selfAdjoint (Matrix n n ℂ)) :=
  reTraceGradient ∘L B

theorem reTraceForce_apply (B : E →L[ℝ] (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ) (k : E)
    (x : I) : reTraceForce B k x = reTraceRiesz
      ((B k).comp (ContinuousLinearMap.single ℝ (fun _ : I ↦ selfAdjoint (Matrix n n ℂ)) x) :
        selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ) :=
  rfl

theorem re_trace_reTraceForce_apply_mul (B : E →L[ℝ] (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ)
    (k : E) (x : I) (z : selfAdjoint (Matrix n n ℂ)) :
    (((reTraceForce B k x : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) * z).trace.re =
      B k (Pi.single x z) :=
  re_trace_reTraceRiesz_mul _ z

/-- **The force is bounded by the trace-norm dual bound of the form**: if
`|B k (δ_x z)| ≤ C ‖z‖₁` for every Hermitian `z`, then `‖(reTraceForce B k)(x)‖ ≤ C` in operator
norm. -/
theorem norm_reTraceForce_apply_le {B : E →L[ℝ] (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ}
    {k : E} {x : I} {C : ℝ} (hC : 0 ≤ C) (hB : ∀ z : selfAdjoint (Matrix n n ℂ),
      |B k (Pi.single x z)| ≤ C * traceNorm (z : Matrix n n ℂ)) :
    ‖((reTraceForce B k x : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ C :=
  norm_reTraceRiesz_le hC hB

end Force

end Matrix
