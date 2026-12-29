/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.Units

/-!
# The massive lattice resolvent in the supremum norm

For a finite additive group `X` with unit steps `e : ι → X`, spacing `h > 0` and a Banach space
`E`, the positive nearest-neighbour Laplacian
`Δ_h f(x) = h⁻² ∑_μ (2 f(x) - f(x + e μ) - f(x - e μ))` (`latticeLaplacianCLM`) acts on `X → E`
with the supremum norm. For a mass `s⁻²`, `s > 0`, the resolvent `R_s = (s⁻² + Δ_h)⁻¹` exists
and (research note rs17 (15.3), the elementary lines):

* `isUnit_and_norm_ringInverse_massiveLaplacian_le`: `‖R_s f‖_∞ ≤ s² ‖f‖_∞`;
* `norm_latticeLaplacian_comp_ringInverse_le`: `‖Δ_h R_s f‖_∞ ≤ 2 ‖f‖_∞`, from
  `Δ_h R_s = 1 - s⁻² R_s`.

Both are uniform in `h`, the volume and `E`: `s⁻² + Δ_h = (s⁻² + 2 d h⁻²) - h⁻² S` with `S` the sum
of the `2 d` translations, `‖S‖ ≤ 2 d`, and the Neumann bound
`isUnit_and_norm_ringInverse_smul_one_sub_le` (`‖(c - T)⁻¹‖ ≤ (c - σ)⁻¹` for `‖T‖ ≤ σ < c`).

`Δ_h` is `h⁻²` times the Hodge Laplacian of the cubical complex on `0`-cochains with coefficients
in `E`, `CubicalCochain.hodgeLaplacian e 0` (`latticeLaplacianCLM_apply_eq_hodgeLaplacian`), for
any order of the directions; `latticeLaplacianCLM` is that operator at the spacing `h`.

The derivative and Hölder lines of (15.3), from the heat kernel, are in
`GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventGradient`.
-/

@[expose] public section

open scoped NNReal

namespace LatticeResolvent

variable {X ι E : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Translation by `v`** on `X → E`: `f ↦ f (· + v)`, a linear isometry of the supremum norm. -/
noncomputable def translateCLM (v : X) : (X → E) →L[ℝ] (X → E) :=
  ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ E) (x + v)

omit [Fintype X] in
@[simp]
theorem translateCLM_apply (v : X) (f : X → E) (x : X) : translateCLM v f x = f (x + v) :=
  rfl

theorem norm_translateCLM_le (v : X) : ‖(translateCLM v : (X → E) →L[ℝ] (X → E))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact pi_norm_le_iff_of_nonneg (norm_nonneg f) |>.2 fun x ↦ norm_le_pi_norm f (x + v)

variable (E) in
/-- **The sum of the `2 d` nearest-neighbour translations**, `S f(x) = ∑_μ (f(x + e μ) +
f(x - e μ))`. -/
noncomputable def neighbourSumCLM (e : ι → X) : (X → E) →L[ℝ] (X → E) :=
  ∑ μ, (translateCLM (e μ) + translateCLM (-e μ))

theorem norm_neighbourSumCLM_le (e : ι → X) :
    ‖neighbourSumCLM E e‖ ≤ 2 * Fintype.card ι := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ, ‖(translateCLM (e μ) + translateCLM (-e μ) : (X → E) →L[ℝ] (X → E))‖
      ≤ ∑ _μ : ι, (2 : ℝ) := Finset.sum_le_sum fun μ _ ↦ by
        have h₁ : ‖(translateCLM (e μ) : (X → E) →L[ℝ] (X → E))‖ ≤ 1 := norm_translateCLM_le _
        have h₂ : ‖(translateCLM (-e μ) : (X → E) →L[ℝ] (X → E))‖ ≤ 1 := norm_translateCLM_le _
        exact (norm_add_le _ _).trans (by linarith)
    _ = 2 * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

variable (E) in
/-- **The positive nearest-neighbour Laplacian at spacing `h`**:
`Δ_h f(x) = h⁻² ∑_μ (2 f(x) - f(x + e μ) - f(x - e μ))`. -/
noncomputable def latticeLaplacianCLM (e : ι → X) (h : ℝ) : (X → E) →L[ℝ] (X → E) :=
  (h ^ 2)⁻¹ • ((2 * Fintype.card ι : ℝ) • ContinuousLinearMap.id ℝ (X → E) - neighbourSumCLM E e)

omit [Fintype X] in
theorem latticeLaplacianCLM_apply (e : ι → X) (h : ℝ) (f : X → E) (x : X) :
    latticeLaplacianCLM E e h f x =
      (h ^ 2)⁻¹ • ∑ μ, ((2 : ℝ) • f x - f (x + e μ) - f (x + -e μ)) := by
  simp only [latticeLaplacianCLM, neighbourSumCLM, smul_apply, sub_apply, FunLike.coe_sum,
    Finset.sum_apply,
    add_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, translateCLM_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [mul_comm]
  abel

omit [Fintype X] in
/-- **`Δ_h` is `h⁻²` times the Hodge Laplacian on `0`-cochains**: for coefficients in a normed
space `E` and ordered directions, `Δ_h f(x) = h⁻² (d* d) (f ∘ site)(x)`, with
`CubicalCochain.hodgeLaplacian e 0` (whose circulant kernel is `CubicalCochain.laplacianKernel`).
The order of the directions is immaterial in degree `0`; the operator `latticeLaplacianCLM`
needs none. -/
theorem latticeLaplacianCLM_apply_eq_hodgeLaplacian [LinearOrder ι] (e : ι → X) (h : ℝ)
    (f : X → E) (x : X) :
    latticeLaplacianCLM E e h f x = (h ^ 2)⁻¹ •
      CubicalCochain.hodgeLaplacian e 0 (f ∘ CubicalCell.vertexEquiv.symm)
        (CubicalCell.vertexEquiv x) := by
  rw [latticeLaplacianCLM_apply, CubicalCochain.hodgeLaplacian_apply_nsmul]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp [CubicalCell.vertexEquiv, sub_eq_add_neg, two_smul]

variable [CompleteSpace E]

/-- **The massive resolvent is bounded by `s²` in the supremum norm** (rs17 (15.3), first line):
`s⁻² + Δ_h` is invertible on `X → E` and `‖(s⁻² + Δ_h)⁻¹‖ ≤ s²`, uniformly in `h > 0`, the volume
and `E`. -/
theorem isUnit_and_norm_ringInverse_massiveLaplacian_le (e : ι → X) {h s : ℝ} (hh : h ≠ 0)
    (hs : 0 < s) :
    IsUnit ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) ∧
      ‖Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)‖ ≤
        s ^ 2 := by
  have hh2 : 0 < (h ^ 2)⁻¹ := inv_pos.2 (pow_pos (abs_pos.2 hh) 2 |>.trans_eq (sq_abs h))
  have heq : (s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h =
      ((s ^ 2)⁻¹ + (h ^ 2)⁻¹ * (2 * Fintype.card ι)) • (1 : (X → E) →L[ℝ] (X → E)) -
        (h ^ 2)⁻¹ • neighbourSumCLM E e := by
    rw [latticeLaplacianCLM, smul_sub, smul_smul, add_smul, ContinuousLinearMap.one_def]
    abel
  have hT : ‖(h ^ 2)⁻¹ • neighbourSumCLM E e‖ ≤ (h ^ 2)⁻¹ * (2 * Fintype.card ι) := by
    rw [norm_smul, Real.norm_of_nonneg hh2.le]
    exact mul_le_mul_of_nonneg_left (norm_neighbourSumCLM_le e) hh2.le
  have hc : (h ^ 2)⁻¹ * (2 * Fintype.card ι) < (s ^ 2)⁻¹ + (h ^ 2)⁻¹ * (2 * Fintype.card ι) := by
    have : 0 < (s ^ 2)⁻¹ := by positivity
    linarith
  obtain ⟨hu, hn⟩ := isUnit_and_norm_ringInverse_smul_one_sub_le
    ContinuousLinearMap.norm_id_le hT hc
  rw [heq]
  refine ⟨hu, hn.trans (le_of_eq ?_)⟩
  rw [add_sub_cancel_right, inv_inv]

/-- **The Laplacian of the massive resolvent is bounded by `2`** (rs17 (15.3), last line):
`Δ_h R_s = 1 - s⁻² R_s`, so `‖Δ_h R_s‖ ≤ 2`. -/
theorem norm_latticeLaplacian_comp_ringInverse_le (e : ι → X) {h s : ℝ} (hh : h ≠ 0)
    (hs : 0 < s) :
    ‖latticeLaplacianCLM E e h *
        Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)‖ ≤
      2 := by
  obtain ⟨hu, hn⟩ := isUnit_and_norm_ringInverse_massiveLaplacian_le (E := E) e hh hs
  set M := (s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h
  have key : latticeLaplacianCLM E e h * Ring.inverse M =
      1 - (s ^ 2)⁻¹ • Ring.inverse M := by
    have h1 : M * Ring.inverse M = 1 := Ring.mul_inverse_cancel M hu
    have h2 : latticeLaplacianCLM E e h = M - (s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) := by
      simp [M]
    rw [h2, sub_mul, h1, smul_mul_assoc, one_mul]
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hs2 : (s ^ 2)⁻¹ * ‖Ring.inverse M‖ ≤ (s ^ 2)⁻¹ * s ^ 2 :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  rw [inv_mul_cancel₀ (by positivity)] at hs2
  have hid : ‖(1 : (X → E) →L[ℝ] (X → E))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

end LatticeResolvent
