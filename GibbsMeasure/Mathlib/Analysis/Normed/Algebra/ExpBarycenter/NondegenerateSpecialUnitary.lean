/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.NondegenerateUnitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Uniform

/-!
# Families of `SU(n)` of diameter `< 1 / (100 n)` are nondegenerate within `1 / 8`

T. Bałaban, CMP 109 (1987), §0 and (0.10): the mean is an analytic operation. The carrier's
nondegeneracy near the diagonal
(`Matrix.eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt`) comes from the inverse
function theorem, with no window. Here the window and the radius are explicit, for every `n` and
every finite family:

* `NormedSpace.star_eq_neg_of_exp_mem_unitary`: in a C⋆-algebra a logarithm of norm `≤ 1 / 4` of
  a unitary is skew-adjoint (`exp` is bi-Lipschitz on that ball,
  `NormedSpace.norm_sub_le_two_mul_norm_exp_sub_exp`);
* `Matrix.isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt`: a nonempty family of `SU(n)` any two
  of which are within `1 / (100 n)` has a nondegenerate barycenter in `sl(n, ℂ)` within `1 / 8`
  (`NormedSpace.IsNondegenerateLieExpBarycenter`). The barycenter is the unitary one of
  `NormedSpace.exists_unitary_isExpBarycenter_one_eighth`, unique within `1 / 8` among all
  matrices; its logarithms have norm `≤ 8 / (100 n)`
  (`NormedSpace.IsExpBarycenter.norm_coe_sub_le`), so their traces have norm `< π` (traceless,
  `Matrix.mem_sl_of_det_eq_one_of_norm_trace_lt`); they are skew-Hermitian of norm `< π / 2`, so
  the derivative of the barycenter map is invertible
  (`Matrix.isInvertible_fderiv_expBarycenterMap_of_star_eq_neg`);
* `Matrix.mem_lieExpMeanDomain_sl_and_isExpBarycenter_of_norm_sub_lt`: such a family lies in the
  domain of the mean in `sl(n, ℂ)`, and its mean is an exponential barycenter of it within `1 / 8`.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace NormedSpace

/-- **A small logarithm of a unitary is skew-adjoint**: in a C⋆-algebra, if `exp X` is unitary
and `‖X‖ ≤ 1 / 4`, then `X⋆ = -X` (`exp X⋆ = (exp X)⋆ = exp (-X)` and `exp` is injective on the
ball of radius `1 / 4`). -/
theorem star_eq_neg_of_exp_mem_unitary {A : Type*} [CStarAlgebra A] {X : A} (hX : ‖X‖ ≤ 1 / 4)
    (hu : exp X ∈ unitary A) : star X = -X := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hl : exp (-X) * exp X = 1 := by
    rw [← exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, exp_zero]
  have h1 : exp (star X) = exp (-X) :=
    calc exp (star X) = star (exp X) := (star_exp X).symm
      _ = exp (-X) * exp X * star (exp X) := by rw [hl, one_mul]
      _ = exp (-X) := by rw [mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  have h := norm_sub_le_two_mul_norm_exp_sub_exp (a := -X) (b := star X) (by rwa [norm_neg])
    (by rwa [norm_star])
  rw [h1, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

end NormedSpace

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **(M1) at an explicit window, every `n`**: a nonempty family `F` of `SU(n)` any two of whose
members are within `1 / (100 n)` has a nondegenerate barycenter in `sl(n, ℂ)` within `1 / 8`,
unitary: `F j = exp (X j) V` with `X j` traceless, `‖X j‖ < 1 / 8`, `∑ j, X j = 0`, the only
such pair within `1 / 8`, and the derivative of the barycenter map at `(X, V)` invertible. -/
theorem isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt [Nonempty ι] {F : ι → Matrix n n ℂ}
    (hF : ∀ j, F j ∈ specialUnitaryGroup n ℂ)
    (hd : ∀ j k, ‖F j - F k‖ < 1 / (100 * Fintype.card n)) :
    ∃ (X : ι → Matrix n n ℂ) (V : unitary (Matrix n n ℂ)), IsNondegenerateLieExpBarycenter ℂ
      (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (1 / 8) F X V := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rcases isEmpty_or_nonempty n with hn | hn
  · have h := hd j₀ j₀
    simp at h
  have hn1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  set D : ℝ := 1 / (100 * Fintype.card n) with hD_def
  have hD0 : 0 < D := by positivity
  have hD : D ≤ 1 / 100 := by
    rw [hD_def]
    gcongr
    linarith
  have hu (j : ι) : F j ∈ unitary (Matrix n n ℂ) := (mem_specialUnitaryGroup_iff.1 (hF j)).1
  let U : ι → unitary (Matrix n n ℂ) := fun j ↦ ⟨F j, hu j⟩
  obtain ⟨V, hV, hVu⟩ := exists_unitary_isExpBarycenter_one_eighth U
    fun j k ↦ (hd j k).trans_le hD
  have hFV (j : ι) : ‖F j - V‖ ≤ 4 * D :=
    IsExpBarycenter.norm_coe_sub_le (by norm_num) hV (fun j k ↦ (hd j k).le) j
  obtain ⟨X, hX, hUX, hs⟩ := hV
  have hUX' (j : ι) : F j = exp (X j) * (V : Matrix n n ℂ) := hUX j
  have hexpX (j : ι) : exp (X j) = F j * star (V : Matrix n n ℂ) := by
    rw [hUX' j, mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one]
  have hX4 (j : ι) : ‖X j‖ ≤ 1 / 4 := (hX j).le.trans (by norm_num)
  -- the logarithms have norm `≤ 8 D`
  have hXn (j : ι) : ‖X j‖ ≤ 8 * D := by
    have h := norm_sub_le_two_mul_norm_exp_sub_exp (a := 0) (b := X j) (by simp) (hX4 j)
    have e : F j * star (V : Matrix n n ℂ) - 1 = (F j - V) * star (V : Matrix n n ℂ) := by
      rw [sub_mul, Unitary.mul_star_self_of_mem V.2]
    have h2 := CStarRing.norm_mul_coe_unitary (F j - V) (star V)
    rw [Unitary.coe_star] at h2
    rw [sub_zero, NormedSpace.exp_zero, hexpX j, e, h2] at h
    linarith [hFV j]
  -- they are skew-Hermitian
  have hskew (j : ι) : star (X j) = -X j := by
    refine star_eq_neg_of_exp_mem_unitary (hX4 j) ?_
    rw [hexpX j]
    exact mul_mem (hu j) (Unitary.star_mem V.2)
  -- and traceless
  have htr (j : ι) : ‖(X j).trace‖ < Real.pi := by
    have h1 : ‖(X j).trace‖ ≤ Fintype.card n * ‖X j‖ := by
      rw [Matrix.trace]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖Matrix.diag (X j) i‖ ≤ ∑ _i : n, ‖X j‖ :=
            Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_l2_opNorm (X j) i i
        _ = Fintype.card n * ‖X j‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card n : ℝ) ≠ 0 := by positivity
    have h2 : (Fintype.card n : ℝ) * (8 * D) = 8 / 100 := by
      rw [hD_def]
      field_simp
    have h3 := mul_le_mul_of_nonneg_left (hXn j) (by positivity : (0 : ℝ) ≤ Fintype.card n)
    linarith [Real.two_le_pi]
  have hdet (j : ι) : (F j).det = 1 := (mem_specialUnitaryGroup_iff.1 (hF j)).2
  refine ⟨X, V, ⟨fun j ↦ mem_sl_of_det_eq_one_of_norm_trace_lt hdet hUX' hs htr j, hX, hUX', hs⟩,
    fun X' V' _ hX' hUX'' hs' ↦ ?_, ?_⟩
  · have hV' : V' = V := hVu V' ⟨X', hX', hUX'', hs'⟩
    refine ⟨funext fun j ↦ ?_, hV'⟩
    have he : exp (X' j) = exp (X j) := by
      have h := (hUX'' j).symm.trans (hUX' j)
      rw [hV'] at h
      have h' := congrArg (· * star (V : Matrix n n ℂ)) h
      simpa only [mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one] using h'
    have h := norm_sub_le_two_mul_norm_exp_sub_exp (a := X j) (b := X' j) (hX4 j)
      ((hX' j).le.trans (by norm_num))
    rw [he, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · exact isInvertible_fderiv_expBarycenterMap_of_star_eq_neg hskew
      (fun j ↦ (hX j).trans (by linarith [Real.two_le_pi])) Unitary.isUnit_coe

/-- **The mean of a family of `SU(n)` of diameter `< 1 / (100 n)` is its barycenter within
`1 / 8`**: the family lies in the domain of the mean in `sl(n, ℂ)` (`lieExpMeanDomain`), and its
mean `lieExpMean` is an exponential barycenter of it within `1 / 8` (the nondegenerate barycenter
of `isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt` is the mean). -/
theorem mem_lieExpMeanDomain_sl_and_isExpBarycenter_of_norm_sub_lt [Nonempty ι]
    {F : ι → Matrix n n ℂ} (hF : ∀ j, F j ∈ specialUnitaryGroup n ℂ)
    (hd : ∀ j k, ‖F j - F k‖ < 1 / (100 * Fintype.card n)) :
    F ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
      IsExpBarycenter (1 / 8) F (lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule F) := by
  obtain ⟨X, V, h⟩ := isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt hF hd
  obtain ⟨hD, hm⟩ := h.mem_lieExpMeanDomain_and_lieExpMean_eq
  rw [hm]
  exact ⟨hD, h.isLieExpBarycenter.isExpBarycenter⟩

end Matrix
