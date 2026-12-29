/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseDerivative
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalResponse
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.Seminorm.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The strong response norm on its source field space

YM3/YM3_main.tex @5d883a6, L26205–26222 and L26654–26655: the strong response
norm is a finite-dimensional norm, including the zero-dimensional cases. We prove norm
comparison, continuity and positive definiteness for the existing `responseNorm`; its
seminorms need no assumed continuity. The positivity premise is discharged at the actual
localized maps, whose spacings are `levelSpacing L i`.

The constants comparing this norm with the ambient function norm may depend on the field
space. They justify its topology only; they are not the uniform propagator constants or
the nonlinear estimates of I-87-35, owed in YM3-STEP-PROGRAMME [DECOUPLED-EXISTENCE].
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

namespace ResponseMaps

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] (M : ResponseMaps n β ρ τ)

/-- The top amplitude has the scalar homogeneity of a seminorm. -/
theorem topNorm_smul (c : ℂ) (y : τ) (A : β → tracelessSubmodule n) :
    M.topNorm y (c • A) = ‖c‖ * M.topNorm y A := by
  have he : (⨆ x : {x // M.bondTop x = y}, ‖(c • A) x‖) =
      ‖c‖ * ⨆ x : {x // M.bondTop x = y}, ‖A x‖ := by
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
    simp only [Pi.smul_apply, norm_smul]
  rw [topNorm, topNorm, he]
  ring

/-- Homogeneity of the existing strong response norm. -/
theorem responseNorm_smul (c : ℂ) (A : β → tracelessSubmodule n) :
    M.responseNorm (c • A) = ‖c‖ * M.responseNorm A := by
  rw [responseNorm, responseNorm, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1
  funext y
  rw [M.topNorm_smul, map_smul_eq_mul]
  exact (mul_max_of_nonneg _ _ (norm_nonneg c)).symm

/-- Finite-dimensionality bounds all the source seminorms simultaneously. -/
theorem exists_responseNorm_le_mul_norm [Fintype β] [Finite τ]
    (hξ : ∀ y, 0 ≤ M.topSpacing y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A, M.responseNorm A ≤ C * ‖A‖ := by
  classical
  choose C hC0 hC using fun y ↦ (M.seminorm y).exists_le_mul_norm_of_finiteDimensional
  let B := max (⨆ y, M.topSpacing y) (⨆ y, C y)
  have hB : 0 ≤ B := (Real.iSup_nonneg hξ).trans (le_max_left _ _)
  refine ⟨B, hB, fun A ↦ Real.iSup_le (fun y ↦ max_le ?_ ?_) (mul_nonneg hB (norm_nonneg A))⟩
  · exact (M.topNorm_le_mul_norm (hξ y) A).trans (mul_le_mul_of_nonneg_right
      ((le_ciSup (Set.finite_range _).bddAbove y).trans (le_max_left _ _)) (norm_nonneg A))
  · exact (hC y A).trans (mul_le_mul_of_nonneg_right
      ((le_ciSup (Set.finite_range _).bddAbove y).trans (le_max_right _ _)) (norm_nonneg A))

/-- The strong response norm is continuous without assuming continuity of its finite seminorms. -/
theorem continuous_responseNorm [Finite β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y) :
    Continuous M.responseNorm := by
  have := Fintype.ofFinite β
  obtain ⟨C, -, hC⟩ := M.exists_responseNorm_le_mul_norm hξ
  refine (LipschitzWith.of_le_add_mul' C fun A B ↦ ?_).continuous
  have h := M.responseNorm_add_le hξ B (A - B)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add_right (by rw [dist_eq_norm]; exact hC (A - B)) _)

/-- Positive spacings on the bonds control the ambient norm by the existing sup norm.
The `max 1` also handles the empty bond space. -/
theorem norm_le_mul_supNorm [Fintype β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (hpos : ∀ b, 0 < M.topSpacing (M.bondTop b)) (A : β → tracelessSubmodule n) :
    ‖A‖ ≤ max 1 (⨆ b, (M.topSpacing (M.bondTop b))⁻¹) * M.supNorm A := by
  have hS := M.supNorm_nonneg hξ A
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hS)).2 fun b ↦ ?_
  calc ‖A b‖ = (M.topSpacing (M.bondTop b))⁻¹ *
        (M.topSpacing (M.bondTop b) * ‖A b‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hpos b).ne', one_mul]
    _ ≤ (M.topSpacing (M.bondTop b))⁻¹ * M.supNorm A :=
      mul_le_mul_of_nonneg_left (M.mul_norm_le_supNorm hξ A b) (inv_nonneg.mpr (hpos b).le)
    _ ≤ max 1 (⨆ b, (M.topSpacing (M.bondTop b))⁻¹) * M.supNorm A :=
      mul_le_mul_of_nonneg_right ((le_ciSup (f := fun b ↦ (M.topSpacing (M.bondTop b))⁻¹)
        (Set.finite_range _).bddAbove b).trans (le_max_right _ _)) hS

/-- Positive spacings on the bonds make the strong response norm positive definite. -/
theorem responseNorm_eq_zero_iff [Finite β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (hpos : ∀ b, 0 < M.topSpacing (M.bondTop b)) {A : β → tracelessSubmodule n} :
    M.responseNorm A = 0 ↔ A = 0 := by
  have := Fintype.ofFinite β
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ M.responseNorm_zero⟩
  have hS : M.supNorm A = 0 := le_antisymm
    ((M.supNorm_le_responseNorm A).trans_eq h) (M.supNorm_nonneg hξ A)
  have hA := M.norm_le_mul_supNorm hξ hpos A
  rw [hS, mul_zero] at hA
  exact norm_le_zero_iff.1 hA

/-- Strong response balls are compact on the existing finite-dimensional field space. -/
theorem isCompact_responseNorm_le [Finite β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (hpos : ∀ b, 0 < M.topSpacing (M.bondTop b)) (r : ℝ) :
    IsCompact {A | M.responseNorm A ≤ r} := by
  have := Fintype.ofFinite β
  let C := max 1 (⨆ b, (M.topSpacing (M.bondTop b))⁻¹)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_le (M.continuous_responseNorm hξ) continuous_const, ?_⟩
  refine isBounded_iff_forall_norm_le.2 ⟨C * r, fun A hA ↦ ?_⟩
  exact (M.norm_le_mul_supNorm hξ hpos A).trans
    (mul_le_mul_of_nonneg_left ((M.supNorm_le_responseNorm A).trans hA) hC)

/-- Strong response balls are complete in the existing uniform structure; the norm comparisons
identify this with their strong response topology when the bond spacings are positive. -/
theorem isComplete_responseNorm_le [Finite β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (r : ℝ) : IsComplete {A | M.responseNorm A ≤ r} := by
  have := Fintype.ofFinite β
  exact (isClosed_le (M.continuous_responseNorm hξ) continuous_const).isComplete

end ResponseMaps

section Local

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N] (𝔐 : ℕ)
  (Ω : ℕ → Finset (BareSite ι L N K)) (t w : ℕ)
  [NeZero (cubeCount (towerSize L N K) w L K)]
  (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K)))
  (P : Pair ι n (BareSite ι L N K))

/-- The actual response spacings are positive at every top, independently of localization. -/
theorem localResponseMaps_topSpacing_pos (y : TopIndex ι L N K Ω) :
    0 < (localResponseMaps 𝔐 Ω t w Yp P).topSpacing y :=
  levelSpacing_pos (NeZero.pos L) y.1

/-- Both actual response pairings have strictly positive weights (YM3 L32921–32922).
In particular, the nondegeneracy premises of the transpose estimates hold at these maps. -/
theorem localResponseMaps_pairingWeights_pos :
    (∀ b, 0 < (localResponseMaps 𝔐 Ω t w Yp P).bondWeight b) ∧
      (∀ c, 0 < (localResponseMaps 𝔐 Ω t w Yp P).rowWeight c) :=
  ⟨fun _ ↦ pow_pos (levelSpacing_pos (NeZero.pos L) K) _,
    fun c ↦ inv_pos.mpr (levelSpacing_pos (NeZero.pos L) c.1)⟩

/-- The actual localized row coefficient is between zero and one (YM3 L32907–32909). -/
theorem localResponseMaps_rowCoefficient_mem_Icc (c : RowIndex (reducedRows L N K Ω)) :
    (localResponseMaps 𝔐 Ω t w Yp P).rowCoefficient c ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  change (if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then (1 : ℝ) else 0) ∈ Set.Icc 0 1
  split_ifs <;> simp only [Set.mem_Icc, zero_le_one, le_refl, and_self]

/-- The strong norm used by the localized source problem is positive definite. -/
theorem localResponseMaps_responseNorm_eq_zero_iff
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    (localResponseMaps 𝔐 Ω t w Yp P).responseNorm A = 0 ↔ A = 0 :=
  ResponseMaps.responseNorm_eq_zero_iff _
    (fun y ↦ (localResponseMaps_topSpacing_pos 𝔐 Ω t w Yp P y).le)
    (fun b ↦ localResponseMaps_topSpacing_pos 𝔐 Ω t w Yp P
      ((localResponseMaps 𝔐 Ω t w Yp P).bondTop b))

/-- The actual strong response balls, at every source radius, are compact. -/
theorem isCompact_localResponseMaps_responseNorm_le (r : ℝ) :
    IsCompact {A | (localResponseMaps 𝔐 Ω t w Yp P).responseNorm A ≤ r} :=
  ResponseMaps.isCompact_responseNorm_le _
    (fun y ↦ (localResponseMaps_topSpacing_pos 𝔐 Ω t w Yp P y).le)
    (fun b ↦ localResponseMaps_topSpacing_pos 𝔐 Ω t w Yp P
      ((localResponseMaps 𝔐 Ω t w Yp P).bondTop b)) r

end Local

end LatticeGauge.LargeField
