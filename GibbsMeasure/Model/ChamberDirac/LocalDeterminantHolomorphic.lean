/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminant
public import GibbsMeasure.Mathlib.Analysis.Complex.ParametricIntegral
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Holomorphic

/-!
# Holomorphy of the local determinant terms

FBM1 Proposition 6.1 (`prop:local-determinant-expansion`), analyticity: the local determinant
term `Ẽ = -i a b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬 G_y 𝒬♯ 𝓑_y] dy` of a family `G_y(t)`, with block maps
`𝒬(t)`, `𝒬♯(t)`, is holomorphic in a complex parameter `t ∈ U` when the entries of `G_y(t)`,
`𝒬(t)`, `𝒬♯(t)` are, the entry sums `∑ᵢⱼ |G_y(t)(i, j)| ≤ T` and the compressed penalty pieces
`|𝒬♯(t) Q_x 𝒬(t)| ≤ q` are bounded uniformly in `t`, and `G(t)` is measurable in `y`
(`differentiableOn_localDeterminant`). FBM1: "the majorants are independent of `A` and integrable
in `y`. Each integrand is analytic in `A`; [...] The result is analytic." The integrand is a
polynomial in the entries (`Matrix.differentiableOn_mul_apply`), its majorant is
`4 q T (b² + y²)⁻¹` (`norm_trace_localDeterminant_integrand_le`), and a dominated integral of
holomorphic functions is holomorphic (`differentiableOn_integral_of_dominated`).

At the first level, `Ẽ₀ = ∫₁^∞ (dy / y) Tr [F₀ G_y] - i ∫₀¹ Tr [γ₅ G_y] dy` is holomorphic when
the entries of `F₀(t)` and `G_y(t)` are and `∑ᵢⱼ |G_y(t)(i, j)| ≤ T (1 + y)⁻¹` uniformly on `U`
(`differentiableOn_localDeterminantZero`): the entries of `F₀` are continuous, hence bounded near
every point, and the integrands are dominated there by `R T y⁻¹ (1 + y)⁻¹` and `g T (1 + y)⁻¹`.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex MeasureTheory Set Filter
open scoped Topology

namespace AffineSignedPerm

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {S P : Matrix ι ι ℂ}
  {U : Set ℂ}

/-- **FBM1 Proposition 6.1, analyticity** (`k ≥ 1`): if the entries of `G_y(t)`, `𝒬(t)` and
`𝒬♯(t)` are holomorphic on the open set `U` (for `y > 0`), `G(t)` is measurable in `y`, and
`∑ᵢⱼ |G_y(t)(i, j)| ≤ T`, `|(𝒬♯(t) Q_x 𝒬(t))(i, j)| ≤ q` uniformly on `U`, then the local
determinant term `Ẽ(t) = -i a b² ∫₀^∞ Tr [S 𝓑_y 𝒬(t) G_y(t) 𝒬♯(t) 𝓑_y] dy` is holomorphic on
`U`. -/
theorem differentiableOn_localDeterminant (hU : IsOpen U) (hSS : S * S = 1) (hPP : P * P = P)
    (hSP : S * P = P * S) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (ab2 : ℝ) {Q : ℂ → Matrix ι V ℂ}
    {Q' : ℂ → Matrix V ι ℂ}
    {G : ℂ → ℝ → Matrix V V ℂ} (hQ : ∀ i j, DifferentiableOn ℂ (fun t ↦ Q t i j) U)
    (hQ' : ∀ i j, DifferentiableOn ℂ (fun t ↦ Q' t i j) U)
    (hG : ∀ y, 0 < y → ∀ i j, DifferentiableOn ℂ (fun t ↦ G t y i j) U)
    (hGm : ∀ t ∈ U, Measurable (G t)) {q T : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ t ∈ U, ∀ x i j, ‖(Q' t * penaltyPiece S 1 P x * Q t) i j‖ ≤ q)
    (hT : ∀ t ∈ U, ∀ y, 0 < y → ∑ i, ∑ j, ‖G t y i j‖ ≤ T) :
    DifferentiableOn ℂ (fun t ↦ localDeterminant S P b c ab2 (Q t) (Q' t) (G t)) U := by
  simp only [localDeterminant]
  refine DifferentiableOn.const_mul ?_ _
  refine differentiableOn_integral_of_dominated (bound := fun y ↦ T * (4 * q * (b ^ 2 + y ^ 2)⁻¹))
    hU (fun t ht ↦ (measurable_localDeterminant_integrand hb hc (Q t) (Q' t)
      (hGm t ht)).aestronglyMeasurable) ?_ ?_
    (((integrableOn_Ioi_inv_sq_add_sq hb).const_mul (4 * q)).const_mul T)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    have hcst : ∀ (A : Matrix ι ι ℂ) i j, DifferentiableOn ℂ (fun _ : ℂ ↦ A i j) U :=
      fun A i j ↦ differentiableOn_const _
    simp only [trace, Matrix.diag]
    refine DifferentiableOn.fun_sum fun i _ ↦ ?_
    refine differentiableOn_mul_apply (hcst S) (fun i j ↦ differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply
        (fun i j ↦ differentiableOn_mul_apply (hcst _) hQ i j) (hG y hy) i j) hQ' i j)
      (hcst _) i j) i i
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy t ht ↦ ?_)
    exact (norm_trace_localDeterminant_integrand_le hSS hPP hSP hb hc y (hq t ht)
      (G t y)).trans (mul_le_mul_of_nonneg_right (hT t ht y hy) (by positivity))

omit [DecidableEq ι] in
/-- **FBM1 Proposition 6.1, analyticity at `k = 0`**: if the entries of `F₀(t)` and of `G_y(t)`
(for `y > 0`) are holomorphic on the open set `U`, `G(t)` is measurable in `y` and
`∑ᵢⱼ |G_y(t)(i, j)| ≤ T (1 + y)⁻¹` uniformly on `U`, then the level-zero local determinant term
`Ẽ₀(t) = ∫₁^∞ (dy / y) Tr [F₀(t) G_y(t)] - i ∫₀¹ Tr [S G_y(t)] dy` is holomorphic on `U`. -/
theorem differentiableOn_localDeterminantZero (hU : IsOpen U) (S : Matrix ι ι ℂ)
    {F₀ : ℂ → Matrix ι ι ℂ} {G : ℂ → ℝ → Matrix ι ι ℂ}
    (hF : ∀ i j, DifferentiableOn ℂ (fun t ↦ F₀ t i j) U)
    (hG : ∀ y, 0 < y → ∀ i j, DifferentiableOn ℂ (fun t ↦ G t y i j) U)
    (hGm : ∀ t ∈ U, Measurable (G t)) {T : ℝ}
    (hT : ∀ t ∈ U, ∀ y, 0 < y → ∑ i, ∑ j, ‖G t y i j‖ ≤ T * (1 + y)⁻¹) :
    DifferentiableOn ℂ (fun t ↦ localDeterminantZero (F₀ t) S (G t)) U := by
  intro t₀ ht₀
  -- the entries of `F₀` are bounded near `t₀`
  set R : ℝ := ∑ i, ∑ j, (‖F₀ t₀ i j‖ + 1) with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hle : ∀ i j, ‖F₀ t₀ i j‖ + 1 ≤ R := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ ‖F₀ t₀ i j‖ + 1) (fun _ _ ↦ by positivity)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, (‖F₀ t₀ i j‖ + 1))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i))
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ i j, ‖F₀ t i j‖ < ‖F₀ t₀ i j‖ + 1 :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      (((hF i j).continuousOn.continuousAt (hU.mem_nhds ht₀)).norm).eventually_lt
        continuousAt_const (lt_add_one _)
  obtain ⟨W, hWsub, hWo, hW0⟩ := eventually_nhds_iff.1 hev
  have hU' : IsOpen (U ∩ W) := hU.inter hWo
  have hFR : ∀ t ∈ U ∩ W, ∀ i j, ‖F₀ t i j‖ ≤ R := fun t ht i j ↦
    ((hWsub t ht.2 i j).le).trans (hle i j)
  set g : ℝ := ∑ i, ∑ j, ‖S i j‖ with hgdef
  have hg : 0 ≤ g := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSg : ∀ i j, ‖S i j‖ ≤ g := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ ‖S i j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖S i j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  have htr : ∀ (A : ℂ → Matrix ι ι ℂ), (∀ i j, DifferentiableOn ℂ (fun t ↦ A t i j) (U ∩ W)) →
      ∀ y, 0 < y → DifferentiableOn ℂ (fun t ↦ (A t * G t y).trace) (U ∩ W) := fun A hA y hy ↦ by
    simp only [trace, Matrix.diag]
    exact DifferentiableOn.fun_sum fun i _ ↦ differentiableOn_mul_apply hA
      (fun i j ↦ (hG y hy i j).mono inter_subset_left) i i
  have hbd : DifferentiableOn ℂ (fun t ↦ localDeterminantZero (F₀ t) S (G t)) (U ∩ W) := by
    simp only [localDeterminantZero, intervalIntegral.integral_of_le zero_le_one]
    refine DifferentiableOn.sub ?_ (DifferentiableOn.const_mul ?_ _)
    · refine differentiableOn_integral_of_dominated (bound := fun y ↦ R * T * (y⁻¹ * (1 + y)⁻¹))
        hU' (fun t ht ↦ (measurable_ofReal.inv.mul (measurable_const.matrix_mul
          (hGm t ht.1)).matrix_trace).aestronglyMeasurable) ?_ ?_
        (integrableOn_Ioi_one_inv_mul_inv_one_add.const_mul (R * T))
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
        exact (differentiableOn_const _).mul (htr F₀ (fun i j ↦ (hF i j).mono inter_subset_left)
          y (one_pos.trans hy))
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy t ht ↦ ?_)
        exact (integrableOn_localDeterminantZero_integrand (hFR t ht) (hGm t ht.1) (hT t ht.1)
          hR0).2 y hy
    · have hint : IntegrableOn (fun y : ℝ ↦ g * T * (1 + y)⁻¹) (Ioc 0 1) := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 ?_
        exact (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun y hy ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hy
          change (1 : ℝ) + y ≠ 0
          linarith [hy.1])).intervalIntegrable
      refine differentiableOn_integral_of_dominated (bound := fun y ↦ g * T * (1 + y)⁻¹) hU'
        (fun t ht ↦ ((measurable_const.matrix_mul (hGm t ht.1)).matrix_trace).aestronglyMeasurable)
        ?_ ?_ hint
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy ↦ ?_)
        exact htr (fun _ ↦ S) (fun _ _ ↦ differentiableOn_const _) y hy.1
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy t ht ↦ ?_)
        exact norm_trace_mul_le_of_sum_le hSg hg (hT t ht.1) hy.1
  exact ((hbd t₀ ⟨ht₀, hW0⟩).differentiableAt (hU'.mem_nhds ⟨ht₀, hW0⟩)).differentiableWithinAt

end AffineSignedPerm
