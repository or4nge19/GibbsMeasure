/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphy of polymer kernels in a parameter

A walk expansion whose pieces depend holomorphically on a complex parameter `t ∈ U`, with
majorant bounds `‖∑ᵢ |D Pᵢ|‖_{w'} ≤ C` and `‖∑ᵢ |Tᵢ|‖_w ≤ q < 1` uniform on `U`, has polymer
kernels holomorphic on `U`. The walks of length `k` contribute at most `C qᵏ / w'(a, b)` to the
entry `(a, b)` uniformly in `t` (`Matrix.weightedRowNorm_sum_map_norm_mul_walkProd_le_mul_pow`,
`Matrix.nnnorm_le_weightedRowNorm_div`), so the series of the length shells converges uniformly
on `U` and its sum is holomorphic (`Complex.differentiableOn_tsum_of_summable_norm`).

## Main results

* `Matrix.differentiableOn_mul_apply`, `Matrix.differentiableOn_det`,
  `Matrix.differentiableOn_ringInverse_apply`: products, determinants and inverses of entrywise
  holomorphic matrices are holomorphic (the inverse where it exists).
* `Parametrix.differentiableOn_walkProd_apply`: so are the walk products `P ω₀ T ω₁ ⋯ T ωₙ`.
* `Parametrix.differentiable_weakenedSum_apply`: a weakened sum `∑_Z s^Z S(Z)` of fixed pieces
  is entire in the weakening parameters `s` (a polynomial).
* `Matrix.differentiableOn_polymerKernel_apply`: the entries of a polymer kernel
  `S(Z) = ∑_{supp ω = Z} D P ω₀ T ω₁ ⋯` are holomorphic on `U` under uniform majorant bounds.

Searched (pin `d13f23b7`): Mathlib has the Weierstrass theorem for series
(`Complex.differentiableOn_tsum_of_summable_norm`) and no form for matrix entries or walk
expansions; the carrier's `Matrix.analyticOnNhd_tsum_walkWeight_smul_apply`
(`Parametrix/Weakening`) is holomorphy in the weakening parameters for fixed pieces, not in the
pieces.
-/

@[expose] public section

noncomputable section

open Finset Parametrix
open scoped NNReal

variable {ι κ l m n X Y : Type*} {U : Set ℂ}

namespace Matrix

/-- **Products of entrywise holomorphic matrices are entrywise holomorphic.** -/
theorem differentiableOn_mul_apply [Fintype m] {A : ℂ → Matrix l m ℂ} {B : ℂ → Matrix m n ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun t ↦ A t i j) U)
    (hB : ∀ i j, DifferentiableOn ℂ (fun t ↦ B t i j) U) (i : l) (j : n) :
    DifferentiableOn ℂ (fun t ↦ (A t * B t) i j) U := by
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

/-- **The determinant of an entrywise holomorphic matrix is holomorphic.** -/
theorem differentiableOn_det [Fintype m] [DecidableEq m] {A : ℂ → Matrix m m ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun t ↦ A t i j) U) :
    DifferentiableOn ℂ (fun t ↦ (A t).det) U := by
  simp only [det_apply]
  refine DifferentiableOn.fun_sum fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ ↦ hA _ _)

/-- **The inverse of an entrywise holomorphic invertible matrix is entrywise holomorphic**
(Cramer's rule, `Matrix.inv_def`). -/
theorem differentiableOn_ringInverse_apply [Fintype m] [DecidableEq m] {A : ℂ → Matrix m m ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun t ↦ A t i j) U) (hunit : ∀ t ∈ U, IsUnit (A t))
    (i j : m) : DifferentiableOn ℂ (fun t ↦ Ring.inverse (A t) i j) U := by
  have hdet : DifferentiableOn ℂ (fun t ↦ (A t).det⁻¹) U :=
    (differentiableOn_det hA).inv fun t ht ↦ ((isUnit_iff_isUnit_det _).1 (hunit t ht)).ne_zero
  have hadj : DifferentiableOn ℂ (fun t ↦ (A t).adjugate i j) U := by
    simp only [adjugate_apply]
    refine differentiableOn_det fun k l ↦ ?_
    simp only [updateRow_apply]
    split_ifs
    · exact differentiableOn_const _
    · exact hA k l
  refine (hdet.mul hadj).congr fun t _ ↦ ?_
  rw [← nonsing_inv_eq_ringInverse, inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rfl

end Matrix

namespace Parametrix

/-- **A weakened sum is entire in the weakening parameters**: every entry of
`∑_Z (∏_{c ∈ Z} s c) S(Z)` is a polynomial in `s`. -/
theorem differentiable_weakenedSum_apply [Fintype κ] (S : Finset κ → Matrix m n ℂ) (i : m)
    (j : n) : Differentiable ℂ fun s : κ → ℂ ↦ weakenedSum S s i j := by
  classical
  have hprod (Z : Finset κ) : Differentiable ℂ fun s : κ → ℂ ↦ ∏ c ∈ Z, s c := by
    induction Z using Finset.induction_on with
    | empty => simp
    | insert c Z hc ih => simpa [Finset.prod_insert hc] using (differentiable_apply c).fun_mul ih
  simp only [weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Differentiable.fun_sum fun Z _ ↦ (hprod Z).mul_const _

/-- **Walk products of entrywise holomorphic pieces are entrywise holomorphic.** -/
theorem differentiableOn_walkProd_apply [Fintype X] [DecidableEq X]
    {T : ℂ → ι → Matrix X X ℂ} (hT : ∀ k i j, DifferentiableOn ℂ (fun t ↦ T t k i j) U) :
    ∀ {n : ℕ} {P : ℂ → ι → Matrix X X ℂ},
      (∀ k i j, DifferentiableOn ℂ (fun t ↦ P t k i j) U) →
      ∀ (ω : Fin (n + 1) → ι) (i j : X),
        DifferentiableOn ℂ (fun t ↦ walkProd (P t) (T t) ω i j) U
  | 0, P, hP, ω, i, j => by simpa only [walkProd_zero] using hP (ω 0) i j
  | n + 1, P, hP, ω, i, j => by
    rw [← Fin.cons_self_tail ω]
    simp only [walkProd_cons]
    exact Matrix.differentiableOn_mul_apply (hP (ω 0))
      (differentiableOn_walkProd_apply hT hT (Fin.tail ω)) i j

end Parametrix

namespace Matrix

variable [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq κ]
  {w : X → X → ℝ≥0} {w' : Y → X → ℝ≥0} {C q : ℝ≥0}

/-- **Polymer kernels of holomorphic walk expansions are holomorphic**: if the pieces `D`, `P`,
`T` of a walk expansion are entrywise holomorphic on an open set `U` and the majorants satisfy
`‖∑ᵢ |D Pᵢ|‖_{w'} ≤ C`, `‖∑ᵢ |Tᵢ|‖_w ≤ q < 1` uniformly on `U`, then every entry of every
polymer kernel `S(Z)` is holomorphic on `U`. -/
theorem differentiableOn_polymerKernel_apply (hU : IsOpen U) (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    {D : ℂ → Matrix Y X ℂ} {P T : ℂ → ι → Matrix X X ℂ}
    (hD : ∀ i j, DifferentiableOn ℂ (fun t ↦ D t i j) U)
    (hP : ∀ k i j, DifferentiableOn ℂ (fun t ↦ P t k i j) U)
    (hT : ∀ k i j, DifferentiableOn ℂ (fun t ↦ T t k i j) U)
    (hDP : ∀ t ∈ U, weightedRowNorm w' (∑ i, (D t * P t i).map (‖·‖)) ≤ C)
    (hTq : ∀ t ∈ U, weightedRowNorm w (∑ i, (T t i).map (‖·‖)) ≤ q) (hq : q < 1)
    (Z : Finset κ) (a : Y) (b : X) :
    DifferentiableOn ℂ (fun t ↦ polymerKernel supp (D t) (P t) (T t) Z a b) U := by
  set G : ℂ → (k : ℕ) × (Fin (k + 1) → ι) → Matrix Y X ℂ := fun t ω ↦
    if supp ω = Z then D t * walkProd (P t) (T t) ω.2 else 0 with hG
  -- the shells of the polymer kernel are geometric, uniformly on `U`
  have hshell : ∀ t ∈ U, ∀ k, weightedRowNorm w' (∑ c, (G t ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k :=
    fun t ht k ↦ (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun x y ↦ by
      rw [nnnorm_sum_map_norm_apply, nnnorm_sum_map_norm_apply]
      refine sum_le_sum fun c _ ↦ ?_
      simp only [hG]
      split_ifs <;> simp).trans
      (weightedRowNorm_sum_map_norm_mul_walkProd_le_mul_pow hw' (D t) (P t) (T t) (hDP t ht)
        (hTq t ht) k)
  have hsum : ∀ t ∈ U, Summable (G t) := fun t ht ↦
    summable_polymerKernel hw0' hw' supp (D t) (P t) (T t) (hDP t ht) (hTq t ht) hq Z
  -- the entry is the series of the entries of the shells
  have heq : ∀ t ∈ U, polymerKernel supp (D t) (P t) (T t) Z a b =
      ∑' k, ∑ c : Fin (k + 1) → ι, G t ⟨k, c⟩ a b := fun t ht ↦ by
    have hab : Summable fun ω ↦ G t ω a b :=
      Pi.summable.1 (Pi.summable.1 (hsum t ht) a) b
    change (∑' ω, G t ω) a b = _
    rw [← (Pi.hasSum.1 (Pi.hasSum.1 (hsum t ht).hasSum a) b).tsum_eq, hab.tsum_sigma]
    exact tsum_congr fun k ↦ tsum_fintype _
  refine DifferentiableOn.congr ?_ heq
  refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k ↦ (C * q ^ k : ℝ) / w' a b)
    (((NNReal.summable_coe.2 (NNReal.summable_geometric hq)).mul_left (C : ℝ)).div_const _)
    (fun k ↦ DifferentiableOn.fun_sum fun c _ ↦ ?_) hU fun k t ht ↦ ?_
  · simp only [hG]
    split_ifs
    · exact differentiableOn_mul_apply hD
        (fun i j ↦ differentiableOn_walkProd_apply hT hP c i j) a b
    · exact differentiableOn_const _
  · have h := nnnorm_le_weightedRowNorm_div (A := ∑ c, (G t ⟨k, c⟩).map (‖·‖)) a b (hw0' a b)
    rw [nnnorm_sum_map_norm_apply] at h
    have h' := (NNReal.coe_le_coe.2 h).trans (NNReal.coe_le_coe.2
      (div_le_div_of_nonneg_right (hshell t ht k) zero_le))
    push_cast at h'
    exact (norm_sum_le _ _).trans h'

end Matrix
