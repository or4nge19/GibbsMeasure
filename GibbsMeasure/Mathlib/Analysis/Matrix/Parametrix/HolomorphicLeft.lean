/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Holomorphic
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Left

/-!
# Holomorphy of left polymer kernels in a parameter

The left companion of `Matrix.differentiableOn_polymerKernel_apply`: a left walk expansion
`T ωₙ ⋯ T ω₁ P ω₀` whose pieces depend holomorphically on `t ∈ U`, with majorants
`‖∑ᵢ |Pᵢ|‖_w ≤ C`, `‖∑ᵢ |Tᵢ|‖_w ≤ q < 1` uniform on `U`, has left polymer kernels holomorphic on
`U`. Both follow from the holomorphy of a polymer part with holomorphic, uniformly geometric
shells (`Matrix.differentiableOn_polymerPart_apply`).

* `Parametrix.differentiableOn_walkProdLeft_apply`: left walk products of entrywise holomorphic
  pieces are entrywise holomorphic.
* `Matrix.differentiableOn_polymerPart_apply`: the polymer parts of a family with holomorphic
  terms and shells `‖∑_c |G ⟨k, c⟩|‖_w ≤ C qᵏ` uniform on `U` are holomorphic.
* `Matrix.differentiableOn_polymerKernelLeft_apply`: the left polymer kernels.
-/

@[expose] public section

noncomputable section

open Finset Parametrix
open scoped NNReal

variable {ι κ X Y : Type*} {U : Set ℂ}

namespace Parametrix

/-- **Left walk products of entrywise holomorphic pieces are entrywise holomorphic.** -/
theorem differentiableOn_walkProdLeft_apply [Fintype X] [DecidableEq X]
    {T : ℂ → ι → Matrix X X ℂ} (hT : ∀ k i j, DifferentiableOn ℂ (fun t ↦ T t k i j) U) :
    ∀ {n : ℕ} {P : ℂ → ι → Matrix X X ℂ},
      (∀ k i j, DifferentiableOn ℂ (fun t ↦ P t k i j) U) →
      ∀ (ω : Fin (n + 1) → ι) (i j : X),
        DifferentiableOn ℂ (fun t ↦ walkProdLeft (P t) (T t) ω i j) U
  | 0, P, hP, ω, i, j => by simpa only [walkProdLeft_zero] using hP (ω 0) i j
  | n + 1, P, hP, ω, i, j => by
    rw [← Fin.cons_self_tail ω]
    simp only [walkProdLeft_cons]
    exact Matrix.differentiableOn_mul_apply
      (differentiableOn_walkProdLeft_apply hT hT (Fin.tail ω)) (hP (ω 0)) i j

end Parametrix

namespace Matrix

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq κ]
  {w : Y → X → ℝ≥0} {C q : ℝ≥0}

omit [DecidableEq X] in
/-- **Polymer parts of holomorphic families with uniformly geometric shells are holomorphic.** -/
theorem differentiableOn_polymerPart_apply {γ : ℕ → Type*} [∀ k, Fintype (γ k)]
    (hU : IsOpen U) (hw0 : ∀ y x, w y x ≠ 0) (supp : (k : ℕ) × γ k → Finset κ)
    {G : ℂ → (k : ℕ) × γ k → Matrix Y X ℂ}
    (hG : ∀ ω i j, DifferentiableOn ℂ (fun t ↦ G t ω i j) U)
    (hshell : ∀ t ∈ U, ∀ k, weightedRowNorm w (∑ c, (G t ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k)
    (hq : q < 1) (Z : Finset κ) (a : Y) (b : X) :
    DifferentiableOn ℂ (fun t ↦ polymerPart supp (G t) Z a b) U := by
  set G' : ℂ → (k : ℕ) × γ k → Matrix Y X ℂ := fun t ω ↦
    if supp ω = Z then G t ω else 0 with hG'
  have hshell' : ∀ t ∈ U, ∀ k, weightedRowNorm w (∑ c, (G' t ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k :=
    fun t ht k ↦ (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun x y ↦ by
      rw [nnnorm_sum_map_norm_apply, nnnorm_sum_map_norm_apply]
      refine sum_le_sum fun c _ ↦ ?_
      simp only [hG']
      split_ifs <;> simp).trans (hshell t ht k)
  have hsum : ∀ t ∈ U, Summable (G' t) := fun t ht ↦
    summable_polymerPart hw0 (hshell t ht) hq supp Z
  have heq : ∀ t ∈ U, polymerPart supp (G t) Z a b =
      ∑' k, ∑ c : γ k, G' t ⟨k, c⟩ a b := fun t ht ↦ by
    have hab : Summable fun ω ↦ G' t ω a b :=
      Pi.summable.1 (Pi.summable.1 (hsum t ht) a) b
    change (∑' ω, G' t ω) a b = _
    rw [← (Pi.hasSum.1 (Pi.hasSum.1 (hsum t ht).hasSum a) b).tsum_eq, hab.tsum_sigma]
    exact tsum_congr fun k ↦ tsum_fintype _
  refine DifferentiableOn.congr ?_ heq
  refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k ↦ (C * q ^ k : ℝ) / w a b)
    (((NNReal.summable_coe.2 (NNReal.summable_geometric hq)).mul_left (C : ℝ)).div_const _)
    (fun k ↦ DifferentiableOn.fun_sum fun c _ ↦ ?_) hU fun k t ht ↦ ?_
  · simp only [hG']
    split_ifs
    · exact hG _ a b
    · exact differentiableOn_const _
  · have h := nnnorm_le_weightedRowNorm_div (A := ∑ c, (G' t ⟨k, c⟩).map (‖·‖)) a b (hw0 a b)
    rw [nnnorm_sum_map_norm_apply] at h
    have h' := (NNReal.coe_le_coe.2 h).trans (NNReal.coe_le_coe.2
      (div_le_div_of_nonneg_right (hshell' t ht k) zero_le))
    push_cast at h'
    exact (norm_sum_le _ _).trans h'

omit [Fintype Y] in
/-- **Left polymer kernels of holomorphic left walk expansions are holomorphic**: if the pieces
`P`, `T` are entrywise holomorphic on an open set `U` and `‖∑ᵢ |Pᵢ|‖_w ≤ C`,
`‖∑ᵢ |Tᵢ|‖_w ≤ q < 1` uniformly on `U`, every entry of every left polymer kernel is holomorphic
on `U`. -/
theorem differentiableOn_polymerKernelLeft_apply [Fintype ι] {w : X → X → ℝ≥0}
    (hU : IsOpen U) (hw0 : ∀ x y, w x y ≠ 0) (hw : ∀ x y z, w x z ≤ w x y * w y z)
    (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ) {P T : ℂ → ι → Matrix X X ℂ}
    (hP : ∀ k i j, DifferentiableOn ℂ (fun t ↦ P t k i j) U)
    (hT : ∀ k i j, DifferentiableOn ℂ (fun t ↦ T t k i j) U)
    (hPC : ∀ t ∈ U, weightedRowNorm w (∑ i, (P t i).map (‖·‖)) ≤ C)
    (hTq : ∀ t ∈ U, weightedRowNorm w (∑ i, (T t i).map (‖·‖)) ≤ q) (hq : q < 1)
    (Z : Finset κ) (a b : X) :
    DifferentiableOn ℂ (fun t ↦ polymerKernelLeft supp (P t) (T t) Z a b) U :=
  differentiableOn_polymerPart_apply (γ := fun k ↦ Fin (k + 1) → ι) hU hw0 supp
    (G := fun t ω ↦ walkProdLeft (P t) (T t) ω.2)
    (fun ω i j ↦ differentiableOn_walkProdLeft_apply hT hP ω.2 i j)
    (fun t ht ↦ weightedRowNorm_sum_map_norm_walkProdLeft_le_mul_pow hw (P t) (T t) (hPC t ht)
      (hTq t ht)) hq Z a b

end Matrix
