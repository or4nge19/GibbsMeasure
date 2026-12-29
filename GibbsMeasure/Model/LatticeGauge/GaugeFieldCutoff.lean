/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusCutoff
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Exponential
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.LieAlgebra
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.Cutoff

/-!
# Analytic bounds for a logarithmic cutoff of a gauge field

Cutting off the self-adjoint generator gives a single unitary field with controlled
link errors and divergence, including at the zero-extension boundary. Bounds on
the generator are needed only where the cutoff is nonzero. A unitary representation
is applied after exponentiation, with its fixed norm-conversion constant retained.

This is the extension step of rs60 §5.2. REG-X still owes the source regularity
chart on all the required reads and the same-tower contour-nearness estimate.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Cutting off a generator in the native Lie algebra preserves the original
closed gauge subgroup. Unused exterior generators need no Lie-algebra condition. -/
theorem expUnitary_cutoff_mem_subgroup
    {X ι : Type*} (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (χ : X → ℝ) (Z : LatticeLink X ι → selfAdjoint A)
    (hZ : ∀ l, χ l.site ≠ 0 → Complex.I • (Z l : A) ∈ Unitary.lieAlgebra G hG)
    (l : LatticeLink X ι) : selfAdjoint.expUnitary (χ l.site • Z l) ∈ G := by
  by_cases hχ : χ l.site = 0
  · simp only [hχ, zero_smul, selfAdjoint.expUnitary_zero]
    exact G.one_mem
  · obtain ⟨u, hu, he⟩ := Unitary.mem_lieAlgebra.1 (hZ l hχ) (χ l.site)
    have hv : selfAdjoint.expUnitary (χ l.site • Z l) = u := by
      apply Subtype.ext
      rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul,
        smul_comm Complex.I (χ l.site), ← he]
    exact hv ▸ hu

/-- A bound at the identity controls differences of represented unitary exponentials.
The generators may be noncommuting and of arbitrary size. -/
theorem norm_map_expUnitary_sub_le (ρ : unitary A →* unitary B)
    {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ u : unitary A, ‖(ρ u : B) - 1‖ ≤ C * ‖(u : A) - 1‖)
    (a b : selfAdjoint A) :
    ‖(ρ (selfAdjoint.expUnitary a) : B) - ρ (selfAdjoint.expUnitary b)‖ ≤
      C * ‖a - b‖ := by
  calc
    _ = ‖(ρ (selfAdjoint.expUnitary a * (selfAdjoint.expUnitary b)⁻¹) : B) - 1‖ := by
      rw [map_mul, map_inv, CStarRing.norm_coe_unitary_sub]
    _ ≤ C * ‖((selfAdjoint.expUnitary a * (selfAdjoint.expUnitary b)⁻¹ : unitary A) :
        A) - 1‖ := hρ _
    _ = C * ‖(selfAdjoint.expUnitary a : A) - selfAdjoint.expUnitary b‖ := by
      rw [CStarRing.norm_coe_unitary_sub]
    _ ≤ C * ‖a - b‖ := mul_le_mul_of_nonneg_left
      (selfAdjoint.norm_expUnitary_sub_expUnitary_le a b) hC

/-- A logarithmic cutoff controls every represented link, with no bound on unused
exterior generators. -/
theorem norm_expUnitary_cutoff_sub_one_le (ρ : unitary A →* unitary B)
    {C b t : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (ht : |t| ≤ 1)
    (hρ : ∀ u : unitary A, ‖(ρ u : B) - 1‖ ≤ C * ‖(u : A) - 1‖)
    (a : selfAdjoint A) (ha : t ≠ 0 → ‖a‖ ≤ b) :
    ‖(ρ (selfAdjoint.expUnitary (t • a)) : B) - 1‖ ≤ C * b := by
  by_cases ht0 : t = 0
  · simp only [ht0, zero_smul, selfAdjoint.expUnitary_zero, map_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    exact mul_nonneg hC hb
  · have h := norm_map_expUnitary_sub_le ρ hC hρ (t • a) 0
    simp only [selfAdjoint.expUnitary_zero, map_one, sub_zero, norm_smul,
      Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul ht (ha ht0) (norm_nonneg _) zero_le_one).trans_eq (one_mul b)) hC)

/-- The divergence of the logarithmically cut-off field retains the first-difference
scale, including where one endpoint has zero cutoff. The single common field is
formed explicitly; no divergence bound is assumed. -/
theorem norm_divergence_expUnitary_cutoff_le
    {X ι : Type*} [AddCommGroup X] [Fintype ι] (e : ι → X)
    (ρ : unitary A →* unitary B) {C b g δ : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hρ : ∀ u : unitary A, ‖(ρ u : B) - 1‖ ≤ C * ‖(u : A) - 1‖)
    (χ : X → ℝ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (hχ : ∀ x μ, |χ (x - e μ) - χ x| ≤ δ)
    (Z : LatticeLink X ι → selfAdjoint A)
    (hZ : ∀ l, χ l.site ≠ 0 → ‖Z l‖ ≤ b)
    (hDZ : ∀ x μ, χ (x - e μ) ≠ 0 → χ x ≠ 0 →
      ‖Z ⟨x - e μ, μ⟩ - Z ⟨x, μ⟩‖ ≤ g) (x : X) :
    ‖divergence e (fun l ↦
      (ρ (selfAdjoint.expUnitary (χ l.site • Z l)) : B)) x‖ ≤
        Fintype.card ι * (C * (g + δ * b)) := by
  rw [divergence_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _μ : ι, C * (g + δ * b) := sum_le_sum fun μ _ ↦
      (norm_map_expUnitary_sub_le ρ hC hρ _ _).trans
        (mul_le_mul_of_nonneg_left
          (norm_smul_sub_smul_le_of_nonzero hb hg (hχ1 _)
            (hχ x μ) (hZ ⟨x - e μ, μ⟩) (hZ ⟨x, μ⟩) (hDZ x μ)) hC)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The native torus cutoff constructs one field with both analytic bounds.
Only the generator and its differences in the cutoff's actual support are read.
This does not assert that a source regularity chart covers that support. -/
theorem norm_expUnitary_torusCutoff_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n W : ℕ} [NeZero n]
    (hW : 0 < W) (r : ℕ) (c : ι → ZMod n)
    (ρ : unitary A →* unitary B) {C b g : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hρ : ∀ u : unitary A, ‖(ρ u : B) - 1‖ ≤ C * ‖(u : A) - 1‖)
    (Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (hZ : ∀ l, torusCutoff W r c l.site ≠ 0 → ‖Z l‖ ≤ b)
    (hDZ : ∀ x μ, torusCutoff W r c (x - Pi.single μ 1) ≠ 0 →
      torusCutoff W r c x ≠ 0 → ‖Z ⟨x - Pi.single μ 1, μ⟩ - Z ⟨x, μ⟩‖ ≤ g) :
    let V := fun l : LatticeLink (ι → ZMod n) ι ↦
      selfAdjoint.expUnitary (torusCutoff W r c l.site • Z l)
    (∀ l, ‖(ρ (V l) : B) - 1‖ ≤ C * b) ∧
      ∀ x, ‖divergence (Pi.single · 1) (fun l ↦ (ρ (V l) : B)) x‖ ≤
        Fintype.card ι * (C * (g + (W : ℝ)⁻¹ * b)) := by
  dsimp only
  have hχ (x : ι → ZMod n) : |torusCutoff W r c x| ≤ 1 := by
    rw [abs_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact torusCutoff_le_one hW _ _ _
  refine ⟨fun l ↦ norm_expUnitary_cutoff_sub_one_le ρ hC hb (hχ _) hρ _ (hZ l), ?_⟩
  apply norm_divergence_expUnitary_cutoff_le (Pi.single · 1) ρ hC hb hg hρ
    (torusCutoff W r c) hχ (fun x μ ↦ ?_) Z hZ hDZ
  have h := abs_torusCutoff_add_single_sub_le hW r c (x - Pi.single μ 1) μ
  rw [sub_add_cancel, abs_sub_comm] at h
  exact h

end LatticeGauge
