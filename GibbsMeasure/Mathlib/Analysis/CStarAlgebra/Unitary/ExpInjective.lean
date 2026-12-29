/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgMul
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Selfadjoint elements with the same exponential unitary

In a unital C⋆-algebra `A`:
* `selfAdjoint.norm_sub_smul_one_lt_of_forall_mem_spectrum`: a selfadjoint `x` whose spectrum lies
  within `ρ` of `c` satisfies `‖x - c • 1‖ < ρ` (`ρ > 0`);
* `selfAdjoint.commute_of_expUnitary_eq`: **if `exp (i x) = exp (i y)` and `‖x - c • 1‖ < π` for
  some real `c`, then `x` commutes with `y`**: `x - c • 1` is the principal argument of
  `exp (i (x - c • 1)) = exp (-i c) exp (i y)` (`argSelfAdjoint_expUnitary`), a continuous
  function of a unitary commuting with `y` (`Unitary.commute_coe_argSelfAdjoint`);
* `selfAdjoint.exists_int_of_mem_spectrum_of_expUnitary_eq_one`: **if `exp (i d) = 1`, the
  spectrum of `d` lies in `2π ℤ`** (spectral mapping, `cfc_map_spectrum`).

Searched: Mathlib at the pin (`argSelfAdjoint_expUnitary`, `Commute.expUnitary_add`,
`Commute.cfc`, `CStarAlgebra.norm_or_neg_norm_mem_spectrum`, `spectrum.sub_singleton_eq`); no
commutation of selfadjoint elements with equal exponentials, no spectrum of a period.
-/

@[expose] public section

open Complex NormedSpace selfAdjoint

namespace selfAdjoint

variable {A : Type*} [CStarAlgebra A]

/-- The coercion of `x - c • 1`. -/
theorem coe_sub_smul_one (x : selfAdjoint A) (c : ℝ) :
    ((x - c • (1 : selfAdjoint A) : selfAdjoint A) : A) = (x : A) - algebraMap ℝ A c := by
  rw [AddSubgroupClass.coe_sub, selfAdjoint.val_smul, selfAdjoint.val_one,
    Algebra.algebraMap_eq_smul_one]

/-- **The spectrum of `x - c • 1` is the spectrum of `x` shifted by `-c`.** -/
theorem sub_mem_spectrum_sub_smul_one {x : selfAdjoint A} (c : ℝ) {θ : ℝ}
    (hθ : θ ∈ spectrum ℝ (x : A)) :
    θ - c ∈ spectrum ℝ ((x - c • (1 : selfAdjoint A) : selfAdjoint A) : A) := by
  rw [coe_sub_smul_one, ← spectrum.sub_singleton_eq]
  exact Set.sub_mem_sub hθ rfl

/-- **The spectrum of a selfadjoint element lies within `‖x - c • 1‖` of `c`.** -/
theorem abs_sub_le_norm_sub_smul_one {x : selfAdjoint A} (c : ℝ) {θ : ℝ}
    (hθ : θ ∈ spectrum ℝ (x : A)) : |θ - c| ≤ ‖x - c • (1 : selfAdjoint A)‖ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [spectrum.of_subsingleton] at hθ
    exact absurd hθ (Set.notMem_empty θ)
  have h := spectrum.norm_le_norm_of_mem (sub_mem_spectrum_sub_smul_one c hθ)
  rw [Real.norm_eq_abs] at h
  exact h

/-- **A selfadjoint element whose spectrum lies within `ρ` of `c` is within `ρ` of `c • 1`.** -/
theorem norm_sub_smul_one_lt_of_forall_mem_spectrum {x : selfAdjoint A} {c ρ : ℝ} (hρ : 0 < ρ)
    (hx : ∀ θ ∈ spectrum ℝ (x : A), |θ - c| < ρ) : ‖x - c • (1 : selfAdjoint A)‖ < ρ := by
  change ‖((x - c • (1 : selfAdjoint A) : selfAdjoint A) : A)‖ < ρ
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim ((x - c • (1 : selfAdjoint A) : selfAdjoint A) : A) 0,
      _root_.norm_zero]
    exact hρ
  have hmem (t : ℝ) (ht : t ∈ spectrum ℝ ((x - c • (1 : selfAdjoint A) : selfAdjoint A) : A)) :
      |t| < ρ := by
    rw [coe_sub_smul_one, ← spectrum.sub_singleton_eq] at ht
    obtain ⟨θ, hθ, c', hc', rfl⟩ := ht
    rw [Set.mem_singleton_iff] at hc'
    subst hc'
    exact hx θ hθ
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum _
      (x - c • (1 : selfAdjoint A)).2 with h | h
  · simpa [abs_of_nonneg (norm_nonneg _)] using hmem _ h
  · simpa using hmem _ h

/-- **Selfadjoint elements with the same exponential unitary commute**, as soon as one of them is
within `π` of a real multiple of `1`: `x - c • 1` is the principal argument of
`exp (i (x - c • 1)) = exp (i y) exp (-i c)` (`argSelfAdjoint_expUnitary`), which commutes with
`y` (`Unitary.commute_coe_argSelfAdjoint`). -/
theorem commute_of_expUnitary_eq {x y : selfAdjoint A} {c : ℝ}
    (hx : ‖x - c • (1 : selfAdjoint A)‖ < Real.pi) (h : expUnitary x = expUnitary y) :
    Commute (x : A) (y : A) := by
  have hc : Commute (x : A) (((-c) • (1 : selfAdjoint A) : selfAdjoint A) : A) := by
    rw [selfAdjoint.val_smul, selfAdjoint.val_one]
    exact (Commute.one_right _).smul_right _
  have hsplit : expUnitary (x - c • (1 : selfAdjoint A)) =
      expUnitary x * expUnitary ((-c) • (1 : selfAdjoint A)) := by
    rw [← hc.expUnitary_add, sub_eq_add_neg, neg_smul]
  have hy : Commute ((expUnitary y : unitary A) : A) (y : A) := by
    rw [expUnitary_coe]
    exact ((Commute.refl (y : A)).smul_left I).exp_left
  have hw : Commute ((expUnitary (x - c • (1 : selfAdjoint A)) : unitary A) : A) (y : A) := by
    rw [hsplit, Submonoid.coe_mul, h, coe_expUnitary_smul_one]
    exact hy.mul_left (Algebra.commute_algebraMap_left _ _)
  have h₀ : Commute ((x - c • (1 : selfAdjoint A) : selfAdjoint A) : A) (y : A) := by
    have h' := Unitary.commute_coe_argSelfAdjoint hw
    rwa [argSelfAdjoint_expUnitary hx] at h'
  have hxe : (x : A) = ((x - c • (1 : selfAdjoint A) : selfAdjoint A) : A) + c • 1 := by
    rw [AddSubgroupClass.coe_sub, selfAdjoint.val_smul, selfAdjoint.val_one, sub_add_cancel]
  rw [hxe]
  exact h₀.add_left ((Commute.one_left _).smul_left c)

/-- **The spectrum of a period of the exponential unitary lies in `2π ℤ`**: if `exp (i d) = 1`,
every `θ` in the spectrum of `d` has `exp (i θ)` in the spectrum of `1` (spectral mapping,
`cfc_map_spectrum`), so `θ ∈ 2π ℤ`. -/
theorem exists_int_of_mem_spectrum_of_expUnitary_eq_one {d : selfAdjoint A}
    (h : expUnitary d = 1) {θ : ℝ} (hθ : θ ∈ spectrum ℝ (d : A)) :
    ∃ k : ℤ, θ = k * (2 * Real.pi) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [spectrum.of_subsingleton] at hθ
    exact absurd hθ (Set.notMem_empty θ)
  have h1 : Complex.exp (θ * I) ∈ spectrum ℂ ((expUnitary d : unitary A) : A) := by
    rw [expUnitary_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul I _ (d : A),
      cfc_map_spectrum .., ← d.2.spectrumRestricts.algebraMap_image]
    refine ⟨(θ : ℂ), ⟨θ, hθ, rfl⟩, ?_⟩
    simp only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ, mul_comm I]
  rw [h, OneMemClass.coe_one, spectrum.one_eq, Set.mem_singleton_iff] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨k, Complex.ofReal_injective ?_⟩
  push_cast
  exact mul_right_cancel₀ I_ne_zero (hk.trans (by ring))

end selfAdjoint
