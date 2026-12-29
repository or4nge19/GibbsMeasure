/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefect
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianOperator

/-!
# A non-flat background in the plaquette class of the multiscale line-sum defect

The hypothesis of `sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le`
on the background is the variable-scale plaquette class `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`. It is met by
fields of nonzero curvature (`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`):
on the torus `(ℤ/M)^ι`, `M ≥ 3`, the constant curvature field `exp (i T 1)` of one flux quantum
`2π / M²` per plaquette of one coordinate plane (`torusCurvatureField` of the one-entry form
`intPhase Θ`, flux quantized by `isFluxQuantizedAlong_intPhase`) has every plaquette within
`exp (2π / M²) - 1 ≤ 4π / M²` of `1`
(`norm_plaquetteHolonomy_lineField_torusCurvatureField_sub_one_le`), hence within `κ₀ ℓ(p)⁻²`
for every multiscale geometry of depth `k` once `4π (L^k)² ≤ κ₀ M²` (since `ℓ ≤ L^k`), and its
plaquettes in that plane are not `1`
(`selfAdjoint.expUnitary_smul_one_ne_one`). The generator is the identity: an abelian background
in the centre of `U(κ)`, not a traceless one.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **A non-flat background in the plaquette class** (the hypothesis on `U` of
`sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le`): on `(ℤ/M)^ι`,
`M ≥ 3`, for directions `μ₀ < ν₀`, a multiscale depth `k` with `L ≥ 1`, any domains `Ω` and
`4π (L^k)² ≤ κ₀ M²`, the constant curvature field of one flux quantum in the plane `(μ₀, ν₀)` has
every plaquette within `κ₀ ℓ(p)⁻²` of `1`, and its plaquette at the origin in that plane is not
`1`. -/
theorem exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one [Nonempty κ]
    {M : ℕ} [NeZero M] (hM : 3 ≤ M) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L k : ℕ} (hL : 1 ≤ L)
    (Ω : ℕ → Finset (ι → ZMod M)) {κ₀ : ℝ}
    (hκ₀ : 4 * Real.pi * ((L : ℝ) ^ k) ^ 2 ≤ κ₀ * (M : ℝ) ^ 2) :
    ∃ U : LatticeLink (ι → ZMod M) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod M) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hM0.ne'
  set b : ℝ := 2 * Real.pi / (M : ℝ) ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [hb, div_le_one (by positivity)]
    nlinarith [Real.pi_le_four]
  have hb2 : |b| < 2 * Real.pi := by
    rw [abs_of_pos hb0, hb]
    exact div_lt_self (by positivity) (by nlinarith)
  set Θ : ι → ι → ℝ := fun a c ↦ if a = μ₀ ∧ c = ν₀ then b else 0 with hΘ
  have hΘb : ∀ a c, 0 ≤ Θ a c ∧ Θ a c ≤ b := by
    intro a c
    simp only [hΘ]
    split_ifs
    · exact ⟨hb0.le, le_rfl⟩
    · exact ⟨le_rfl, hb0.le⟩
  have hk : ∀ a c, (M : ℝ) ^ 2 * Θ a c =
      ((fun a c ↦ if a = μ₀ ∧ c = ν₀ then (1 : ℤ) else 0) a c : ℝ) * (2 * Real.pi) := by
    intro a c
    simp only [hΘ]
    split_ifs
    · rw [hb]
      push_cast
      field_simp
    · simp
  have hq := isFluxQuantizedAlong_intPhase (A := 𝔼 →L[ℂ] 𝔼) M
    (fun a c ↦ if a = μ₀ ∧ c = ν₀ then (1 : ℤ) else 0) hk
  have hθ : ∀ a c, MagneticKernel.intPhase Θ (Pi.single a 1) (Pi.single c 1) = Θ a c := by
    intro a c
    simp [MagneticKernel.intPhase_apply, Pi.single_apply]
  have hκ0 : 0 ≤ κ₀ := by
    by_contra h
    have h1 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity : (0 : ℝ) < (M : ℝ) ^ 2)
    have h2 : 0 ≤ 4 * Real.pi * ((L : ℝ) ^ k) ^ 2 := by positivity
    linarith
  refine ⟨lineField 1 (torusCurvatureField M (MagneticKernel.intPhase Θ) 0 0), fun p ↦ ?_, ?_⟩
  · refine (norm_plaquetteHolonomy_lineField_torusCurvatureField_sub_one_le hq 0 0 p).trans ?_
    rw [hθ, hθ, selfAdjoint.val_one, norm_one, mul_one]
    have habs : |Θ p.dir1 p.dir2 - Θ p.dir2 p.dir1| ≤ b := by
      obtain ⟨h1, h2⟩ := hΘb p.dir1 p.dir2
      obtain ⟨h3, h4⟩ := hΘb p.dir2 p.dir1
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hexp : Real.exp b - 1 ≤ 2 * b := by
      have h := Real.abs_exp_sub_one_le (x := b) (by rw [abs_of_pos hb0]; exact hb1)
      rw [abs_of_pos hb0] at h
      exact (le_abs_self _).trans h
    have hℓ : layerScale L k Ω p.site ^ 2 ≤ ((L : ℝ) ^ k) ^ 2 := by
      have h0 : 0 ≤ layerScale L k Ω p.site := (layerScale_pos (by omega) p.site).le
      refine pow_le_pow_left₀ h0 ?_ 2
      exact pow_le_pow_right₀ (by exact_mod_cast hL) (layer_le k Ω p.site)
    have hb4 : 2 * b ≤ κ₀ / ((L : ℝ) ^ k) ^ 2 := by
      rw [hb, le_div_iff₀ (by positivity)]
      rw [show 2 * (2 * Real.pi / (M : ℝ) ^ 2) * ((L : ℝ) ^ k) ^ 2 =
        4 * Real.pi * ((L : ℝ) ^ k) ^ 2 / (M : ℝ) ^ 2 by ring, div_le_iff₀ (by positivity)]
      exact hκ₀
    calc Real.exp (|Θ p.dir1 p.dir2 - Θ p.dir2 p.dir1|) - 1 ≤ Real.exp b - 1 := by
          gcongr
      _ ≤ 2 * b := hexp
      _ ≤ κ₀ / ((L : ℝ) ^ k) ^ 2 := hb4
      _ ≤ κ₀ / layerScale L k Ω p.site ^ 2 :=
          div_le_div_of_nonneg_left hκ0 (pow_pos (layerScale_pos (by omega) p.site) 2) hℓ
  · rw [plaquetteHolonomy_lineField_torusCurvatureField hq 0 0]
    dsimp only
    have e : Θ μ₀ ν₀ - Θ ν₀ μ₀ = b := by
      simp [hΘ, hμν.ne']
    rw [hθ, hθ, e]
    exact selfAdjoint.expUnitary_smul_one_ne_one hb0.ne' hb2

end LatticeGauge.Multiscale
