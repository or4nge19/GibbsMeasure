/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HaarLowerBound
public import GibbsMeasure.Model.LatticeGauge.VolumeTransfer

/-!
# The Haar lower bound for the Wilson torus at zero source

For a continuous unitary representation `ρ` of a compact group with Haar probability `ν`, the
partition function at zero source of the Wilson torus `T = (ℤ/2M(r+1))^{d+1}` satisfies
`Re Z_T(0) ≥ e^{-β n |P| (4δ)² / 2} ν(O_δ)^{|E|}` for every `δ > 0`, `β ≥ 0`
(`exp_mul_measure_pow_le_re_torusPartition_zero`), from the Haar lower bound
`exp_mul_measure_pow_le_lintegral_pi` with the density `e^{-β ∑_p (n - Re tr ρ(U_p))}` itself, which
satisfies its hypothesis with `C = 0`. Hence **the lower free energy of register Y-6**
(`IsBalabanFreeLower`, the hypothesis `hY6` of the volume transfer) holds for every vacuum energy
`E` and every `C_low` with `E + β n |P| (4δ)² / 2 + |E| log (1 / ν(O_δ)) ≤ C_low |T|`
(`isBalabanFreeLower_of_le`).

At the bare coupling `β` this `C_low` grows with `β` (choose `δ ~ (β n)^{-1/2}`; then
`log (1 / ν(O_δ))` grows like `log β`), so the uniform constant that the volume transfer consumes
must come from Bałaban's vacuum energy `E`, through the normalised last-scale density of
`exp_neg_mul_le_lintegral_pi` (register L4).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

namespace LatticeGauge

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →ₜ* unitaryGroup n ℂ)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] {d : ℕ}

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] in
/-- The Wilson weight times `e^{-β n |P|}` is the exponential of minus `β` times the Wilson
energy. -/
theorem exp_mul_torusWilsonWeight_eq (β : ℝ) (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]
    (U : LatticeLink (RectTorus 𝔫) (Fin (d + 1)) → G) :
    Real.exp (-β * Fintype.card n) ^ Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) *
        torusWilsonWeight (ρ : G →* unitaryGroup n ℂ) β 𝔫 U =
      Real.exp (-(β * Fintype.card n) * ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
        (Fintype.card n : ℝ)⁻¹ * wilsonEnergy ρ (plaquetteHolonomy (rectUnit 𝔫) U p)) := by
  rw [torusWilsonWeight, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [wilsonEnergy_apply, MonoidHom.coe_coe]
  by_cases hn : Fintype.card n = 0
  · have := Fintype.card_eq_zero_iff.1 hn
    simp [trace]
  · have hn' : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

omit [IsTopologicalGroup G] [ν.IsMulLeftInvariant] in
/-- **The Haar lower bound for the zero-source Wilson torus**: for `β ≥ 0` and `δ > 0`,
`e^{-β n |P| (4δ)² / 2} ν(O_δ)^{|E|} ≤ Re Z_T(0)`. -/
theorem exp_mul_measure_pow_le_re_torusPartition_zero {β : ℝ} (hβ : 0 ≤ β) (ε δ : ℝ)
    (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)] :
    Real.exp (-(β * Fintype.card n *
        Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) * (4 * δ) ^ 2 / 2)) *
        (ν {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ}).toReal ^
          Fintype.card (LatticeLink (RectTorus 𝔫) (Fin (d + 1))) ≤
      (torusPartition (ρ : G →* unitaryGroup n ℂ) β ε 0 ν 𝔫).re := by
  have hc : Continuous fun x ↦ ((ρ x : unitaryGroup n ℂ) : Matrix n n ℂ) :=
    continuous_subtype_val.comp ρ.continuous
  have hρm : ∀ i j, Measurable fun x ↦ ((ρ : G →* unitaryGroup n ℂ) x : Matrix n n ℂ) i j :=
    fun i j ↦ (hc.matrix_elem i j).measurable
  set f : (LatticeLink (RectTorus 𝔫) (Fin (d + 1)) → G) → ℝ := fun U ↦
    Real.exp (-β * Fintype.card n) ^ Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) *
      torusWilsonWeight (ρ : G →* unitaryGroup n ℂ) β 𝔫 U with hfdef
  have hfi : Integrable f (Measure.pi fun _ ↦ ν) :=
    (integrable_torusWilsonWeight (ρ : G →* unitaryGroup n ℂ) β hρm ν 𝔫).const_mul _
  have hf0 : 0 ≤ᵐ[Measure.pi fun _ ↦ ν] f := Filter.Eventually.of_forall fun U ↦
    mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (torusWilsonWeight_pos _ _ _ U).le
  have hre : (torusPartition (ρ : G →* unitaryGroup n ℂ) β ε 0 ν 𝔫).re =
      ∫ U, f U ∂Measure.pi fun _ ↦ ν := by
    rw [torusPartition_zero, Complex.ofReal_re, hfdef, integral_const_mul]
  have hlow := exp_mul_measure_pow_le_lintegral_pi (rectUnit 𝔫) ν ρ
    (φ := fun U ↦ ENNReal.ofReal (f U)) (C := 0) (x := β * Fintype.card n) (δ₀ := δ)
    (mul_nonneg hβ (Nat.cast_nonneg _)) le_rfl (Filter.Eventually.of_forall fun U _ ↦ by
      rw [hfdef]
      dsimp only
      rw [exp_mul_torusWilsonWeight_eq, neg_zero, zero_sub, neg_mul])
  beta_reduce at hlow
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf0, ← hre] at hlow
  have hpos := (re_torusPartition_zero_pos (ρ : G →* unitaryGroup n ℂ) β hρm ν 𝔫 ε).le
  have hmtop : ν {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hmtop, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff hpos] at hlow
  refine le_trans (le_of_eq ?_) hlow
  congr 2
  ring

/-- **The lower free energy (register Y-6) at the bare coupling**: on the torus
`(ℤ/2M(r+1))^{d+1}` with `|T| = (ε (r + 1))^{d+1} (2M)^{d+1}`, for `β ≥ 0` and `δ > 0`,
`e^{-E} Re Z_T(0) ≥ e^{-C_low |T|}` whenever
`E + β n |P| (4δ)² / 2 + |E| log (1 / ν(O_δ)) ≤ C_low |T|`. -/
theorem isBalabanFreeLower_of_le {β : ℝ} (hβ : 0 ≤ β) {ε δ : ℝ} (hδ : 0 < δ) {M r : ℕ}
    [NeZero M] {E Cl : ℝ}
    (hCl : E + β * Fintype.card n *
        Fintype.card (LatticePlaquette (RectTorus fun _ : Fin (d + 1) ↦ 2 * (M * (r + 1)))
          (Fin (d + 1))) * (4 * δ) ^ 2 / 2 +
        Fintype.card (LatticeLink (RectTorus fun _ : Fin (d + 1) ↦ 2 * (M * (r + 1)))
          (Fin (d + 1))) *
          Real.log (1 / (ν {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ}).toReal) ≤
        Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * M) ^ (d + 1) : ℕ) : ℝ))) :
    IsBalabanFreeLower (ρ : G →* unitaryGroup n ℂ) β d ν ε M r E Cl := by
  have hlow := exp_mul_measure_pow_le_re_torusPartition_zero ρ ν hβ ε δ
    (fun _ : Fin (d + 1) ↦ 2 * (M * (r + 1)))
  have hm₀ : 0 < (ν {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ}).toReal :=
    ENNReal.toReal_pos (measure_setOf_norm_sub_one_lt_pos ν ρ hδ).ne' (measure_ne_top _ _)
  set m := (ν {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ}).toReal
  set kE := Fintype.card (LatticeLink (RectTorus fun _ : Fin (d + 1) ↦ 2 * (M * (r + 1)))
    (Fin (d + 1)))
  have hpow : m ^ kE = Real.exp (-(kE * Real.log (1 / m))) := by
    rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hm₀]
  rw [hpow, ← Real.exp_add] at hlow
  unfold IsBalabanFreeLower
  calc Real.exp (-Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * M) ^ (d + 1) : ℕ) : ℝ)))
      ≤ Real.exp (-E) * Real.exp (-(β * Fintype.card n *
          Fintype.card (LatticePlaquette (RectTorus fun _ : Fin (d + 1) ↦ 2 * (M * (r + 1)))
            (Fin (d + 1))) * (4 * δ) ^ 2 / 2) + -(kE * Real.log (1 / m))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

end LatticeGauge
