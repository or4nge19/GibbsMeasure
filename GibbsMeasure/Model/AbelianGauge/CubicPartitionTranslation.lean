/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideFold

/-!
# Translation invariance of the cubic photon–fermion integrals

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side` uses the
translation invariance of the finite functionals twice: Jensen's inequality and translation
invariance give eq:sides-jensen (L4471–4480), and the cell offsets `o₁ = c₀`, `o₂ = c₊`,
`o₃ = c₃` (L4421–4424) are free. The carrier's three one-step folds cut `C(n)` at the levels
`x₁ - x₂ ∈ 1 + hℤ`, `x₁ + x₂ ∈ 1 + hℤ` and `x₃ ∈ 1/2 + hℤ`; the open cells of
eq:sides-partition-comparison (the offsets `(0, 0, -1/2)`) fit the first two windows and the third
after the translation by `e₃`. This file gives that step at the level of the unnormalized
integrals:

* `AbelianGauge.integral_photonFermionWeight_cubicProjHom_translateField`: for every side `n`, every
  lattice translation `v` and every measurable observable `Φ` of the periodically extended field
  strength, `∫ w_{C(n)} Φ(τ_v F̃) = ∫ w_{C(n)} Φ(F̃)` (`w i ≠ 0`, `ρ² ≠ 1`: the partition function
  is positive; the law is translation invariant,
  `measurePreserving_translateField_map_periodicExtension_chamberLaw_cubic`);
* `AbelianGauge.integral_photonFermionWeight_cubicProjHom_seventyThree_translateField_single_two`:
  the instance used by the third fold, `v = e₃`, at the odd side `n = 73`, `w = 1`, `ρ = 0`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The unnormalized cubic photon–fermion integrals are translation invariant** ([LP1]
`prop:fold-any-side`, eq:sides-jensen L4471–4480 and the choice of the offsets L4421–4424): for
every side `n`, `w i ≠ 0`, `ρ² ≠ 1`, every lattice translation `v` and every measurable observable
`Φ` of the periodically extended field strength,
`∫ w_{C(n)} Φ(τ_v F̃) = ∫ w_{C(n)} Φ(F̃)` (`integral_map_periodicExtension_chamberLaw`,
`measurePreserving_translateField_map_periodicExtension_chamberLaw_cubic`,
`integral_photonFermionWeight_pos`). -/
theorem integral_photonFermionWeight_cubicProjHom_translateField {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ) (n : ℕ) [NeZero n]
    (v : Fin 3 → ℤ) {Φ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Φ (translateField v 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2 (fieldStrength _ r 1 c))) =
      ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Φ (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2 (fieldStrength _ r 1 c)) := by
  have hZ : 0 < ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
      photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ n) 1) c :=
    integral_photonFermionWeight_pos _ pauli w ρ M _ hr Matrix.pauli_mul_add_pauli_mul hw hρ
  have hτm : Measurable (translateField v 2 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → _) :=
    (continuous_translateField v 2).measurable
  have hmp := measurePreserving_translateField_map_periodicExtension_chamberLaw_cubic hr w ρ M n v
  have h1 := integral_map_periodicExtension_chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) (r := r) (hΦ.comp hτm)
  have h2 := integral_map_periodicExtension_chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) (r := r) hΦ
  have h3 : ∫ F, Φ (translateField v 2 F) ∂(((chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) pauli w
      ρ M (cubicBackground (fun _ : Fin 3 ↦ n) 1) r).map (fieldStrength _ r 1)).map
        (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2)) =
      ∫ F, Φ F ∂(((chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ n) 1) r).map (fieldStrength _ r 1)).map
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2)) := by
    rw [← integral_map hτm.aemeasurable hΦ.aestronglyMeasurable, hmp.map_eq]
  have e := h1.symm.trans (h3.trans h2)
  exact mul_left_cancel₀ (inv_ne_zero hZ.ne') e

/-- **The translation by `e₃` at the odd side `n = 73`** (the instance of
`integral_photonFermionWeight_cubicProjHom_translateField` used before the third fold, at `w = 1`,
`ρ = 0`, for every measurable observable). -/
theorem integral_photonFermionWeight_cubicProjHom_seventyThree_translateField_single_two {r : ℝ}
    (hr : 0 < r) (M : ℝ) {Φ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli (fun _ ↦ 1) 0 M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c *
        Φ (translateField (Pi.single 2 1) 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 73) 2 (fieldStrength _ r 1 c))) =
      ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli (fun _ ↦ 1) 0 M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c *
        Φ (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 73) 2 (fieldStrength _ r 1 c)) :=
  integral_photonFermionWeight_cubicProjHom_translateField hr (fun _ ↦ one_ne_zero)
    (by norm_num) M 73 (Pi.single 2 1) hΦ

end AbelianGauge
