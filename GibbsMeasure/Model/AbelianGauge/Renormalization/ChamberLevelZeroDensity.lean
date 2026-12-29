/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroOperators
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockDensity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity

/-!
# The level-zero input density (a definition under review)

The input density of the renormalisation step at level zero, QED3.tex 31a47c5
eq:rg-step-input-density (l.10650–10658) at `k = 0`: the chamber space `𝒱_0 = 𝒮^ch(1, ℓ)` with
mode measure `1/48` (l.10244–10251), `𝒟_0(B) = D_B + μ` (l.10265–10271), identity field maps
(l.10630), the chamber mass pairing `48⁻¹ Σ ψ̄ψ` (l.10645–10646), `𝓔 = 0` (l.12699), the weighted
Berezin functional (l.7934–7946) and the reference at the boundary character `A_χ`.

The definition `AbelianGauge.chamberLevelZeroDensity` is a normalisation reading, with three
companions:

* `AbelianGauge.chamberLevelZeroDensity_eq_smul_gaussianDensity`: the element is
  `48^{|I|}` times the printed density, written inline;
* `AbelianGauge.berezin_val_chamberLevelZeroDensity`: its counting Berezin integral is
  `e^c det(D_0(B) + m) / det D_0(A_χ)`, the printed `y_0^x` (the weights `1/48` cancel);
* `AbelianGauge.isUnit_det_chamberLevelZeroDensity_reference`: the reference determinants are
  units at the printed data, `μ > 0` and every real character.

Every statement typed on this definition is guarded, on a definition under review.

## References

* QED3.tex 31a47c5: eq:rg-step-input-density l.10650–10658; l.10244–10272; l.10626–10660;
  l.7930–7948; thm:rgnl-current-step at level zero l.12728–12742.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- NORMALISATION READING. QED3.tex 31a47c5 eq:rg-step-input-density
l.10650–10658 at k = 0, with l.10244–10251, l.10630, l.10645–10647, l.7932–7946, l.10683–10685
and the print's own statement of the two conventions, l.1443–1460 ('∫dΨ := 48^{192V}∫_𝕋 … The
factor 48^{192V} cancels the weighted determinant factor'): chamberLevelZeroDensity is the density
of the level-zero functional with respect to the carrier's COUNTING Berezin form. As an element it
is 48^{|I|} times the printed 𝓕_0^x, |I| = 192·T³ the number of chamber modes
(chamberLevelZeroDensity_eq_smul_gaussianDensity); its counting Berezin integral is the printed
weighted integral y_0^x = e^{c} det(D_0(B) + m)/det D_0(A_χ) (berezin_val_chamberLevelZeroDensity).
With it the level-zero transform is stepTransform at c_0 = 1 and the step has no additional vacuum
normalization, as printed (l.12862–12865). READING: the reference at the boundary character A_χ;
D_0(B) = Σ_i Δ_i(e^{iqB}) + μ on the chamber modes. It is not the printed element: a statement
that names 𝓕_0^x as an element, and not through ∫dΨ or T_0^x, carries the factor.

**The level-zero input density** (QED3.tex 31a47c5 eq:rg-step-input-density l.10650–10658 at
`k = 0`): on the chamber modes `ChamberSite T × (Fin 2 ⊕ Fin 2)` of the level-zero torus
`(ℤ/T)³`, in the Lean normalisation,
`(det (48⁻¹ D_0(A_χ)))⁻¹ exp {-⟨Ψ̄, 48⁻¹ (D_0(A + C + A_χ) + m) Ψ⟩ - ε^v T³ + Σ_{X ∈ Pol} 𝔓(X, C)}`,
with `D_0(B) = Σᵢ Δᵢ(e^{iqB}) + μ` at unit mesh (`bondDifferenceC` at the printed data
`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`, `ρ`), `n_0 = T³`, the photon field
`H_0^ph A = A` (identity field maps, l.10630), the reference at the boundary character `A_χ`
(`chamberSeamField`), `𝓔 = 0` at level zero (l.12699) and the mass `m` in the chamber pairing
`48⁻¹ Σ ψ̄ψ` (l.10645–10646). The printed kinetic pairing `⟨Ψ̄, D Ψ⟩_{1/48}` has the matrix
`48⁻¹ D` (l.7934–7940). -/
def chamberLevelZeroDensity (ρ μ : ℝ) (T : ℕ) [NeZero T] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    WeightedEven (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 :=
  WeightedEven.gaussianDensity 1
    ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i + (μ : ℂ) • 1))
    ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ))
        i + ((μ : ℂ) + m) • 1))
    (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) 0

/-- **The normalisation factor of the level-zero density**:
`chamberLevelZeroDensity` is `48^{|I|}`, `|I| = card (ChamberSite T × (Fin 2 ⊕ Fin 2))`, times
the printed density `(det D_0(A_χ))⁻¹ exp {-⟨Ψ̄, D_0(B) + m Ψ⟩_{1/48} - ε^v T³ + Σ 𝔓}` (QED3.tex
31a47c5 eq:rg-step-input-density l.10650–10658 at `k = 0`), written with the Gaussian density at
the reference `D_0(A_χ)` without the weight `48⁻¹`. -/
theorem chamberLevelZeroDensity_eq_smul_gaussianDensity (ρ μ : ℝ) (T : ℕ) [NeZero T] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C =
      (48 : ℂ) ^ Fintype.card (ChamberSite T × (Fin 2 ⊕ Fin 2)) •
        WeightedEven.gaussianDensity 1
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i + (μ : ℂ) • 1)
          ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ)) i +
              ((μ : ℂ) + m) • 1))
          (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) 0 := by
  rw [chamberLevelZeroDensity, WeightedEven.gaussianDensity, WeightedEven.gaussianDensity,
    smul_smul, Matrix.det_smul, mul_inv, inv_pow, inv_inv, mul_assoc]

/-- **The determinant does not depend on the decidable equality of the indices.** -/
theorem det_eq_det_of_decidableEq {κ : Type*} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (M : Matrix κ κ ℂ) : @Matrix.det κ i₁ _ ℂ _ M = @Matrix.det κ i₂ _ ℂ _ M := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  rfl

/-- **A common scalar of the two determinants of a density cancels**: for `a ≠ 0`,
`(det (a D₀))⁻¹ c det (a D) = c det D / det D₀` (also when `det D₀ = 0`). -/
theorem inv_det_smul_mul_det_smul {κ : Type*} [Fintype κ] [DecidableEq κ] {a : ℂ} (ha : a ≠ 0)
    (c : ℂ) (D₀ D : Matrix κ κ ℂ) :
    (a • D₀).det⁻¹ * c * (a • D).det = c * D.det / D₀.det := by
  rw [Matrix.det_smul, Matrix.det_smul, mul_inv, div_eq_mul_inv]
  have h : (a ^ Fintype.card κ)⁻¹ * a ^ Fintype.card κ = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
  linear_combination (c * D.det * D₀.det⁻¹) * h

/-- **The counting Berezin integral of the level-zero density** (QED3.tex 31a47c5
l.7934–7946, l.12715 at `k = 0`): with `c = -ε^v T³ + Σ_{X ∈ Pol} 𝔓(X, C)`,
`∫ dΨ chamberLevelZeroDensity = e^c det(D_0(A + C + A_χ) + m) / det D_0(A_χ)`: the printed
`y_0^x`, the weights `48⁻¹` of the two determinants cancelling. -/
theorem berezin_val_chamberLevelZeroDensity (ρ μ : ℝ) (T : ℕ) [NeZero T] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    berezin (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C)) =
      Complex.exp (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ)) i +
            ((μ : ℂ) + m) • 1).det /
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
            (μ : ℂ) • 1).det := by
  rw [chamberLevelZeroDensity, WeightedEven.berezin_val_gaussianDensity, berezinDensity]
  simp only [map_zero, NormedSpace.exp_zero, map_one, mul_one]
  rw [berezin_exp_gaussianForm]
  exact (congrArg (fun d ↦ _ * d) (det_eq_det_of_decidableEq _ _ _)).trans
    (inv_det_smul_mul_det_smul (a := (48 : ℂ)⁻¹) (by norm_num) _ _ _)

/-- **The reference determinants of the level-zero density are units** (QED3.tex 31a47c5
prop:rg-step-real-inverses l.10301–10302, "including the
determinants on the chamber space `𝒱_0`"): at the printed data, `ρ > 0`, `μ > 0`, every charge and
every real character, on the level-zero torus `(ℤ/L N)³`, `det D_0(A_χ)` and
`det (48⁻¹ D_0(A_χ))` (the reference of `chamberLevelZeroDensity`) are units
(`isUnit_det_levelZero_chamberSeamField`). -/
theorem isUnit_det_chamberLevelZeroDensity_reference {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L]
    (N : ℕ) [NeZero N] {μ : ℝ} (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    IsUnit (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L * N) αχ)) i +
          (μ : ℂ) • 1).det ∧
      IsUnit ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L * N) αχ)) i +
          (μ : ℂ) • 1)).det := by
  have hγ : ∀ μ, (chamberGamma μ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have h := (isUnit_det_levelZero_chamberSeamField hγ (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ.le L N hμ q αχ).1
  refine ⟨h, ?_⟩
  rw [Matrix.det_smul]
  exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (by norm_num))).mul h

end AbelianGauge
