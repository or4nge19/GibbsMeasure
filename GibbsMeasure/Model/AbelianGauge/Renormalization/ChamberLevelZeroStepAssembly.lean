/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepIntegration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepAssembly
public import GibbsMeasure.Mathlib.Analysis.Matrix.DetResolvent

/-!
# The photon-box assembly of the step at level zero and the substituted fields

Route step A3 of `thm:rgnl-current-step` at `k = 0`, the ζ-assembly (QED3.tex 31a47c5
eq:rg-step-block-transformation l.10666–10685 and the proof of prop:rg-step-density-identity
l.10828–10849 at `k = 0`; l.12730–12741), and the identification of the substituted fields of the
block integration with `Ψ^f = Ψ^c + Γ_0(𝒯) W`, `Ψ̄^f = Ψ̄^c + W̄` (l.10723–10729, at `k = 0`
l.10989–10995). NEW statements, the level-zero twins of
`exists_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral` (which needs
`1 ≤ k` and the invertibility of `F_∞` and `K_k`): at level zero the density is
`chamberLevelZeroDensity` on the `192 n_0` chamber modes and the only premise is `hF`, `F_0`
invertible at the given background: a PREMISE, not discharged (the print derives the invertibility
on its domain, "`Γ_0(B)` exists for `k = 0`", l.10341–10345; here it is assumed at the given
data).

* `ExteriorAlgebra.inl_comp_pairMap_add_inr_comp_smul_pairMap_single_zero`,
  `ExteriorAlgebra.inl_comp_pairMap_add_inr_comp_smul_pairMap_single_one`: the images of the
  integrated generators under a substitution `inl ∘ pairMap A A' + inr ∘ c • pairMap X Y`.
* `AbelianGauge.inl_comp_pairMap_inv_smul_terminalFineMaps_add_inr_single_zero`,
  `AbelianGauge.inl_comp_pairMap_inv_smul_terminalFineMaps_add_inr_single_one` (the field
  identification): the substitution of the level-zero block integration
  (`val_blockIntegral_chamberLevelZeroDensity`) sends `Ψ_v` to
  `∑_u (48 F_0⁻¹)_{vu} W_u + c ∑_z (b_L F_0⁻¹ 𝒜_0♯)_{vz} Ψ'_z` and `Ψ̄_v` to
  `W̄_v + c ∑_z H̄_{vz} Ψ̄'_z`: `Ψ^f = Ψ^c + Γ W`, `Ψ̄^f = Ψ̄^c + W̄` with
  `Ψ^c = c b_L F_0⁻¹ 𝒜_0♯ Ψ'`, `c = L⁻¹` ("each field by `L⁻¹`", l.10863–10864) and the counting
  `Γ = 48 F_0⁻¹`. READING: the print writes `Γ_0(𝒯) = F_0(𝒯)⁻¹` with the identity measure in
  `W` of "mode measure `1/48`" and
  "two-point kernel `48` times the identity matrix of the modes" (l.10990–10995); the carrier's
  counting generators carry that `48` in `Γ`. That `Ψ^c` is the outgoing inserted field `ψ'_L`
  (l.10989) is NOT stated here.
* `AbelianGauge.exists_blockTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral`
  (the ζ-assembly at a background `B`): for every family `A(ζ)` of photon fields on a measurable
  set `S`, the block transformation of the level-zero densities at `A(ζ)` with the averages of
  `B` is `e^c det F_0(B) / det D_0(A_χ)` times `exp(-⟨Ψ̄', D_1(B) Ψ'⟩) ∫_S Φ`, `Φ(ζ)` the
  fluctuation integral of `val_blockIntegral_chamberLevelZeroDensity` at `A(ζ)`.
* `AbelianGauge.exists_stepTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral` (the
  ζ-assembly at the step): `T_0^x` of the level-zero densities at the photon block fields
  `A_0(ζ)` (the left side of `(EX₀)`) is the same factor at `B = 𝒯 + A_χ` times
  `exp(-⟨Ψ̄', D_1(𝒯') Ψ'⟩) ∫_{Box_0} Φ dμ_I`, `D_1(𝒯')` the operator of the OUTPUT density.

No integrability of the densities on the box is assumed or proved here (the scalar and the outgoing
Gaussian leave the integral because `exp g` is a unit).

## References

* QED3.tex 31a47c5: l.10341–10345, eq:rg-step-block-transformation l.10666–10685,
  prop:rg-step-density-identity l.10707–10763, proof l.10812–10850, eq:rg-step-first-exponent
  l.10979–10995, l.12730–12741.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace ExteriorAlgebra

section Substitution

variable {R κ κ' : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- **The image of an integrated generator under a substitution of the fluctuation integral**:
`inl ∘ pairMap A A' + inr ∘ c • pairMap X Y` sends `ψ_v` to
`(∑_u A_{uv} W_u, c ∑_z X_{zv} ψ'_z)`. -/
theorem inl_comp_pairMap_add_inr_comp_smul_pairMap_single_zero (A A' : Matrix κ κ R)
    (X Y : Matrix κ' κ R) (c : R) (v : κ) :
    (LinearMap.inl R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ pairMap A A' +
        LinearMap.inr R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ (c • pairMap X Y))
        (Pi.single (toLex (v, 0)) 1) =
      (∑ u, A u v • Pi.single (toLex (u, 0)) 1,
        c • ∑ z, X z v • Pi.single (toLex (z, 0)) 1) := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, pairMap_single_zero,
    LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]

/-- **The image of a barred integrated generator under a substitution of the fluctuation
integral**: `inl ∘ pairMap A A' + inr ∘ c • pairMap X Y` sends `ψ̄_v` to
`(∑_u A'_{uv} W̄_u, c ∑_z Y_{zv} ψ̄'_z)`. -/
theorem inl_comp_pairMap_add_inr_comp_smul_pairMap_single_one (A A' : Matrix κ κ R)
    (X Y : Matrix κ' κ R) (c : R) (v : κ) :
    (LinearMap.inl R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ pairMap A A' +
        LinearMap.inr R (κ ×ₗ Fin 2 → R) (κ' ×ₗ Fin 2 → R) ∘ₗ (c • pairMap X Y))
        (Pi.single (toLex (v, 1)) 1) =
      (∑ u, A' u v • Pi.single (toLex (u, 1)) 1,
        c • ∑ z, Y z v • Pi.single (toLex (z, 1)) 1) := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, pairMap_single_one,
    LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]

end Substitution

end ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Fields

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- **The substituted field `Ψ^f = Ψ^c + Γ W` of the level-zero block integration** (QED3.tex
31a47c5 l.10723–10729 and l.10989–10991 at `k = 0`): the substitution
`inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ c • pairMap Hᵀ H̄ᵀ` of
`val_blockIntegral_chamberLevelZeroDensity` (`F = R + b Q'Q` the terminal fine operator, at
level zero `F_0 = D_0(B) + b_L 𝒜_0♯ 𝒜_0`, `H = b F⁻¹ Q'`) sends the integrated generator `Ψ_v` to
`∑_u (48 F⁻¹)_{vu} W_u + c ∑_z (b F⁻¹ Q')_{vz} Ψ'_z`: `Ψ^f = Γ W + Ψ^c` with the counting
`Γ = 48 F⁻¹` (READING of the print's `Γ_0 = F_0⁻¹` and its kernel `48` times the identity,
l.10990–10995) and `Ψ^c = c b F⁻¹ Q' Ψ'` (at `c = L⁻¹`, `b = b_L`: `b_L Γ_0 𝒜_0♯ Ψ'_L`,
eq:rg-step-mean-fields l.10477–10479). No invertibility is needed (`(c A)⁻¹ = c⁻¹ A⁻¹` for
`c ≠ 0`). -/
theorem inl_comp_pairMap_inv_smul_terminalFineMaps_add_inr_single_zero (R : Matrix ι ι ℂ)
    (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ) (b : ℝ) (Hb : Matrix ι κ ℂ) (c : ℂ) (v : ι) :
    (LinearMap.inl ℂ (ι ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ) ∘ₗ
        pairMap (((48 : ℂ)⁻¹ • ChamberDirac.terminalFineMaps R Q Q' b)⁻¹ᵀ) 1 +
      LinearMap.inr ℂ (ι ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ) ∘ₗ
        (c • pairMap (ChamberDirac.terminalFieldMaps R Q Q' b)ᵀ Hbᵀ))
        (Pi.single (toLex (v, 0)) 1) =
      (∑ u, ((48 : ℂ) • (ChamberDirac.terminalFineMaps R Q Q' b)⁻¹) v u •
          Pi.single (toLex (u, 0)) 1,
        c • ∑ z, ((b : ℂ) • ((ChamberDirac.terminalFineMaps R Q Q' b)⁻¹ * Q')) v z •
          Pi.single (toLex (z, 0)) 1) := by
  rw [ExteriorAlgebra.inl_comp_pairMap_add_inr_comp_smul_pairMap_single_zero,
    Matrix.inv_smul_of_ne_zero _ (by norm_num : (48 : ℂ)⁻¹ ≠ 0), inv_inv]
  rfl

/-- **The substituted field `Ψ̄^f = Ψ̄^c + W̄` of the level-zero block integration** (QED3.tex
31a47c5 l.10728 at `k = 0`): the same substitution sends the barred integrated generator `Ψ̄_v`
to `W̄_v + c ∑_z H̄_{vz} Ψ̄'_z`. -/
theorem inl_comp_pairMap_inv_smul_terminalFineMaps_add_inr_single_one (R : Matrix ι ι ℂ)
    (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ) (b : ℝ) (Hb : Matrix ι κ ℂ) (c : ℂ) (v : ι) :
    (LinearMap.inl ℂ (ι ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ) ∘ₗ
        pairMap (((48 : ℂ)⁻¹ • ChamberDirac.terminalFineMaps R Q Q' b)⁻¹ᵀ) 1 +
      LinearMap.inr ℂ (ι ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ) ∘ₗ
        (c • pairMap (ChamberDirac.terminalFieldMaps R Q Q' b)ᵀ Hbᵀ))
        (Pi.single (toLex (v, 1)) 1) =
      (Pi.single (toLex (v, 1)) 1, c • ∑ z, Hb v z • Pi.single (toLex (z, 1)) 1) := by
  rw [ExteriorAlgebra.inl_comp_pairMap_add_inr_comp_smul_pairMap_single_one]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.transpose_apply]

end Fields

section LevelZero

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **The photon-box assembly at level zero, at a background** (QED3.tex 31a47c5
eq:rg-step-block-transformation l.10666–10685 with the proof of prop:rg-step-density-identity
l.10828–10849 at `k = 0`; route step A3, the ζ-assembly): on the level-zero torus
`T = L^0 (L N)`, at every background `B` where `F_0(B) = D_0(B) + b_L 𝒜_0♯ 𝒜_0` is invertible (a
PREMISE, not discharged: the print derives it on its domain, l.10341–10345), for every measure space
`(Ω, ν)`, measurable set `S` and family `A(ζ)` of real photon fields, the block transformation (`c_0
= 1`) of the level-zero densities `chamberLevelZeroDensity … (A(ζ), C)` with the averages `𝒜_0(±B)`,
the coefficient `b_L L³` and the outgoing fields `L⁻¹ Ψ'`, `L⁻¹ Ψ̄'` is
`e^{-ε^v T³ + Σ𝔓} det F_0(B) / det D_0(A_χ)` times `exp(-⟨Ψ̄', D_1(B) Ψ'⟩)` times `∫_S Φ dν`, where
`Φ(ζ)` is the fluctuation integral `∫ e^{-W̄ W} e^{𝓡(Ψ^f; ζ)}` of
`val_blockIntegral_chamberLevelZeroDensity` at `A(ζ)`. No integrability is assumed. The level-zero
twin of `exists_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral` (premises
`1 ≤ k`, `F_∞` and `K_k` invertible). -/
theorem exists_blockTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral {T : ℕ}
    [NeZero T] (hL : 1 < L) (h₀ : T = L * N) (hT : T = L ^ 0 * (L * N))
    (h : T = L ^ (0 + 1) * N) (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S)
    (A : Ω → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det) :
    ∃ Φ : Ω → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      (∀ ζ, WeightedEven.val _ 1 (Φ ζ) =
        berezinPartial (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
            ExteriorAlgebra.map (LinearMap.inl ℂ _
                (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
                pairMap (((48 : ℂ)⁻¹ • ChamberDirac.terminalFineMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (1 / (L : ℝ)))⁻¹ᵀ) 1 +
              LinearMap.inr ℂ (((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) _ ∘ₗ
                ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (1 / (L : ℝ)))ᵀ
                  (ChamberDirac.terminalFieldMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                  (1 / (L : ℝ)))ᵀ))
            (WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1
              ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A ζ l : ℂ)) + C +
                  chamberSeamField T αχ)) i + ((μ : ℂ) + m) • 1) -
                (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1))))))) ∧
      WeightedEven.blockTransform 1 1 1 ν S
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 (A ζ) C) =
      (Complex.exp (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
          (ChamberDirac.terminalFineMaps
            (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
              fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
              fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
            (1 / (L : ℝ))).det /
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
              (μ : ℂ) • 1).det) •
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
          (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B)
          (chamberSitePhase L (0 + 1) q B))) *
          ∫ ζ in S, Φ ζ ∂ν) := by
  refine ⟨fun ζ ↦ @id (WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ
    Fin 2)) 1) ⟨_, WeightedEven.berezinPartial_exp_gaussianForm_mul_map_mem_even 1 1
      (LinearMap.inl ℂ _
        (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
        pairMap (((48 : ℂ)⁻¹ • ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
          (1 / (L : ℝ)))⁻¹ᵀ) 1 +
      LinearMap.inr ℂ (((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) _ ∘ₗ
        ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
          (1 / (L : ℝ)))ᵀ
          (ChamberDirac.terminalFieldMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
            fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
          (1 / (L : ℝ)))ᵀ))
      (NormedSpace.exp (WeightedEven.gaussianFormEven 1
      ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A ζ l : ℂ)) + C +
          chamberSeamField T αχ)) i + ((μ : ℂ) + m) • 1) -
        (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1))))
    ⟩, fun ζ ↦ WeightedEven.val_mk _ _ _ _, ?_⟩
  refine WeightedEven.blockTransform_one_eq_smul_exp_mul_setIntegral 1 1 ν hS _ _ _ _ _ _ _ _ _
    fun ζ _ ↦ ?_
  apply WeightedEven.val_injective
  rw [val_blockIntegral_chamberLevelZeroDensity L N hL h₀ hT h ρ μ q αχ εv m Pol 𝔓 (A ζ) C B hF,
    WeightedEven.val_smul_exp_gaussianFormEven_mul]
  congr 2

/-- **The photon-box assembly of the step at level zero** (QED3.tex 31a47c5
eq:rg-step-block-transformation l.10666–10685, proof of prop:rg-step-density-identity
l.10780–10849 at `k = 0`; eq:rgnl-exact-step l.12702–12706 and l.12730–12741; route steps A2 and
A3 at `k = 0`): at the step data of `(EX₀)` (the level-zero torus `T₀ = L^0 (L N)`, the chamber
blocks, the block phases `χ₀`, `b_L = 1/L`, the outgoing phases at the `L`-spaced sites, the box
`Box_0 = [-p₀, p₀]^{…}` with the unnormalised `μ_I`), the step transformation of the level-zero
densities at the photon block fields `A_0(ζ)` and `𝒞'_L` is
`e^{-ε^v n_0 + Σ𝔓} det F_0(𝒯 + A_χ) / det D_0(A_χ)` times `exp(-⟨Ψ̄', D_1(𝒯') Ψ'⟩)` times
`∫_{Box_0} Φ dμ_I`, with `D_1(𝒯')` the coarse operator of the OUTPUT density on
`(ℤ/L L^0 N)³` (charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`) and `Φ(ζ)` the fluctuation
integral at the photon field `𝒜 + 𝒵(ζ) = L^{1/2} H_1^ph A' + Sq_0 ζ` (the names `A`, `C`, `B` are
bound to the step's fields by the equations `hA`, `hC`, `hB`). Label RV124-i (review RV124,
coordinator ruling 48), verbatim: "the ζ-assembly of T_0^x at the step data. PREMISE hF (F₀(𝒯+A_χ)
invertible): the print derives it on the domain (l.10341–10345); here assumed at the given
(A', 𝒞'), witnessed at A' = 0, 𝒞' = 0 only. Integrability of ζ ↦ Φ(ζ) on the box is not stated
(print l.10703–10705); without it both sides are the junk value." (Witness at `A' = 0`, `𝒞' = 0`:
`isUnit_det_terminalFineMaps_levelZero_chamberSeamField`.) Proof: route step A2 at `k = 0`
(`stepTransform_chamberLevelZeroDensity_eq_blockTransform`), the assembly at a background and
`coarseOperatorC_step` at `k = 0`. -/
theorem exists_stepTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral (hL : 1 < L)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h₁ : L * N = L ^ 0 * (L * N))
    (h₂ : towerSize L N 1 = L ^ 0 * (L * N)) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (A : ((Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℝ)
    (hA : A = fun ζ l ↦ (L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L N 1 A') l +
      linkTransport h₁ (chamberBlockFluctuation L N 0 bE ζ) l)
    (C : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hC : C = (connectionScale L (L ^ 0) N (C', 0)).1)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det) :
    ∃ Φ : ((Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) →
        WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      (∀ ζ, WeightedEven.val _ 1 (Φ ζ) =
        berezinPartial (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
            ExteriorAlgebra.map (LinearMap.inl ℂ _
                (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
                pairMap (((48 : ℂ)⁻¹ • ChamberDirac.terminalFineMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (1 / (L : ℝ)))⁻¹ᵀ) 1 +
              LinearMap.inr ℂ (((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                _ ∘ₗ
                ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (1 / (L : ℝ)))ᵀ
                  (ChamberDirac.terminalFieldMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                  (1 / (L : ℝ)))ᵀ))
            (WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1
              ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N)))
                chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A ζ l : ℂ)) + C +
                  chamberSeamField (L ^ 0 * (L * N)) αχ)) i + ((μ : ℂ) + m) • 1) -
                (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N)))
                  chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1))))))) ∧
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
          (fun x ↦ chamberStepBlockPhase L 0 N q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 N q A')
          (fun ζ ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
            (linkTransport h₁ (chamberBlockField L N 0 bE A' ζ))
            (connectionScale L (L ^ 0) N (C', 0)).1) =
      (Complex.exp (-(εv * ((L ^ 0 * (L * N) : ℕ) : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
          (ChamberDirac.terminalFineMaps
            (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
              fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
              fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
            (1 / (L : ℝ))).det /
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
              (μ : ℂ) • 1).det) •
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
          (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (0 + 1) N hT' A' + C' +
              chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
          ∫ ζ in (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀), Φ ζ ∂(Measure.pi
            fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
              ProbabilityTheory.gaussianReal 0 1)) := by
  subst hA hC hB
  have key := exists_blockTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral L N hL h₀
    rfl h ρ μ q αχ εv m Pol 𝔓 (S := Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
    (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
      ProbabilityTheory.gaussianReal 0 1) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    (fun ζ l ↦ (L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L N 1 A') l +
      linkTransport h₁ (chamberBlockFluctuation L N 0 bE ζ) l)
    (connectionScale L (L ^ 0) N (C', 0)).1 _ hF
  rw [stepTransform_chamberLevelZeroDensity_eq_blockTransform L N ρ μ q αχ εv m Pol 𝔓 bE p₀ A' C'
      h₀ h₁ h₂ h,
    coarseOperatorC_step L 0 N (0 + 1) hT' h e chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ _ _ _ q αχ
      A' C']
  exact key

end LevelZero

end AbelianGauge
