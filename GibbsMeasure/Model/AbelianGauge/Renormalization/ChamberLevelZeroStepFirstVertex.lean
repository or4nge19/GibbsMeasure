/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepAssembly
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityStep
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# The first vertex of the step at level zero

QED3.tex 31a47c5, proof of thm:rgnl-current-step at `k = 0`, l.12785–12787: "At zero the explicit
first vertex gives this same identity with the chamber pairing: `D_0(B) = D_B + μ` and the mass
form has no connection dependence" — the level-zero case of eq:rgnl-first-contour-evaluation
(l.12780–12784), with the first-step vertex `𝒱_0` of eq:rg-step-first-vertex (l.10999–11009) and
its evaluation prop:rg-step-first-vertex (l.11018–11026), and the level-zero fluctuation exponent
eq:rg-step-first-exponent (l.10979–10995). NEW statements at the step's chamber data (the `k ≥ 1`
twin is lane C9's route step B2,
`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep`, a reduction on
its premise `h𝒴`).

* `AbelianGauge.linkPhaseC_add`: `e^{iq(B + Z)} = e^{iqB} e^{iqZ}`.
* `AbelianGauge.sum_map_firstVertex_levelZero_eq_map_gaussianForm` (l.12785–12787): for every
  evaluation `ev_f = map φ` that sends the vertex's ordinary generators to the substituted fields
  `Ψ^f`, `Ψ̄^f` of a substitution `σ` and its pair generators to the covariant differences of the
  last bond, the cube sum of the evaluated vertices `𝒱_0(Z, □)` (site measure `1/48`) is
  `σ_* gaussianForm(48⁻¹ (D_{B + Z} - D_B))`, i.e. `-⟨Ψ̄^f, (D_{B+Z} - D_B) Ψ^f⟩^ch` in the
  chamber pairing (the masses `μ`, `m` cancel in the connection difference).
* `AbelianGauge.levelZeroFluctuationMatrix_eq`: the matrix of the fluctuation exponent of the
  level-zero block integration (`val_blockIntegral_chamberLevelZeroDensity`) is the connection
  difference at `Z = A + C + A_χ - B` plus the mass term `48⁻¹ m`.
* `AbelianGauge.map_gaussianForm_levelZeroFluctuation_eq_sum_map_firstVertex_add` (the exponent,
  eq:rg-step-first-exponent read in the carrier's generators): after the substitution, the
  fluctuation exponent is the evaluated first vertex plus `σ_* gaussianForm(48⁻¹ m)`, the mass
  form `-m ⟨Ψ̄^f, Ψ^f⟩^ch`. The print splits the mass form further into
  `-m(⟨Ψ̄^f, Ψ^f⟩^ch - ⟨Ψ̄^c, Ψ^c⟩^ch)` and the `W`-free `-m ⟨Ψ̄^c, Ψ^c⟩^ch`; that split and the
  identification `Ψ^c = ψ'_L` (l.10989) are NOT stated here.

NOT REACHED here (weaker than the print, said first): the level-zero premises of the chain from
the exponent to the fluctuation logarithm `E_0^#` — `h𝒴₀`, the identity `ev ∑_Y F_0(Y) = V_0^x`
for lane C9's level-zero finite activity `levelZeroFiniteActivity` (the level-zero twin of B2),
and `hFb₀`, the bound eq:rgnl-F-bound (l.11824) of `F_0` — are not stated.

## References

* QED3.tex 31a47c5: l.10979–10995, l.10999–11053, l.12780–12787.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **The complex link field of a sum of connections is the product**: `e^{iq(B + Z)} =
e^{iqB} e^{iqZ}`. -/
theorem linkPhaseC_add {n : ℕ} {X : Type*} (q : ℝ)
    (B Z : LatticeGauge.LatticeLink X (Fin (n + 1)) → ℂ) :
    linkPhaseC q (B + Z) = linkPhaseC q B * linkPhaseC q Z := by
  funext b
  simp only [linkPhaseC, Pi.add_apply, Pi.mul_apply, mul_add, Complex.exp_add]

section LevelZero

variable {T : ℕ} [NeZero T]

/-- **The first vertex of the step at level zero, evaluated at the substituted fields** (QED3.tex
31a47c5 l.12785–12787, "At zero the explicit first vertex gives this same identity with the
chamber pairing: `D_0(B) = D_B + μ` and the mass form has no connection dependence"; the vertex
eq:rg-step-first-vertex l.10999–11009 and its evaluation l.11023–11026): on the level-zero torus,
for every linear map `φ` of the vertex's generators (`ψ, ψ̄` ordinary, `χ, χ̄` the pairs of the
last bond) and every substitution `σ` of the chamber generators into one module, with
`φ(ψ_a) = σ(Ψ_a) = Ψ^f_a`, `φ(ψ̄_a) = σ(Ψ̄_a) = Ψ̄^f_a` and
`φ(χ_{(x, β')}) = e^{iqB}(x) Ψ^f(x^{(l)}) - Ψ^f(x)`,
`φ(χ̄_{(x, α)}) = e^{-iqB}(x) Ψ̄^f(x^{(l)}) - Ψ̄^f(x)` (the covariant differences of the last bond
`l`), the cube sum of the evaluated first vertices `𝒱_0(Z, □)` at site measure `1/48`
is `σ_* gaussianForm(48⁻¹ (D_{B + Z} - D_B))` — `-⟨Ψ̄^f, (D_{B+Z} - D_B) Ψ^f⟩^ch`, the connection
difference of the chamber action, in which the masses cancel. Every complex `B`, `Z`; at the step
`B = 𝒯 + A_χ`, `Z = 𝒵(ζ)`. -/
theorem sum_map_firstVertex_levelZero_eq_map_gaussianForm (ρ q : ℝ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] {G : Type*} [LinearOrder G]
    (ψ ψb χ χb : ChamberSite T × (Fin 2 ⊕ Fin 2) → G) {E : Type*} [AddCommGroup E]
    [Module ℂ E] (φ : (G → ℂ) →ₗ[ℂ] E)
    (σ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (B Z : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hψ : ∀ a, φ (Pi.single (ψ a) 1) = σ (Pi.single (toLex (a, 0)) 1))
    (hψb : ∀ a, φ (Pi.single (ψb a) 1) = σ (Pi.single (toLex (a, 1)) 1))
    (hχ : ∀ x β', φ (Pi.single (χ (x, β')) 1) =
      bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x (Fin.last (2 + 1)) •
        σ (Pi.single (toLex ((chamberNeighbor (ZMod.torusCast T) x (Fin.last (2 + 1)), β'), 0))
          1) - σ (Pi.single (toLex ((x, β'), 0)) 1))
    (hχb : ∀ x α, φ (Pi.single (χb (x, α)) 1) =
      (bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x (Fin.last (2 + 1)))⁻¹ •
        σ (Pi.single (toLex ((chamberNeighbor (ZMod.torusCast T) x (Fin.last (2 + 1)), α), 1))
          1) - σ (Pi.single (toLex ((x, α), 1)) 1))
    {C : Type*} [Fintype C] [DecidableEq C] (cube : ChamberSite T → C) :
    ∑ c : C, ExteriorAlgebra.map φ (firstVertex (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ ψ ψb χ χb (48 : ℂ)⁻¹ (linkPhaseC q Z) {x | cube x = c}) =
      ExteriorAlgebra.map σ (gaussianForm ((48 : ℂ)⁻¹ •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (B + Z)) i -
        ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i))) := by
  have key := map_sum_firstVertex (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    ψ ψb χ χb (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i) (48 : ℂ)⁻¹
    (linkPhaseC q B) (linkPhaseC q Z) (ExteriorAlgebra.map φ)
    (fun a ↦ ι ℂ (σ (Pi.single (toLex (a, 0)) 1)))
    (fun a ↦ ι ℂ (σ (Pi.single (toLex (a, 1)) 1)))
    (fun a ↦ by simp only [gen, ExteriorAlgebra.map_apply_ι, hψ])
    (fun a ↦ by simp only [gen, ExteriorAlgebra.map_apply_ι, hψb])
    (fun x β' ↦ by simp only [gen, ExteriorAlgebra.map_apply_ι, hχ, map_sub, map_smul])
    (fun x α ↦ by simp only [gen, ExteriorAlgebra.map_apply_ι, hχb, map_sub, map_smul]) cube
  rw [key, ← linkPhaseC_add,
    chamberDiracC_eq_sum_bondDifferenceC _ _ _ _ sum_smul_bondDirection_standard,
    chamberDiracC_eq_sum_bondDifferenceC _ _ _ _ sum_smul_bondDirection_standard, gaussianForm]
  simp only [map_neg, map_sum, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, Matrix.smul_apply,
    smul_eq_mul, Finset.smul_sum, smul_smul]

omit [NeZero T] in
/-- **The matrix of the level-zero fluctuation exponent** (QED3.tex 31a47c5
eq:rg-step-first-exponent l.10979–10988, "The terms with `μ` and `m` cancel in the connection
difference of the actions; the second difference of interactions gives the displayed mass
term"): the matrix `48⁻¹ (D_0(A + C + A_χ) + m) - 48⁻¹ D_0(B)` of the fluctuation exponent of
`val_blockIntegral_chamberLevelZeroDensity` (`D_0(B) = Σᵢ Δᵢ(e^{iqB}) + μ`) is the connection
difference `48⁻¹ (D_{B + Z} - D_B)` at `Z = A + C + A_χ - B` plus `48⁻¹ m`. -/
theorem levelZeroFluctuationMatrix_eq (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℂ) (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C +
          chamberSeamField T αχ)) i + ((μ : ℂ) + m) • 1) -
      (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1) =
    (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (B + ((fun l ↦ (A l : ℂ)) + C +
          chamberSeamField T αχ - B))) i -
      ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i) + ((48 : ℂ)⁻¹ * m) • 1 := by
  rw [add_sub_cancel]
  simp only [smul_add, smul_sub, add_smul, smul_smul]
  abel

/-- **The level-zero fluctuation exponent at the substituted fields is the evaluated first vertex
plus the mass form** (QED3.tex 31a47c5 eq:rg-step-first-exponent l.10979–10995 with
l.12785–12787, in the carrier's counting generators): under every substitution `σ` and
evaluation `φ` as in `sum_map_firstVertex_levelZero_eq_map_gaussianForm`, the image of the
quadratic form of the fluctuation exponent of `val_blockIntegral_chamberLevelZeroDensity` is the
cube sum of the evaluated first vertices `𝒱_0(Z, □)` at `Z = A + C + A_χ - B` plus
`σ_* gaussianForm(48⁻¹ m)` (the mass form `-m ⟨Ψ̄^f, Ψ^f⟩^ch`). -/
theorem map_gaussianForm_levelZeroFluctuation_eq_sum_map_firstVertex_add (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] {G : Type*} [LinearOrder G]
    (ψ ψb χ χb : ChamberSite T × (Fin 2 ⊕ Fin 2) → G) {E : Type*} [AddCommGroup E]
    [Module ℂ E] (φ : (G → ℂ) →ₗ[ℂ] E)
    (σ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (C B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hψ : ∀ a, φ (Pi.single (ψ a) 1) = σ (Pi.single (toLex (a, 0)) 1))
    (hψb : ∀ a, φ (Pi.single (ψb a) 1) = σ (Pi.single (toLex (a, 1)) 1))
    (hχ : ∀ x β', φ (Pi.single (χ (x, β')) 1) =
      bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x (Fin.last (2 + 1)) •
        σ (Pi.single (toLex ((chamberNeighbor (ZMod.torusCast T) x (Fin.last (2 + 1)), β'), 0))
          1) - σ (Pi.single (toLex ((x, β'), 0)) 1))
    (hχb : ∀ x α, φ (Pi.single (χb (x, α)) 1) =
      (bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x (Fin.last (2 + 1)))⁻¹ •
        σ (Pi.single (toLex ((chamberNeighbor (ZMod.torusCast T) x (Fin.last (2 + 1)), α), 1))
          1) - σ (Pi.single (toLex ((x, α), 1)) 1))
    {Cc : Type*} [Fintype Cc] [DecidableEq Cc] (cube : ChamberSite T → Cc) :
    ExteriorAlgebra.map σ (gaussianForm ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2)
        (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ)) i +
          ((μ : ℂ) + m) • 1) -
      (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1))) =
    ∑ c : Cc, ExteriorAlgebra.map φ (firstVertex (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ ψ ψb χ χb (48 : ℂ)⁻¹
        (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ - B))
        {x | cube x = c}) +
      ExteriorAlgebra.map σ (gaussianForm (((48 : ℂ)⁻¹ * m) • 1)) := by
  rw [levelZeroFluctuationMatrix_eq ρ μ q αχ m A C B, gaussianForm_add, map_add,
    sum_map_firstVertex_levelZero_eq_map_gaussianForm ρ q ψ ψb χ χb φ σ B _ hψ hψb hχ hχb cube]

end LevelZero

end AbelianGauge
