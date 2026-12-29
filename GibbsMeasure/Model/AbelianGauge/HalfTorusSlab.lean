/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellTorus
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianDomination
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional

/-!
# The half-cell torus functional on the time-slice torus

The rectangular torus `∏ ν, ℤ/(K ν p)` read along a coordinate direction `μ` is the time-slice
torus `ℤ/(K μ p) × Y`, `Y = ∏_{ν ≠ μ} ℤ/(K ν p)` (`sliceIsometry`), with the antiperiodic
background pulled back to the slab background with the seam at the time `-1`
(`pullbackLinkField_sliceIsometry_cubicBackground`). This file writes the unnormalized functional
of the Pauli chamber weight (`halfTorusFunctional`) of a scalar observable `G` of the field strength
as the chamber functional of the time-slice torus, in any unitary spin frame `V`
(`ofReal_halfTorusFunctional_eq_chamberFunctional`): with the doubled spins `γ = diag(σ, -σ)`,

`Z_K[G] = Z_{ℤ/(K μ p) × Y}[G ∘ (φ*)⁻¹]`,

`φ*` the oriented pullback of the plaquette fields along `sliceIsometry`
(`LatticeIsometry.pullbackEquiv`), with the spins `V⋆ γ V`. This is the entry point of the slab
trace formula of the time-slice torus (`chamberFunctional_heights_eq_tsum_inner_slabOp`), with
`V` the frame in which the time spin matrix is diagonal.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-trace`.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §3.1, §4.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

section Frame

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)

/-- **A unitary change of the spin frame does not change the functional of scalar integrands**:
`Z_{V⋆ γ V}[g] = Z_γ[g]`, the chamber determinant being invariant (`det_chamberDirac_conj`). -/
theorem chamberFunctional_algebraMap_conj (V : unitaryGroup s ℂ)
    (g : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p (fun μ ↦ star (V : Matrix s s ℂ) * γ μ * (V : Matrix s s ℂ)) w ρ M τ r
        (fun c ↦ algebraMap ℂ _ (g c)) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ algebraMap ℂ _ (g c)) := by
  rw [chamberFunctional_algebraMap, chamberFunctional_algebraMap]
  simp only [det_chamberDirac_conj]

end Frame

section Slice

variable (p : ℕ) (K : Fin 3 → ℕ) [∀ ν, NeZero (K ν * p)] (μ : Fin 3)

/-- **The half-cell torus functional on the time-slice torus**: for a measurable scalar observable
`G` of the field strength and a unitary spin frame `V`,
`Z_K[G] = Z_{ℤ/(K μ p) × Y}[G ∘ (φ*)⁻¹]` with the spins `V⋆ diag(σ, -σ) V` and the slab
background with the seam at `-1`, `φ = sliceIsometry` and `φ*` the oriented pullback of the
plaquette fields. -/
theorem ofReal_halfTorusFunctional_eq_chamberFunctional
    [LinearOrder (((ZMod ((fun ν ↦ K ν * p) μ) × SliceSpace (fun ν ↦ K ν * p) μ) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (w : Fin 4 → ℝ) (ρ M : ℝ) {r : ℝ} (hr : 0 < r) (V : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ)
    (G : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ) :
    ((halfTorusFunctional p K w ρ M r G : ℝ) : ℂ) =
      chamberFunctional (timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ))
          (sliceSteps (fun ν ↦ K ν * p) μ))
        (fun ν ↦ star (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
          fromBlocks (Matrix.pauli ν) 0 0 (-Matrix.pauli ν) * (V : Matrix (Fin 2 ⊕ Fin 2) _ ℂ))
        w ρ M (slabBackground (sliceBackground (fun ν ↦ K ν * p) μ) (-1)) r
        (fun c ↦ algebraMap ℂ _ (G (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm
          (fieldStrength _ r 1 c)))) := by
  let : LinearOrder (((∀ i, ZMod (K i * p)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨S, S', hSS', hS⟩ := exists_spinIntertwiner_fromBlocks
    (σ := Matrix.pauli) Matrix.pauli_mul_add_pauli_mul
    (sliceIsometry (fun ν ↦ K ν * p) μ).signedPerm
  rw [chamberFunctional_algebraMap_conj, ← pullbackLinkField_sliceIsometry_cubicBackground,
    chamberFunctional_algebraMap_pullbackConfig (sliceIsometry (fun ν ↦ K ν * p) μ) w ρ M _ hr
      hSS' hS,
    chamberFunctional_algebraMap_fromBlocks _ _ _ _ _ _ Matrix.isHermitian_pauli,
    halfTorusFunctional, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only [fieldStrength_pullbackConfig]
  rw [← LatticeIsometry.coe_pullbackEquiv (R := ℝ), LinearEquiv.symm_apply_apply]
  push_cast
  rfl

end Slice

end AbelianGauge
