/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalFiniteFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalAxisThreeFold

/-!
# The quotient presentation of the cubic torus at any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) writes the cubic torus `C(n)`
as `ℤ³ / nℤ³` carrying the three axis seams (the boundary characters `-1` on `n e_ν`); the
carrier's cubic chamber law lives on `(ℤ/n)³` (`cubicProjHom`) with the antiperiodic background
`cubicBackground`. The quotient isometry `cubicQuotientIsometry` identifies the two presentations
at every side `n`, odd included (the case `n = 2m`, at the level of the laws, is
`map_periodicExtension_chamberLaw_axisCoordSeams_eq`):

* `periodicExtension_pullback_cubicQuotientIsometry`: the periodic extension of a field pulled
  back to the quotient presentation is its periodic extension on `∏ᵢ ℤ/Nᵢ`;
* `pullbackLinkField_cubicQuotientIsometry_cubicBackground_one`: the pulled-back antiperiodic
  background of `(ℤ/n)³` is the product of the axis seams `x_ν mod n`;
* `integral_photonFermionWeight_cubicProjHom_eq_cubicTorus`: for every measurable observable `Φ` of
  the periodically extended field strength the unnormalized photon–fermion integrals of the two
  presentations agree; this is the presentation step of [LP1] `prop:fold-any-side` (the torus
  `C(n)` of the first fold, L4496–4503, is the cubic torus of `eq:sides-partition-comparison`,
  L4596–4600);
* `integral_photonFermionWeight_cubicProjHom_seventyThree_eq_cubicTorus`: the instance at the odd
  side `n = 73` of the printed scale.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §3.1 (lattice isometry covariance), §10
  (`prop:fold-any-side`).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The periodic extension of a field pulled back to the quotient presentation of the
rectangular torus** is its periodic extension on `∏ᵢ ℤ/Nᵢ` (`cellMap_cubicQuotientIsometry_mk`). -/
theorem periodicExtension_pullback_cubicQuotientIsometry {n : ℕ} (N : Fin (n + 1) → ℕ)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hΓ : (cubicProjHom N).ker = Γ) {k : ℕ}
    (u : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) k → ℝ) :
    periodicExtension (QuotientAddGroup.mk' Γ) k (pullback (cubicQuotientIsometry N hΓ).toFun
      (cubicQuotientIsometry N hΓ).dirs (cubicQuotientIsometry N hΓ).sign
        (fun μ ↦ cubicProjHom N (Pi.single μ 1)) k u) =
      periodicExtension (cubicProjHom N) k u := by
  funext c
  have ho : orientation (R := ℝ) (cubicQuotientIsometry N hΓ).dirs
      (cubicQuotientIsometry N hΓ).sign (c.dirs : Finset (Fin (n + 1))) = 1 :=
    orientation_refl_one _
  rw [periodicExtension_apply, periodicExtension_apply, LatticeIsometry.pullback_eq, ho, one_mul,
    QuotientAddGroup.mk'_apply, cellMap_cubicQuotientIsometry_mk]

/-- **The pulled-back antiperiodic background of `(ℤ/n)³` is the product of the three axis seams**
of `ℤ³ / nℤ³`, at every side `n` (`pullbackLinkField_cubicQuotientIsometry_cubicBackground`,
`axisCoordSeams_cubicTorus_linkEquiv`). -/
theorem pullbackLinkField_cubicQuotientIsometry_cubicBackground_one (n : ℕ) :
    pullbackLinkField (cubicQuotientIsometry (fun _ : Fin 3 ↦ n) (ker_cubicProjHom_const n))
        (cubicBackground (fun _ : Fin 3 ↦ n) 1) =
      axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
        axisCoordSeam 2 (cubicTorus_dvd n 2) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  induction x using QuotientAddGroup.induction_on with
  | H v =>
    rw [pullbackLinkField_cubicQuotientIsometry_cubicBackground,
      axisCoordSeams_cubicTorus_linkEquiv, Pi.one_apply, zpow_one]

/-- **The two presentations of the cubic torus have the same photon–fermion integrals**, at every
side `n` (odd included): for a measurable observable `Φ` of the periodically extended field
strength, `∫ w_{(ℤ/n)³} Φ(F̃) = ∫ w_{ℤ³/nℤ³} Φ(F̃)`, with the antiperiodic background of `(ℤ/n)³`
on the left and the three axis seams of `ℤ³ / nℤ³` on the right
(`integral_photonFermionWeight_mul_comp_pullback` along `cubicQuotientIsometry`,
`periodicExtension_pullback_cubicQuotientIsometry`,
`pullbackLinkField_cubicQuotientIsometry_cubicBackground_one`). -/
theorem integral_photonFermionWeight_cubicProjHom_eq_cubicTorus (n : ℕ) [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    {r : ℝ} (hr : 0 < r) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {Φ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Φ (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2 (fieldStrength _ r 1 c)) =
      ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1))
          r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) c *
        Φ (periodicExtension (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) 2
          (fieldStrength _ r 1 c)) := by
  have key := integral_photonFermionWeight_mul_comp_pullback
    (cubicQuotientIsometry (fun _ : Fin 3 ↦ n) (ker_cubicProjHom_const n)) hr w ρ M
    (cubicBackground (fun _ : Fin 3 ↦ n) 1)
    (hΦ.comp (measurable_periodicExtension (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) 2))
  rw [pullbackLinkField_cubicQuotientIsometry_cubicBackground_one] at key
  refine Eq.trans ?_ key
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  exact congrArg (fun F ↦ photonFermionWeight _ pauli w ρ M _ c * Φ F)
    (periodicExtension_pullback_cubicQuotientIsometry (fun _ : Fin 3 ↦ n)
      (ker_cubicProjHom_const n) (fieldStrength _ r 1 c)).symm

/-- **The two presentations of `C(73)`** (the odd side of the printed scale `h = 18`, `m = 72`):
the instance of `integral_photonFermionWeight_cubicProjHom_eq_cubicTorus` at `Φ = 1`,
`Z_{(ℤ/73)³}[1] = Z_{ℤ³/73ℤ³}[1]`. -/
theorem integral_photonFermionWeight_cubicProjHom_seventyThree_eq_cubicTorus
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ))] {r : ℝ} (hr : 0 < r)
    (w : Fin 4 → ℝ) (ρ M : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c * 1 =
      ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ)))
          (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd 73 0) * axisCoordSeam 1 (cubicTorus_dvd 73 1) *
            axisCoordSeam 2 (cubicTorus_dvd 73 2)) c * 1 :=
  integral_photonFermionWeight_cubicProjHom_eq_cubicTorus 73 hr w ρ M
    (Φ := fun _ ↦ 1) measurable_const

end AbelianGauge
