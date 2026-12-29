/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.IsometryInsertion
public import GibbsMeasure.Model.AbelianGauge.FunctionalGauge

/-!
# Translation covariance of the chamber functional up to a gauge

A background whose translate is itself up to a gauge, `τ_a* τ = τ · dg` (a seam background: the
translated seam is the seam times a level gauge), makes the chamber functional translation
invariant up to the gauge transformation of the insertions.

* `chamberFunctional_shiftAut_eq_gaugeAut`: `Z_τ[T_a G] = Z_τ[g · G]` when `τ_a* τ = τ · dg`
  (`chamberFunctional_shiftAut` and `chamberFunctional_gaugeAut`).
* `IsLocalIns.gaugeAut_eq_self`: a sign gauge constant on the sites of a local even insertion acts
  trivially; `IsLocalIns.chamberFunctional_shiftAut_eq`: so then `Z_τ[T_a G] = Z_τ[G]`.
* `pullbackLinkField_zpow`: the pullback of link fields commutes with integer powers.

These are the single-insertion, arbitrary-translation forms of the slab translation invariances
of the seam backgrounds ([LP1] §4, the closing of the slab chain; §8.3, the coarse offsets of
`eq:diag-coarse-widths`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4, §8.3.
-/

@[expose] public section

noncomputable section

open CubicalCochain ExteriorAlgebra LatticeGauge

namespace AffineSignedPerm

theorem pullbackLinkField_zpow {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}
    (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))
    (u : CubicalCell Y (Fin (n + 1)) 1 → Circle) (e : ℤ) :
    pullbackLinkField φ (u ^ e) = pullbackLinkField φ u ^ e := by
  funext b
  simp only [pullbackLinkField, Pi.pow_apply]
  rw [← zpow_mul, mul_comm, zpow_mul]

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- **Translation covariance of the chamber functional up to a gauge**: if the translated
background is the background up to the gauge `g`, `τ_a* τ = τ · dg`, then
`Z_τ[T_a G] = Z_τ[g · G]`. -/
theorem chamberFunctional_shiftAut_eq_gaugeAut (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {τ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hr : 0 < r)
    {a : X} {g : X → Circle}
    (hτ : pullbackLinkField (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) τ =
      τ * gaugeLinkField p g) (G : ConfigEven s p r) :
    AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦ (shiftAut a G c : _)) =
      AbelianGauge.chamberFunctional p γ w ρ M τ r
        (fun c ↦ (gaugeAut s p r g G c : ExteriorAlgebra ℂ _)) := by
  rw [chamberFunctional_shiftAut γ w ρ M τ hr a G, hτ, chamberFunctional_gaugeAut]

omit [DecidableEq X] [DecidableEq s] in
/-- **A sign gauge constant on the sites of a local even insertion acts trivially**: if `g ≡ ε`,
`ε² = 1`, on the sites `U` of `G`, then `g · G = G`. -/
theorem IsLocalIns.gaugeAut_eq_self
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)} {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : Set (X × SignedPerm (Fin (n + 1)))} {G : ConfigEven s p r} (hG : IsLocalIns R₁ R₂ U G)
    {g : X → Circle} {ε : Circle} (hε : ε * ε = 1) (hg : ∀ x ∈ U, g x.1 = ε) :
    AffineSignedPerm.gaugeAut s p r g G = G := by
  obtain ⟨Φ, hΦ, -, hs, he, -⟩ := hG
  funext c
  refine Subtype.ext ?_
  rw [gaugeAut_apply, hΦ]
  exact map_gaugeSubst_eq_self_of_mem_even (ε := ε⁻¹) (by rw [← mul_inv, hε, inv_one])
    (fun b hb ↦ by simp only [hg b.1 hb]) (hs _) (he _)

/-- **Translation invariance of the chamber functional of a seam background**: if
`τ_a* τ = τ · dg` and the gauge `g` is a constant sign on the sites of the local even insertion
`G`, then `Z_τ[T_a G] = Z_τ[G]`. -/
theorem IsLocalIns.chamberFunctional_shiftAut_eq (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {τ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hr : 0 < r)
    {a : X} {g : X → Circle}
    (hτ : pullbackLinkField (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) τ =
      τ * gaugeLinkField p g)
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)} {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : Set (X × SignedPerm (Fin (n + 1)))} {G : ConfigEven s p r} (hG : IsLocalIns R₁ R₂ U G)
    {ε : Circle} (hε : ε * ε = 1) (hg : ∀ x ∈ U, g x.1 = ε) :
    AbelianGauge.chamberFunctional p γ w ρ M τ r
        (fun c ↦ (AffineSignedPerm.shiftAut a G c : ExteriorAlgebra ℂ _)) =
      AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦ (G c : ExteriorAlgebra ℂ _)) := by
  rw [chamberFunctional_shiftAut_eq_gaugeAut γ w ρ M hr hτ, hG.gaugeAut_eq_self hε hg]

end AffineSignedPerm
