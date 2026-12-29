/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSubstitutionRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftColumns

/-!
# `sub_{Y,B}` of two tori at the seam connections

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195 at `k ≥ 1` ("First compare a
connection pair with its global pullback") and l.947–948 (the antiperiodic signs as a gauge):
at the connections `𝒜_i + A_χ + 𝒞_i` of the two tori, with `A_χ` the seam of the
antiperiodic boundary condition at `α = π / q`, the gauges `Λ_i` are the seam potentials, the
gauged connections are `𝒜_i + 𝒞_i` on the links with both end points in a set `R'` of sites
(`add_seam_add_sub_gradient_apply`), and their phases are the antiperiodic signs
(`circleExp_mul_seamPotential`, `latticeFermionSign_blockCenter`). So
`copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap` holds as soon as the seam-free
connections agree on `R`.

* `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam`.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace CubicalCell

namespace AbelianGauge.Extraction

open OddCover

/-- PREMISES, said first: the seam-free connections `𝒜_i + 𝒞_i` of the two tori agree on the links
based in `R`; a finite set `R'` of sites on which the reduction to the smaller site torus is
injective contains `R` with the end points of its links, `B`, and the centres of the blocks of
`B_u`; `q ≠ 0`; and the tying conditions of
`copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap`.
**`sub_{Y,B}` of two tori at the seam connections is intertwined by the signed generator map**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195, l.13206–13210 at `k ≥ 1`): at
`A_i = 𝒜_i + A_χ + 𝒞_i` with the seams `A_χ` of `α = π / q`,
`Φ (map (id × sub_{Y₁,B}) x) = map (id × sub_{Y₂,B}) (Φ x)`. -/
theorem copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap_seam {L k N₁ N₂ sc : ℕ}
    [NeZero L] [NeZero N₁] [NeZero N₂] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (C C' : Matrix s s ℂ) (hL : Odd L)
    (hN : N₁ ∣ N₂) (hsc : 2 * (sc + 1) < L ^ k * N₁) (Y₁ : Set (Fin 3 → ZMod (L ^ k * N₁)))
    (Y₂ : Set (Fin 3 → ZMod (L ^ k * N₂))) [DecidablePred (· ∈ Y₁)] [DecidablePred (· ∈ Y₂)]
    (b μ h : ℝ) {q : ℝ} (hq : q ≠ 0) (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) {R : Set (Fin 3 → ℤ)}
    {R' : Finset (Fin 3 → ℤ)} (hR' : Set.InjOn (latticeProj (L ^ k * N₁)) (R' : Set (Fin 3 → ℤ)))
    (hRR' : ∀ z ∈ R, z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈ R')
    (h𝒜 : ∀ z ∈ R, ∀ ν, 𝒜₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ + 𝒞₁ ⟨latticeProj (L ^ k * N₁) z, ν⟩ =
      𝒜₂ ⟨latticeProj (L ^ k * N₂) z, ν⟩ + 𝒞₂ ⟨latticeProj (L ^ k * N₂) z, ν⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBR' : ∀ z ∈ B, z ∈ R') (hcR' : ∀ bt ∈ Bu, blockCenter (L ^ k) bt ∈ R')
    (hU : ∀ a ∈ unitLabelsOver (s := s) Y₁, ∃ bt ∈ Bu, latticeProj N₁ bt = a.1)
    (hblock : ∀ bt ∈ Bu, ∀ β : s, (latticeProj N₁ bt, β) ∈ unitLabelsOver (s := s) Y₁ →
      ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B)
    (hYB : ∀ y ∈ Y₂, y ∈ B.image (latticeProj (L ^ k * N₂)))
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hBBu₃ : ∀ z ∈ B, ∀ g : SignedPerm (Fin 3),
      latticeCoarse (L ^ k) (z + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu)
    (hR : ∀ z, latticeCoarse (L ^ k) z ∈ Bu → z ∈ R)
    (hR₃ : ∀ z ∈ B, ∀ (g : SignedPerm (Fin 3)) ν,
      z + g • translationPart (wallReflection (Fin.last 3)) - Pi.single ν 1 ∈ R)
    (hYc : ∀ z, latticeCoarse (L ^ k) z ∈ Bu →
      (ZMod.torusCast (L ^ k * N₁) z ∈ Y₁ ↔ ZMod.torusCast (L ^ k * N₂) z ∈ Y₂))
    (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
        (map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
          (ZMod.torusCast (L ^ k * N₁)) γ w ρ C C' Y₁ b μ h q
            fun y ↦ (𝒜₁ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * N₁)
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₁ :
                LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
              (LatticeLink.equivCubicalCell.symm y))) x) =
      map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
          (ZMod.torusCast (L ^ k * N₂)) γ w ρ C C' Y₂ b μ h q
            fun y ↦ (𝒜₂ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * N₂)
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₂ :
                LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
              (LatticeLink.equivCubicalCell.symm y)))
        (copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s x) := by
  have hR'₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hR'
  have hℓ : 0 < L ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k
  refine copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap γ w ρ C C' hL hN hsc Y₁ Y₂ b μ
    h q (Λ₁ := seamPotential (L ^ k * N₁) R' fun _ ↦ Real.pi / q)
    (Λ₂ := seamPotential (L ^ k * N₂) R' fun _ ↦ Real.pi / q) (R := R) (fun z hz ν ↦ ?_) hBu hB
    hU hblock hYB hBBu hBBu₃ hR hR₃ hYc (fun z hz ↦ circleExp_mul_seamPotential hR' hq (hBR' z hz))
    (fun z hz ↦ circleExp_mul_seamPotential hR'₂ hq (hBR' z hz))
    (fun bt hbt ↦ (circleExp_mul_seamPotential hR' hq (hcR' bt hbt)).trans
      (latticeFermionSign_blockCenter hℓ N₁ bt))
    (fun bt hbt ↦ (circleExp_mul_seamPotential hR'₂ hq (hcR' bt hbt)).trans
      (latticeFermionSign_blockCenter hℓ N₂ bt)) x
  exact (add_seam_add_sub_gradient_apply hR' _ 𝒜₁ 𝒞₁ (hRR' z hz).1 ν ((hRR' z hz).2 ν)).trans
    ((h𝒜 z hz ν).trans
      (add_seam_add_sub_gradient_apply hR'₂ _ 𝒜₂ 𝒞₂ (hRR' z hz).1 ν ((hRR' z hz).2 ν)).symm)

end AbelianGauge.Extraction
