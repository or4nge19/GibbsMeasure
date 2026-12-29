/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity

/-!
# The first vertex and mass form on identified chamber sites

The first-step vertex and diagonal mass form commute with signed identifications of the
sites and odd generators. The barred and unbarred factors have reciprocal coefficients;
only the sites entering the finite polynomial need counterparts. Both boundary coefficients
of the first vertex are retained, as is its site measure divided by two.

These polynomial identities are ingredients of the comparison of level-zero finite
activities. The lattice identifications and their coefficient identities remain hypotheses.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AffineSignedPerm

open AbelianGauge.Extraction

/-- The first vertex transports between different site and generator sets when its two
boundary coefficients agree and its four generator families have reciprocal common factors. -/
theorem map_firstVertex_image {n : ℕ} {X X' s G G' : Type*}
    [AddCommGroup X] [DecidableEq X] [Fintype X]
    [AddCommGroup X'] [DecidableEq X'] [Fintype X'] [Fintype s] [DecidableEq s]
    [LinearOrder G] [LinearOrder G']
    (p : (Fin (n + 1) → ℤ) →+ X) (p' : (Fin (n + 1) → ℤ) →+ X')
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G)
    (ψ' ψb' χ' χb' : (X' × SignedPerm (Fin (n + 1))) × s → G')
    (φ : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (G' → ℂ))
    {e : X × SignedPerm (Fin (n + 1)) → X' × SignedPerm (Fin (n + 1))}
    (S : Finset (X × SignedPerm (Fin (n + 1)))) (he : Set.InjOn e ↑S)
    (ε εb : X × SignedPerm (Fin (n + 1)) → ℂ) (hε : ∀ x ∈ S, εb x * ε x = 1)
    (hψ : ∀ x ∈ S, ∀ β, φ (gen (ψ (x, β))) = ε x • gen (ψ' (e x, β)))
    (hψb : ∀ x ∈ S, ∀ β, φ (gen (ψb (x, β))) = εb x • gen (ψb' (e x, β)))
    (hχ : ∀ x ∈ S, ∀ β, φ (gen (χ (x, β))) = ε x • gen (χ' (e x, β)))
    (hχb : ∀ x ∈ S, ∀ β, φ (gen (χb (x, β))) = εb x • gen (χb' (e x, β)))
    (ν : ℂ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (z' : CubicalCell X' (Fin (n + 1)) 1 → ℂ)
    (hforward : ∀ x ∈ S, ∀ α β,
      bondHopping γ w ρ x.2 (Fin.last (n + 1)) α β *
          (bondPhaseC p z x (Fin.last (n + 1)) - 1) =
        bondHopping γ w ρ (e x).2 (Fin.last (n + 1)) α β *
          (bondPhaseC p' z' (e x) (Fin.last (n + 1)) - 1))
    (hbackward : ∀ x ∈ S, ∀ α β,
      bondHopping γ w ρ (chamberNeighbor p x (Fin.last (n + 1))).2 (Fin.last (n + 1)) α β *
          (bondPhaseC p z (chamberNeighbor p x (Fin.last (n + 1))) (Fin.last (n + 1)) - 1) =
        bondHopping γ w ρ (chamberNeighbor p' (e x) (Fin.last (n + 1))).2
            (Fin.last (n + 1)) α β *
          (bondPhaseC p' z' (chamberNeighbor p' (e x) (Fin.last (n + 1)))
            (Fin.last (n + 1)) - 1)) :
    φ (firstVertex p γ w ρ ψ ψb χ χb ν z S) =
      firstVertex p' γ w ρ ψ' ψb' χ' χb' ν z' (S.image e) := by
  simp only [firstVertex, map_smul, map_sum]
  rw [sum_image he]
  congr 1
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
  simp only [map_add, map_smul, map_mul, hψ x hx, hψb x hx, hχ x hx, hχb x hx,
    ← smul_add, smul_mul_smul_comm, hε x hx, one_smul, hforward x hx, hbackward x hx]

end AffineSignedPerm

namespace AbelianGauge.Extraction

/-- A diagonal spin bilinear, at any site measure and spin matrix, transports under a signed
local identification of the sites. No identification of the unused ambient sites is needed. -/
theorem map_diagBilin_image {C C' V V' s G G' : Type*}
    [DecidableEq C] [DecidableEq C'] [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [Fintype s] [LinearOrder G] [LinearOrder G']
    (cube : V → C) (cube' : V' → C') (ψ ψb : V × s → G) (ψ' ψb' : V' × s → G')
    (φ : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (G' → ℂ))
    (X : Finset C) (X' : Finset C') {e : V → V'} (he : Set.InjOn e ↑(sitesOver cube X))
    (hsite : sitesOver cube' X' = (sitesOver cube X).image e)
    (ε εb : V → ℂ) (hε : ∀ x ∈ sitesOver cube X, εb x * ε x = 1)
    (hψ : ∀ x ∈ sitesOver cube X, ∀ β, φ (gen (ψ (x, β))) = ε x • gen (ψ' (e x, β)))
    (hψb : ∀ x ∈ sitesOver cube X, ∀ β, φ (gen (ψb (x, β))) = εb x • gen (ψb' (e x, β)))
    (ν : ℝ) (A : Matrix s s ℂ) :
    φ (diagBilin cube ψ ψb ν A X) = diagBilin cube' ψ' ψb' ν A X' := by
  simp only [diagBilin, map_sum, map_smul, map_mul]
  rw [hsite, sum_image he]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
  rw [hψ x hx, hψb x hx, smul_mul_smul_comm, hε x hx, one_smul]

/-- With zero incoming activity, identifying the mass bilinear and the root cardinality
identifies the entire local interaction, including its single-cube cutoff. The bilinear
identity is supplied by `map_diagBilin_image` from the local signed generators and sites. -/
theorem map_localInteraction_zero_image {C C' V V' s G G' : Type*}
    [DecidableEq C] [DecidableEq C'] [Fintype V] [Fintype V'] [Fintype s]
    [DecidableEq s] [Finite G] [Finite G'] [LinearOrder G] [LinearOrder G']
    (cube : V → C) (cube' : V' → C') (ψ ψb : V × s → G) (ψ' ψb' : V' × s → G')
    (φ : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (G' → ℂ))
    (X : Finset C) (X' : Finset C') (hcard : X'.card = X.card) (ν : ℝ) (m : ℂ)
    (hdiag : φ (diagBilin cube ψ ψb ν 1 X) = diagBilin cube' ψ' ψb' ν 1 X') :
    φ (localInteraction cube ψ ψb ν m 0 X) = localInteraction cube' ψ' ψb' ν m 0 X' := by
  simp only [localInteraction, Pi.zero_apply, map_sub, map_zero, hcard]
  split_ifs
  · rw [map_smul, hdiag]
  · rw [map_zero]

end AbelianGauge.Extraction
