/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceRetained
public import GibbsMeasure.Model.LatticeGauge.RetainedLevelBondRange

/-!
# CMP 99a Proposition 3 on the retained rows at the torus-rooted tower

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections` (not a scan):
(1.42), C.md:65, "`Q_j(U_0, ηA) = B` on `Λ_j`, `|B| < 2dLα₁`" (PDF p. 83), and (1.56),
C.md:171–173, "hence `L^jηQ_jA = B₁`, `B₁ = B − C_j(L^jηA)` on `Λ_j`, `|B₁| < 2dLα₁ + C₂α₂²`"
(PDF p. 86): the data of Proposition 3 (C.md:221) are bounded on the bonds `Λ_j`. The statement
alongside (`exists_norm_le_card_mul_of_twistField_landau_retained`) takes as a hypothesis that
every bond of the levels is the bond of a retained row; at the torus-rooted tower (`Ω 0 = univ`)
this is the theorem `retainedLevelBond_surjective`, used here.

* `exists_norm_le_card_mul_of_twistField_landau_torus`: Proposition 3 with the four entries of
  (1.62) at `Ω 0 = univ`, the data premise on the retained rows; a REDUCTION to that premise.

WEAKER THAN THE PRINT, said first: those of the statement alongside (no Hölder bound; `D*D`, `Δ`
read as `Δ₁`, `Δ₁ + 𝒟𝒟ᴴ`; `α₂′ = L³ |m| α₂`; of (1.40) only `D*∂U₁`; a bond at the scale of its base
point, the print: either end-point, A.md:27); `Ω₀ = T`, the torus-rooted tower of (1.131), a
reading for the cube tower of CMP 102b; the data premise bounds the line sums `𝒬A`, the print's
linear `Q_j` at `U₀ = 1` (CMP 98 (125), PDF p. 36), and stays a premise: the print derives it from
(1.42) through (1.56), whose quadratic remainder is that of the new average of CMP 98 (89)–(91)
(CMP 98 Proposition 4, PDF p. 38); that derivation is owed.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

universe u

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- **CMP 99a Proposition 3 with the four entries of (1.62) at the torus-rooted tower, the data
premise on the retained rows `Λ_j`, a REDUCTION** (C.md:51–67, :145–221, the extract; (1.42),
C.md:65, PDF p. 83; (1.56), C.md:171–173, PDF p. 86). At the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed. REDUCTION, premise named first: (R2) the
data premise `m_c^{-d} abs((𝒬A)(c, i)) ≤ 2dLα₁ + C₂α₂′²`, `m_c = L^{K-j}`, on the retained rows
`c` of every level `j` (the index set `Λ_j` of (1.42)), the bound of `B₁` that the print derives
from (1.42) through (1.56). The onto property of `retainedLevelBond` that the statement alongside
takes as a hypothesis is DISCHARGED here at `Ω 0 = univ` by `retainedLevelBond_surjective`.
WEAKER THAN THE PRINT, said first: those of
`exists_norm_le_card_mul_of_twistField_landau_retained` (no Hölder bound; `D*D`, `Δ` read as
`Δ₁ = ½ CᴴC`, `Δ₁ + 𝒟𝒟ᴴ`; `α₂′ = L³ abs(m) α₂` in the smallness conditions and (1.61); of (1.40)
only `abs(D*∂U₁(l)) ≤ α₀ ℓ(l₋)^{-3}`; a bond carries the scale of its base point, the print:
either end-point, A.md:27); `Ω₀ = T`; the data premise is on the line sums `𝒬A` (the print's
linear `Q_j` at `U₀ = 1`, CMP 98 (125), PDF p. 36) and is a premise, not derived from (1.42).
There are `B ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only and bound before the volume, the
depth, the domains, the order, the matrix size, the field and the constants, such that on the
finest torus of every tower with a domain sequence separated by `ϱ ≥ ϱ₀` with `Ω 0 = univ`, every
complete axial order and every self-adjoint `m × m` field `Y` with `A = vec Y`, under the
smallness conditions and (1.61), the premises on `D*∂ e^{iY}`, `Y` and `ℛ𝒟ᴴA = 0` and (R2) give
`abs(A) ≤ 5dLB(α₀ + α₁) ℓ^{-1}`, `abs(∇A) ≤ 5dLB(α₀ + α₁) ℓ^{-2}` and
`abs(Δ₁A), abs((Δ₁ + 𝒟𝒟ᴴ)A) ≤ 5dLB(α₀ + α₁) ℓ^{-3}` entry by entry. -/
theorem exists_norm_le_card_mul_of_twistField_landau_torus [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), Ω 0 = univ →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (m : Type u) [Fintype m] [DecidableEq m]
        (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint (Matrix m m ℂ))
        (A : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → ℂ)
        (α₀ α₁ b C₂ : ℝ),
        (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix m m ℂ) c.1.2.1 c.1.2.2) →
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ b → 0 ≤ C₂ →
        72 * (Fintype.card ι : ℝ) * B * ((L : ℝ) ^ 3 * Fintype.card m * b) ≤ 1 →
        50 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) ≤ 1 →
        20 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b) +
          2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 2 ≤ α₀ + α₁ →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
            (twistField 1 Y) l‖ ≤ α₀ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖(Y l : Matrix m m ℂ)‖ ≤ b * (Multiscale.layerScale L K Ω l.site)⁻¹) →
        Multiscale.flatLandauCodiff (m × m) o L K Ω *ᵥ A = 0 →
        (∀ (s : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (i : m × m),
          (((L : ℝ) ^ (K - (s.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
            ‖((Multiscale.levelLineSumMatrix univ o L K Ω
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix id
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _) *ᵥ
              A) (retainedLevelBond hΩ s.1 s.2, i)‖ ≤
          2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 2) →
        (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (Multiscale.layerScale L K Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
              (Multiscale.layerScale L K Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (1 : LatticeLink
              (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)) *ᵥ
              A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
            (Multiscale.layerScale L K Ω x ^ 3)⁻¹) ∧
        (∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (1 : LatticeLink
              (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              Subtype.val +
            (Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            ((Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
            (Multiscale.layerScale L K Ω x ^ 3)⁻¹) := by
  obtain ⟨B, ϱ₀, hB, H⟩ := exists_norm_le_card_mul_of_twistField_landau_retained ι hL
  exact ⟨B, ϱ₀, hB, fun ϱ hϱ N K Mc _ Ω hΩ h0 ↦
    H ϱ hϱ N K Mc Ω hΩ (retainedLevelBond_surjective hΩ h0)⟩

end LatticeGauge
