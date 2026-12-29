/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPolymerFamiliesSpec
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverPolymerConnection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPhasePullback

/-!
# A block function in the phases of the local Dirac primitives; projected neighbouring cubes

Two lemmas at the local Dirac primitives `M_k(X)` (`weakenedDiracPrimitive`,
`Model/ChamberDirac/CoarseCovarianceComplex`). The comparison of `M_k` on two tori over a covering
polymer (QED3.tex 31a47c5 prop:rgcov-supported-rows l.13121–13124), with no analytic hypothesis,
is `weakenedDiracPrimitive_apply_eq_of_cover` (`Renormalization/WeakenedFamiliesCoverChart`) and
its signed form `weakenedDiracPrimitive_apply_eq_signed_of_cover`
(`Renormalization/DiracPrimitiveSignedCover`).

* `AffineSignedPerm.weakenedDiracPrimitive_mul_comp_of_block_eq`: a block function in the
  phases conjugates `M_k` by its diagonal.
* `OddCover.cubeNeighbours_siteProj`: the neighbouring cubes of a projected cube are the
  projections of the neighbouring cubes.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm

namespace AffineSignedPerm

/-- **A block function in the phases conjugates the local Dirac primitives** (FBM1
(block-algebra); the block sign of the chain's data, QED3.tex 31a47c5 l.12925–12952): for aligned
surjective unit blocks `β₁` of side `ℓ₁` and `χ` constant on the coarse blocks of `π ∘ β₁`, the
local Dirac primitive at the phases `ψ · (χ ∘ β₁)` is `diag χ · M(Z) · diag χ⁻¹` at the phases
`ψ` (the penalized operator and its local operators do not change:
`penalizedOperatorC_mul_of_block_eq`, `chartPenalizedOperatorC_mul_of_block_eq`; the block maps
transform by `blockAverageUnits_mul_comp`, `blockLiftUnits_mul_comp`). -/
theorem weakenedDiracPrimitive_mul_comp_of_block_eq {n : ℕ} {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ}
    [NeZero N] [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hs₁ : Surjective β₁)
    (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (a b : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (χ : B₁ → ℂˣ)
    (hχ : ∀ x x', π (β₁ x) = π (β₁ x') → χ (β₁ x) = χ (β₁ x')) (Z : Finset κ') :
    weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z
        (fun v ↦ ψ v * χ (β₁ v.1)) Z =
      diagonal (fun e : B₁ × s ↦ (χ e.1 : ℂ)) *
        weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z *
        diagonal (fun e : B₁ × s ↦ (((χ e.1)⁻¹ : ℂˣ) : ℂ)) := by
  have h1 := penalizedOperatorC_mul_of_block_eq γ w ρ p (NeZero.pos ℓ₁) hβ₁ hs₁ M Γ π ψL z ψ
    (fun x ↦ χ (β₁ x)) hχ (fun _ ↦ ((a * b : ℝ) : ℂ))
  have h2 : chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z
      (fun v ↦ ψ v * χ (β₁ v.1)) (fun _ ↦ ((a * b : ℝ) : ℂ)) =
      chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
        (fun _ ↦ ((a * b : ℝ) : ℂ)) :=
    funext fun k ↦ chartPenalizedOperatorC_mul_of_block_eq γ w ρ L hβ₁ hs₁ M _ sc Γ π ψL z ψ
      (fun x ↦ χ (β₁ x)) hχ _ k
  beta_reduce at h1
  unfold weakenedDiracPrimitive
  rw [h1, h2, blockAverageUnits_mul_comp, blockLiftUnits_mul_comp]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end AffineSignedPerm

namespace AbelianGauge.OddCover

/-- **The neighbouring cubes of a projected cube are the projections of the neighbouring cubes**
(the support map hypothesis `X₁ (p k) = q '' X₂ k` of theorem F at `X = cubeNeighbours`). -/
theorem cubeNeighbours_siteProj {n J K : ℕ} [NeZero J] [NeZero K]
    (k : Fin (n + 1) → ZMod (J * K)) :
    cubeNeighbours (siteProj J K k) = (cubeNeighbours k).image (siteProj J K) := by
  rw [cubeNeighbours, cubeNeighbours]
  have h := Fintype.piFinset_image (fun _ : Fin (n + 1) ↦ ZMod.castHom (Dvd.intro_left J rfl)
    (ZMod K)) (fun μ ↦ ({k μ - 1, k μ, k μ + 1} : Finset (ZMod (J * K))))
  refine Eq.trans ?_ h
  congr 1
  funext μ
  simp only [siteProj, Finset.image_insert, Finset.image_singleton, map_sub, map_add, map_one]

end AbelianGauge.OddCover
