/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFamiliesCoverChart
public import GibbsMeasure.Model.ChamberDirac.WeakenedChargeConjugation

/-!
# The barred weakened mean fields of two tori over a covering polymer

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13260 ("The supported-row lemma
identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair endpoints"),
for the carrier's barred family `barWeakenedMeanField`
(`Model/ChamberDirac/WeakenedChargeConjugation`),
`H̄(t) = (1 ⊗ V') H(t; z⁻¹, ψ⁻¹, ψ_L⁻¹) (1 ⊗ V)`, on two tori of sides `sc K_i`.

* `barWeakenedMeanField_apply_eq_of_cover`: the rows of `H̄(t_i)` at the reductions of the lattice
  sites over a covering polymer `X` agree at the columns of the unit blocks of such sites, for any
  spin matrices `V`, `V'`: it is `weakenedMeanField_apply_eq_of_cover` at the inverted data,
  entry by entry in the two spin sums. No summability, smallness or majorant hypothesis.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq B₂]
  [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
  {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁} {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂}
  {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂} {X : Finset (Fin (n + 1) → ℤ)} {ψL₁ : B₁ → ℂˣ}
  {ψL₂ : B₂ → ℂˣ} {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
  {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
  {ψ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
  {ψ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}

/-- **The rows of the barred weakened mean fields of two tori agree over a covering polymer**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13260: "the supported-row lemma
identifies ... `H̄_k` ... at all rows used"): under the hypotheses of
`weakenedMeanField_apply_eq_of_cover` (aligned blocks, a covering polymer `X` of spread at most
`K_i - 2`, data `(z_i, ψ_i, ψ_{L,i})` agreeing over `X`, parameters `t_i` vanishing off the
reductions of `X` and agreeing along the lift), for any spin matrices `V`, `V'` the entries of
`H̄(t_i) = (1 ⊗ V') H(t_i; z_i⁻¹, ψ_i⁻¹, ψ_{L,i}⁻¹) (1 ⊗ V)` at the row of the reduction of a
lattice site `x` over `X` (any chamber label and spin) and the column of the unit block of the
reduction of a lattice site `x'` over `X` agree: the inverted data agree over `X`, and the two
Kronecker factors act on the spin index alone (`kronecker_one_mul_apply`,
`mul_kronecker_one_apply`). NO summability, smallness or majorant hypothesis. -/
theorem barWeakenedMeanField_apply_eq_of_cover
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc)
    (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ) (Γ : Matrix s s ℂ) (a b : ℝ)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        z₂ (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast (sc * K₁) x, σ) = ψ₂ (ZMod.torusCast (sc * K₂) x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast (sc * K₁) x)) = ψL₂ (β₂ (ZMod.torusCast (sc * K₂) x)))
    (V V' : Matrix s s ℂ)
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ c, c ∉ X.image (ZMod.torusCast K₁) → t₁ c = 0)
    (ht₂ : ∀ c, c ∉ X.image (ZMod.torusCast K₂) → t₂ c = 0)
    (ht : ∀ c ∈ X, t₁ (ZMod.torusCast K₁ c) = t₂ (ZMod.torusCast K₂ c))
    {x x' : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X)
    (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) (σ : SignedPerm (Fin (n + 1))) (α α' : s) :
    barWeakenedMeanField γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁
        a b z₁ ψ₁ V V' t₁ ((ZMod.torusCast (sc * K₁) x, σ), α)
        (β₁ (ZMod.torusCast (sc * K₁) x'), α') =
      barWeakenedMeanField γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂
        a b z₂ ψ₂ V V' t₂ ((ZMod.torusCast (sc * K₂) x, σ), α)
        (β₂ (ZMod.torusCast (sc * K₂) x'), α') := by
  have hH := fun α₁ α₂ : s ↦ weakenedMeanField_apply_eq_of_cover γ w ρ hdvd hodd hsc hN3₁ hN3₂
    hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ a b hX₁ hX₂ (z₁ := z₁⁻¹) (z₂ := z₂⁻¹) (ψ₁ := ψ₁⁻¹) (ψ₂ := ψ₂⁻¹)
    (ψL₁ := ψL₁⁻¹) (ψL₂ := ψL₂⁻¹)
    (fun y hy μ ↦ by simp only [Pi.inv_apply, hz y hy μ])
    (fun y hy τ ↦ by simp only [Pi.inv_apply, hψ y hy τ])
    (fun y hy ↦ by simp only [Pi.inv_apply, hψL y hy]) ht₁ ht₂ ht hx hx' σ α₁ α₂
  simp only [barWeakenedMeanField, mul_kronecker_one_apply, kronecker_one_mul_apply]
  exact Finset.sum_congr rfl fun α₂ _ ↦ congrArg (· * V α₂ α')
    (Finset.sum_congr rfl fun α₁ _ ↦ congrArg (V' α α₁ * ·) (hH α₁ α₂))

end AffineSignedPerm
