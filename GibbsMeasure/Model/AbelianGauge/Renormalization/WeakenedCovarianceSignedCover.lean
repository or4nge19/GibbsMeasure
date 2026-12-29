/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedMeanFieldSignedCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedCovarianceCoverChart

/-!
# The weakened coarse covariances of a torus and of a cover of it, up to the antiperiodic sign

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13261 ("the supported-row lemma
identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair endpoints"),
on two tori whose connections differ over a covering polymer by the sign gauge of the cover,
`e^{iπ ∑_μ ⌊y_μ / N₁⌋}` (the spinor period character `χ(w) = (-1)^{w₁+w₂+w₃}`,
l.12925–12930). The comparison is `weakenedCovariance_apply_eq_of_cover`
(`Renormalization/WeakenedCovarianceCoverChart`, termwise on the walks) and the gauge covariance
`weakenedCovariance_gauge`: NO summability, smallness or majorant hypothesis. The form of
`weakenedDiracPrimitive_apply_eq_signed_of_cover` (`Renormalization/DiracPrimitiveSignedCover`)
for `Γ_k`, at the rows and columns over the polymer (the coarse penalty inverse is not supported
over the polymer, so the statement is not at every row).

* **`weakenedCovariance_apply_eq_signed_of_cover`**: at the unit blocks of the reductions of two
  lattice sites `x`, `x'` over `X`, `Γ₂(t₂) = σ(x) σ(x') Γ₁(t₁)` with the signs of the cover
  `σ(x) = (-1)^{∑_μ ⌊x_μ / N₁⌋}` read on the top torus.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

section Signed

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ N₁ N₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂]
  [Finite Bc₂]

/-- HYPOTHESES, said first: the sizes (`sc K_i = N_i`, `L ℓ₁ ∣ sc` with odd quotient,
`4 L ℓ₁ < sc`, `3 sc + L ℓ₁ ≤ N_i`); aligned unit blocks `β_i` (onto) and coarse blocks
`π_i ∘ β_i`; a covering polymer `X` of spread at most `K_i - 2`; over `X` (at the reductions of the
lattice sites whose cube lies in `X`): the link field of the top torus is that of the smaller
torus times the gauge link of the sign of the cover (`hz`), the fine and the coarse phases agree
(`hψ`, `hψL`); the parameters vanish off the reductions of `X` and agree along the lift.
**The weakened coarse covariance of the top torus is the signed covariance of the smaller torus
over the polymer** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13261; the
characters l.12925–12930): at the unit blocks of the reductions of two lattice sites `x`, `x'`
over `X`, `Γ₂(t₂) = σ(x) σ(x') Γ₁(t₁)`, `σ(x) = (-1)^{∑_μ ⌊x_μ / N₁⌋}` read on the top torus. The
sign of the cover is a gauge of the top torus, constant on the coarse blocks
(`exists_coverSign_gauge`), so `Γ₂` is the conjugate by the unit signs of the covariance at the
link field with the sign removed (`weakenedCovariance_gauge`), which agrees with `Γ₁` over `X`
(`weakenedCovariance_apply_eq_of_cover`). NO summability, smallness or majorant
hypothesis. -/
theorem weakenedCovariance_apply_eq_signed_of_cover (hN₁ : sc * K₁ = N₁)
    (hN₂ : sc * K₂ = N₂) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b c : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {ψ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast N₁ x, μ)) *
          (gaugeLinkField (ZMod.torusCast N₂)
            (fun y : Fin (n + 1) → ZMod N₂ ↦ Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ)))
            (linkEquiv (ZMod.torusCast N₂ x, μ)) : ℂ) =
        z₂ (linkEquiv (ZMod.torusCast N₂ x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast N₁ x, σ) = ψ₂ (ZMod.torusCast N₂ x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast N₁ x)) = ψL₂ (β₂ (ZMod.torusCast N₂ x)))
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ k, k ∉ X.image (ZMod.torusCast K₁) → t₁ k = 0)
    (ht₂ : ∀ k, k ∉ X.image (ZMod.torusCast K₂) → t₂ k = 0)
    (ht : ∀ k ∈ X, t₁ (ZMod.torusCast K₁ k) = t₂ (ZMod.torusCast K₂ k))
    {x x' : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X)
    (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) (α α' : s) :
    weakenedCovariance γ w ρ (ZMod.torusCast N₂) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a b c z₂
        ψ₂ t₂ (β₂ (ZMod.torusCast N₂ x), α) (β₂ (ZMod.torusCast N₂ x'), α') =
      (-1 : ℂ) ^ (∑ μ, (ZMod.torusCast N₂ x μ).val / N₁) *
          (-1 : ℂ) ^ (∑ μ, (ZMod.torusCast N₂ x' μ).val / N₁) *
        weakenedCovariance γ w ρ (ZMod.torusCast N₁) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b c
          z₁ ψ₁ t₁ (β₁ (ZMod.torusCast N₁ x), α) (β₁ (ZMod.torusCast N₁ x'), α') := by
  subst hN₁ hN₂
  obtain ⟨hsg, κ, χ, hsgdef, -, hκc, hκi, e1, e2, e3, hrem⟩ :=
    exists_coverSign_gauge (N₁ := sc * K₁) hπ₂ (hdvd.mul_right K₁) hs₂ ψL₂ z₂ ψ₂
  rw [hsgdef] at hz
  have hz' : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ))
          (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)) := fun x hx μ ↦ hrem _ _ (hz x hx μ)
  have hgauge := weakenedCovariance_gauge γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ
    cubeNeighbours π₂ ψL₂ a b c
    (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ)) ψ₂ hsg κ χ
    (ZMod.torusCast_single _) t₂
  rw [e1, e2, e3] at hgauge
  have hT2 := weakenedCovariance_apply_eq_of_cover γ w ρ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ hs₁
    hs₂ hπ₁ hπ₂ M Γ a b c hX₁ hX₂ hz' hψ hψL ht₁ ht₂ ht hx hx' α α'
  rw [hgauge]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hκi, hκc, ← hT2]
  ring

end Signed

end AffineSignedPerm
