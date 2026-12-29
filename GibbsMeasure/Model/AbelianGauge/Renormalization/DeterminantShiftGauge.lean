/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainPairGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationActivity
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain

/-!
# The gauge covariance of the determinant shift at FBM1's local determinants

The activity step of [NL1, eq:rgnl-full-step] carries the determinant shift
`δE^det(X; 𝒜, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)` of a local determinant family `E^d`; [RN1, §2.2]
requires it to be covariant under the real gauges of the bonds near `X` (`IsGaugeCovariant` at
`nearLinks`). This file proves the requirement at FBM1's family (Proposition 6.1):
`E^d(X, ·) = symmetrizedTerm Ẽ(X, ·)`, `Ẽ = ChamberDirac.localDeterminantC` at the walk cubes
`X'_k = cubeNeighbours k`, read on the lattice links through `LatticeLink.equivCubicalCell`.

* `isGaugeCovariant_determinantShift_localDeterminantC`: the determinant shift of FBM1's family
  is gauge covariant for every choice of the bonds near `X` containing the bonds based in the
  cubes of `X` (`Ẽ(X, ·)` reads only those, `localDeterminantC_comp_gauge_of_cubeIndex`).
* a bond based over `X` is in `nearLinks R X` at every radius `R`
  (`mem_nearLinks_of_cb_mem`, ChainPairGeometry), so the requirement holds at every neighbourhood
  `nearLinks R`, e.g. RN1's bonds at physical distance at most one from `X` (`R = n`).

The hypotheses are those of `localDeterminantC_comp_gauge_of_cubeIndex`: aligned `L`-blocks of
side `L ℓ₁ ∣ s`, FBM1's geometry `4 L ℓ₁ < s` of the folded charts, FBM1's phase map
`τ_k = nestedPhaseMap p L k lift` (odd `L`, `lift` a section of `p`, unit blocks and the joins of
`P` inside the blocks of side `L^k`, those inside the `L`-blocks), and the sup range `L ℓ₁` of the
penalty pieces.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1.
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex`), §2.2 (the local
  gauge requirement).
* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §2 (`δE^det`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker

namespace AbelianGauge.Extraction

open AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The determinant shift of FBM1's local determinants is gauge covariant** ([RN1, §2.2] for
`δE^det` of [NL1, §2], `E^d = symmetrizedTerm Ẽ` of FBM1 Proposition 6.1 at the walk cubes): for
every charge, generator signs and sites, every domain of connection pairs and every choice `near`
of bonds containing the bonds based in the cubes of `X`, `δE^det` is covariant under the real
gauges of the bonds `near X` (`isGaugeCovariant_determinantShift_symmetrizedTerm`,
`AffineSignedPerm.localDeterminantC_comp_gauge_of_cubeIndex`). The bonds within `R` lattice
steps of `X`, `near = nearLinks R (cubeIndex s K)`, are such a choice for every `R`
(`mem_nearLinks_of_cb_mem`). -/
theorem isGaugeCovariant_determinantShift_localDeterminantC {N K : ℕ} [NeZero N] [NeZero K]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {B B₁ : Type*} [DecidableEq B₁] [Fintype B₁] {β : (Fin (n + 1) → ZMod N) → B}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : Function.Surjective β₁) {L ℓ₁ sc : ℕ} [NeZero L]
    [NeZero ℓ₁] (hβ : IsTorusBlocks (L * ℓ₁) β) (hdvd : L * ℓ₁ ∣ sc) (hNK : sc * K = N)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 4 * (L * ℓ₁) < sc)
      (M : ℝ) (Γ : Matrix s s ℂ) (b bL q : ℝ)
    (k : ℕ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, p (lift x) = x)
    (hL : Odd L)
    (hβk : ∀ z x, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift x) → β (p z) = β x)
    (hβ₁k : ∀ x x', β₁ x = β₁ x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    {Su P : Matrix (B₁ × s) (B₁ × s) ℂ} (hSu : ∀ e e', Su e e' ≠ 0 → e.1 = e'.1)
    (hPk : ∀ e e', P e e' ≠ 0 → ∀ x x', β₁ x = e.1 → β₁ x' = e'.1 →
      blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x'))
    (hR : ∀ (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) e x x',
      penaltyPiece (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) ψ) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    {G : Type*} (qg : ℝ) (sgn : G → ℤˣ) (site : G → Fin (n + 1) → ZMod N)
    (near : Finset (Fin (n + 1) → ZMod K) → Set (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1))))
    (hnear : ∀ X (l : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1))),
      cubeIndex sc K l.site ∈ X → l ∈ near X)
    (dom : Set ((LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ) ×
      (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ))) :
    IsGaugeCovariant (Pi.single · 1) qg sgn site near dom fun X ζ ↦
      algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift (fun X ↦
        symmetrizedTerm fun a ↦ localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift Su P
          cubeNeighbours X (a ∘ LatticeLink.equivCubicalCell.symm)) X ζ) :=
  isGaugeCovariant_determinantShift_symmetrizedTerm _ qg sgn site near dom fun X lam _ _ h ↦
    localDeterminantC_comp_gauge_of_cubeIndex γ w ρ hp hβ₁ hβ hdvd hNK hodd hN3 hsc M Γ b bL q k
      hlift hL hβk hβ₁k hSu hPk hR X lam fun l hl ↦ h l (hnear X l hl)

end AbelianGauge.Extraction
