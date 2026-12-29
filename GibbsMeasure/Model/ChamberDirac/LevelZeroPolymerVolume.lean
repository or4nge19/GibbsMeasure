/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymer
public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbationVolume
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantZeroLift

/-!
# The level-zero polymer propagators do not depend on the volume

The level-zero input of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison (at zero the full
chamber operator `F_0` with its `L`-block penalty, identical finite formulas on the lift,
l.13212–13215; the traces over `X`, l.13233–13243), for the level-zero polymer propagators
`S_{0,y}(Z, A)` (`levelZeroPolymerKernel`): on two tori with a common finite index set `U`
(injections `f₁`, `f₂`), a bijection of the corners `k` with `X₁ k ⊆ Z₁` and those with
`X₂ k ⊆ Z₂`, and link fields, phases and operator rows agreeing along the charts of matched
corners, the restrictions of `S_{0,y}(Z₁)` and `S_{0,y}(Z₂)` along `f₁`, `f₂` agree, and so do
the level-zero local determinant terms built from them.

* `levelZeroPolymerKernel_mul_eq_perturbedPolymerKernel`: at the block side `L ℓ₁` the level-zero
  polymer propagator IS the polymer propagator `perturbedPolymerKernel` of the perturbation
  `F_y(A)` (`levelZeroDiracAt`) with the corner references `levelZeroReference` (`rfl`). At the
  block side `L` of the chamber data it is so only after writing `L = L · 1`: the two auxiliary
  tori are typed at `chartSide (L · 1) J` and `chartSide L J`.
* `submatrix_levelZeroPolymerKernel_eq_of_chart`: the restrictions agree, at every block side `ℓ`
  (`submatrix_perturbedPolymerKernel_eq_of_chart` at `ℓ₁ = 1` after `ℓ = ℓ · 1`; the references of
  matched corners agree by `levelZeroReference_eq_of_chart`). The window is FBM1's
  `J = ⌊3 (s / ℓ) / 2⌋` of `levelZeroPiece`.
* `localDeterminantZero_levelZeroPolymerKernel_eq_of_chart`: the level-zero local determinant terms
  with these propagators agree when, moreover, the restrictions of `F₀` and of `S` along `f₁`,
  `f₂` agree (`localDeterminantZero_eq_of_submatrix` with `D = D' = 1`; the propagators live over
  the cutoffs of the corners in `Z`,
  `exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`).

Not here: the data of the step at the antiperiodic character on two tori (the sign gauges of the
two seams, the block phases, the restriction of `F₀`); the hypotheses above are stated for data
that agree along the charts.
-/

@[expose] public section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv

namespace AffineSignedPerm

section Volume

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **At the block side `L ℓ₁` the level-zero polymer propagator is a perturbation propagator**:
`S_{0,y}(Z, A)` (`levelZeroPolymerKernel` at `ℓ = L ℓ₁`, window `J = ⌊3 (s / (L ℓ₁)) / 2⌋`) is
`perturbedPolymerKernel` of the operator `F_y(A)` with the corner references `F_y(A^W)`
(`levelZeroReference`): the local operators, pieces and defects are the same formulas. -/
theorem levelZeroPolymerKernel_mul_eq_perturbedPolymerKernel {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*} [DecidableEq B]
    (β : (Fin (n + 1) → ZMod N) → B) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ) (sc : ℕ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    levelZeroPolymerKernel γ w ρ p β (L * ℓ₁) M Γ bL sc u φL X' Z y =
      perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (fun k ↦ levelZeroReference γ w ρ (L * ℓ₁) M Γ bL (3 * (sc / (L * ℓ₁)) / 2) sc u φL y k)
        (levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y) X' Z :=
  rfl

/-- **The level-zero polymer propagators do not depend on the volume** (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13212–13215 at zero, the polymer kernels on the lift; the
level-zero case of [CV1, eq:rgcov-local-polymer-kernel]): let `f₁`, `f₂` be injections of a
common finite index set `U` into the chamber spinors of two tori of sides `s K₁`, `s K₂`, and `Φ`
a bijection of the corners `k` with `X₁ k ⊆ Z₁` and those with `X₂ k ⊆ Z₂`, with
`X₂ (Φ k) = ψ(X₁ k)` for a map `ψ` injective on `Z₁` and `ψ(Z₁) = Z₂`. Suppose that matched
corners have one residue mod the block side `ℓ`, that along their charts a spinor over the window
`J = ⌊3 (s / ℓ) / 2⌋` lies in `f₁(t)` iff it lies in `f₂(t)`, that the cutoffs of the corners in
`Z₁` live in `f₁(U)`, and that the link fields, the block phases and the rows of the two
operators `F_y(A)` (`levelZeroDiracAt`, of sup range `ℓ`) agree along the charts on the window. If
`2 ℓ (J + 1) ≤ s K_i` and `3 s + 4 ℓ + 3 ≤ 4 ℓ J`, then `S_{0,y}(Z₁)` restricted along `f₁` is
`S_{0,y}(Z₂)` restricted along `f₂`. -/
theorem submatrix_levelZeroPolymerKernel_eq_of_chart {ℓ sc : ℕ} [NeZero ℓ] {N₁ N₂ K₁ K₂ : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂] (hNK₁ : sc * K₁ = N₁)
    (hNK₂ : sc * K₂ = N₂) (hs : 0 < sc) (hE₁ : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N₁)
    (hE₂ : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N₂)
    (hwin : 3 * sc + 4 * ℓ + 3 ≤ 4 * (ℓ * (3 * (sc / ℓ) / 2)))
    {p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₁)}
    {p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₂)} {B₁ B₂ : Type*} [DecidableEq B₁]
    [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (M : ℝ) (Γ : Matrix s s ℂ) (bL y : ℝ)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hF₁ : ∀ x e, levelZeroDiracAt p₁ γ w ρ M u₁ Γ (blockMeanUnits (fun v ↦ β₁ v.1) φL₁) bL y
      x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ ℓ)
    (hF₂ : ∀ x e, levelZeroDiracAt p₂ γ w ρ M u₂ Γ (blockMeanUnits (fun v ↦ β₂ v.1) φL₂) bL y
      x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ ℓ)
    {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂] {X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁}
    {X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂} {Z₁ : Finset κ₁} {Z₂ : Finset κ₂}
    (Φ : {k // X₁ k ⊆ Z₁} ≃ {k // X₂ k ⊆ Z₂}) {ψ : κ₁ → κ₂} (hψ : Set.InjOn ψ Z₁)
    (hZ : Z₁.image ψ = Z₂) (hX : ∀ k, X₂ (Φ k) = (X₁ k).image ψ)
    (hk : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ ν, sc * (k.1 ν).val % ℓ = sc * ((Φ k).1 ν).val % ℓ)
    {U : Type*} [Finite U]
    {f₁ : U → ((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s}
    {f₂ : U → ((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s}
    (hf₁ : Injective f₁) (hf₂ : Injective f₂)
    (hf : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ t x, x.1.1 ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2) →
      (f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1) x ↔
        f₂ t = chartIndex (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1) x))
    (hcut : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 → z ∈ Set.range f₁)
    (hu : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2), ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1 z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1 z, μ)))
    (hφL : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2), ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1 z, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1 z, σ))
    (hF : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x x', x.1.1 ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2) →
      x'.1.1 ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2) →
      levelZeroDiracAt p₁ γ w ρ M u₁ Γ (blockMeanUnits (fun v ↦ β₁ v.1) φL₁) bL y
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1) x') =
        levelZeroDiracAt p₂ γ w ρ M u₂ Γ (blockMeanUnits (fun v ↦ β₂ v.1) φL₂) bL y
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1) x')) :
    (levelZeroPolymerKernel γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ X₁ Z₁ y).submatrix f₁ f₁ =
      (levelZeroPolymerKernel γ w ρ p₂ β₂ ℓ M Γ bL sc u₂ φL₂ X₂ Z₂ y).submatrix f₂ f₂ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ' * 1 = ℓ := ⟨ℓ, mul_one ℓ⟩
  have : NeZero ℓ' := ⟨fun h ↦ NeZero.ne (ℓ' * 1) (by rw [h, zero_mul])⟩
  rw [levelZeroPolymerKernel_mul_eq_perturbedPolymerKernel,
    levelZeroPolymerKernel_mul_eq_perturbedPolymerKernel]
  exact submatrix_perturbedPolymerKernel_eq_of_chart hNK₁ hNK₂ hs hE₁ hE₂ hwin hF₁ hF₂ Φ hψ hZ hX
    hk hf₁ hf₂ hf hcut
    (fun k ↦ levelZeroReference_eq_of_chart γ w ρ hE₁ M Γ bL y (hu k) (hφL k)) hF

/-- **The level-zero local determinant terms agree along a common lift** (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13233–13243 at zero, at data agreeing along the charts): under the
hypotheses of `submatrix_levelZeroPolymerKernel_eq_of_chart` at every `y > 0`, if moreover the
cutoffs of the corners in `Z₂` live in `f₂(U)` (`hcut₂`; the proof of
`submatrix_perturbedPolymerKernel_eq_of_chart` derives it from the others, it is not restated
here) and the restrictions of `F₀` and of `S` along `f₁`, `f₂` agree, the level-zero terms
`localDeterminantZero F₀ S S_{0,·}(Z)` of the two tori are equal: the propagators live over the
cutoffs of the corners in `Z` (`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`),
so in `f_i(U)`, and `localDeterminantZero_eq_of_submatrix` applies with `D = D' = 1`. -/
theorem localDeterminantZero_levelZeroPolymerKernel_eq_of_chart {ℓ sc : ℕ} [NeZero ℓ]
    {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂] (hNK₁ : sc * K₁ = N₁)
    (hNK₂ : sc * K₂ = N₂) (hs : 0 < sc) (hE₁ : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N₁)
    (hE₂ : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N₂)
    (hwin : 3 * sc + 4 * ℓ + 3 ≤ 4 * (ℓ * (3 * (sc / ℓ) / 2)))
    {p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₁)}
    {p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₂)} {B₁ B₂ : Type*} [DecidableEq B₁]
    [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hF₁ : ∀ y > 0, ∀ x e, levelZeroDiracAt p₁ γ w ρ M u₁ Γ (blockMeanUnits (fun v ↦ β₁ v.1) φL₁)
      bL y x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ ℓ)
    (hF₂ : ∀ y > 0, ∀ x e, levelZeroDiracAt p₂ γ w ρ M u₂ Γ (blockMeanUnits (fun v ↦ β₂ v.1) φL₂)
      bL y x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ ℓ)
    {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂] {X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁}
    {X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂} {Z₁ : Finset κ₁} {Z₂ : Finset κ₂}
    (Φ : {k // X₁ k ⊆ Z₁} ≃ {k // X₂ k ⊆ Z₂}) {ψ : κ₁ → κ₂} (hψ : Set.InjOn ψ Z₁)
    (hZ : Z₁.image ψ = Z₂) (hX : ∀ k, X₂ (Φ k) = (X₁ k).image ψ)
    (hk : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ ν, sc * (k.1 ν).val % ℓ = sc * ((Φ k).1 ν).val % ℓ)
    {U : Type*} [Finite U]
    {f₁ : U → ((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s}
    {f₂ : U → ((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s}
    (hf₁ : Injective f₁) (hf₂ : Injective f₂)
    (hf : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ t x, x.1.1 ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2) →
      (f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1) x ↔
        f₂ t = chartIndex (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1) x))
    (hcut : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 → z ∈ Set.range f₁)
    (hcut₂ : ∀ k : {k // X₂ k ⊆ Z₂}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 → z ∈ Set.range f₂)
    (hu : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2), ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1 z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1 z, μ)))
    (hφL : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2), ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1 z, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1 z, σ))
    (hF : ∀ y > 0, ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x x', x.1.1 ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2) →
      x'.1.1 ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2) →
      levelZeroDiracAt p₁ γ w ρ M u₁ Γ (blockMeanUnits (fun v ↦ β₁ v.1) φL₁) bL y
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ (3 * (sc / ℓ) / 2) sc k.1) x') =
        levelZeroDiracAt p₂ γ w ρ M u₂ Γ (blockMeanUnits (fun v ↦ β₂ v.1) φL₂) bL y
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ (3 * (sc / ℓ) / 2) sc (Φ k).1) x'))
    {F₀₁ S₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₀₂ S₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF₀ : F₀₁.submatrix f₁ f₁ = F₀₂.submatrix f₂ f₂)
    (hS : S₁.submatrix f₁ f₁ = S₂.submatrix f₂ f₂) :
    localDeterminantZero F₀₁ S₁ (levelZeroPolymerKernel γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ X₁ Z₁) =
      localDeterminantZero F₀₂ S₂
        (levelZeroPolymerKernel γ w ρ p₂ β₂ ℓ M Γ bL sc u₂ φL₂ X₂ Z₂) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hsupp₁ : ∀ y > 0, ∀ a b,
      levelZeroPolymerKernel γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ X₁ Z₁ y a b ≠ 0 →
        a ∈ Set.range f₁ ∧ b ∈ Set.range f₁ := fun y _ a b h ↦ by
    obtain ⟨⟨k, hk, ha⟩, ⟨k', hk', hb⟩⟩ :=
      exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero X₁ Z₁ h
    exact ⟨hcut ⟨k, hk⟩ a ha, hcut ⟨k', hk'⟩ b hb⟩
  have hsupp₂ : ∀ y > 0, ∀ a b,
      levelZeroPolymerKernel γ w ρ p₂ β₂ ℓ M Γ bL sc u₂ φL₂ X₂ Z₂ y a b ≠ 0 →
        a ∈ Set.range f₂ ∧ b ∈ Set.range f₂ := fun y _ a b h ↦ by
    obtain ⟨⟨k, hk, ha⟩, ⟨k', hk', hb⟩⟩ :=
      exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero X₂ Z₂ h
    exact ⟨hcut₂ ⟨k, hk⟩ a ha, hcut₂ ⟨k', hk'⟩ b hb⟩
  refine localDeterminantZero_eq_of_submatrix hf₁ hf₂ (F₀₁.submatrix f₁ f₁) (S₁.submatrix f₁ f₁)
    (fun y ↦ (levelZeroPolymerKernel γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ X₁ Z₁ y).submatrix f₁ f₁) 1 1
    hsupp₁ hsupp₂ ?_ ?_ ?_ ?_ (fun y _ ↦ ?_) (fun y hy ↦ ?_) <;>
    simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  · exact hF₀.symm
  · exact hS.symm
  · exact (submatrix_levelZeroPolymerKernel_eq_of_chart γ w ρ hNK₁ hNK₂ hs hE₁ hE₂ hwin M Γ bL y
      (hF₁ y hy) (hF₂ y hy) Φ hψ hZ hX hk hf₁ hf₂ hf hcut hu hφL (hF y hy)).symm

end Volume

end AffineSignedPerm
