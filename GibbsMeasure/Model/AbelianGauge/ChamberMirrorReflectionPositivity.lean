/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberReflectionPositivity
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorTorus
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorDiagonal

/-!
# Reflection positivity of the chamber law at the mirrors of the tori

The finite-volume photon–chamber-fermion law `chamberLaw` is reflection positive at every
coordinate link mirror and coordinate site mirror of the cubic torus `(ℤ/2N)ⁿ⁺¹`, and at every
diagonal and antidiagonal mirror of the split torus `ℤⁿ⁺¹ ⧸ diagSplitLattice τ σ m`, for every
`N, m ≥ 1`, in every dimension ([M] Theorem 4.10 = [Q] Theorem 2.5, scalar observables). The
background is `τ₀ · seam`, the seam of the mirror (`MirrorHeight.seam`, the adapted character
`χ(g₀) = -1`) times any background `τ₀` invariant under the reflection and trivial on the cut
links (`τ₀ = 1` is allowed).

The statements are in the vocabulary `RandomField.IsReflectionPositiveOn` of the field-strength
laws, with the torus reflections, steps and upper cells of the photon split reflections
(`torusReflAt`, `hatReflAt`, `diagRefl`, `torusUpperCells`, `torusSiteUpperCells`,
`diagonalUpperCells`, `SplitReflection.antidiagonalSplit`): the form of the hypotheses of
`CubicalCochain.eventually_isReflectionPositiveOn_map_periodicExtension_{link,site,diagonal}`.

## Main results

* `isReflectionPositiveOn_chamberLaw_torusLink`, `isReflectionPositiveOn_chamberLaw_torusSite`,
  `isReflectionPositiveOn_chamberLaw_diagonal`, `isReflectionPositiveOn_chamberLaw_antidiagonal`.

## References

* [M] the QED₃ manuscript, Definition 4.2, Lemma 4.3, Theorem 4.10.
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, Theorem 2.5.
-/

@[expose] public section

open MeasureTheory CubicalCochain LatticeGauge MeasureTheory.GibbsMeasure

namespace AffineSignedPerm.MirrorHeight

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {r : ℝ}

/-- **Reflection positivity at the coordinate link mirror `x_μ = -1/2` of the cubic torus**
`(ℤ/2N)ⁿ⁺¹`, for every `N ≥ 1`: the field strength of `chamberLaw` with background `τ₀ · seam`
is reflection positive on the observables of the upper cells `torusUpperCells N μ`. -/
theorem isReflectionPositiveOn_chamberLaw_torusLink (N : ℕ) [NeZero N] (μ : Fin (n + 1))
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (torusLink N μ).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (torusLink N μ).photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((AbelianGauge.chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M
        (τ₀ * (torusLink N μ).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      (pullback (R := ℝ) (torusReflAt N μ) (LatticeReflection.torusLink N μ).dirs
        (LatticeReflection.torusLink N μ).sign (Pi.single · 1) 2)
      (torusUpperCells N μ 2) := by
  have h := (torusLink N μ).toChamberMirror.isReflectionPositiveOn_map_fieldStrength_chamberLaw
    hσ hσσ hw hρ M hτ₀ hτ₀cut hr
  simp only [toChamberMirror_photon, toChamberMirror_seam, torusLink_photon,
    SplitReflection.congrSteps_toFun, SplitReflection.congrSteps_dirs,
    SplitReflection.congrSteps_sign, SplitReflection.congrSteps_upper,
    SplitReflection.congrSteps_boundary] at h
  rw [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicTorusProjHom (n + 1) N (Pi.single μ 1)) (1 + 1)
    = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
      congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicTorusProjHom_steps (n + 1) N).symm] at h
  exact h.mono Set.subset_union_left

/-- **Reflection positivity at the coordinate site mirror `x_μ = 0` of the cubic torus**
`(ℤ/2N)ⁿ⁺¹`, for every `N ≥ 1`: the field strength of `chamberLaw` with background `τ₀ · seam`
is reflection positive on the observables of the upper cells `torusSiteUpperCells N μ`. -/
theorem isReflectionPositiveOn_chamberLaw_torusSite (N : ℕ) [NeZero N] (μ : Fin (n + 1))
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (torusSite N μ).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (torusSite N μ).photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((AbelianGauge.chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M
        (τ₀ * (torusSite N μ).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      (pullback (R := ℝ) (hatReflAt N μ) (LatticeReflection.torusLink N μ).dirs
        (LatticeReflection.torusLink N μ).sign (Pi.single · 1) 2)
      (torusSiteUpperCells N μ 2) := by
  have h := (torusSite N μ).toChamberMirror.isReflectionPositiveOn_map_fieldStrength_chamberLaw
    hσ hσσ hw hρ M hτ₀ hτ₀cut hr
  simp only [toChamberMirror_photon, toChamberMirror_seam, torusSite_photon,
    SplitReflection.congrSteps_toFun, SplitReflection.congrSteps_dirs,
    SplitReflection.congrSteps_sign, SplitReflection.congrSteps_upper,
    SplitReflection.congrSteps_boundary] at h
  rw [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicTorusProjHom (n + 1) N (Pi.single μ 1)) (1 + 1)
    = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
      congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicTorusProjHom_steps (n + 1) N).symm] at h
  exact h.mono Set.subset_union_left

open Classical in
/-- **Reflection positivity at the diagonal mirror `x_μ - x_ν = k` of the split torus**
`ℤⁿ⁺¹ ⧸ diagSplitLattice μ ν m`, for every `m ≥ 1`: the field strength of `chamberLaw` with
background `τ₀ · seam` is reflection positive on the observables of the upper cells
`diagonalUpperCells μ ν k`. -/
theorem isReflectionPositiveOn_chamberLaw_diagonal {μ ν : Fin (n + 1)} (hμν : μ ≠ ν) (m : ℕ)
    [NeZero m] (k : ℤ) [Fintype ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m)]
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (diagonal hμν m k).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (diagonal hμν m k).photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' (diagSplitLattice μ ν m)) σ w ρ M
        (τ₀ * (diagonal hμν m k).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      (pullback (R := ℝ) (diagRefl μ ν k (comp_swap_mem_diagSplitLattice m)) (Equiv.swap μ ν) 1
        (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin (n + 1) → Fin (n + 1) → ℤ)) 2)
      (diagonalUpperCells μ ν k (dvd_sub_of_mem_diagSplitLattice m) 2) :=
  ((diagonal hμν m k).toChamberMirror.isReflectionPositiveOn_map_fieldStrength_chamberLaw
    hσ hσσ hw hρ M hτ₀ hτ₀cut hr).mono Set.subset_union_left

open Classical in
/-- **Reflection positivity at the antidiagonal mirror `x_μ + x_ν = k` of the split torus**
`ℤⁿ⁺¹ ⧸ diagSplitLattice μ ν m`, for every `m ≥ 1`: the field strength of `chamberLaw` with
background `τ₀ · seam` is reflection positive on the observables of the upper cells of
`SplitReflection.antidiagonalSplit μ ν m k`. -/
theorem isReflectionPositiveOn_chamberLaw_antidiagonal {μ ν : Fin (n + 1)} (hμν : μ ≠ ν)
    (m : ℕ) [NeZero m] (k : ℤ) [Fintype ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m)]
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (antidiagonal hμν m k).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (antidiagonal hμν m k).photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' (diagSplitLattice μ ν m)) σ w ρ M
        (τ₀ * (antidiagonal hμν m k).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      (pullback (R := ℝ) (SplitReflection.antidiagonalSplit hμν m k).toFun (Equiv.swap μ ν)
        (SplitReflection.antidiagonalSplit hμν m k).sign
        (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin (n + 1) → Fin (n + 1) → ℤ)) 2)
      ((SplitReflection.antidiagonalSplit hμν m k).upper 2) :=
  ((antidiagonal hμν m k).toChamberMirror.isReflectionPositiveOn_map_fieldStrength_chamberLaw
    hσ hσσ hw hρ M hτ₀ hτ₀cut hr).mono Set.subset_union_left

end AffineSignedPerm.MirrorHeight
