/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLawReflection
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorTorus
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorDiagonal
public import GibbsMeasure.Model.ChamberDirac.MirrorSeam

/-!
# Reflection invariance of the chamber law at a mirror

For height data `H` of a mirror (`AffineSignedPerm.MirrorHeight`), the reflected seam is the seam
up to the gauge `-1` on the photon sites at the far level (`MirrorHeight.reflectLinkField_seam`).
Hence, for every background `τ₀` invariant under the reflection, the law `chamberLaw` with
background `τ₀ · seam` (the law whose reflection positivity is
`isReflectionPositiveOn_map_fieldStrength_chamberLaw`) is invariant under the reflection
(`MirrorHeight.measurePreserving_reflect_chamberLaw`), and so is its field-strength law under the
oriented pullback (`MirrorHeight.measurePreserving_pullback_map_fieldStrength_chamberLaw`): the
statement "it is invariant under this reflection" of [M] Theorem 4.10 / LPM1 Proposition
`thm:reg-adapted-positivity`.

The per-family statements at the coordinate link and site mirrors of the cubic torus and at the
diagonal and antidiagonal mirrors of the split torus are in the form of the hypotheses of
`CubicalCochain.eventually_isReflectionPositiveOn_map_periodicExtension_{link,site,diagonal}`.

## References

* [M] the QED₃ manuscript, Theorem 4.10.
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.4.
-/

@[expose] public section

open MeasureTheory CubicalCochain LatticeGauge MeasureTheory.GibbsMeasure

namespace AffineSignedPerm.MirrorHeight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {p : (Fin (n + 1) → ℤ) →+ X} (H : MirrorHeight p) {s : Type*} [Fintype s] [DecidableEq s]
  {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
  (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) {r : ℝ}

include hσ hσσ in
/-- **Reflection invariance of the law at a mirror**: for a background `τ₀` invariant under the
reflection, the reflection preserves `chamberLaw` with background `τ₀ · seam`. -/
theorem measurePreserving_reflect_chamberLaw
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField H.photon.toLatticeReflection τ₀ = τ₀) (hr : 0 < r) :
    MeasurePreserving (AbelianGauge.reflect H.photon.toLatticeReflection r 1)
      (AbelianGauge.chamberLaw p σ w ρ M (τ₀ * H.seam) r)
      (AbelianGauge.chamberLaw p σ w ρ M (τ₀ * H.seam) r) :=
  AbelianGauge.measurePreserving_reflect_chamberLaw w ρ M (τ₀ * H.seam) hσ hσσ
    H.photon.toLatticeReflection H.normal_dvd H.signedPerm_eq hr (g := H.levelGauge)
    (by rw [reflectLinkField_mul, hτ₀, H.reflectLinkField_seam, mul_assoc])

include hσ hσσ in
/-- **Reflection invariance of the field-strength law at a mirror**: for a background `τ₀`
invariant under the reflection, the oriented pullback preserves the field-strength law of
`chamberLaw` with background `τ₀ · seam`. -/
theorem measurePreserving_pullback_map_fieldStrength_chamberLaw
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField H.photon.toLatticeReflection τ₀ = τ₀) (hr : 0 < r) :
    MeasurePreserving
      (pullback H.photon.toFun H.photon.dirs H.photon.sign (fun μ ↦ p (Pi.single μ 1)) (1 + 1))
      ((AbelianGauge.chamberLaw p σ w ρ M (τ₀ * H.seam) r).map
        (AbelianGauge.fieldStrength _ r 1))
      ((AbelianGauge.chamberLaw p σ w ρ M (τ₀ * H.seam) r).map
        (AbelianGauge.fieldStrength _ r 1)) :=
  AbelianGauge.measurePreserving_pullback_map_fieldStrength_chamberLaw w ρ M (τ₀ * H.seam) hσ
    hσσ H.photon.toLatticeReflection H.normal_dvd H.signedPerm_eq hr (g := H.levelGauge)
    (by rw [reflectLinkField_mul, hτ₀, H.reflectLinkField_seam, mul_assoc])

/-! ### The torus mirror families -/

include hσ hσσ in
/-- **Invariance at the coordinate link mirror `x_μ = -1/2` of the cubic torus** `(ℤ/2N)ⁿ⁺¹`:
for a reflection-invariant background `τ₀`, the torus reflection preserves the field-strength law
of `chamberLaw` with background `τ₀ · seam`. -/
theorem measurePreserving_chamberLaw_torusLink (N : ℕ) [NeZero N] (μ : Fin (n + 1))
    {τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (torusLink N μ).photon.toLatticeReflection τ₀ = τ₀) (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (torusReflAt N μ) (LatticeReflection.torusLink N μ).dirs
        (LatticeReflection.torusLink N μ).sign (Pi.single · 1) 2)
      ((AbelianGauge.chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M
        (τ₀ * (torusLink N μ).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      ((AbelianGauge.chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M
        (τ₀ * (torusLink N μ).seam) r).map (AbelianGauge.fieldStrength _ r 1)) := by
  have h := (torusLink N μ).measurePreserving_pullback_map_fieldStrength_chamberLaw hσ hσσ w ρ M
    hτ₀ hr
  simp only [torusLink_photon, SplitReflection.congrSteps_toFun, SplitReflection.congrSteps_dirs,
    SplitReflection.congrSteps_sign] at h
  rwa [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicTorusProjHom (n + 1) N (Pi.single μ 1)) (1 + 1)
    = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
      congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicTorusProjHom_steps (n + 1) N).symm] at h

include hσ hσσ in
/-- **Invariance at the coordinate site mirror `x_μ = 0` of the cubic torus** `(ℤ/2N)ⁿ⁺¹`. -/
theorem measurePreserving_chamberLaw_torusSite (N : ℕ) [NeZero N] (μ : Fin (n + 1))
    {τ₀ : CubicalCell (Fin (n + 1) → ZMod (2 * N)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (torusSite N μ).photon.toLatticeReflection τ₀ = τ₀) (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (hatReflAt N μ) (LatticeReflection.torusLink N μ).dirs
        (LatticeReflection.torusLink N μ).sign (Pi.single · 1) 2)
      ((AbelianGauge.chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M
        (τ₀ * (torusSite N μ).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      ((AbelianGauge.chamberLaw (cubicTorusProjHom (n + 1) N) σ w ρ M
        (τ₀ * (torusSite N μ).seam) r).map (AbelianGauge.fieldStrength _ r 1)) := by
  have h := (torusSite N μ).measurePreserving_pullback_map_fieldStrength_chamberLaw hσ hσσ w ρ M
    hτ₀ hr
  simp only [torusSite_photon, SplitReflection.congrSteps_toFun, SplitReflection.congrSteps_dirs,
    SplitReflection.congrSteps_sign] at h
  rwa [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicTorusProjHom (n + 1) N (Pi.single μ 1)) (1 + 1)
    = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
      congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicTorusProjHom_steps (n + 1) N).symm] at h

open Classical in
include hσ hσσ in
/-- **Invariance at the diagonal mirror `x_μ - x_ν = k` of the split torus**. -/
theorem measurePreserving_chamberLaw_diagonal {μ ν : Fin (n + 1)} (hμν : μ ≠ ν) (m : ℕ)
    [NeZero m] (k : ℤ) [Fintype ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m)]
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (diagonal hμν m k).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (diagRefl μ ν k (comp_swap_mem_diagSplitLattice m)) (Equiv.swap μ ν) 1
        (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin (n + 1) → Fin (n + 1) → ℤ)) 2)
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' (diagSplitLattice μ ν m)) σ w ρ M
        (τ₀ * (diagonal hμν m k).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' (diagSplitLattice μ ν m)) σ w ρ M
        (τ₀ * (diagonal hμν m k).seam) r).map (AbelianGauge.fieldStrength _ r 1)) :=
  (diagonal hμν m k).measurePreserving_pullback_map_fieldStrength_chamberLaw hσ hσσ w ρ M hτ₀ hr

open Classical in
include hσ hσσ in
/-- **Invariance at the antidiagonal mirror `x_μ + x_ν = k` of the split torus**. -/
theorem measurePreserving_chamberLaw_antidiagonal {μ ν : Fin (n + 1)} (hμν : μ ≠ ν) (m : ℕ)
    [NeZero m] (k : ℤ) [Fintype ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m)]
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ diagSplitLattice μ ν m) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (antidiagonal hμν m k).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (SplitReflection.antidiagonalSplit hμν m k).toFun (Equiv.swap μ ν)
        (SplitReflection.antidiagonalSplit hμν m k).sign
        (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin (n + 1) → Fin (n + 1) → ℤ)) 2)
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' (diagSplitLattice μ ν m)) σ w ρ M
        (τ₀ * (antidiagonal hμν m k).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' (diagSplitLattice μ ν m)) σ w ρ M
        (τ₀ * (antidiagonal hμν m k).seam) r).map (AbelianGauge.fieldStrength _ r 1)) :=
  (antidiagonal hμν m k).measurePreserving_pullback_map_fieldStrength_chamberLaw hσ hσσ w ρ M hτ₀
    hr

end AffineSignedPerm.MirrorHeight
