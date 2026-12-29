/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariantKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerSubstitution

/-!
# Proposition 3 of CMP 102b at the chart of a background with the layer bound

T. Bałaban, CMP 102 (1985), 277, Proposition 3 (PDF p. 289): the linearising transformation
`A′ ↦ A′ - H D(A′)` at the chart of the retained rows at a background with the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on the space of every scaling of the fields whose link weights are at
least the layer scale (the configuration norm of the print is one), with one choice of the
constants for all its clauses.

* `exists_linearizingMap_structureNewCoordC_spec_of_layer`: REDUCTION of Proposition 3, with the
  remark on `D^{(2)}` after it, to (45), (46) of `H` and, for (73), the value bound of the kernel
  of `H` used inside (69).
* `exists_pos_radius_linearizingMap_structureNewCoordC_spec`: for all constants of the signs of
  that statement there is a radius `ε₃ > 0` with every condition on `ε₃` there.
* `linearizingMap_structureNewCoordC_spec_flat_witness`: its hypotheses on
  the background, the scaling and `H`, and its rate conditions, hold together at the flat
  background with the flat `H`.
* `exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer`:
  REDUCTION of the bound of the derivative `𝔇₂` of `D₃ = D - C^{(2)}` used in (86) to the
  hypotheses of the clause (73) of the package: (73) with `‖A′‖² / ε₃` in the place of `ε₃`.
* `exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_sq`:
  the same at the print's strength in the form of (98): `K ‖A′‖²` for `‖A′‖ < a₃`, the radius
  `a₃` and `K` chosen before the volume, the domains, the background and `H`.
* `norm_apply_fderiv_sub_half_fderiv_fderiv_apply_le`: the second-order Schwarz bound for the
  derivative of the cubic part `D(x) - ½ Φ″(0) x x` of a holomorphic map, in one direction.
* `exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer`: REDUCTION of Proposition 3 with
  the bound of `𝔇₂` and the transposes `𝔇*`, `𝔇₂*` tested on `δ_l u`, at ONE choice of the
  constants (the form in which (85), (88)–(90) read them).
* `norm_sum_clm_fderiv_single_rate_witness`: the rate conditions of the transposes hold for every
  large separation, and the families `M s^r · id` have the size bound.
-/

@[expose] public section

open Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: a REDUCTION of T. Bałaban, CMP 102 (1985), 277, Proposition 3 (PDF p. 289), with
the remark on `D^{(2)}` after it, at the chart of the retained rows at a background with the layer
bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on the space of every scaling `S` of the fields whose link weights
are at least the layer scale, to the properties of `H` named first: (45) in the carrier's
block-sum form, (46) (`‖H‖ ≤ B₀`) and, for (73) only, the value bound of the kernel of `H` used
inside (69) in the entry form of
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` (one constant `B₀` for
(46) and (69), as printed). The operator `H` of the print at `W` is owed by its construction. On
the scope `N ≥ ν₁`, separation `ϱ ≥ ϱ₀`, with `F = contourFamily`. The print's smallness
`2 ε₃ ≤ c₄`, `18 C₂ B₀ d c₁(½) ε₃ ≤ 1` is here `2 ε₃ ≤ c₄`, `18 C₂ B₀ ε₃ ≤ 1` for every clause but
(73); WEAKER THAN THE PRINT for (73): the conditions on `ε₃` and the rates of
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` (with `a = ε₃`,
`η = B₀`) are hypotheses of that clause, and its bound has the form there. The constants are
chosen before the volume, the depth, the domains, the background, `H`, `B₀` and `ε₃`.

**Proposition 3 at the chart of a background with the layer bound.** For `2 ≤ L` there are
`α₀ > 0`, `C₂ ≥ 0`, `c₄ > 0`, `C ≥ 0`, `ρT > 0`, `ρc > 0`, `M ≥ 0`, `ν₁` and `ϱ₀`, depending on
`d`, `L` and the algebra, such that for every tower, domain sequence, background, scaled space
and `H` with (45), `‖H‖ ≤ B₀`, `B₀ > 0`, and every `ε₃ > 0` with `2 ε₃ ≤ c₄` and
`18 C₂ B₀ ε₃ ≤ 1`, the map `D = linearizingMap (Φ - Φ′(0)) H` is holomorphic on the ball of
radius `ε₃`; for `‖A′‖ < ε₃`: `Φ(A′ - H D(A′)) = Φ′(0) A′` ((48)), `‖D(A′)‖ ≤ 4 C₂ ‖A′‖²` ((55))
and `‖A′ - H D(A′)‖ < 2 ε₃` (the range in the set with `2 ε₃`); for `0 < ε₂ ≤ ε₃ / 4` every
`A₀` with `‖A₀‖ < ε₂` is `A′ - H D(A′)` for an `A′` with `‖A′‖ < 2 ε₂` and `Φ(A₀) = Φ′(0) A′`,
the only one with `‖A′‖ ≤ 2 ε₂` (the range contains the set with `ε₂`); `D″(0) = Φ″(0)`
(`D^{(2)} = C^{(2)}`); and (73) in the form of
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer`. Proof:
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer`,
`exists_sub_linearizingMap_structureNewCoordC_bijOn_of_layer`,
`exists_fderiv_fderiv_linearizingMap_structureNewCoordC_zero_of_layer` and
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` at one choice of the
constants (`C₂` the largest and `c₄` the smallest of theirs). -/
theorem exists_linearizingMap_structureNewCoordC_spec_of_layer [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ c₄ > 0, ∃ C ≥ 0, ∃ ρT > 0, ∃ ρc > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ,
      ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → 0 < B₀ → ∀ ε₃ : ℝ, 0 < ε₃ → 2 * ε₃ ≤ c₄ → 18 * C₂ * B₀ * ε₃ ≤ 1 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      AnalyticOnNhd ℂ D (ball 0 ε₃) ∧
      (∀ A' ∈ ball (0 : ScaledSup S) ε₃,
        Φ (A' - H (D A')) = fderiv ℂ Φ 0 A' ∧ ‖D A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 ∧
          ‖A' - H (D A')‖ < 2 * ε₃) ∧
      (∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ ε₃ → ∀ A₀ ∈ ball (0 : ScaledSup S) ε₂,
        ∃ A', ‖A'‖ < 2 * ε₂ ∧ A' - H (D A') = A₀ ∧ Φ A₀ = fderiv ℂ Φ 0 A' ∧
          ∀ A'' : ScaledSup S, ‖A''‖ ≤ 2 * ε₂ → A'' - H (D A'') = A₀ → A'' = A') ∧
      fderiv ℂ (fderiv ℂ D) 0 = fderiv ℂ (fderiv ℂ Φ) 0 ∧
      ∀ δ₀ δ g : ℝ, 0 ≤ δ → 0 < g →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ε₃ ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * B₀ + 1)) →
      2 * (24 * M / ρc ^ 2) * B₀ * ε₃ ≤ 1 → 2 * ε₃ ≤ ρT → 2 * ε₃ ≤ ρc →
      2 * Fintype.card ι * L * C * (2 * ε₃) *
          Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
          (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2 →
      ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨α₁, hα₁, C₁, hC₁, c₁, hc₁, ν₁, ϱ₁, H1⟩ :=
    exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₂, hα₂, C₂', -, c₂, hc₂, ν₂, ϱ₂, H2⟩ :=
    exists_sub_linearizingMap_structureNewCoordC_bijOn_of_layer.{_, _, _, 0} (ι := ι) (A := A) hL
  obtain ⟨α₃, hα₃, C₃, -, c₃, hc₃, ν₃, ϱ₃, H3⟩ :=
    exists_fderiv_fderiv_linearizingMap_structureNewCoordC_zero_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₄, hα₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₄, ϱ₄, H4⟩ :=
    exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer (ι := ι) (A := A) hL
  refine ⟨min (min α₁ α₂) (min α₃ α₄), lt_min (lt_min hα₁ hα₂) (lt_min hα₃ hα₄),
    max C₁ (max C₂' C₃), le_max_of_le_left hC₁, min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃),
    C, hC, ρT, hρT, ρc, hρc, M, hM, max (max ν₁ ν₂) (max ν₃ ν₄), max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄ hεC ↦ ?_⟩
  intro Φ D
  have hCB : ∀ C' : ℝ, C' ≤ max C₁ (max C₂' C₃) → 18 * C' * B₀ * ε₃ ≤ 1 := fun C' hC' ↦
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC' (by norm_num)) hB₀.le) hε₃.le) hεC
  have h1 := H1 N K Mc (((le_max_left _ _).trans (le_max_left _ _)).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W α hα
    (hαα.trans ((min_le_left _ _).trans (min_le_left _ _))) hW κ S hS H B₀ hH hHB hB₀ ε₃ hε₃
    (hc₄.trans (min_le_left _ _)) (hCB C₁ (le_max_left _ _))
  have h2 := H2 N K Mc (((le_max_right _ _).trans (le_max_left _ _)).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) W α hα
    (hαα.trans ((min_le_left _ _).trans (min_le_right _ _))) hW κ S hS H B₀ hH hHB hB₀ ε₃ hε₃
    (hc₄.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hCB C₂' ((le_max_left _ _).trans (le_max_right _ _)))
  have h3 := H3 N K Mc (((le_max_left _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) W α hα
    (hαα.trans ((min_le_right _ _).trans (min_le_left _ _))) hW κ S hS H B₀ hH hHB hB₀ ε₃ hε₃
    (hc₄.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hCB C₃ ((le_max_right _ _).trans (le_max_right _ _)))
  have h4 := H4 N K Mc (((le_max_right _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) W α hα
    (hαα.trans ((min_le_right _ _).trans (min_le_right _ _))) hW κ S hS H B₀ hH hHB
  have hD1 : AnalyticOnNhd ℂ D (ball 0 ε₃) := h1.1
  have hD2 : ∀ A' ∈ ball (0 : ScaledSup S) ε₃,
      Φ (A' - H (D A')) = fderiv ℂ Φ 0 A' ∧ ‖D A'‖ ≤ 4 * max C₁ (max C₂' C₃) * ‖A'‖ ^ 2 ∧
        ‖A' - H (D A')‖ < 2 * ε₃ := by
    intro A' hA'
    refine ⟨(h1.2 A' hA').1, ((h1.2 A' hA').2.2.1).trans ?_, (h2.1 A' hA').2.1⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by norm_num)) (sq_nonneg _)
  exact ⟨hD1, hD2, h2.2, h3.1, fun δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5 ↦
    h4 B₀ δ₀ δ g hB₀.le hδ hg hker hθ hθg hcond ε₃ ha1 ha2 ha3 ha4 ha5⟩

omit [LinearOrder ι] in
/-- **A radius with every condition of the Proposition 3 package**: for all constants `C₂ ≥ 0`,
`c₄ > 0`, `C ≥ 0`, `ρT > 0`, `ρc > 0`, `M ≥ 0` (the signs of the constants of
`exists_linearizingMap_structureNewCoordC_spec_of_layer`), `B₀ > 0`, `δ` and `g > 0`, some
`ε₃ > 0` satisfies all the conditions on `ε₃` of that statement: `2 ε₃ ≤ c₄`,
`18 C₂ B₀ ε₃ ≤ 1` and the conditions of its clause (73) at `a = ε₃`, `η = B₀`. (The regime part
of the joint witness: these hypotheses hold together whatever the constants.) -/
theorem exists_pos_radius_linearizingMap_structureNewCoordC_spec {L : ℕ}
    {C₂ c₄ C ρT ρc M B₀ δ g : ℝ} (hC₂ : 0 ≤ C₂) (hc₄ : 0 < c₄) (hC : 0 ≤ C) (hρT : 0 < ρT)
    (hρc : 0 < ρc) (hM : 0 ≤ M) (hB₀ : 0 < B₀) (hg : 0 < g) :
    ∃ ε₃ > 0, 2 * ε₃ ≤ c₄ ∧ 18 * C₂ * B₀ * ε₃ ≤ 1 ∧
      ε₃ ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * B₀ + 1)) ∧
      2 * (24 * M / ρc ^ 2) * B₀ * ε₃ ≤ 1 ∧ 2 * ε₃ ≤ ρT ∧ 2 * ε₃ ≤ ρc ∧
      2 * Fintype.card ι * L * C * (2 * ε₃) *
          Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
          (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * Fintype.card ι * L * C * 2 *
      Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
      (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) := ⟨_, rfl⟩
  have hS := Multiscale.layerSumConst_nonneg (Fintype.card ι) L (g / 2 / 4)
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hCB : 0 ≤ 18 * C₂ * B₀ := by positivity
  have hKB : 0 ≤ 4 * (24 * M / ρc ^ 2) * B₀ := by positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 18 * C₂ * B₀ + 4 * (24 * M / ρc ^ 2) * B₀ + 2 * X + 1 :=
    ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  have hmul : ∀ c : ℝ, 0 ≤ c → c ≤ T → ∀ e : ℝ, 0 ≤ e → e ≤ 1 / T → c * e ≤ 1 := by
    intro c hc hcT e he heT
    calc c * e ≤ T * (1 / T) := mul_le_mul hcT heT he hT0.le
      _ = 1 := by field_simp
  refine ⟨min (min (c₄ / 2) (ρc / 8)) (min (ρT / 2) (1 / T)), lt_min (lt_min (by positivity)
    (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  set e := min (min (c₄ / 2) (ρc / 8)) (min (ρT / 2) (1 / T))
  have he0 : 0 ≤ e := le_of_lt (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity)))
  have h1 : e ≤ c₄ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : e ≤ ρc / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : e ≤ ρT / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : e ≤ 1 / T := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by linarith, ?_, le_min h2 ?_, ?_, by linarith, by linarith, ?_⟩
  · exact hmul _ hCB (by rw [hT]; linarith) e he0 h4
  · have hT' : 4 * (24 * M / ρc ^ 2) * B₀ + 1 ≤ T := by rw [hT]; linarith
    calc e ≤ 1 / T := h4
      _ ≤ 1 / (4 * (24 * M / ρc ^ 2) * B₀ + 1) :=
        one_div_le_one_div_of_le (by positivity) hT'
  · have h := hmul (4 * (24 * M / ρc ^ 2) * B₀) hKB (by rw [hT]; linarith) e he0 h4
    have h' : 0 ≤ 2 * (24 * M / ρc ^ 2) * B₀ * e := by positivity
    nlinarith
  · have h := hmul (2 * X) (by positivity) (by rw [hT]; linarith) e he0 h4
    have e2 : 2 * Fintype.card ι * L * C * (2 * e) *
        Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) = X * e := by
      rw [hX]
      ring
    rw [e2]
    linarith

/-- **Joint witness of the hypotheses of `exists_linearizingMap_structureNewCoordC_spec_of_layer`
at the flat background.** There are `B₀ > 0`, `δ₀ > 0` and `ϱ₁`, depending on `d`, `L` and the
algebra, such that for every separation `ϱ ≥ ϱ₁` the rate conditions of the clause (73) hold at
`δ = δ₀ / 4`, `g = δ₀ / 2`, and for every torus base `N`, depth `K` and side `Mc` the whole torus
is a domain sequence and a complete axial order exists; for every domain sequence `Ω`, every
`α ≥ 0` and every complete axial order `o`, at the background `W = 1`, the scaling
`S = layerCurlScaling` and the flat `H = towerFlatVariationalH A L K N Ω o`, these hold together:
the layer bound of the plaquettes, the link weights, (45), `‖H‖ ≤ B₀` and the value bound of the
kernel of `H` in the entry form at `(B₀, δ₀)` (`norm_toFun_towerFlatVariationalH_single_le` with
CMP 102b (161), `Multiscale.exists_norm_flatVariationalH_le`). With
`exists_pos_radius_linearizingMap_structureNewCoordC_spec` (a radius `ε₃` for every choice of the
constants) every hypothesis of the package holds jointly at `W = 1`.

Exercises: (i) premise satisfiability, in the flat regime `W = 1` only: all hypotheses jointly,
at every `N`, `K`, `α ≥ 0` and `ϱ ≥ ϱ₁`; the regime-dependent hypotheses `N ≥ ν₁`, `ϱ ≥ ϱ₀`,
`α ≤ α₀` are covered by "every", the rate conditions are compiled here for `ϱ ≥ ϱ₁`, the
conditions on `ε₃` by the radius lemma. Not (ii). Not (iii): the background is flat. At a
background `W ≠ 1` the hypotheses on `H` are properties of the operator `H` of the print at `W`,
owed by its construction: no witness of them at `W ≠ 1` is given here. -/
theorem linearizingMap_structureNewCoordC_spec_flat_witness [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀ > 0, ∃ δ₀ > 0, ∃ ϱ₁ : ℝ, ∀ ϱ : ℝ, ϱ₁ ≤ ϱ →
      (Real.log L / (ϱ - 1) ≤ δ₀ - (δ₀ / 4 + δ₀ / 2) ∧ Real.log L / (ϱ - 1) ≤ δ₀ / 2 / 2 ∧
        2 * Fintype.card ι * Real.log L ≤ δ₀ / 2 / 2 / 4 / 2 * (ϱ - 1)) ∧
      ∀ (N K Mc : ℕ) [NeZero N],
      IsDomainSequence L N K Mc ϱ (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      (∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o) ∧
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ (α : ℝ), 0 ≤ α → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
            1‖ ≤ α / Multiscale.layerScale L K Ω p.site ^ 2) ∧
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ (layerCurlScaling A L K N Ω).weight l) ∧
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
            (fun l ↦ realPart (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l)) b.1 :
              A) +
          Complex.I • (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l))
              b.1 : A) = w j b) ∧
      ‖towerFlatVariationalH A L K N Ω o‖ ≤ B₀ ∧
      ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  obtain ⟨η, hη, ϱ₂, Hw⟩ :=
    structureNewCoordC_layer_towerFlatVariationalH_witness (ι := ι) (A := A) hL
  obtain ⟨B₁, δ₀, ϱ₃, -, hδ₀, Hk⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg (Nat.one_le_cast.2 (NeZero.pos L))
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine ⟨max η B₁ + 1, lt_of_lt_of_le one_pos (le_add_of_nonneg_left (le_max_of_le_left hη)),
    δ₀, hδ₀,
    max (max ϱ₂ ϱ₃) (2 + 64 * (Fintype.card ι + 1) * Real.log L / δ₀), fun ϱ hϱ ↦ ⟨?_, ?_⟩⟩
  · have hR : 2 + 64 * (Fintype.card ι + 1) * Real.log L / δ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
    have hq : 0 ≤ 64 * (Fintype.card ι + 1) * Real.log L / δ₀ := by positivity
    have hu : 0 < ϱ - 1 := by linarith
    have key : 64 * (Fintype.card ι + 1) * Real.log L ≤ (ϱ - 1) * δ₀ := by
      have h1 : 64 * (Fintype.card ι + 1) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
      exact (div_le_iff₀ hδ₀).1 h1
    have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hℓ
    refine ⟨(div_le_iff₀ hu).2 (by nlinarith), (div_le_iff₀ hu).2 (by nlinarith), by nlinarith⟩
  · intro N K Mc _
    obtain ⟨hdom, hord, H⟩ := Hw ϱ (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) N K Mc
    refine ⟨hdom, hord, fun Ω hΩ α hα o ho ho' ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := H Ω hΩ α hα o ho ho'
    have hB : B₁ ≤ max η B₁ + 1 := by linarith [le_max_right η B₁]
    refine ⟨h1, h2, h3, h4.trans (by linarith [le_max_left η B₁]), fun p w l ↦ ?_⟩
    have hk := Hk ϱ (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) (towerSize L N K) K Ω
      o hΩ.isMultiscaleGeometry ho ho' hΩ.separated_of_one_le
    refine (norm_toFun_towerFlatVariationalH_single_le hΩ o (fun x ν c ↦ (hk.2.2 x ν c).1) p w
      l).trans ?_
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
      (Real.exp_pos _).le) (inv_nonneg.2 (pow_nonneg hL0.le _))) (norm_nonneg w)

/-- Said first: a REDUCTION of the bound of the derivative `𝔇₂` of `D₃ = D - C^{(2)}` that
T. Bałaban, CMP 102 (1985), 277, (86) (PDF p. 291) uses (the bound (73) with `ε₃²` in the place
of `ε₃`; `D₃` of (78), `C^{(2)}(A′) = ½ C″(0) A′ A′` the quadratic part of `C = Φ - Φ′(0)`), at
the chart of the retained rows at a background with the layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on
the space of every scaling `S` of the fields whose link weights are at least the layer scale, to
the hypotheses of the clause (73) of `exists_linearizingMap_structureNewCoordC_spec_of_layer`:
(45), (46) of `H` and the value bound of the kernel of `H` used inside (69). The operator `H` of
the print at `W` is owed by its construction. WEAKER THAN THE PRINT as that clause (the rates `δ`,
`g`, the scale `ℓ(l)` of the link, the conditions on `ε₃`), and with `‖A′‖² / ε₃` in the place of
`ε₃²`: for `‖A′‖ < ε ≤ ε₃` the bound is the print's with `ε` for the radius of `A′` and the
constant `8 L C e^{δ r₀} / ε₃`. The joint witness of the hypotheses is the one of the package,
`linearizingMap_structureNewCoordC_spec_flat_witness` with
`exists_pos_radius_linearizingMap_structureNewCoordC_spec` (flat background only).

**The derivative of the cubic part of the linearising map at the chart.** With the constants of
`exists_linearizingMap_structureNewCoordC_spec_of_layer`, under its hypotheses and those of its
clause (73), `D₃(A′) = D(A′) - ½ Φ″(0) A′ A′` satisfies, for `‖A′‖ < ε₃`, every fine link `l`,
`u ∈ A` and row `(j, c)`,
`‖D₃′(A′) (δ_l u) (j, c)‖ ≤ 8 L C e^{δ r₀} (‖A′‖² / ε₃) ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. Proof: for fixed `(l, u, j, c)` the map `z ↦ D′(z) (δ_l u) (j, c)` is
holomorphic on the ball of radius `ε₃` with the bound (73) of the package, `B ‖z‖`; the
second-order Schwarz bound (`LargeField.norm_apply_sub_fderiv_apply_le`, applied to
`z ↦ D′(z) - D′(0)`) gives `‖(D′(A′) - D″(0) A′) (δ_l u) (j, c)‖ ≤ 2 B ‖A′‖² / ε₃`; and
`D₃′(A′) = D′(A′) - Φ″(0) A′` because `Φ″(0) = D″(0)` (the package) is symmetric (`D` is
holomorphic at `0`). -/
theorem exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer
    [Nonempty ι] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ c₄ > 0, ∃ C ≥ 0, ∃ ρT > 0, ∃ ρc > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ,
      ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → 0 < B₀ → ∀ ε₃ : ℝ, 0 < ε₃ → 2 * ε₃ ≤ c₄ → 18 * C₂ * B₀ * ε₃ ≤ 1 →
      ∀ δ₀ δ g : ℝ, 0 ≤ δ → 0 < g →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ε₃ ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * B₀ + 1)) →
      2 * (24 * M / ρc ^ 2) * B₀ * ε₃ ≤ 1 → 2 * ε₃ ≤ ρT → 2 * ε₃ ≤ ρc →
      2 * Fintype.card ι * L * C * (2 * ε₃) *
          Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
          (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      let D₃ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun A' ↦
        D A' - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 A' A'
      ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          8 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            (‖A'‖ ^ 2 / ε₃) * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HP⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄' hεC δ₀ δ g hδ
      hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5 ↦ ?_⟩
  intro Φ D D₃ A' hA' l u j c
  have hP := HP N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW κ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄' hεC
  have hDan : AnalyticOnNhd ℂ D (ball 0 ε₃) := hP.1
  have hD2 : fderiv ℂ (fderiv ℂ D) 0 = fderiv ℂ (fderiv ℂ Φ) 0 := hP.2.2.2.1
  have hℓ : 0 < Multiscale.layerScale L K Ω l.site :=
    Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, Bs = 4 * L * C *
      Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
      (Multiscale.layerScale L K Ω l.site /
        Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
      Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := ⟨_, rfl⟩
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  -- (73) of the package at every point of the ball, for the fixed input and row
  have h73 : ∀ z : ScaledSup S, ‖z‖ < ε₃ →
      ‖fderiv ℂ D z (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤ Bs * ‖z‖ := by
    intro z hz
    have h := hP.2.2.2.2 δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5 z hz l u j c
    rw [hBs]
    exact h.trans (le_of_eq (by ring))
  -- the second derivative of `Φ` at `0` as a variable
  obtain ⟨Q, hQ⟩ : ∃ Q, fderiv ℂ (fderiv ℂ Φ) 0 = Q := ⟨_, rfl⟩
  have hD₃ : D₃ = fun A'' ↦ D A'' - (1 / 2 : ℂ) • Q A'' A'' := by
    subst hQ
    rfl
  clear_value D₃ D Φ
  have hD2' : fderiv ℂ (fderiv ℂ D) 0 = Q := hD2.trans hQ
  have hsym : IsSymmSndFDerivAt ℂ D 0 :=
    ((hDan 0 (mem_ball_self hε₃)).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  have hQs : Q (ScaledSup.ofFun S (Pi.single l u)) A' =
      Q A' (ScaledSup.ofFun S (Pi.single l u)) := by
    rw [← hD2']
    exact hsym _ _
  have hA'b : A' ∈ ball (0 : ScaledSup S) ε₃ := mem_ball_zero_iff.2 hA'
  -- the derivative of `D₃` at `A′`
  have hDd : HasFDerivAt D (fderiv ℂ D A') A' := (hDan A' hA'b).differentiableAt.hasFDerivAt
  have hD3d : HasFDerivAt D₃ (fderiv ℂ D A' - (1 / 2 : ℂ) •
      ((Q A').comp (ContinuousLinearMap.id ℂ (ScaledSup S)) + Q.flip A')) A' := by
    rw [hD₃]
    exact hDd.fun_sub ((Q.hasFDerivAt.clm_apply (hasFDerivAt_id A')).fun_const_smul (1 / 2 : ℂ))
  have h12 : ∀ b : A, (1 / 2 : ℂ) • (b + b) = b := fun b ↦ by
    rw [← two_smul ℂ b, smul_smul]
    norm_num
  have e3 : fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)) j c =
      fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) j c -
        fderiv ℂ (fderiv ℂ D) 0 A' (ScaledSup.ofFun S (Pi.single l u)) j c := by
    simp only [hD3d.fderiv, hD2', _root_.sub_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, hQs, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, h12]
  -- the evaluation at the input `δ_l u` and the row `(j, c)`
  obtain ⟨ev, hev⟩ : ∃ ev : (ScaledSup S →L[ℂ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)) →L[ℂ] A,
      ∀ T, ev T = T (ScaledSup.ofFun S (Pi.single l u)) j c :=
    ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedBonds L N K Ω j ↦ A) c).comp
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun j' : Fin (K + 1) ↦ retainedBonds L N K Ω j' → A) j).comp
        (ContinuousLinearMap.apply ℂ _ (ScaledSup.ofFun S (Pi.single l u)))), fun _ ↦ rfl⟩
  have hev0 : fderiv ℂ D 0 (ScaledSup.ofFun S (Pi.single l u)) j c = 0 := by
    have h := h73 0 (by simpa using hε₃)
    have h' : ‖fderiv ℂ D 0 (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤ 0 :=
      h.trans (by simp)
    exact norm_le_zero_iff.1 h'
  have hB : ∀ z ∈ ball (0 : ScaledSup S) ε₃,
      ‖ev (fderiv ℂ D z - fderiv ℂ D 0)‖ ≤ Bs * ‖z‖ := by
    intro z hz
    simp only [hev, _root_.sub_apply, Pi.sub_apply, hev0, sub_zero]
    exact h73 z (mem_ball_zero_iff.1 hz)
  -- the second-order Schwarz bound
  have key := LargeField.norm_apply_sub_fderiv_apply_le
    (H := fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) ev
    (hDan.fderiv.differentiableOn.sub_const _) (sub_self _) hBs0 hB hA'b
  have hfd : fderiv ℂ (fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) 0 = fderiv ℂ (fderiv ℂ D) 0 :=
    fderiv_sub_const _
  have hval : ev ((fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) A' -
      fderiv ℂ (fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) 0 A') =
      fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) j c -
        fderiv ℂ (fderiv ℂ D) 0 A' (ScaledSup.ofFun S (Pi.single l u)) j c := by
    simp only [hfd, hev, _root_.sub_apply, Pi.sub_apply, hev0, sub_zero]
  refine (congrArg norm (e3.trans hval.symm)).trans_le (key.trans_eq ?_)
  rw [hBs]
  ring

/-- Said first: a REDUCTION of the bound of the derivative `𝔇₂` of `D₃ = D - C^{(2)}` that
T. Bałaban, CMP 102 (1985), 277, (86) (PDF p. 291) uses, AT THE PRINT'S STRENGTH `ε₃²` in the
form of (98) (`X(A′)²`), at the chart of the retained rows at a background with the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on the space of every scaling `S` of the fields whose link weights are
at least the layer scale, to (45), (46) of `H` and the value bound of the kernel of `H` used
inside (69), with the rate conditions of the clause (73) of
`exists_linearizingMap_structureNewCoordC_spec_of_layer` (the rates `δ`, `g`, the scale `ℓ(l)`
of the link). The operator `H` of the print at `W` is owed by its construction. The conditions
on the radius are discharged: the radius `a₃` is chosen after `B₀`, `δ`, `g` and before the
volume, the depth, the domains, the background, the scaling and `H`. For `‖A′‖ < ε₃ ≤ a₃` the
bound is at most `K ε₃² ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`, `K = 8 L C e^{δ r₀} / a₃` (the print's
`O(1) ε₃²`, with `O(1)` depending on `d`, `L`, the algebra, `B₀`, `δ`, `g` only). The joint
witness of the hypotheses is the one of the package,
`linearizingMap_structureNewCoordC_spec_flat_witness` (flat background only).

**The derivative of the cubic part of the linearising map is quadratic in the field.** For
`2 ≤ L` there are `α₀ > 0`, `C ≥ 0`, `ν₁` and `ϱ₀`, depending on `d`, `L` and the algebra, such
that for every `B₀ > 0`, `δ ≥ 0` and `g > 0` there is `a₃ > 0` with: under the hypotheses of
`exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer` other
than those on its radius, `D₃(A′) = D(A′) - ½ Φ″(0) A′ A′` satisfies, for `‖A′‖ < a₃`, every fine
link `l`, `u ∈ A` and row `(j, c)`,
`‖D₃′(A′) (δ_l u) (j, c)‖ ≤ (8 L C e^{δ r₀} / a₃) ‖A′‖² ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. Proof: that theorem at the radius `ε₃ = a₃` of
`exists_pos_radius_linearizingMap_structureNewCoordC_spec` for its constants, `B₀`, `δ`, `g`. -/
theorem exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_sq
    [Nonempty ι] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ δ g : ℝ, 0 ≤ δ → 0 < g →
      ∃ a₃ > 0, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → ∀ δ₀ : ℝ,
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      let D₃ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun A' ↦
        D A' - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 A' A'
      ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          8 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) /
              a₃ * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, H3⟩ :=
    exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer
      (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C, hC, ν₁, ϱ₀, fun B₀ hB₀ δ g hδ hg ↦ ?_⟩
  obtain ⟨a₃, ha₃, hc₄', hεC, ha1, ha2, ha3, ha4, ha5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (δ := δ) hC₂ hc₄
      hC hρT hρc hM hB₀ hg
  refine ⟨a₃, ha₃, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H hH hHB δ₀ hker hθ hθg
    hcond ↦ ?_⟩
  intro Φ D D₃ A' hA' l u j c
  have h := H3 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW κ S hS H B₀ hH hHB hB₀ a₃ ha₃ hc₄' hεC δ₀ δ g
    hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5 A' hA' l u j c
  exact h.trans_eq (by ring)

/-- **The derivative of the cubic part of a holomorphic map, in one direction** (the second-order
Schwarz bound for the derivative): let `D` be holomorphic on the ball of radius `ε` about `0` of a
complex normed space, `Φ` a map with `Φ″(0) = D″(0)`, `T` a continuous linear map, `v` a vector
and `B ≥ 0` with `‖T (D′(z) v)‖ ≤ B ‖z‖` on the ball. Then the cubic part
`D₃(x) = D(x) - ½ Φ″(0) x x` has `‖T (D₃′(x) v)‖ ≤ 2 B ‖x‖² / ε` on the ball. Proof: the
second-order Schwarz bound (`LargeField.norm_apply_sub_fderiv_apply_le`) for `z ↦ D′(z) - D′(0)`,
evaluated at `v` and composed with `T`; `D₃′(x) = D′(x) - D″(0) x` by the symmetry of `D″(0)`
(`D` is holomorphic at `0`). -/
theorem norm_apply_fderiv_sub_half_fderiv_fderiv_apply_le {V Y Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {D Φ : V → Y} {ε B : ℝ}
    (hD : AnalyticOnNhd ℂ D (ball 0 ε))
    (hD2 : fderiv ℂ (fderiv ℂ D) 0 = fderiv ℂ (fderiv ℂ Φ) 0) (T : Y →L[ℂ] Z) (v : V)
    (hB : 0 ≤ B) (hb : ∀ z ∈ ball (0 : V) ε, ‖T (fderiv ℂ D z v)‖ ≤ B * ‖z‖) {x : V}
    (hx : x ∈ ball (0 : V) ε) :
    ‖T (fderiv ℂ (fun y ↦ D y - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 y y) x v)‖ ≤
      2 * B / ε * ‖x‖ ^ 2 := by
  have hε : 0 < ε := nonempty_ball.1 ⟨x, hx⟩
  have hsym : IsSymmSndFDerivAt ℂ D 0 :=
    ((hD 0 (mem_ball_self hε)).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  have hQs : fderiv ℂ (fderiv ℂ Φ) 0 v x = fderiv ℂ (fderiv ℂ Φ) 0 x v := by
    simpa only [hD2] using hsym v x
  have hDd : HasFDerivAt D (fderiv ℂ D x) x := (hD x hx).differentiableAt.hasFDerivAt
  have hD3d : HasFDerivAt (fun y ↦ D y - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 y y)
      (fderiv ℂ D x - (1 / 2 : ℂ) • ((fderiv ℂ (fderiv ℂ Φ) 0 x).comp
        (ContinuousLinearMap.id ℂ V) + (fderiv ℂ (fderiv ℂ Φ) 0).flip x)) x :=
    hDd.fun_sub (((fderiv ℂ (fderiv ℂ Φ) 0).hasFDerivAt.clm_apply
      (hasFDerivAt_id x)).fun_const_smul (1 / 2 : ℂ))
  have h12 : ∀ w : Y, (1 / 2 : ℂ) • (w + w) = w := fun w ↦ by
    rw [← two_smul ℂ w, smul_smul]
    norm_num
  have e3 : fderiv ℂ (fun y ↦ D y - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 y y) x v =
      fderiv ℂ D x v - fderiv ℂ (fderiv ℂ Φ) 0 x v := by
    simp only [hD3d.fderiv, _root_.sub_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, hQs, h12]
  -- the evaluation at `v` followed by `T`
  obtain ⟨ev, hev⟩ : ∃ ev : (V →L[ℂ] Y) →L[ℂ] Z, ∀ S, ev S = T (S v) :=
    ⟨T.comp (ContinuousLinearMap.apply ℂ Y v), fun _ ↦ rfl⟩
  have hev0 : T (fderiv ℂ D 0 v) = 0 := by
    have h := hb 0 (mem_ball_self hε)
    have h' : ‖T (fderiv ℂ D 0 v)‖ ≤ 0 := h.trans (by simp)
    exact norm_le_zero_iff.1 h'
  have hB' : ∀ z ∈ ball (0 : V) ε, ‖ev (fderiv ℂ D z - fderiv ℂ D 0)‖ ≤ B * ‖z‖ := by
    intro z hz
    simp only [hev, _root_.sub_apply, map_sub, hev0, sub_zero]
    exact hb z hz
  have key := LargeField.norm_apply_sub_fderiv_apply_le
    (H := fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) ev
    (hD.fderiv.differentiableOn.sub_const _) (sub_self _) hB hB' hx
  have hfd : fderiv ℂ (fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) 0 = fderiv ℂ (fderiv ℂ D) 0 :=
    fderiv_sub_const _
  have hval : ev ((fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) x -
      fderiv ℂ (fun z ↦ fderiv ℂ D z - fderiv ℂ D 0) 0 x) =
      T (fderiv ℂ D x v - fderiv ℂ (fderiv ℂ Φ) 0 x v) := by
    simp only [hfd, hD2, hev, _root_.sub_apply, map_sub, hev0, sub_zero]
  exact ((congrArg (fun w ↦ ‖T w‖) e3).trans (congrArg norm hval.symm)).trans_le key

/-- Said first: a REDUCTION of T. Bałaban, CMP 102 (1985), 277, Proposition 3 (PDF p. 289)
together with the two kernel facts that its Section D reads from it (PDF p. 291): the bound of
the derivative `𝔇₂` of `D₃ = D - C^{(2)}` used in (86), and the transposes `𝔇*`, `𝔇₂*` of
(85), (88)–(90) tested on `δ_l u`, at ONE choice of the constants, to the hypotheses of
`exists_linearizingMap_structureNewCoordC_spec_of_layer` ((45), (46) of `H` and, for the kernel
clauses, the value bound of the kernel of `H` used inside (69)); the transposes take in addition
the rate conditions of `norm_sum_clm_fderiv_single_le_of_rate`. The operator `H` of the print at
`W` is owed by its construction. WEAKER THAN THE PRINT as that package for (73) and as
`exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer` for
`𝔇₂`. Joint witness of the hypotheses (flat background only): the package's
(`linearizingMap_structureNewCoordC_spec_flat_witness`,
`exists_pos_radius_linearizingMap_structureNewCoordC_spec`) and, for the rate conditions of the
transposes and the families `φ`, `norm_sum_clm_fderiv_single_rate_witness`.

**Proposition 3 with the kernel of `D₃` and the transposes, at one choice of the constants.** For
`2 ≤ L` there are `α₀ > 0`, `C₂ ≥ 0`, `c₄ > 0`, `C ≥ 0`, `ρT > 0`, `ρc > 0`, `M ≥ 0`, `ν₁` and
`ϱ₀`, depending on `d`, `L` and the algebra, such that under the hypotheses of
`exists_linearizingMap_structureNewCoordC_spec_of_layer` its clauses hold (holomorphy on the
`ε₃`-ball, (48), (55), the two ranges, `D″(0) = Φ″(0)`) and, under the hypotheses of its clause
(73): for `‖A′‖ < ε₃` the bound (73) of `D′(A′)` and the bound
`8 L C e^{δ r₀} (‖A′‖² / ε₃) ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖` of `D₃′(A′)`,
`D₃(A′) = D(A′) - ½ Φ″(0) A′ A′`; and for `b > 0` and an integer `r` with the rate conditions of
`norm_sum_clm_fderiv_single_le_of_rate`, every normed complex space `E` and every family
`φ_p : A →L[ℂ] E` on the rows with `‖φ_p‖ ≤ M′ s_p^r`,
`‖Σ_p φ_p (D′(A′) (δ_l u) (p))‖ ≤ L^{|r|} S(b) (4 L C e^{δ r₀}) ‖A′‖ M′ ℓ(l)^r ℓ(l)^{1-d} ‖u‖`
and the same for `D₃` with `(8 L C e^{δ r₀}) (‖A′‖² / ε₃)`. Proof: the package; the bound of
`D₃′` by `norm_apply_fderiv_sub_half_fderiv_fderiv_apply_le` at the evaluation of the row; the
transposes by `norm_sum_clm_fderiv_single_le_of_rate`. -/
theorem exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ c₄ > 0, ∃ C ≥ 0, ∃ ρT > 0, ∃ ρc > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ,
      ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → 0 < B₀ → ∀ ε₃ : ℝ, 0 < ε₃ → 2 * ε₃ ≤ c₄ → 18 * C₂ * B₀ * ε₃ ≤ 1 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      let D₃ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun A' ↦
        D A' - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 A' A'
      AnalyticOnNhd ℂ D (ball 0 ε₃) ∧
      (∀ A' ∈ ball (0 : ScaledSup S) ε₃,
        Φ (A' - H (D A')) = fderiv ℂ Φ 0 A' ∧ ‖D A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 ∧
          ‖A' - H (D A')‖ < 2 * ε₃) ∧
      (∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ ε₃ → ∀ A₀ ∈ ball (0 : ScaledSup S) ε₂,
        ∃ A', ‖A'‖ < 2 * ε₂ ∧ A' - H (D A') = A₀ ∧ Φ A₀ = fderiv ℂ Φ 0 A' ∧
          ∀ A'' : ScaledSup S, ‖A''‖ ≤ 2 * ε₂ → A'' - H (D A'') = A₀ → A'' = A') ∧
      fderiv ℂ (fderiv ℂ D) 0 = fderiv ℂ (fderiv ℂ Φ) 0 ∧
      ∀ δ₀ δ g : ℝ, 0 ≤ δ → 0 < g →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ε₃ ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * B₀ + 1)) →
      2 * (24 * M / ρc ^ 2) * B₀ * ε₃ ≤ 1 → 2 * ε₃ ≤ ρT → 2 * ε₃ ≤ ρc →
      2 * Fintype.card ι * L * C * (2 * ε₃) *
          Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
          (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2 →
      (∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
          ‖fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
            4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
              ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
                Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                  fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
                (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                  towerCorner L N K j c.1.site
                else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ ∧
          ‖fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
            8 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
              (‖A'‖ ^ 2 / ε₃) * (Multiscale.layerScale L K Ω l.site /
                Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                  fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
                (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                  towerCorner L N K j c.1.site
                else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                (Multiscale.layerCorner L K Ω l.site))) * ‖u‖) ∧
      ∀ b : ℝ, 0 < b → Real.log L / (ϱ - 1) ≤ b / 2 →
      2 * Fintype.card ι * Real.log L ≤ b / 2 / 4 / 2 * (ϱ - 1) →
      ∀ r : ℤ, b + r.natAbs * (Real.log L / (ϱ - 1)) ≤ δ →
      ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
        (φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] E) (M' : ℝ), 0 ≤ M' →
      (∀ p, ‖φ p‖ ≤ M' * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r) →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ ≤
          (L : ℝ) ^ r.natAbs * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
            (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L +
              Fintype.card ι))) * ‖A'‖ * M' * Multiscale.layerScale L K Ω l.site ^ r *
            (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ ∧
        ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            φ p (fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ ≤
          (L : ℝ) ^ r.natAbs * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) *
            (8 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L +
              Fintype.card ι))) * (‖A'‖ ^ 2 / ε₃) * M' *
            Multiscale.layerScale L K Ω l.site ^ r *
            (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HP⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, max ϱ₀ 2,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄' hεC ↦ ?_⟩
  intro Φ D D₃
  have hϱ1 : 1 < ϱ := one_lt_two.trans_le ((le_max_right _ _).trans hϱ)
  have hP := HP N K Mc hN ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα hαα hW κ S hS H B₀ hH hHB
    hB₀ ε₃ hε₃ hc₄' hεC
  have hDan : AnalyticOnNhd ℂ D (ball 0 ε₃) := hP.1
  have hD2 : fderiv ℂ (fderiv ℂ D) 0 = fderiv ℂ (fderiv ℂ Φ) 0 := hP.2.2.2.1
  refine ⟨hDan, hP.2.1, hP.2.2.1, hD2,
    fun δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5 ↦ ?_⟩
  have hK₁ : 0 ≤ 4 * (L : ℝ) * C *
      Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) := by positivity
  -- (73) of the package
  have h73 : ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ :=
    hP.2.2.2.2 δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5
  -- the bound of `D₃′`
  have h3 : ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          8 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            (‖A'‖ ^ 2 / ε₃) * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
    intro A' hA' l u j c
    have hℓ : 0 < Multiscale.layerScale L K Ω l.site :=
      Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
    obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, Bs = 4 * L * C *
        Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := ⟨_, rfl⟩
    have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
    obtain ⟨T, hT⟩ : ∃ T : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] A,
        ∀ w, T w = w j c :=
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedBonds L N K Ω j ↦ A) c).comp
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun j' : Fin (K + 1) ↦ retainedBonds L N K Ω j' → A) j), fun _ ↦ rfl⟩
    have hb : ∀ z ∈ ball (0 : ScaledSup S) ε₃,
        ‖T (fderiv ℂ D z (ScaledSup.ofFun S (Pi.single l u)))‖ ≤ Bs * ‖z‖ := by
      intro z hz
      simp only [hT]
      rw [hBs]
      exact (h73 z (mem_ball_zero_iff.1 hz) l u j c).trans (le_of_eq (by ring))
    have key := norm_apply_fderiv_sub_half_fderiv_fderiv_apply_le hDan hD2 T
      (ScaledSup.ofFun S (Pi.single l u)) hBs0 hb (mem_ball_zero_iff.2 hA')
    simp only [hT] at key
    refine key.trans (le_of_eq ?_)
    rw [hBs]
    ring
  refine ⟨fun A' hA' l u j c ↦ ⟨h73 A' hA' l u j c, h3 A' hA' l u j c⟩,
    fun b hb hθb hcondb r hδr A' hA' E _ _ φ M' hM' hφ l u ↦ ⟨?_, ?_⟩⟩
  · exact norm_sum_clm_fderiv_single_le_of_rate hΩ hϱ1 D A'
      (K₄ := 4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)))
      (t := ‖A'‖) hK₁ (norm_nonneg _) hb hθb hcondb r hδr (h73 A' hA') φ hM' hφ l u
  · have hK₃ : 0 ≤ 8 * (L : ℝ) * C *
        Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) := by positivity
    exact norm_sum_clm_fderiv_single_le_of_rate hΩ hϱ1 D₃ A'
      (K₄ := 8 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)))
      (t := ‖A'‖ ^ 2 / ε₃) hK₃ (by positivity) hb hθb hcondb r hδr (h3 A' hA') φ hM' hφ l u

/-- **The rate conditions of the transposes hold for every large separation** (the regime part of
the joint witness of `exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer`): for every
`δ > 0` and integer `r` there is `ϱ₁` such that for every `ϱ ≥ ϱ₁`: `1 < ϱ` and, at `b = δ / 2`,
`log L / (ϱ - 1) ≤ b / 2`, the counting condition at `b` and `b + |r| log L / (ϱ - 1) ≤ δ`; and
for every `M ≥ 0` the family `φ_p = M s_p^r · id` of continuous linear maps on the rows has
`‖φ_p‖ ≤ M s_p^r`. Exercises: (i) premise satisfiability only. -/
theorem norm_sum_clm_fderiv_single_rate_witness {L : ℕ} [NeZero L] {δ : ℝ} (hδ : 0 < δ)
    (r : ℤ) :
    ∃ ϱ₁ : ℝ, ∀ ϱ : ℝ, ϱ₁ ≤ ϱ → 1 < ϱ ∧ Real.log L / (ϱ - 1) ≤ δ / 2 / 2 ∧
      2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 / 4 / 2 * (ϱ - 1) ∧
      δ / 2 + r.natAbs * (Real.log L / (ϱ - 1)) ≤ δ ∧
      ∀ (N K : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (M : ℝ), 0 ≤ M →
        ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ‖((M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ A‖ ≤
            M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r := by
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg (Nat.one_le_cast.2 (NeZero.pos L))
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ r.natAbs := Nat.cast_nonneg _
  refine ⟨2 + (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ,
    fun ϱ hϱ ↦ ⟨?_, ?_, ?_, ?_, fun N K _ Ω M hM p ↦ ?_⟩⟩
  · have hq : 0 ≤ (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ := by positivity
    linarith
  · have hq : 0 ≤ (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ := by positivity
    have hu : 0 < ϱ - 1 := by linarith
    have key : (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L ≤ (ϱ - 1) * δ := by
      have h1 : (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ ≤ ϱ - 1 := by
        linarith
      exact (div_le_iff₀ hδ).1 h1
    rw [div_le_iff₀ hu]
    nlinarith [mul_nonneg hd hℓ, mul_nonneg hr hℓ]
  · have hq : 0 ≤ (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ := by positivity
    have key : (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L ≤ (ϱ - 1) * δ := by
      have h1 : (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ ≤ ϱ - 1 := by
        linarith
      exact (div_le_iff₀ hδ).1 h1
    nlinarith [mul_nonneg hd hℓ, mul_nonneg hr hℓ]
  · have hq : 0 ≤ (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ := by positivity
    have hu : 0 < ϱ - 1 := by linarith
    have key : (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L ≤ (ϱ - 1) * δ := by
      have h1 : (128 * Fintype.card ι + 2 * r.natAbs + 4) * Real.log L / δ ≤ ϱ - 1 := by
        linarith
      exact (div_le_iff₀ hδ).1 h1
    have h2 : r.natAbs * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hu]
      nlinarith [mul_nonneg hd hℓ, mul_nonneg hr hℓ]
    linarith
  · have hs : 0 ≤ M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r := by positivity
    refine (norm_smul_le ((M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r : ℝ) : ℂ)
      (ContinuousLinearMap.id ℂ A)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs (ContinuousLinearMap.norm_id_le)

/-- info:
'LatticeGauge.exists_linearizingMap_structureNewCoordC_spec_of_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_linearizingMap_structureNewCoordC_spec_of_layer

/-- info:
'LatticeGauge.exists_pos_radius_linearizingMap_structureNewCoordC_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_pos_radius_linearizingMap_structureNewCoordC_spec

/-- info:
'LatticeGauge.linearizingMap_structureNewCoordC_spec_flat_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.linearizingMap_structureNewCoordC_spec_flat_witness

/-- info:
'LatticeGauge.exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer

/-- info:
'LatticeGauge.norm_apply_fderiv_sub_half_fderiv_fderiv_apply_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_apply_fderiv_sub_half_fderiv_fderiv_apply_le

/-- info:
'LatticeGauge.exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer

/-- info:
'LatticeGauge.norm_sum_clm_fderiv_single_rate_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_clm_fderiv_single_rate_witness

/-- info:
'LatticeGauge.exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_sq

end LatticeGauge
