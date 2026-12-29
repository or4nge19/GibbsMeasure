/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingAxialSupply
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingApplied

/-!
# The derivative of the linearising map at the chart of a background: a reduction to the source

T. Bałaban, CMP 102 (1985) 277: the bound of
`norm_fderiv_linearizingMap_single_le_of_rate_of_source` (the form of CMP 102b (73), PDF p. 289,
for every chart and every source) at the chart of the retained rows at a background `U₀`, as ONE
REDUCTION for every continuous linear `H`, the two premises named first: T1
(`IsLayeredChart Φ_{U₀} H ρc M η`: the first clause of CMP 102b (45) and the first bound of (46)
in the layered norm, PDF p. 285) and the kernel bound of `H` in layered units (the bound used
inside CMP 102b (69), PDF p. 288; the first member of CMP 99b (3.133), PDF p. 422, with the
additional factor of the remark below it, which Theorem 3.12, PDF p. 423, gives for backgrounds
with both regularity conditions (3.35) and (3.36)). The two other premises of that statement are
theorems here: the link form of (72) at `U₀` (by the axial gauge, not the print's route) and the
locality of the rows. This is CMP 102b (73) only at the `H` of CMP 102b (45); no instance of the
two premises at a background other than `1` is cited here.

* `exists_norm_fderiv_linearizingMap_single_le_of_plaquette_le_ball_of_source`: the plaquette
  bound (52) at the scale of each retained row, on a ball around it (the hypothesis of
  `exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball`);
* `exists_norm_fderiv_linearizingMap_single_le_of_plaquette_of_source`: the plaquette bound on
  every plaquette of the torus at the finest scale, a corollary.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable (A) in
/-- Said first: a REDUCTION for every continuous linear `H`, the two premises named first: T1
(`IsLayeredChart Φ_{U₀} H ρc M η`: the chart at `U₀` holomorphic and bounded on a layered ball,
`Φ_{U₀}′(0) H = 1`, `‖H‖ ≤ η`; the first clause of CMP 102b (45) and the first bound of (46) in
the layered norm, PDF p. 285) and the kernel bound of `H` in layered units (the bound
`Lʲη |H(b, c′)| ≤ B₀ (L^{j′}η)^{-d} e^{-δ₀ d(c₋, c′₋)}` used inside CMP 102b (69), PDF p. 288; the
first member of CMP 99b (3.133), PDF p. 422, with the additional factor of the remark below it;
Theorem 3.12, PDF p. 423, gives the bounds of `H` for backgrounds with both regularity conditions
(3.35) and (3.36), and prints the number "(1.133)", read here as (3.133)). `H` is a binder: this
is CMP 102b (73) only at the `H` of CMP 102b (45), the constrained minimiser, and the second
clause of (45), `R D* H B = 0`, is not among the premises. No instance of the two premises at a
background other than `1` is cited here. The background hypothesis is the plaquette bound (52) at
the scale of each retained row `(j, c)` on a ball around it: some fine site `y` of the block of
`c₋` has its plaquettes within `R₁ + 1` (`R₁ = 3 d R + 1`, `R = 2 d L^{K-j}`) within
`ε L^{-2(K-j)}` of `1`; it is not the bound the print has for `U₀` (CMP 102b (38), PDF p. 284: on
`Ω_j` at the scale `Lʲη`) and not the hypothesis under which the print gives either premise. The
chart constants, the kernel constants and the radius `a` are bound after the tower and the
background.

**The bound of the derivative of the linearising map at the chart of a background with the
plaquette bound on a ball around each retained row.** Here `Φ_{U₀}` is the chart of the retained
rows at `U₀`, `Z ↦ structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) Z`. The link form
of (72) at `U₀` and the differentiability on its ball are
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball` (constants `ε`, `ρT`, `C`,
`ϱ₀` before the tower; by the axial gauge, not the print's route; `N ≥ 12 d² + 2 d + 4`); the
locality of the rows is `fderiv_structureNewCoordC_single_apply_eq_zero_at`; the bound is that of
`norm_fderiv_linearizingMap_single_le_of_rate_of_source`. WEAKER THAN THE PRINT'S (73): the rate
`δ` and the gap `g` with `log L / (ϱ - 1) ≤ g / 2` stand for `½ δ₀`; the bound below stands for
`O(1) C₃ ε₃ (Lʲη)^{-d+1} e^{-½ δ₀ d(c₋, y)}`. Conclusion, for `‖A′‖ < a` and
`D = linearizingMap (Φ_{U₀} - Φ′_{U₀}(0)) H`:
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. -/
theorem exists_norm_fderiv_linearizingMap_single_le_of_plaquette_le_ball_of_source [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > 0, ∃ ρT > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N → 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), ∃ y : ι → ZMod (towerSize L N K),
          towerIndex L N K j y = c.1.site ∧
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            torusDist p.site y ≤
              ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - (j : ℕ)))) + 1 : ℕ) : ℝ) +
                1 →
            ‖((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary A) : A) - 1‖ ≤
              ε * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
          ScaledSup (layerCurlScaling A L K N Ω)) (ρc M η : ℝ),
        IsLayeredChart (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          H ρc M η →
      ∀ B₀ δ g : ℝ, 0 ≤ B₀ → 0 ≤ δ → 0 < g →
        (∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          ‖((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
              ScaledSup.toFun (H fun j b ↦ X ⟨j, b⟩) l‖ ≤
            B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
              Real.exp (-((δ + g) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω l.site)
                  (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                    towerCorner L N K p.1 p.2.1.site
                  else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                    (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖) →
        1 < ϱ → ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
        2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ →
        Real.log L / (ϱ - 1) ≤ g / 2 →
        2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ a : ℝ, a ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        2 * (24 * M / ρc ^ 2) * η * a ≤ 1 → 2 * a ≤ ρT → 2 * a ≤ ρc →
        2 * Fintype.card ι * L * C * (2 * a) *
            Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2 →
      ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ (linearizingMap (fun z ↦
            structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) (ScaledSup.toFun z) -
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω)
                  (ScaledSup.toFun Z)) 0 z) H)
            A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
          4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨ε, hε, ρT, hρT, C, hC, ϱ₀, H₀⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball (ι := ι) A hL
  refine ⟨ε, hε, ρT, hρT, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 hN₀ U₀ hU₀ H ρc M η hch
    B₀ δ g hB₀ hδ hg hH hϱ1 hϱ' hϱR hθg hcond a ha1 ha2 ha3 ha4 ha5 A' hA' l u j c ↦ ?_⟩
  exact norm_fderiv_linearizingMap_single_le_of_rate_of_source hL hΩ
    (H₀ ϱ hϱ N K Mc Ω hΩ hN hN4 hN₀ U₀ hU₀).1 hC hch
    (fun z j c l u hl ↦ fderiv_structureNewCoordC_single_apply_eq_zero_at
      isContourChoice_contourFamily U₀ (retainedBonds L N K Ω) z j c l u hl)
    hB₀ hδ hg hH hϱ1 hϱ' hϱR hθg hcond ha1 ha2 ha3 ha4 ha5 hA' l u j c

variable (A) in
/-- RV153-e. A REDUCTION for every continuous linear `H`, the two premises named first: T1
(`IsLayeredChart Φ_{U₀} H ρc M η`: the chart at `U₀` holomorphic and bounded on a layered ball,
`Φ_{U₀}′(0) H = 1`, `‖H‖ ≤ η` — the first clause of CMP 102b (45) and the first bound of (46) in
the layered norm, PDF p. 285) and the kernel bound of `H` in layered units (the bound
`Lʲη |H(b, c′)| ≤ B₀ (L^{j′}η)^{-d} e^{-δ₀ d(c₋, c′₋)}` used inside CMP 102b (69), PDF p. 288;
the first member of CMP 99b (3.133), PDF p. 422, with the additional factor of the remark below
it; Theorem 3.12, PDF p. 423, gives the bounds of `H` for backgrounds with BOTH regularity
conditions (3.35) and (3.36), and prints the number "(1.133)", READ here as (3.133)). `H` is a
binder: this is CMP 102b (73) only at the `H` of CMP 102b (45), the constrained minimiser (the
carrier's object for it is `physicalLift` of a `BackgroundSystem`; its identification with that
minimiser at this chart is not proved here), and the second clause of (45), `R D* H B = 0`, is
not among the premises. No instance of the two premises at a background other than `1` is cited
here. The plaquette bound on every plaquette is stronger than the bound the print has for `U₀`
(CMP 102b (38), PDF p. 284: on `Ω_j` at the scale `Lʲη`) and is not the hypothesis under which
the print gives either premise. The chart constants, the kernel constants and the radius `a`
are bound after the tower and the background.

**The bound of the derivative of the linearising map at the chart of a background with the
plaquette bound on every plaquette of the torus**: the corollary of
`exists_norm_fderiv_linearizingMap_single_le_of_plaquette_le_ball_of_source` at the uniform
hypothesis (`ε L^{-2K} ≤ ε L^{-2(K-j)}`, as
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le` is of its ball form). Here
`Φ_{U₀}` is the chart of the retained rows at `U₀`,
`Z ↦ structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) Z`. WEAKER THAN THE PRINT'S
(73): the rate `δ` and the gap `g` with `log L / (ϱ - 1) ≤ g / 2` stand for `½ δ₀`; the bound
below stands for `O(1) C₃ ε₃ (Lʲη)^{-d+1} e^{-½ δ₀ d(c₋, y)}`. Conclusion, for `‖A′‖ < a` and
`D = linearizingMap (Φ_{U₀} - Φ′_{U₀}(0)) H`:
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. -/
theorem exists_norm_fderiv_linearizingMap_single_le_of_plaquette_of_source [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > 0, ∃ ρT > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N → 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ K)⁻¹ ^ 2) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
          ScaledSup (layerCurlScaling A L K N Ω)) (ρc M η : ℝ),
        IsLayeredChart (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          H ρc M η →
      ∀ B₀ δ g : ℝ, 0 ≤ B₀ → 0 ≤ δ → 0 < g →
        (∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          ‖((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
              ScaledSup.toFun (H fun j b ↦ X ⟨j, b⟩) l‖ ≤
            B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
              Real.exp (-((δ + g) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω l.site)
                  (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                    towerCorner L N K p.1 p.2.1.site
                  else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                    (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖) →
        1 < ϱ → ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
        2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ →
        Real.log L / (ϱ - 1) ≤ g / 2 →
        2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ a : ℝ, a ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        2 * (24 * M / ρc ^ 2) * η * a ≤ 1 → 2 * a ≤ ρT → 2 * a ≤ ρc →
        2 * Fintype.card ι * L * C * (2 * a) *
            Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2 →
      ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ (linearizingMap (fun z ↦
            structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) (ScaledSup.toFun z) -
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω)
                  (ScaledSup.toFun Z)) 0 z) H)
            A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
          4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨ε, hε, ρT, hρT, C, hC, ϱ₀, H₀⟩ :=
    exists_norm_fderiv_linearizingMap_single_le_of_plaquette_le_ball_of_source (ι := ι) A hL
  refine ⟨ε, hε, ρT, hρT, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 hN₀ U₀ hU₀ ↦
    H₀ ϱ hϱ N K Mc Ω hΩ hN hN4 hN₀ U₀ fun j c ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_towerIndex_eq (L := L) (N := N) (Nat.le_of_lt_succ j.2) c.1.site
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - (j : ℕ)) := pow_pos (by linarith) _
  have hKj : ((L : ℝ) ^ K)⁻¹ ^ 2 ≤ ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) K))
      (inv_anti₀ hP0 (pow_le_pow_right₀ hL1 (Nat.sub_le K j))) 2
  exact ⟨y, hy, fun p _ ↦ (hU₀ p).trans (mul_le_mul_of_nonneg_left hKj hε.le)⟩

end LatticeGauge
