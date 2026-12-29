/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapAtPlaquette

/-!
# The linearising map at the chart of a background: one reduction to the source

T. Bałaban, CMP 102 (1985) 277, Proposition 3 (PDF p. 289): "The transformation (47) satisfying
the identity (48), i.e. linearizing the averaging operation `Q(ηA)`, is defined and analytic for
`A′` satisfying (43) with `ε₃` sufficiently small ... The range of this transformation contains
the set (43) with `ε₂ ≤ ¼ ε₃`, and is contained in the corresponding set with `2 ε₃` instead of
`ε₂`. The function `D(A′)` satisfies the bound (55) and its functional derivative satisfies the
bound (73)." Here, at the chart of the retained rows at a background `U₀` with the plaquette
bound (52) on a ball around each retained row, ONE REDUCTION for every continuous linear `H`, the
premises named first: T1 (`IsLayeredChart Φ_{U₀} H ρc M η`) for every clause, and the kernel
bound of `H` in layered units for the bound of the derivative only. No instance of either
premise at a background other than `1` is cited here.

* `IsLayeredChart.norm_sub_H_linearizingMap_le`: for every chart, `‖A′ − H D(A′)‖ ≤ 2 ‖A′‖` on
  the ball of `IsLayeredChart.linearizingMap_spec` when `2 K η ‖A′‖ ≤ 1`, `K = 24 M / ρ²`.
* `exists_linearizingMap_spec_and_norm_fderiv_single_le_of_plaquette_le_ball_of_source`: the
  clauses at the chart of `U₀`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsLayeredChart

variable {L : ℕ} [NeZero L] {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
  {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
    ScaledSup (layerCurlScaling A L K N Ω)} {ρ M η : ℝ}

/-- **The change of variables of a chart maps a ball into the doubled ball** (CMP 102b
Proposition 3, PDF p. 289: the range "is contained in the corresponding set with `2 ε₃` instead
of `ε₂`"; fields (1), (2)): with `K = 24 M / ρ²` and `b = min (ρ / 8) (1 / (4 K η + 1))`, for
`‖A′‖ < b` and `2 K η ‖A′‖ ≤ 1`, `‖A′ − H D(A′)‖ ≤ 2 ‖A′‖`, `D = linearizingMap (Φ - Φ′(0)) H`
(from (55) and `‖H‖ ≤ η`). -/
theorem norm_sub_H_linearizingMap_le (hΦ : IsLayeredChart Φ H ρ M η)
    {B : ScaledSup (layerCurlScaling A L K N Ω)}
    (hB : B ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))))
    (hBη : 2 * (24 * M / ρ ^ 2) * η * ‖B‖ ≤ 1) :
    ‖B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B)‖ ≤ 2 * ‖B‖ := by
  have hD := (hΦ.linearizingMap_spec.2 B hB).2.1
  have hη : 0 ≤ η := (norm_nonneg _).trans hΦ.norm_H_le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hΦ.norm_le 0 (mem_ball_self hΦ.pos))
  have hK0 : 0 ≤ 24 * M / ρ ^ 2 := by have := hΦ.pos; positivity
  have h1 := norm_sub_le B (H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))
  have h2 := H.le_opNorm (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B)
  have h3 : ‖H‖ * ‖linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B‖ ≤
      η * (2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2) :=
    mul_le_mul hΦ.norm_H_le hD (norm_nonneg _) hη
  have hB0 := norm_nonneg B
  have h5 : η * (2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2) ≤ ‖B‖ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hBη) hB0]
  linarith

end IsLayeredChart

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable (A) in
/-- Said first: a REDUCTION for every continuous linear `H`, the premises named first: T1
(`IsLayeredChart Φ_{U₀} H ρc M η`: the chart at `U₀` holomorphic and bounded on a layered ball,
`Φ_{U₀}′(0) H = 1`, `‖H‖ ≤ η`; the first clause of CMP 102b (45) and the first bound of (46) in
the layered norm, PDF p. 285) for every clause, and, for the last clause only, the kernel bound
of `H` in layered units (the bound used inside CMP 102b (69), PDF p. 288; the first member of
CMP 99b (3.133), PDF p. 422, with the additional factor of the remark below it; Theorem 3.12,
PDF p. 423, gives the bounds of `H` for backgrounds with both regularity conditions (3.35) and
(3.36), and prints the number "(1.133)", read here as (3.133)). `H` is a binder: the clauses are
the print's only at the `H` of CMP 102b (45), the constrained minimiser, and the second clause of
(45), `R D* H B = 0`, is not among the premises. No instance of the premises at a background
other than `1` is cited here. WEAKER THAN THE PRINT: the layered norm of `layerCurlScaling` (one
norm for the field and its curl) stands for (43); the radius `b = min (ρc / 8) (1 / (4 K η + 1))`,
`K = 24 M / ρc²`, stands for "`ε₃` sufficiently small"; the range is shown for the radii `9 c`
and `36 c` with `36 c ≤ β / 2` (the ratio `¼` of the print); the image clause holds under
`2 K η ‖A′‖ ≤ 1`; the bound of the derivative is the one of
`exists_norm_fderiv_linearizingMap_single_le_of_plaquette_le_ball_of_source` (the rate `δ` and
the gap `g` stand for `½ δ₀`); the background hypothesis is the plaquette bound (52) at the
scale of each retained row on a ball around it, not the bound the print has for `U₀` (CMP 102b
(38), PDF p. 284) and not the hypothesis under which the print gives either premise; the chart
constants, the kernel constants and the radius `a` are bound after the tower and the background.

**The linearising map at the chart of a background with the plaquette bound on a ball: defined,
analytic, the identity (48), the bound (55), its range, its image and the bound of its
derivative.** The clauses have the form of the sentences of CMP 102b Proposition 3 (PDF p. 289).
With `Φ` the chart of the retained rows at `U₀` and `D = linearizingMap (Φ - Φ′(0)) H`: (i) `D`
is holomorphic on the layered ball of radius `b`; (ii) for `‖B‖ < b`: `Φ(B − H D(B)) = Φ′(0) B`
((48)), `‖D(B)‖ ≤ 2 K ‖B‖²` ((55)), `D(B)` is the only `X` with `‖X‖ ≤ 4 K b²` and
`Φ(B − H X) = Φ′(0) B`, and `‖B − H D(B)‖ ≤ 2 ‖B‖` when `2 K η ‖B‖ ≤ 1`; (iii) for
`36 c ≤ β / 2`, `β = min b (1 / (4 η (2 K) + 1))`, every `A₀` with `‖A₀‖ < 9 c` is
`A′ − H D(A′)` for exactly one `A′` with `‖A′‖ ≤ 36 c`, and `‖A′‖ < 36 c`; (iv) the bound of
`D′(A′)` on one link of the ball-form reduction,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. Proof: (i)–(iii) are `IsLayeredChart.linearizingMap_spec`,
`IsLayeredChart.norm_sub_H_linearizingMap_le` and
`IsLayeredChart.exists_unique_sub_linearizingMap_eq` at T1; (iv) is
`exists_norm_fderiv_linearizingMap_single_le_of_plaquette_le_ball_of_source` at the same
constants. -/
theorem exists_linearizingMap_spec_and_norm_fderiv_single_le_of_plaquette_le_ball_of_source
    [Nonempty ι] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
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
      let Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily U₀ (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
          ScaledSup (layerCurlScaling A L K N Ω)) (ρc M η : ℝ),
        IsLayeredChart Φ H ρc M η →
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      AnalyticOnNhd ℂ D (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) ∧
      (∀ B ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
          (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))),
        Φ (B - H (D B)) = fderiv ℂ Φ 0 B ∧ ‖D B‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖B‖ ^ 2 ∧
        (∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          ‖X‖ ≤ 4 * (24 * M / ρc ^ 2) *
            min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) ^ 2 →
          Φ (B - H X) = fderiv ℂ Φ 0 B → X = D B) ∧
        (2 * (24 * M / ρc ^ 2) * η * ‖B‖ ≤ 1 → ‖B - H (D B)‖ ≤ 2 * ‖B‖)) ∧
      (∀ c : ℝ, 36 * c ≤ min (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
          (1 / (4 * η * (2 * (24 * M / ρc ^ 2)) + 1)) / 2 →
        ∀ A₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖A₀‖ < 9 * c →
        ∃ A', ‖A'‖ < 36 * c ∧ A' - H (D A') = A₀ ∧
          ∀ A'' : ScaledSup (layerCurlScaling A L K N Ω), ‖A''‖ ≤ 36 * c →
            A'' - H (D A'') = A₀ → A'' = A') ∧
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
        ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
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
  refine ⟨ε, hε, ρT, hρT, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 hN₀ U₀ hU₀ ↦ ?_⟩
  intro Φ H ρc M η hch D
  refine ⟨hch.linearizingMap_spec.1, fun B hB ↦ ⟨(hch.linearizingMap_spec.2 B hB).1,
    (hch.linearizingMap_spec.2 B hB).2.1, (hch.linearizingMap_spec.2 B hB).2.2,
    fun hBη ↦ hch.norm_sub_H_linearizingMap_le hB hBη⟩,
    fun c hc A₀ hA₀ ↦ hch.exists_unique_sub_linearizingMap_eq hc hA₀, ?_⟩
  intro B₀ δ g hB₀ hδ hg hH hϱ1 hϱ' hϱR hθg hcond a ha1 ha2 ha3 ha4 ha5 A' hA' l u j c
  exact H₀ ϱ hϱ N K Mc Ω hΩ hN hN4 hN₀ U₀ hU₀ H ρc M η hch B₀ δ g hB₀ hδ hg hH hϱ1 hϱ' hϱR hθg
    hcond a ha1 ha2 ha3 ha4 ha5 A' hA' l u j c

end LatticeGauge
