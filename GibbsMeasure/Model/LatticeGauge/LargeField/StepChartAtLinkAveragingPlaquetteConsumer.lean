/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingAxialSupply
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingApplied

/-!
# CMP 102b (72) in kernel form at a field of the cube of every row, and at the plaquette bound (52)

T. Bałaban, CMP 102 (1985) 277, (72) (PDF p. 289: "Proposition 5 of [4] implies that
`|L^jη (δC_j/δA)(L^jη(A′ − HD(A′)))| ≤ L^jη(L^jη)^{-d} C₃ 2ε₃`"), with [4] = CMP 98 and its
Proposition 5 ((157), PDF p. 42), in the kernel form of
`norm_fderiv_sub_structureNewCoordC_apply_le_at` (the input of (68)–(73)), at the two instances of
the class `IsLayeredLinkAveraging`:

* `exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_cubeField` — AT BACKGROUNDS THAT ARE GAUGE
  EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: per row a gauge `u j c` and a
  Hermitian field `X j c` of the whole torus at the scale of the cone with
  `U^{u j c} = exp (i X j c)` on the fine links of the cone
  (`exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField`).
* `exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_plaquette_le_ball` — AT THE PLAQUETTE
  BOUND (52) ON A BALL AROUND EACH RETAINED ROW
  (`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball`; the route is one axial
  gauge per row on the fine lattice, NOT the print's).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **CMP 102b (72) in kernel form at a field of the cube of every retained row** (AT BACKGROUNDS
THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: here the field of
the row is `exp (i X j c)`, `X j c` Hermitian at the scale of the cone, CMP 99 (1985) 389 (CMP 99b),
(3.35), PDF p. 396, in lattice units). NOT CMP 98 Proposition 5 at its hypothesis (52), said first:
the premises are those of `exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField` (per row a
gauge `u j c` and a field `X j c` of the WHOLE torus with links at most `L^{-(K-j)} s` and curls at
most `L^{-2(K-j)} s`, `U^{u j c} = exp (i X j c)` on the fine links of the cone of `c`; the plain
curl; constants of `d`, `L` and the algebra; `N ≥ 4`); the field `z` is measured in the layered
curl norm of the whole torus, where CMP 98 (157) has `|A|` and (72) has `2 ε₃` of (51); (156) and
(147) are not stated; (72) in kernel form only, not (68)–(71), (73); the new average is the
carrier's reading (the root average CMP 109 (0.4) with the mean over its contour family); (vii) the
rows are the retained rows of a domain sequence with separation `ϱ ≥ ϱ₀` and `2 (R + 1) ≤ L N`, the
setting in which (72) is used, which CMP 98 Proposition 5 does not have. At every `z` of the layered
ball of radius `ρ`, for every field `w` and row `(j, c)`:
`‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`, `q(l) = (2 d L^{(K-j) d})⁻¹` on the
cone of `c`, `0` off it, `Φ` the retained rows of the composite at `U`. BINDERS: `s₀`, `ρ`, `C`,
`ϱ₀` after the dimension type, the algebra and `L` only; then the separation, `N`, `K`, `Ω`, `U`,
the gauges, the fields, `s`, `z`, `w` and the row. -/
theorem exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_cubeField [FiniteDimensional ℂ A]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ s₀ > 0, ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (u : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (ι → ZMod (towerSize L N K)) →
          unitary A)
        (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (s : ℝ),
      0 < s → s ≤ s₀ →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) l,
        ‖(X j c l : A)‖ ≤ ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ * s) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) p,
        ‖curlC (Pi.single · 1) (fun l ↦ (X j c l : A)) p‖ ≤
          ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2 * s) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        (towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u j c) U l =
          selfAdjoint.expUnitary (X j c l)) →
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
      ∀ (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
            (ScaledSup.ofFun _ fun l ↦
              (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
          2 * Fintype.card ι * L * C * ‖z‖ *
            ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                (towerIndex L N K j l.site = c.1.site ∨
                  towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                  towerIndex L N K j (l.site + Pi.single l.dir 1) =
                    c.1.site + Pi.single c.1.dir 1)) then
              (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
              ‖w l‖ := by
  obtain ⟨s₀, hs₀, ρ, hρ, C, hC, ϱ₁, H⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_cubeField (ι := ι) A hL
  refine ⟨s₀, hs₀, ρ, hρ, C, hC, max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 U u X s hs hss hX hcurl hgauge z hz w j c ↦ ?_⟩
  exact norm_fderiv_sub_structureNewCoordC_apply_le_at
    (H ϱ (le_of_max_le_left hϱ) N K Mc Ω hΩ hN hN4 U u X s hs hss hX hcurl hgauge).1
    isContourChoice_contourFamily hΩ (le_of_max_le_right hϱ) hC hz w j c

variable (A) in
/-- **CMP 102b (72) in kernel form at every background with the plaquette bound (52) on a ball
around each retained row** (AT THE PLAQUETTE BOUND (52) ON A BALL AROUND EACH RETAINED ROW: NOT CMP
98 Proposition 5 and not its route — the print's proof, PDF pp. 39–42, takes no gauge on the cone;
here one axial gauge per row on the fine lattice supplies the field of the cone,
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball`). The printed statement is
CMP 98 Proposition 5 (PDF p. 42), (157) at a background with (52) (PDF p. 26), used as CMP 102b (72)
(PDF p. 289). WEAKER THAN THAT STATEMENT, said first: the field `z` in the layered curl norm of the
whole torus (where (157) has `|A|` and (72) has `2 ε₃` of (51)); constants of `d`, `L` and the
algebra; (156), (147) not stated; (72) in kernel form only, not (68)–(71), (73); the new average is
the carrier's reading (CMP 109 (0.4) with the mean over its contour family); (52) asked, for every
retained row `(j, c)`, at `η = L^{-(K-j)}` on the ball of radius `R₁ + 1` (`R₁ = 3 d R + 1`,
`R = 2 d L^{K-j}`) about some fine site of the block of `c₋`; `N ≥ 4` and `N ≥ 12 d² + 2 d + 4`;
(vii) the rows are the retained rows of a domain sequence with separation `ϱ ≥ ϱ₀` and
`2 (R + 1) ≤ L N`, the setting in which (72) is used, which CMP 98 Proposition 5 does not have. At
every `z` of the layered ball of radius `ρ`, for every `w` and row `(j, c)`:
`‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`, `q(l) = (2 d L^{(K-j) d})⁻¹` on the
cone of `c`, `0` off it. BINDERS: `ε`, `ρ`, `C`, `ϱ₀` after the dimension type, the algebra and `L`
only; then the separation, `N`, `K`, `Ω`, `U`, `z`, `w` and the row. -/
theorem exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_plaquette_le_ball
    [FiniteDimensional ℂ A] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > 0, ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N → 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), ∃ y : ι → ZMod (towerSize L N K),
          towerIndex L N K j y = c.1.site ∧
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            torusDist p.site y ≤
              ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - (j : ℕ)))) + 1 : ℕ) : ℝ) +
                1 →
            ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
              ε * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2) →
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
      ∀ (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
            (ScaledSup.ofFun _ fun l ↦
              (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
          2 * Fintype.card ι * L * C * ‖z‖ *
            ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                (towerIndex L N K j l.site = c.1.site ∨
                  towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                  towerIndex L N K j (l.site + Pi.single l.dir 1) =
                    c.1.site + Pi.single c.1.dir 1)) then
              (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
              ‖w l‖ := by
  obtain ⟨ε, hε, ρ, hρ, C, hC, ϱ₁, H⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball (ι := ι) A hL
  refine ⟨ε, hε, ρ, hρ, C, hC, max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 hN₀ U hU z hz w j c ↦ ?_⟩
  exact norm_fderiv_sub_structureNewCoordC_apply_le_at
    (H ϱ (le_of_max_le_left hϱ) N K Mc Ω hΩ hN hN4 hN₀ U hU).1
    isContourChoice_contourFamily hΩ (le_of_max_le_right hϱ) hC hz w j c

end LatticeGauge
