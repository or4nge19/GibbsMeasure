/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChart

/-!
# The affine constraint of CMP 102b (156)–(157) through the linearising map of a chart

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), §F (the extract `balaban1985-3/sections`, not a scan),
F.md:85–91: the data `B ≠ 0` of (155) turn the constraint into "`Q(ηA) = B`" (156), and after the
change of variables `A = A′ − HD(A′)` into "`L^j η Q_j A′ = B` on `Λ′_j`" (157): an AFFINE slice.
The map `D` of §C is defined at every `A′` (C.md:23–41: "`Q_j(ηA) = L^jηQ_jA′ − L^jηQ_jHD(A′) +
C_j(…)`", no homogeneous constraint), so the change of variables of a chart carries the affine
slice of every datum onto the nonlinear constraint set of that datum. So the affine slice
of F.md:85–91 is reached through the chart without a homogeneous constraint (C.md:23–41).

* `IsLayeredChart.map_sub_linearizingMap_eq_iff_and`: for a chart with T1 and a datum `w`: on the
  ball of `IsLayeredChart.linearizingMap_spec`, `Φ(A′ − HD(A′)) = w ↔ Φ′(0)A′ = w`; every `A′` of
  the affine slice is `A₁ + H w` with `Φ′(0)A₁ = 0`; every such `A₁` with `A₁ + H w` in the ball
  satisfies the nonlinear constraint `Φ((A₁ + Hw) − HD(A₁ + Hw)) = w`; and for every datum `w`
  there is `t > 0` with `H (t • w)` in the ball (the slice of `t • w` meets the ball).
-/

@[expose] public section

open Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

namespace IsLayeredChart

variable {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
  {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
    ScaledSup (layerCurlScaling A L K N Ω)} {ρ M η : ℝ}

/-- **The affine constraint of CMP 102b (156)–(157) through the linearising map of a chart**
(F.md:85–91, C.md:23–41, the extract). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. A REDUCTION to T1 ONLY (`IsLayeredChart Φ H ρ M η`, the
fields (1)–(2) of the bundle: `Φ` analytic and bounded on the layered ball with `Φ 0 = 0`, and
`Φ′(0) H = 1`; no T2, no kernel bound): with
`b = min (ρ / 8) (1 / (4 K η + 1))`, `K = 24 M / ρ²` and `D = linearizingMap (Φ - Φ′(0)) H`, for
every datum `w` of the retained rows (the print's `B` of (155), any size): (i) at every `A′` with
`‖A′‖ < b`, `Φ(A′ − H D(A′)) = w` iff `Φ′(0) A′ = w` (the nonlinear constraint (156) on
`A = A′ − H D(A′)` is the affine constraint (157) on `A′`); (ii) every `A′` with `Φ′(0) A′ = w`
is `A₁ + H w` with `Φ′(0) A₁ = 0` (`A₁ = A′ − H w`: the decomposition `A′ = A₁ + HB` of F.md:93);
(iii) every `A₁` with `Φ′(0) A₁ = 0` and `‖A₁ + H w‖ < b` has
`Φ((A₁ + H w) − H D(A₁ + H w)) = w`; (iv) there is `t > 0` with `‖H (t w)‖ < b` (so for every
datum the slice of `t • w` meets the ball; it is nonzero when `w ≠ 0`). The statement is about
the chart's `Φ` and `H`; it does not identify them with the source's `Q` and `H` on the cube tower
of (150) (owed: the read-out F.md:119–143 at the cube tower; Divergences E2-ROUTE), and the
source's data on `Λ′₀ = □₁^c ∩ □̃` reach links outside `Ω′₀ = □₀` (at the tower with `Ω′₀ = □̃`
the carrier's `H` on those data is that of the torus-rooted tower, a READING:
`exists_towerFlatVariationalH_eq_ite_zero_univ_inter_cubeTowerOuter`). T1 holds at every step with
the bundle
(`isLayeredChart_towerStepUnits_of_le`) and at the (0.4) chart
(`towerFlatLinearizingMap_spec_via_isLayeredChart`). -/
theorem map_sub_linearizingMap_eq_iff_and (hΦ : IsLayeredChart Φ H ρ M η)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    (∀ A' : ScaledSup (layerCurlScaling A L K N Ω),
      ‖A'‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) →
      (Φ (A' - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H A')) = w ↔
        fderiv ℂ Φ 0 A' = w)) ∧
    (∀ A' : ScaledSup (layerCurlScaling A L K N Ω), fderiv ℂ Φ 0 A' = w →
      fderiv ℂ Φ 0 (A' - H w) = 0 ∧ A' = (A' - H w) + H w) ∧
    (∀ A₁ : ScaledSup (layerCurlScaling A L K N Ω), fderiv ℂ Φ 0 A₁ = 0 →
      ‖A₁ + H w‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) →
      Φ ((A₁ + H w) - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H (A₁ + H w))) = w) ∧
    ∃ t : ℝ, 0 < t ∧
      ‖H ((t : ℂ) • w)‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) := by
  have hspec := hΦ.linearizingMap_spec.2
  have hb : 0 < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) := by
    have hρ := hΦ.pos
    have hM : 0 ≤ M := (norm_nonneg _).trans (hΦ.norm_le 0 (mem_ball_self hρ))
    have hη : 0 ≤ η := (norm_nonneg _).trans hΦ.norm_H_le
    exact lt_min (by linarith) (by positivity)
  have hiff (A' : ScaledSup (layerCurlScaling A L K N Ω))
      (hA' : ‖A'‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) :
      Φ (A' - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H A')) = w ↔
        fderiv ℂ Φ 0 A' = w := by
    rw [(hspec A' (mem_ball_zero_iff.2 hA')).1]
  refine ⟨hiff, fun A' hA' ↦ ⟨?_, (sub_add_cancel A' (H w)).symm⟩, fun A₁ hA₁ hA ↦ ?_, ?_⟩
  · rw [map_sub, hA', hΦ.fderiv_apply_H, sub_self]
  · rw [hiff _ hA, map_add, hA₁, zero_add, hΦ.fderiv_apply_H]
  · refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) / (2 * (‖H w‖ + 1)),
      div_pos hb (by positivity), ?_⟩
    rw [map_smul, norm_smul, Complex.norm_of_nonneg (div_pos hb (by positivity)).le]
    have h1 : 0 < ‖H w‖ + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (H w)]

end IsLayeredChart

end LatticeGauge
