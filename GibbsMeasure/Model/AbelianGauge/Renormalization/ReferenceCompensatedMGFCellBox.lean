/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceCompensatedMGFTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceCellBox

/-!
# The generating function of the full box of reference cells as `R_sf + L_c`

QED3.tex 31a47c5 eq:external-generating-cells (l.17030–17033) with
eq:external-reference-partition (l.17017–17024) and eq:interacting-small-field-representation
(l.19081–19087), on the full box `𝒞_* = {0, …, 2L-1}³` of reference cells (l.17147) with an
admitted placement (eq:interacting-admitted-placement l.17135–17138): the compensated
generating function of the reference cells, read through the equivalence of the box with
`{0, …, 2L-1}³` that keeps each cell, is `Φ = R_sf + L_c` on the real box, from the three
equations for `R_sf`, `L_c` and `Φ`. The placement enters in its ball form at mesh `η ≤ 1`, and
the torus side as `L^k N = L p`.

* `exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq`: the cell bound,
  the `(2L)³` cells, and one equivalence `e_F`, chosen before all data, at which
  `ψ_ref(x ∘ e_F⁻¹) = Φ(x)` for real marks `|x_u| < t_x/2`.

## References

* QED3.tex 31a47c5: l.17017–17033, l.17135–17148, l.19081–19087.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder ContDiff

namespace AbelianGauge

open Extraction

/-- WEAKER THAN THE PRINT, said first: as `ofReal_referenceCompensatedMGF_comp_symm_eq_of_split`
(real marks; the generating function in the tower's form; the small-field event any measurable
`S`; the weights `w ≥ 0`, `ρ ≥ 0`, the mass `μ₀ > 0`, the shift `m`, `ε^v` and the charge
`q > 0` binders at that generality); the placement in the ball form of radius `r + 2` at mesh
`η ≤ 1`.
**The generating function of the full box of reference cells is `Φ = R_sf + L_c` on the real
box** (QED3.tex 31a47c5 eq:external-generating-cells l.17030–17033 with
eq:external-reference-partition l.17017–17024, eq:interacting-small-field-representation
l.19081–19087 and the complement after it, on `𝒞_* = {0, …, 2L-1}³` of l.17147 with
eq:interacting-admitted-placement l.17135–17138): a REDUCTION on three equations. For `L` odd
and `F` the full cell box `piFinset fun _ ↦ range (2L)`: every cell of `F` has its coordinates
below `2L`, `F` has `(2L)³ ≥ 2` cells, and there is ONE equivalence `e_F : F ≃ {0, …, 2L-1}³`,
keeping each cell and chosen before all data, such that for every tower torus
`(ℤ/L^k N)³` with `L^k N = L p`, every `q`, `w`, `ρ`, `μ₀`, `m`, `ε^v`, every smooth probe `β`
supported in `‖y - z‖ ≤ r`, every mesh `0 < η ≤ 1`, every placement `η w_l` whose closed ball of
radius `r + 2` about `z + η w_l` lies in `[ℓ_c/8, 7ℓ_c/8]³` (`ℓ_c = pη/2`), every `e` and every
measurable `S`: PREMISES, named first, `hRsf`, `R_sf(t) = ν̄^{a(t)}(S) / ν̄(F_N)`; `hLc`,
`L_c(t) = ν̄^{a(t)}(Sᶜ) / ν̄(F_N)`, at `a(t) = e⁻¹ ∑_{u ∈ F} t_u â_u`; `hΦ`, `Φ = R_sf + L_c` on
the polydisc of radius `t_x/2`. CONCLUSION: for real marks `x` with `|x_u| < t_x/2`,
`ψ_ref(x ∘ e_F⁻¹) = Φ(x)`, `ψ_ref = referenceCompensatedMGF` at the torus side
`n_R = towerSize L N k`, the weights `w`, the mass `μ₀ + m` and the charge `q` - the premise on
`ψ_ref` of `exists_referenceRoot_le_of_seam_flowStop_of_complement` at these data, whose other
premises on `F` are the cell bound and `2 ≤ |F|`. Proof: `exists_equiv_referenceCellBox`;
`towerSize_eq`; `add_two_mul_le_and_le_sub_of_admittedPlacement` (the margin form);
`ofReal_referenceCompensatedMGF_comp_symm_eq_of_split`. -/
theorem exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq {L : ℕ}
    [NeZero L] (hL : Odd L) {F : Finset (Fin 3 → ℕ)}
    (hF : F = Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) :
    (∀ c ∈ F, ∀ μ, c μ < 2 * L) ∧ Fintype.card ↥F = (2 * L) ^ 3 ∧ 2 ≤ Fintype.card ↥F ∧
    ∃ eF : ↥F ≃ (Fin 3 → Fin (2 * L)), (∀ u : ↥F, (u : Fin 3 → ℕ) = fun i ↦ (eF u i : ℕ)) ∧
    ∀ (k N : ℕ) [NeZero N] (p : ℕ), L ^ k * N = L * p →
    ∀ q : ℝ, 0 < q → ∀ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) → ∀ ρ : ℝ, 0 ≤ ρ →
    ∀ μ₀ : ℝ, 0 < μ₀ → ∀ m εv : ℝ, ∀ β : Fin 3 → Fin 3 → ProbeSpace → ℝ,
    (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → ∀ (z : ProbeSpace) (r : ℝ), 0 ≤ r →
    (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ wl : ProbeLattice,
    (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
    ∀ (e : ℝ)
      (S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))),
    MeasurableSet S → ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ) (tx : ℝ),
    (∀ t : ↥F → ℂ, Rsf t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) →
    (∀ t : ↥F → ℂ, Lc t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in Sᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) →
    (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
    ∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
      (referenceCompensatedMGF (towerSize L N k) p L w ρ (μ₀ + m) q η e (latticePoint η wl) β
        (x ∘ eF.symm) : ℂ) = Φ fun i ↦ (x i : ℂ) := by
  subst hF
  obtain ⟨hlt, hcard, eF, heF⟩ := exists_equiv_referenceCellBox L
  refine ⟨hlt, hcard, ?_, eF, heF, ?_⟩
  · have h1 := NeZero.pos L
    rw [hcard]
    calc 2 ≤ 2 ^ 3 := by norm_num
      _ ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  · intro k N _ p hn q hq w hw ρ hρ μ₀ hμ₀ m εv β hβ z r hr hsupp η hη hη1 wl hball e S hS Φ
      Rsf Lc tx hRsf hLc hΦ
    exact ofReal_referenceCompensatedMGF_comp_symm_eq_of_split hL k N
      ((towerSize_eq (L := L) (N := N) k).trans hn) hq hw hρ hμ₀ m εv hβ hr hsupp hη wl
      (add_two_mul_le_and_le_sub_of_admittedPlacement hη1 hr hball) e hS eF heF hRsf hLc hΦ

end AbelianGauge

/-- info:
'AbelianGauge.exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq
