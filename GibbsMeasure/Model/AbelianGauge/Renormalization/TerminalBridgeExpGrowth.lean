/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.IntegrableExpNorm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistMeasure

/-!
# The bridge of the backgrounds for observables of exponential growth

QED3.tex 31a47c5 route A23(c) (eq:external-density-zero-sector l.16846–16860) and
eq:term-matter-normalization (l.15004–15010) for the print's class of observables, the
"exponentially bounded complex functions" of l.16802–16804: `‖Φ(G)‖ ≤ C e^{C ‖G‖}`. The bounded
forms (`twistAverage_cubicBackground_eq`, `continuous_integral_mul_fineWeight`,
`matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight(_antiperiodic)`) stay; these are ADDED
alongside.

* `continuous_integral_mul_fineWeight_of_norm_le`, `twistAverage_cubicBackground_eq_of_norm_le`:
  GENERALISATIONS of the bounded forms to observables with an integrable majorant under `γ_{N'}`
  (the only use of boundedness was the domination of the twist-continuity).
* `continuous_integral_mul_fineWeight_of_expBound`, `twistAverage_cubicBackground_eq_of_expBound`:
  the same for exponential growth (the majorant `C e^{C ‖G‖}` is integrable by Fernique's
  theorem, `ProbabilityTheory.IsGaussian.integrable_exp_mul_norm`).
* `matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_of_expBound` (periodic intermediate form)
  and `matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_antiperiodic_of_expBound` (the
  normalisation of record, `c_ap` explicit; rulings 39, 40): A23(c) for every measurable `Φ` of
  exponential growth.

## References

* QED3.tex 31a47c5 l.16788–16860 (A23).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

section Tower

variable {L : ℕ} [NeZero L]

/-- **The twisted tower integrals are continuous in the twist, for dominated observables**:
if `‖Φ‖ ≤ g` with `g` integrable under `γ_{N'}`, then `θ ↦ ∫ Φ(F) w_N(A(F) + H_θ) dγ_{N'}(F)` is
continuous (dominated by `g · sup |w_N|`). GENERALISATION of `continuous_integral_mul_fineWeight`
(bounded `Φ`). -/
theorem continuous_integral_mul_fineWeight_of_norm_le (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv q M m : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ)
    {g : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℝ}
    (hg : Integrable g ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))
    (hΦ : ∀ G, ‖Φ G‖ ≤ g G) :
    Continuous fun θ : Fin 3 → ℝ ↦ ∫ G, Φ G *
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  obtain ⟨Cw, hCw⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m 0
  have hθc : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      Continuous fun θ : Fin 3 → ℝ ↦ fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) := fun G ↦ by
    refine (continuous_fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m).comp ?_
    refine continuous_pi fun l ↦ ?_
    exact Complex.continuous_ofReal.comp (continuous_const.add ((continuous_apply _).div_const _))
  have hGc : ∀ θ : Fin 3 → ℝ, Continuous fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) := fun θ ↦ by
    refine (continuous_fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m).comp ?_
    refine continuous_pi fun l ↦ ?_
    exact Complex.continuous_ofReal.comp (((continuous_apply l).comp
      (continuous_towerTransversePotential k N)).add continuous_const)
  refine continuous_of_dominated (bound := fun G ↦ g G * Cw) (fun θ ↦ ?_) (fun θ ↦ ?_)
    (hg.mul_const Cw) ?_
  · exact hΦm.aestronglyMeasurable.mul (hGc θ).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun G ↦ (norm_mul_le _ _).trans
      (mul_le_mul (hΦ G) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hΦ G)))
    have h := hCw fun l ↦ towerTransversePotential (Fin 3) L k N G l +
      θ l.dir / (q * (towerSize L N k : ℕ))
    rwa [add_zero] at h
  · exact Filter.Eventually.of_forall fun G ↦ continuous_const.mul (hθc G)

/-- **The twisted tower integrals are continuous in the twist, for observables of exponential
growth** (the class of QED3.tex 31a47c5 l.16802–16804): `‖Φ(G)‖ ≤ C e^{C ‖G‖}`; the majorant is
integrable under `γ_{N'}` by Fernique's theorem. -/
theorem continuous_integral_mul_fineWeight_of_expBound (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv q M m : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C * Real.exp (C * ‖G‖)) :
    Continuous fun θ : Fin 3 → ℝ ↦ ∫ G, Φ G *
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) :=
  continuous_integral_mul_fineWeight_of_norm_le k N γ w ρ εv q M m hΦm
    ((IsGaussian.integrable_exp_mul_norm _ C).const_mul C) hΦ

/-- **The twist average absorbs the seam background, for dominated observables** (QED3.tex
31a47c5 l.16768): `twistAverage_cubicBackground_eq` for every measurable `Φ` with `‖Φ‖ ≤ g`, `g`
integrable under `γ_{N'}`. GENERALISATION of the bounded form (boundedness was used only to
dominate the twist-continuity, now by `g · sup |det|`). -/
theorem twistAverage_cubicBackground_eq_of_norm_le (k N : ℕ) [NeZero N] {q : ℝ}
    (hq : q ≠ 0) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ)
    {g : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℝ}
    (hg : Integrable g ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))
    (hΦ : ∀ G, ‖Φ G‖ ≤ g G) :
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) γ w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
          (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b) + twistConnection
              (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                AddCircle (2 * Real.pi / q)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
          ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b))) *
            constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  obtain ⟨K, hK⟩ := exists_norm_det_chamberDirac_le (n := 2) (towerSize L N k) γ w ρ M
  have hθc : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      Continuous fun θ : Fin 3 → ℝ ↦ det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ))) := fun G ↦
    continuous_det_chamberDirac_mul_constantLink (towerSize L N k) γ w ρ M _
  have hGc : ∀ θ : Fin 3 → ℝ, Continuous fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ))) := fun θ ↦ by
    refine ((continuous_chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M).comp ?_).matrix_det
    refine continuous_pi fun b ↦ ?_
    simp only [Pi.mul_apply]
    exact ((map_continuous Circle.exp).comp (continuous_const.mul ((continuous_apply _).comp
      (continuous_towerTransversePotential k N)))).mul continuous_const
  have hI : Continuous fun θ : Fin 3 → ℝ ↦ ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
    refine continuous_of_dominated (bound := fun G ↦ g G * K) (fun θ ↦ ?_) (fun θ ↦ ?_)
      (hg.mul_const K) ?_
    · exact hΦm.aestronglyMeasurable.mul (hGc θ).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun G ↦ (norm_mul_le _ _).trans
        (mul_le_mul (hΦ G) (hK _) (norm_nonneg _) ((norm_nonneg _).trans (hΦ G)))
    · exact Filter.Eventually.of_forall fun G ↦ continuous_const.mul (hθc G)
  have hĜc := hI.const_smul ((2 * Real.pi) ^ 3)⁻¹
  have hĜper : ∀ (j : Fin 3) (θ : Fin 3 → ℝ), ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ (θ + Pi.single j (Real.pi - -Real.pi) : Fin 3 → ℝ) μ /
            (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := fun j θ ↦ by
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    simp only [det_chamberDirac_mul_constantLink_add_two_pi]
  have hpt : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) γ w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
        (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b) + twistConnection
            (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
              AddCircle (2 * Real.pi / q)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := fun θ ↦ by
    simp only [chamberDetWeight_cubicBackground_eq (towerSize L N k) hq γ w ρ M]
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun θ _ ↦ hpt θ]
  exact integral_pi_Icc_add_eq_of_periodic (by linarith [Real.pi_pos]) hĜc hĜper
    (fun _ ↦ Real.pi)

/-- **The twist average absorbs the seam background, for observables of exponential growth**
(QED3.tex 31a47c5 l.16768, with the class of l.16802–16804): `twistAverage_cubicBackground_eq`
for every measurable `Φ` with `‖Φ(G)‖ ≤ C e^{C ‖G‖}` (Fernique's theorem,
`ProbabilityTheory.IsGaussian.integrable_exp_mul_norm`). -/
theorem twistAverage_cubicBackground_eq_of_expBound (k N : ℕ) [NeZero N] {q : ℝ}
    (hq : q ≠ 0) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C * Real.exp (C * ‖G‖)) :
    ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k) γ w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
          (fun b ↦ ((towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b) + twistConnection
              (fun _ : Fin 3 ↦ towerSize L N k) (2 * Real.pi / q) θ b : ℝ) :
                AddCircle (2 * Real.pi / q)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
        Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ M
          ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
            (LatticeLink.equivCubicalCell.symm b))) *
            constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) :=
  twistAverage_cubicBackground_eq_of_norm_le k N hq γ w ρ M hΦm
    ((IsGaussian.integrable_exp_mul_norm _ C).const_mul C) hΦ

/-- The print's normalisation is the antiperiodic one (`D₀ = det(D^ch[0] + m̄η)`, QED3.tex
31a47c5 l.14085–14090, l.14568–14570); this statement is the intermediate form in the periodic
normalisation of `fineWeight`, carried to the normalisation of record by
`matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_antiperiodic_of_expBound`.

**Route A23(c) and the `D₀` of the tower's measure, for every `Φ` of exponential growth**
(QED3.tex 31a47c5 eq:external-density-zero-sector l.16846–16860 with the class of l.16802–16804,
eq:term-matter-normalization l.15004–15010):
`matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight` with `‖Φ(G)‖ ≤ C e^{C ‖G‖}` in place of a
bound, `z_{r,N'} E_{μ̄}[Φ(F)] = e^{ε^v N'³} D₀^tow ν̄(Φ)` with `ν̄` the twist average of
`w_N(A(F) + H_θ) dγ_{N'}`. Weaker than the print first: `D₀^tow` is the periodic determinant (the
record is the antiperiodic one). -/
theorem matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_of_expBound (hL : Odd L)
    (k N : ℕ) [NeZero N]
    {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C * Real.exp (C * ‖G‖))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition (towerSize L N k) q σ w ρ (M₀ + m) : ℂ) *
        ∫ x, Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x)))
          ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
            (2 * Real.pi / q)) =
      (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
        det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hD₀ : det (chamberDiracC (ZMod.torusCast (towerSize L N k))
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) ≠ 0 := by
    have h1 : (1 : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → ℂ) =
        fun b ↦ (((1 : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle) b :
          Circle) : ℂ) := by
      funext b
      simp
    rw [h1, chamberDiracC_coe]
    exact (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0
      (fun i ↦ (hw i).le) hM₀ 1).ne'
  have hΦm' : Measurable fun u : CubicalCell
      (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ ↦
      Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)) :=
    hΦm.comp ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp
      (PiLp.continuous_toLp 2 _)).measurable
  have hΦ' : ∀ u : CubicalCell
      (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ,
      ‖Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u))‖ ≤
        C * Real.exp (C * √(∑ p, u p ^ 2)) := fun u ↦ by
    have hn : ‖plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u)‖ = √(∑ p, u p ^ 2) := by
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
      simp
    rw [← hn]
    exact hΦ _
  rw [matterPartition_mul_integral_zeroFluxLaw_eq_stdGaussian hL k N hq hσ hσσ
    (fun i ↦ (hw i).ne') hρ (M₀ + m) hΦm' hΦ' f hf]
  simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_ofLp]
  rw [twistAverage_cubicBackground_eq_of_expBound k N hq0 (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
    (M₀ + m) hΦm hΦ]
  have hpt : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G,
      Φ G * det (chamberDirac (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (M₀ + m)
        ((fun b ↦ Circle.exp (q * towerTransversePotential (Fin 3) L k N G
          (LatticeLink.equivCubicalCell.symm b))) *
          constantLink fun μ ↦ θ μ / (towerSize L N k : ℕ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ((Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
        det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)) *
        (((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
          fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := fun θ ↦ by
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    dsimp only
    rw [det_chamberDirac_circleExp_mul_constantLink (towerSize L N k) hq0,
      det_chamberDiracC_linkPhaseC_eq_fineWeight (towerSize L N k) _ w ρ εv q M₀ m hD₀]
    ring
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun θ _ ↦ hpt θ, integral_const_mul]

/-- The print's normalisation is the antiperiodic one (`D₀ = det(D^ch[0] + m̄η)` on antiperiodic
spinors, QED3.tex 31a47c5 l.14085–14090, l.14568–14570); `fineWeight` divides by the periodic
`det 𝒟[1]`, and this statement carries the constant `c_ap = det 𝒟[τ_ap] / det 𝒟[1]` explicitly
(rulings 39, 40).

**Route A23(c) and eq:term-matter-normalization IN THE NORMALISATION OF RECORD, for every `Φ` of
exponential growth** (QED3.tex 31a47c5 l.15004–15010, l.16834–16860, the class of l.16802–16804):
`matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_antiperiodic` with `‖Φ(G)‖ ≤ C e^{C ‖G‖}`
in place of a bound: `z_{r,N'} E_{μ̄}[Φ(F)] = e^{ε^v N'³} D₀^ap ν̄^ap(Φ)`, `ν̄^ap` the twist average
of `(D₀^tow / D₀^ap) w_N(A(F) + H_θ) dγ_{N'}(F)`. -/
theorem matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_antiperiodic_of_expBound
    (hL : Odd L)
    (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C * Real.exp (C * ‖G‖))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    (matterPartition (towerSize L N k) q σ w ρ (M₀ + m) : ℂ) *
        ∫ x, Φ (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x)))
          ∂(zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
            (2 * Real.pi / q)) =
      (Real.exp (εv * ((towerSize L N k : ℕ) : ℝ) ^ 3) : ℂ) *
        det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
            (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) /
              det (chamberDirac (ZMod.torusCast (towerSize L N k))
                (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
                (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) *
            fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
              w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
                θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hap : det (chamberDirac (ZMod.torusCast (towerSize L N k))
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
      (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) ≠ 0 :=
    (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast (towerSize L N k)) w ρ M₀ hσ hρ0
      (fun i ↦ (hw i).le) hM₀ _).ne'
  rw [matterPartition_mul_integral_zeroFluxLaw_eq_fineWeight_of_expBound hL k N hq hσ hσσ hw hρ0
    hρ M₀ m εv
    hM₀ hΦm hΦ f hf]
  have hin : ∀ θ : Fin 3 → ℝ, ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
      (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) /
        det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) *
      fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1) /
        det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))) *
      (((2 * Real.pi) ^ 3)⁻¹ • ∫ G, Φ G *
        fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
          w ρ εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := fun θ ↦ by
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    dsimp only
    ring
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun θ _ ↦ hin θ, integral_const_mul]
  have key : ∀ a b c x : ℂ, b ≠ 0 → a * c * x = a * b * (c / b * x) := fun a b c x hb ↦ by
    field_simp
  exact key _ _ _ _ hap

end Tower

end AbelianGauge
