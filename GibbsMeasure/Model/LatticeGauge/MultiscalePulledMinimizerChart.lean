/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLiftNorm
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerGaugeClause
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariantProposition

/-!
# The chart of the lift of the constrained minimiser of the pulled form, and (73) there

T. Bałaban, CMP 102 (1985), 277, (45), (46), (69) and (73), pp. 285–289, at the operator
`H = retainedLift S b (retainedBonds L N K Ω) H₀`, the lift of the constrained minimiser `H_π` of
the pulled form of T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420, on the retained rows of a
domain sequence, on the layered value scaling (link weights `ℓ(l) = L^{j(l)}`, no derivative
part), at every background whose plaquettes are within `ε ℓ⁻²` of `1` and whose current is at
most `ε_J ℓ⁻³`.

* `div_sub_one_le_rates_of_two_add_le`: the three conditions on the separation of
  `exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` at the rate `δ₀ / 2`
  and the gap `δ₀ / 4`, from `ϱ ≥ 2 + 128 (d + 1) log L / δ₀`;
* `exists_retainedLift_pullbackGauge_chart_premises_of_plaquette`: with one choice of the
  constants, the block-sum form of the first clause of (45), the second clause `R D* H_π = 0`, the
  value part of (46) and the value bound of the kernel of `H` used inside (69), jointly;
* `exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette`: the same four
  properties and (73) for the linearising map `D = linearizingMap (Φ - Φ′(0)) H` of the chart, at
  the rate `½ δ₀` (`δ₀ = μ / 256` the rate of the kernel), on a ball whose radius is chosen with
  the constants;
* `exists_linearizingMap_retainedLift_spec_of_plaquette`: the same four properties and Proposition
  3 (with `D^{(2)} = C^{(2)}` of the remark after it) for the linearising map, (73) included, on
  the ball of radius `r`;
* `norm_fderiv_linearizingMap_retainedLift_pullbackGauge_curved_witness`: every hypothesis of the
  (73) theorem at one curved background, and its conclusion there.

AGAINST THE PRINT, FIRST: the readings of the theorems composed (the averages a READING of
`Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35), with the bound
`ε_J ℓ⁻³` of the current; `L ≥ 3`) and of
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` (the scale `ℓ(l)` of the
link in the place of `L^j η` in (73); the kernel bound in the entry form). The derivative part of
(46) is neither used nor stated: the chart theorem reads every scaled space whose link weights are
at least `ℓ`, and the layered value scaling is one of them.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.126), p. 420.
* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (45)–(46), p. 285, (69),
  p. 288, (73), p. 289.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **The conditions on the separation of the chart theorem at the rate `δ₀ / 2`**: for `d ≥ 0`,
`x ≥ 0`, `δ₀ > 0` and `ϱ ≥ 2 + 128 (d + 1) x / δ₀`, the three conditions of
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` on the separation hold
at the rate `δ = δ₀ / 2` and the gap `g = δ₀ / 4` (there `x = log L`, `d` the dimension):
`x / (ϱ - 1) ≤ δ₀ - (δ + g)`, `x / (ϱ - 1) ≤ g / 2` and `2 d x ≤ (g / 2 / 4 / 2) (ϱ - 1)`. -/
theorem div_sub_one_le_rates_of_two_add_le {d x δ₀ ϱ : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hδ₀ : 0 < δ₀) (hϱ : 2 + 128 * (d + 1) * x / δ₀ ≤ ϱ) :
    x / (ϱ - 1) ≤ δ₀ - (δ₀ / 2 + δ₀ / 4) ∧ x / (ϱ - 1) ≤ δ₀ / 4 / 2 ∧
      2 * d * x ≤ δ₀ / 4 / 2 / 4 / 2 * (ϱ - 1) := by
  have hq : 0 ≤ 128 * (d + 1) * x / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hx) hδ₀.le
  have hu : 0 < ϱ - 1 := by linarith
  have key : 128 * (d + 1) * x ≤ (ϱ - 1) * δ₀ := by
    have h1 : 128 * (d + 1) * x / δ₀ ≤ ϱ - 1 := by linarith
    exact (div_le_iff₀ hδ₀).1 h1
  have hdx : 0 ≤ d * x := mul_nonneg hd hx
  refine ⟨(div_le_iff₀ hu).2 (by nlinarith), (div_le_iff₀ hu).2 (by nlinarith), by nlinarith⟩

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette` and
`exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette` (the averages a READING of
`Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35), with the bound
`ε_J ℓ⁻³` of the current; `L ≥ 3`), at the depth `K` of a domain sequence, on the scaled spaces
with the link weights `ℓ` and no derivative part; the VALUE part of (46) only.

**The properties of the lift of the constrained minimiser of the pulled form that the chart reads,
with one choice of the constants** (T. Bałaban, CMP 102 (1985), 277, (45) and the value part of
(46), p. 285, and the value bound of the kernel of `H` used inside (69), p. 288, for `H = H_π` of
CMP 99 (1985), 389, (3.126), p. 420, on the retained rows): for `L ≥ 3` and `a > 0` there are
`μ > 0`, `B₀, B₁, η₀, η₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`
and the colour algebra with `b`, `τ`, `proj`, such that on every domain sequence `Ω` of depth `K`
with `N ≥ ν_*`, `ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with the print's objects at the
depth `K` and `H₀` the matrix of `H_π` on the columns of the retained rows times
`diag(L^{d (K - j)})`, the lift `H = retainedLift S b (retainedBonds L N K Ω) H₀` on every scaled
space `S` with the link weights `ℓ` and no derivative part has, jointly: the block-sum form of the
first clause of (45), `Q^B_j(W)(ℜ (H w))(c) + i Q^B_j(W)(ℑ (H w))(c) = w(j, c)`
(`exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette`); the second clause
`R D* H_π = 0` (`exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette`);
`‖H‖ ≤ η₀ + η₁ ε_J` (`exists_norm_retainedLift_pullbackGauge_le_of_plaquette`); and
`‖(H (δ_p w))(l)‖ ≤ (B₀ + B₁ ε_J) e^{-(μ/256) D(r(l), p₋)} (L^{K-j(p)})⁻¹ ‖w‖`
(`exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette` at its largest rate `μ`).
Proof: the four theorems at the smallest of their constants of the plaquettes and of the current
and the largest of their thresholds of the volume and the separation. -/
theorem exists_retainedLift_pullbackGauge_chart_premises_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ B₀ B₁ η₀ η₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < μ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧
    0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
        (∀ l, S.weight l = layerScale L K Ω l.site) → (∀ p, S.derWeight p = 0) →
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
              selfAdjoint A) : A) = w j c) ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 ∧
        ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJ ∧
        ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  refine (exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun B₀ h' ↦ h'.elim fun B₁ h' ↦ h'.elim fun ε₄ h' ↦
    h'.elim fun εJ₄ h' ↦ h'.elim fun ϱ₄ h' ↦ h'.elim fun ν₄ H4 ↦ ?_
  refine (exists_norm_retainedLift_pullbackGauge_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj).elim fun η₀ h' ↦ h'.elim fun η₁ h' ↦ h'.elim fun ε₃ h' ↦
      h'.elim fun εJ₃ h' ↦ h'.elim fun ϱ₃ h' ↦ h'.elim fun ν₃ H3 ↦ ?_
  obtain ⟨ϱ₂, ε₂, ν₂, hε₂, H2⟩ :=
    exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨ϱ₅, ε₅, ν₅, hε₅, H5⟩ :=
    exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  refine ⟨μ, B₀, B₁, η₀, η₁, min (min ε₄ ε₃) (min ε₂ ε₅), min εJ₄ εJ₃,
    max (max ϱ₄ ϱ₃) (max ϱ₂ ϱ₅), max (max ν₄ ν₃) (max ν₂ ν₅), h.1, H4.1, H4.2.1, H3.1, H3.2.1,
    lt_min (lt_min H4.2.2.1 H3.2.2.1) (lt_min hε₂ hε₅), lt_min H4.2.2.2.1 H3.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ
      H₀ hH₀ S hSw hSd ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact H2 N K Mc (((le_max_left _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
      (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
        (hεs.trans ((min_le_right _ _).trans (min_le_left _ _))) (sq_nonneg _)))
      Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S
  · exact (H5 N K (((le_max_right _ _).trans (le_max_right _ _)).trans hN) K Ω le_rfl
      hΩ.isMultiscaleGeometry ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ)
      hΩ.separated_of_one_le W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
        (hεs.trans ((min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg _)))
      Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ).2.2
  · exact (H3.2.2.2.2 N K Mc (((le_max_right _ _).trans (le_max_left _ _)).trans hN) ϱ Ω hΩ
      (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
      (hεs.trans ((min_le_left _ _).trans (min_le_right _ _))) hW εJ hεJ
      (hεJs.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀).2 S
      (fun l ↦ (hSw l).le) hSd
  · exact H4.2.2.2.2 N K Mc (((le_max_left _ _).trans (le_max_left _ _)).trans hN) ϱ Ω hΩ
      (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
      (hεs.trans ((min_le_left _ _).trans (min_le_left _ _))) hW εJ hεJ
      (hεJs.trans (min_le_left _ _)) hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S

open scoped Matrix.Norms.L2Operator in
/-- Said first: the readings of `exists_retainedLift_pullbackGauge_chart_premises_of_plaquette` and
of `exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` (the scale `ℓ(l)` of
the link in the place of `L^j η` in (73); the kernel bound in the entry form); the derivative part
of (46) is neither used nor stated (the chart theorem reads every scaled space whose link weights
are at least `ℓ`).

**(73) at the chart of the lift of the constrained minimiser of the pulled form, every premise
discharged, with the constants chosen before the volume, the depth, the domains, the background
and the current** (T. Bałaban, CMP 102 (1985), 277, (73), p. 289, at the operator `H = H_π` of
CMP 99 (1985), 389, (3.126), p. 420, with (45), the value part of (46) and the kernel bound used
inside (69)): for `L ≥ 3` and `a > 0` there are `μ > 0`, `B₀, B₁, η₀, η₁, C ≥ 0`, `r > 0`,
`ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with
`b`, `τ`, `proj`, such that on every domain sequence, background, current and scaled space as in
`exists_retainedLift_pullbackGauge_chart_premises_of_plaquette` the four properties there hold,
and the linearising map `D = linearizingMap (Φ - Φ′(0)) H` of the chart
`Φ = structureNewCoordC contourFamily W (retainedBonds L N K Ω)` satisfies, for `‖A′‖ < r`, every
fine link `l`, `u ∈ A` and retained row `(j, c)`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`, at the rate
`δ = δ₀ / 2` of the print, `δ₀ = μ / 256` the rate of the kernel, `r₀ = 2 (d + 1) L + d`.
Proof: `exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` at
`κ := LatticePlaquette`, with `η` and its `B₀` both equal to
`η₀ + η₁ ε_J* + (B₀ + B₁ ε_J*) + 1` (the values `η₀ + η₁ ε_J` and `B₀ + B₁ ε_J` are below it for
`ε_J ≤ ε_J*`), its `δ₀ = μ / 256`, `δ = δ₀ / 2`, `g = δ₀ / 4`; the conditions on the separation
by `div_sub_one_le_rates_of_two_add_le`, those on the radius by
`exists_pos_radius_linearizingMap_structureNewCoordC_spec`; `ε_*` also below the plaquette
constant of the chart theorem. -/
theorem exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ B₀ B₁ η₀ η₁ C r εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < μ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧
    0 ≤ C ∧ 0 < r ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
        (∀ l, S.weight l = layerScale L K Ω l.site) → (∀ p, S.derWeight p = 0) →
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
              selfAdjoint A) : A) = w j c) ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 ∧
        ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJ ∧
        (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) ∧
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ A' : ScaledSup S, ‖A'‖ < r →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          4 * L * C *
            Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (layerScale L K Ω l.site /
              layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(μ / 8 / 32 / 2 * layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (layerCorner L K Ω l.site))) * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_retainedLift_pullbackGauge_chart_premises_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
        h.elim fun ϱs h ↦ h.elim fun νs HP ↦ ?_
  obtain ⟨α₀, hα₀, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, H19⟩ :=
    exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer (ι := ι) (A := A) hL2
  have hμ : 0 < μ / 8 / 32 := div_pos (div_pos HP.1 (by norm_num)) (by norm_num)
  have hδ : 0 ≤ μ / 8 / 32 / 2 := (div_pos hμ two_pos).le
  have hg : 0 < μ / 8 / 32 / 4 := div_pos hμ (by norm_num)
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJs + (B₀ + B₁ * εJs) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg HP.2.2.2.2.1 HP.2.2.2.2.2.2.1.le
    have h2 := mul_nonneg HP.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.1, HP.2.2.2.1]
  obtain ⟨r, hr, -, -, hr1, hr2, hr3, hr4, hr5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (C₂ := 0)
      (c₄ := 1) (δ := μ / 8 / 32 / 2) le_rfl one_pos hC hρT hρc hM hBb0 hg
  refine ⟨μ, B₀, B₁, η₀, η₁, C, r, min εs α₀, εJs,
    max (max ϱs ϱ₀) (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)),
    max νs ν₁, HP.1, HP.2.1, HP.2.2.1, HP.2.2.2.1, HP.2.2.2.2.1, hC, hr,
    lt_min HP.2.2.2.2.2.1 hα₀, HP.2.2.2.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ
      H₀ hH₀ S hSw hSd ↦ ?_⟩
  have hP := HP.2.2.2.2.2.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
    (hεs.trans (min_le_left _ _)) hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S
    hSw hSd
  have hrate := div_sub_one_le_rates_of_two_add_le hd hlog hμ ((le_max_right _ _).trans hϱ)
  have hBk : B₀ + B₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs HP.2.2.1
    have h2 := mul_nonneg HP.2.2.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.2.2.1]
  have hηB : η₀ + η₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs HP.2.2.2.2.1
    have h2 := mul_nonneg HP.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.1]
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, H19 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
    (hεs.trans (min_le_right _ _)) hW (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) S
    (fun l ↦ (hSw l).ge) (retainedLift S b (retainedBonds L N K Ω) H₀) Bb hP.1
    (hP.2.2.1.trans hηB) Bb (μ / 8 / 32) (μ / 8 / 32 / 2) (μ / 8 / 32 / 4) hBb0.le hδ hg
    (fun p w l ↦ (hP.2.2.2 p w l).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le) (inv_nonneg.2 (pow_nonneg hL0.le _)))
      (norm_nonneg w)))
    hrate.1 hrate.2.1 hrate.2.2 r hr1 hr2 hr3 hr4 hr5⟩

open scoped Matrix.Norms.L2Operator in
/-- Said first: the readings of `exists_retainedLift_pullbackGauge_chart_premises_of_plaquette` and
of `exists_linearizingMap_structureNewCoordC_spec_of_layer` (its clause (73) in the form stated
there, with the scale `ℓ(l)` of the link in the place of `L^j η`; here its conditions on the radius
and the rates are discharged); the derivative part of (46) is neither used nor stated (the package
reads every scaled space whose link weights are at least `ℓ`; the flat-curl form of that part
fails at curved backgrounds,
`not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le`).

**Proposition 3 at the chart of the lift of the constrained minimiser of the pulled form, every
premise discharged, with the constants chosen before the volume, the depth, the domains, the
background and the current** (T. Bałaban, CMP 102 (1985), 277, Proposition 3, p. 289, with the
identity `D^{(2)} = C^{(2)}` of the remark after it, at the operator `H = H_π` of CMP 99 (1985),
389, (3.126), p. 420; the bound of `𝔇₂` in that remark is
`exists_norm_fderiv_linearizingMap_sub_quadratic_structureNewCoordC_single_le_of_layer`, not
composed here):
for `L ≥ 3` and `a > 0` there are `μ > 0`, `B₀, B₁, η₀, η₁, C₂, C ≥ 0`, `r > 0`, `ε_* > 0`,
`ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`,
`proj`, such that on every domain sequence, background, current and scaled space as in
`exists_retainedLift_pullbackGauge_chart_premises_of_plaquette` the four properties there hold,
and the linearising map `D = linearizingMap (Φ - Φ′(0)) H` of the chart
`Φ = structureNewCoordC contourFamily W (retainedBonds L N K Ω)` is holomorphic on the ball of
radius `r`; for `‖A′‖ < r`: `Φ(A′ - H D(A′)) = Φ′(0) A′` ((48)), `‖D(A′)‖ ≤ 4 C₂ ‖A′‖²` ((55))
and `‖A′ - H D(A′)‖ < 2 r`; for `0 < ε₂` with `4 ε₂ ≤ r`, every `A₀` with `‖A₀‖ < ε₂` is
`A′ - H D(A′)` for an `A′` with `‖A′‖ < 2 ε₂` and `Φ(A₀) = Φ′(0) A′`, the only one with
`‖A′‖ ≤ 2 ε₂`; `D″(0) = Φ″(0)`; and (73) at the rate `δ = δ₀ / 2` of the print, `δ₀ = μ / 256`
the rate of the kernel, as in `exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette`.
Proof: `exists_linearizingMap_structureNewCoordC_spec_of_layer` at `κ := LatticePlaquette`, the
lift for its `H`, `η₀ + η₁ ε_J* + (B₀ + B₁ ε_J*) + 1` for its `B₀` (the norm bound and the kernel
constant), `ε₃ := r` from `exists_pos_radius_linearizingMap_structureNewCoordC_spec` at its
`C₂`, `c₄`, the rates by `div_sub_one_le_rates_of_two_add_le`. The hypotheses are those of
`exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette`, held jointly at a curved
background by `norm_fderiv_linearizingMap_retainedLift_pullbackGauge_curved_witness`. -/
theorem exists_linearizingMap_retainedLift_spec_of_plaquette
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ B₀ B₁ η₀ η₁ C₂ C r εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < μ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧
    0 ≤ C₂ ∧ 0 ≤ C ∧ 0 < r ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
        (∀ l, S.weight l = layerScale L K Ω l.site) → (∀ p, S.derWeight p = 0) →
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
              selfAdjoint A) : A) = w j c) ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 ∧
        ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJ ∧
        (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) ∧
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        AnalyticOnNhd ℂ Dl (Metric.ball 0 r) ∧
        (∀ A' ∈ Metric.ball (0 : ScaledSup S) r,
          Φ (A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')) = fderiv ℂ Φ 0 A' ∧
            ‖Dl A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 ∧
            ‖A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')‖ < 2 * r) ∧
        (∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ r → ∀ A₀ ∈ Metric.ball (0 : ScaledSup S) ε₂,
          ∃ A', ‖A'‖ < 2 * ε₂ ∧ A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A') = A₀ ∧
            Φ A₀ = fderiv ℂ Φ 0 A' ∧ ∀ A'' : ScaledSup S, ‖A''‖ ≤ 2 * ε₂ →
              A'' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'') = A₀ → A'' = A') ∧
        fderiv ℂ (fderiv ℂ Dl) 0 = fderiv ℂ (fderiv ℂ Φ) 0 ∧
        ∀ A' : ScaledSup S, ‖A'‖ < r →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          4 * L * C *
            Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (layerScale L K Ω l.site /
              layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(μ / 8 / 32 / 2 * layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (layerCorner L K Ω l.site))) * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_retainedLift_pullbackGauge_chart_premises_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
        h.elim fun ϱs h ↦ h.elim fun νs HP ↦ ?_
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HS⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_of_layer (ι := ι) (A := A) hL2
  have hμ : 0 < μ / 8 / 32 := div_pos (div_pos HP.1 (by norm_num)) (by norm_num)
  have hδ : 0 ≤ μ / 8 / 32 / 2 := (div_pos hμ two_pos).le
  have hg : 0 < μ / 8 / 32 / 4 := div_pos hμ (by norm_num)
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJs + (B₀ + B₁ * εJs) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg HP.2.2.2.2.1 HP.2.2.2.2.2.2.1.le
    have h2 := mul_nonneg HP.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.1, HP.2.2.2.1]
  obtain ⟨r, hr, hrc, hrC, hr1, hr2, hr3, hr4, hr5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (C₂ := C₂)
      (c₄ := c₄) (δ := μ / 8 / 32 / 2) hC₂ hc₄ hC hρT hρc hM hBb0 hg
  refine ⟨μ, B₀, B₁, η₀, η₁, C₂, C, r, min εs α₀, εJs,
    max (max ϱs ϱ₀) (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)),
    max νs ν₁, HP.1, HP.2.1, HP.2.2.1, HP.2.2.2.1, HP.2.2.2.2.1, hC₂, hC, hr,
    lt_min HP.2.2.2.2.2.1 hα₀, HP.2.2.2.2.2.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ
      H₀ hH₀ S hSw hSd ↦ ?_⟩
  have hP := HP.2.2.2.2.2.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
    (hεs.trans (min_le_left _ _)) hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S
    hSw hSd
  have hrate := div_sub_one_le_rates_of_two_add_le hd hlog hμ ((le_max_right _ _).trans hϱ)
  have hBk : B₀ + B₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs HP.2.2.1
    have h2 := mul_nonneg HP.2.2.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.2.2.1]
  have hηB : η₀ + η₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs HP.2.2.2.2.1
    have h2 := mul_nonneg HP.2.2.1 HP.2.2.2.2.2.2.1.le
    rw [hBb]
    linarith only [h1, h2, HP.2.1]
  have hS := HS N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0
    (hεs.trans (min_le_right _ _)) hW (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) S
    (fun l ↦ (hSw l).ge) (retainedLift S b (retainedBonds L N K Ω) H₀) Bb hP.1
    (hP.2.2.1.trans hηB) hBb0 r hr hrc hrC
  refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, ?_⟩
  intro Φ Dl
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2 (μ / 8 / 32) (μ / 8 / 32 / 2)
    (μ / 8 / 32 / 4) hδ hg
    (fun p w l ↦ (hP.2.2.2 p w l).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le) (inv_nonneg.2 (pow_nonneg hL0.le _)))
      (norm_nonneg w)))
    hrate.1 hrate.2.1 hrate.2.2 hr1 hr2 hr3 hr4 hr5⟩

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_const_univ`
(the `2 × 2` matrices; depth `K = 1`, the domains `Ω j = univ`, a domain sequence at every `M`,
`ϱ`), at the constants of
`exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette`.

**The composite (73) at a curved background**: every hypothesis of
`exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette` holds at one curved
background (the thresholds of the volume and the separation, the domain sequence, the bounds of the
plaquettes and of the current below its constants, a scaled space with the link weights `ℓ` and no
derivative part), and its conclusion holds there: both clauses of (45), `‖H‖ ≤ η₀ + η₁ ε_J`, the
kernel bound and (73) on the ball of radius `r`.

Exercises: (i) premise satisfiability of the hypotheses of the composite, jointly, at one curved
background; their numeric regime (the rates, the gap and the radius of the chart theorem) is
compiled in the proof of the composite; (iii) non-degeneracy: the curvature (the plaquette in the
plane `(μ₀, ν₀)` is not `1` at any site) and `ε > 0` are stated in the same example. Not (ii).
NOT shown: a retained row, a nonzero `H` or a nonzero derivative of the linearising map, `ε_J > 0`,
a lower bound in (73), a geometry of depth `K ≥ 2`. -/
theorem norm_fderiv_linearizingMap_retainedLift_pullbackGauge_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ B₀ B₁ η₀ η₁ C r : ℝ, 0 < μ ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧ 0 ≤ C ∧ 0 < r ∧
    ∃ (N : ℕ) (ϱ : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄)
      (ε εJ : ℝ), (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < ε ∧
      0 ≤ εJ ∧ ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∃ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι) 𝕄,
        (∀ l, S.weight l = layerScale L 1 Ω l.site) ∧ ∀ p, S.derWeight p = 0) ∧
      ∀ hΩ : IsDomainSequence L (N + 1) 1 1 ϱ Ω,
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L (N + 1) 1)
          ((Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (1 - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι) 𝕄,
        (∀ l, S.weight l = layerScale L 1 Ω l.site) → (∀ p, S.derWeight p = 0) →
        (∀ (w : (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j → 𝕄) (j : Fin (1 + 1))
          (c : retainedBonds L (N + 1) 1 Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ w) l)) c.1 : selfAdjoint 𝕄) : 𝕄) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ w) l)) c.1 :
              selfAdjoint 𝕄) : 𝕄) = w j c) ∧
        Rℓ * Dᴴ * Matrix.constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 ∧
        ‖retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀‖ ≤ η₀ + η₁ * εJ ∧
        (∀ (p : Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) (w : 𝕄)
          (l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι),
        ‖ScaledSup.toFun (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) → 𝕄) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω l.site)
            (if layer 1 Ω (towerCorner L (N + 1) 1 p.1 p.2.1.site) = 1 - p.1 then
              towerCorner L (N + 1) 1 p.1 p.2.1.site
            else towerCorner L (N + 1) 1 p.1 p.2.1.site + (L ^ (1 - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            ((L : ℝ) ^ (1 - (p.1 : ℕ)))⁻¹ * ‖w‖) ∧
        let Φ : ScaledSup S → (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j → 𝕄 := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L (N + 1) 1 Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀)
        ∀ A' : ScaledSup S, ‖A'‖ < r →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι) (u : 𝕄) (j : Fin (1 + 1))
          (c : retainedBonds L (N + 1) 1 Ω j),
        ‖fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          4 * L * C *
            Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (layerScale L 1 Ω l.site /
              layerScale L 1 Ω l.site ^ Fintype.card ι) *
            Real.exp (-(μ / 8 / 32 / 2 * layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (if layer 1 Ω (towerCorner L (N + 1) 1 j c.1.site) = 1 - j then
                towerCorner L (N + 1) 1 j c.1.site
              else towerCorner L (N + 1) 1 j c.1.site + (L ^ (1 - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L (N + 1) 1)))
              (layerCorner L 1 Ω l.site))) * ‖u‖ := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  refine (exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun C h ↦ h.elim fun r h ↦ h.elim fun εs h ↦
        h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L (νs + 1) 1) (L := L) hμν
      (lt_min H.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.1) proj
  refine ⟨μ, B₀, B₁, η₀, η₁, C, r, H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1,
    H.2.2.2.2.2.2.1, νs, ϱs, W, ε, εJ, hcurv, hε, hJ0, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hW, hJ,
    ⟨⟨fun l ↦ layerScale L 1 (fun _ ↦ univ) l.site, fun l ↦ layerScale_pos hL0 _, fun _ ↦ 0,
      fun _ ↦ le_rfl, 0⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun hΩ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSw hSd ↦ ?_⟩
  exact H.2.2.2.2.2.2.2.2.2 (νs + 1) 1 1 (Nat.le_succ _) ϱs _ hΩ le_rfl W ε hε.le
    (hεm.trans (min_le_left _ _)) hW εJ hJ0 (hJm.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q'
    hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSw hSd

end Witness

/-- info:
'LatticeGauge.Multiscale.div_sub_one_le_rates_of_two_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_sub_one_le_rates_of_two_add_le

/-- info:
'LatticeGauge.Multiscale.exists_retainedLift_pullbackGauge_chart_premises_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedLift_pullbackGauge_chart_premises_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_fderiv_linearizingMap_retainedLift_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_fderiv_linearizingMap_retainedLift_pullbackGauge_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_linearizingMap_retainedLift_pullbackGauge_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_retainedLift_spec_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_linearizingMap_retainedLift_spec_of_plaquette

end LatticeGauge.Multiscale
