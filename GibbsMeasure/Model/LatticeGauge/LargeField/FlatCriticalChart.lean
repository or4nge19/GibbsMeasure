/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerGradientCommon
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCriticalColour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence

/-!
# The `A₁` term of CMP 102b (165) for a critical configuration in the chart of the new average

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), PDF p. 304: "This bound, the equality (159) and
Eq. (158) imply" (165), whose summand `B₀C₄(36dL²B₁Mε₀)²` is the `A₁` term: Eq. (158)
(F.md:97, PDF p. 302), `A₁ + G̃ (δV/δA′)(A₁ + HB) = 0`, with the bound (98) of `δV/δA′` at
`A′ = A₁ + HB`. The carrier's form of that term
(`Multiscale.exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`) is applied
here end to end through the chart of the new average built on (0.4), with the field `f` of
`exists_hasFDerivAt_re_card_mul_action_hermitianPart_and_norm_le_towerFlatLinearizingMap`:

* `exists_norm_le_of_isCriticalConfiguration_towerFlatLinearizingMap`: for a critical
  configuration of the action (5) on the torus that is the chart image of a Hermitian `A′` of the
  ball, with its line sums, Landau rows and fibre as premises, `A₁ = A′ − H B` and its
  derivatives are at most `K₀ r² ℓ⁻¹`, `K₀ r² ℓ⁻²`, `K₀ r² ℓ⁻³`, `K₀` of `d`, `L` and `n` only.
  No premise on the field `f` is left: the derivative and the bound (98) are theorems.

WEAKER THAN THE PRINT, said first: a REDUCTION (the premises below); `Ω₀` the torus (the
torus-rooted tower of CMP 99a (1.131), a READING for the cube tower of CMP 102b F.md:51, :65); the
chart of the new average built on (0.4) (the averaging `contourFamily` of CMP 109 (0.4));
`U(n)`-valued configurations and the `U(n)` action; the constant depends on `n`; a bond carries the
scale of its base point.

The chart is that of the NEW average and the line sums `𝒬` are its linear part at `0` (one step:
`fderiv_stepChart_stepNewAverageUnits_one`; every level: `fderiv_structureNewCoordC_one_layer`,
`toMatrix_towerBlockSumAverage_one_mulVec_levelBond`): this is the average of CMP 102b (154)–(157);
the root average (0.4) and its linear part do not enter. (CMP 102b PDF pp. 301–302, a double bar on
the page.)
-/

@[expose] public section

open Finset Matrix Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open Classical in
/-- **CMP 102b (165), the `A₁` term, for a critical configuration in the chart of the new average,
with the derivative and the bound (98) as theorems** (PDF p. 304: "This bound, the equality (159)
and Eq. (158) imply", the summand `B₀C₄(36dL²B₁Mε₀)²` of (165) that comes from Eq. (158), F.md:97,
PDF p. 302, "`A₁ + G̃ (δV/δA′)(A₁ + HB) = 0`", with (98) at `A′ = A₁ + HB`; the extract
F.md:87–149). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form
is owed. REDUCTION, premises named first: (P1) the critical configuration `U` of the action (5) on
`Ω₀ = T` is the chart image `Ψ (vec A′)` of a Hermitian `A′` of the ball (in the print the critical
configuration is reached through (157) and CMP 99a Theorem 2 at the cube, F.md:59–65; here it is a
hypothesis), and `U` is critical (`IsCriticalConfiguration`, Proposition 8's own hypothesis); (P2)
the constraint data: near `vec A′` the vectors with the line sums of `vec A′` are mapped by `Ψ` into
the class `R` and the fibre `M = V`, and `j ∘ Ψ` is differentiable along the line-sum-null
directions (The chart is that of the NEW average and the line sums `𝒬` are its linear part at `0`
(one step: `fderiv_stepChart_stepNewAverageUnits_one`; every level:
`fderiv_structureNewCoordC_one_layer`, `toMatrix_towerBlockSumAverage_one_mulVec_levelBond`): this
is the average of CMP 102b (154)–(157); the root average (0.4) and its linear part do not enter.);
(P3) `𝒬 vec A′ = B`, `ℛ 𝒟ᴴ vec A′ = 0` and `A₁ = vec A′ − H B`. No premise on the field `f`: the
derivative of `n S ∘ Ψ` and the bound `‖n f‖ ≤ n C r² ℓ⁻³` on the same `f` are
`exists_hasFDerivAt_re_card_mul_action_hermitianPart_and_norm_le_towerFlatLinearizingMap`. WEAKER
THAN THE PRINT, said first: `Ω₀` the torus (the torus-rooted tower of CMP 99a (1.131), a READING for
the cube tower of CMP 102b F.md:51, :65; the print's (165) is on a cube `Δ`); the chart of the new
average built on (0.4) (`contourFamily`, CMP 109 (0.4)); `U(n)` configurations and the `U(n)` action
(the leaf's are `SU(n)`); the right side `K₀ r² ℓ^{-m}` in the place of the print's
`B₀C₄(36dL²B₁Mε₀)²` (with `r ≥ ‖A′‖` the radius of the ball (77)), `K₀` depending on `d`, `L` and
`n`; a bond carries the scale of its base point (the print: either end-point, CMP 99a A.md:27).
There are `a > 0`, `K₀ ≥ 0` and `ϱ₀`, bound before the separation, the volume, the depth, the
domains, the order, the chart, the point, `r`, `Ψ` and the configuration data, such that for every
domain sequence with `ϱ ≥ ϱ₀` and `Ω₀ = T`, `2 (R + 1) ≤ L N`, every complete axial order, every
Hermitian `A′` of the ball with `‖A′‖ ≤ r` and first differences at most `r ℓ⁻²`, every map `Ψ` into
the `U(n)` configurations equal to `exp (i (χ x − H D(χ x)))` link by link on the ball, and every
critical configuration `U = Ψ (vec A′)` with (P2), (P3): every entry of `A₁` is at most `K₀ r² ℓ⁻¹`,
of `∇A₁` at most `K₀ r² ℓ⁻²`, of `Δ₁A₁` and `(Δ₁ + 𝒟𝒟ᴴ)A₁` at most `K₀ r² ℓ⁻³`. LABEL RV134-b
(verbatim): "At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. A REDUCTION, NOT counted as CMP 102b (165) nor as Proposition 8. Premises, named first: (P1)
`U` is a critical configuration (`IsCriticalConfiguration`, for an abstract class `R` and fibre `M =
V`) and is the chart image `Ψ (vec A′)` of a Hermitian `A′` of the ball; in the print this is CMP
99a Theorem 2 at the cube (CMP 102b (149)–(154), PDF pp. 301–302), the passage from the root average
of the axial-gauge configuration to the new average of `U₁`, and it is owed; (P2) near `vec A′`
every vector with the line sums of `vec A′` is mapped by `Ψ` into `R` and into the fibre, and `j ∘
Ψ` is differentiable along the directions with zero line sums; (P3) `ℛ𝒟ᴴ vec A′ = 0`, with `B = 𝒬
vec A′` and `A₁ = vec A′ − H B`. The chart is that of the NEW average and the line sums `𝒬` are its
linear part at `0` (one step: `fderiv_stepChart_stepNewAverageUnits_one`; every level:
`fderiv_structureNewCoordC_one_layer`, `toMatrix_towerBlockSumAverage_one_mulVec_levelBond`): this
is the average of CMP 102b (154)–(157); the root average (0.4) and its linear part do not enter.
Against the print: the four entries of `A₁` are at most `K₀ r² ℓ^{-m}`, the form of the summand
`B₀C₄(36dL²B₁Mε₀)²` of (165) (PDF p. 304), with `r` in the place of `36dL²B₁Mε₀` and `K₀` of `d`,
`L` and `n` in the place of `B₀C₄` (WEAKER in the constant); the summands of `HB` and of `HD(A₁ +
HB)` of (165) are not in this statement. WEAKER also: `Ω₀` the torus; the contour family; `U(n)`; a
bond at the scale of its base point. NOT WITNESSED: no compiled instance of (P1)–(P3); the flat
configuration is an instance by hand only, with conclusion `0 ≤ 0`." -/
theorem exists_norm_le_of_isCriticalConfiguration_towerFlatLinearizingMap
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ K₀ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ χ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →L[ℝ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω),
      (∀ x b, ScaledSup.toFun (χ x) b = (2 : ℂ)⁻¹ •
        (Matrix.of (fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩) +
          star (Matrix.of fun a c ↦ x ⟨((b.site, b.dir), (a, c)), Or.inl (mem_univ _)⟩))) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
        star (ScaledSup.toFun A') = ScaledSup.toFun A' →
      ∀ r : ℝ, ‖A'‖ ≤ r →
      (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
        ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
          r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
      ∀ Ψ : (Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ),
        (∀ x, χ x ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a → ∀ l,
          ((Ψ x l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
            NormedSpace.exp (Complex.I • ScaledSup.toFun (χ x -
              towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l)) →
      ∀ (Dt E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        (j : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) → E)
        (M : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) → Dt)
        (R : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))) (V : Dt)
        (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)),
        IsCriticalConfiguration j (fun U ↦ ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then
            normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) U p)
          else 0) M R V U →
        Ψ (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = U →
        (∀ᶠ x in 𝓝 (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2),
          (Multiscale.levelLineSumMatrix univ o L K Ω
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix id
            (Subtype.val :
              Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _) *ᵥ x =
          (Multiscale.levelLineSumMatrix univ o L K Ω
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix id
            (Subtype.val :
              Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _) *ᵥ
            (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) →
          Ψ x ∈ R ∧ M (Ψ x) = V) →
        (∀ δ, (Multiscale.levelLineSumMatrix univ o L K Ω
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix id
            (Subtype.val :
              Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _) *ᵥ δ =
            0 →
          DifferentiableAt ℝ (fun t : ℝ ↦
            j (Ψ ((fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) + t • δ))) 0) →
      ∀ (Bd : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × (n × n) →
          ℂ)
        (A₁ : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → ℂ),
        (Multiscale.levelLineSumMatrix univ o L K Ω
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix id
            (Subtype.val :
              Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _) *ᵥ
            (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = Bd →
        Multiscale.flatLandauCodiff (n × n) o L K Ω *ᵥ
            (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = 0 →
        A₁ = (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) -
          Multiscale.flatVariationalH (n × n) o L K Ω *ᵥ Bd →
        (∀ x ν i, ‖A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          K₀ * r ^ 2 * (Multiscale.layerScale L K Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A₁ ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            K₀ * r ^ 2 * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _)
              Subtype.val) *ᵥ A₁)
            ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          K₀ * r ^ 2 * (Multiscale.layerScale L K Ω x ^ 3)⁻¹) ∧
        (∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _)
              Subtype.val) +
            (Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (n × n) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            ((Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (n × n) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) *ᵥ A₁)
            ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          K₀ * r ^ 2 * (Multiscale.layerScale L K Ω x ^ 3)⁻¹) := by
  obtain ⟨a₁, ha₁, C, hC, ϱ₁, H1⟩ :=
    exists_hasFDerivAt_re_card_mul_action_hermitianPart_and_norm_le_towerFlatLinearizingMap
      (ι := ι) (n := n) hL
  obtain ⟨a₂, ha₂, ϱ₂, H2⟩ := exists_towerFlatLinearizingMap_star (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨B₀, B, Bp, ϱ₃, hB₀, -, -, H3⟩ :=
    Multiscale.exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour ι hL
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, max B₀ (1 + B + Bp * B₀) * Fintype.card n * C,
    mul_nonneg (mul_nonneg (le_max_of_le_left hB₀) (Nat.cast_nonneg _)) hC, max ϱ₁ (max ϱ₂ ϱ₃),
    fun ϱ hϱ N K Mc _ Ω hΩ hΩ0 hN o ho ho' χ hχ A' hA' hs r hr hd Ψ hΨ Dt E _ _ _ j M R V U hU
      hΨU hfib hj Bd A₁ hQA hRA hA₁ ↦ ?_⟩
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₂ : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ₃ : ϱ₃ ≤ ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  obtain ⟨f, -, hfn, φ, hφ, hφδ⟩ := H1 ϱ hϱ₁ N K Mc Ω hΩ hΩ0 hN o ho ho' χ hχ A'
    (ball_subset_ball (min_le_left _ _) hA') hs r hr hd
  have hZ : ∀ x, χ x ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
      (min a₁ a₂) →
      fieldStar (ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
        (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x)))) =
      ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
        (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) := by
    intro x hx
    have hχs : star (ScaledSup.toFun (χ x)) = ScaledSup.toFun (χ x) :=
      star_toFun_hermitianPartCLM χ hχ x
    have hD := H2 ϱ hϱ₂ N K Mc Ω hΩ hN o ho ho' (χ x) (ball_subset_ball (min_le_right _ _) hx)
    have hof : ScaledSup.ofFun (layerCurlScaling (Matrix n n ℂ) L K N Ω)
        (star (ScaledSup.toFun (χ x))) = χ x := by
      rw [hχs]
      rfl
    rw [hof] at hD
    have hH := towerFlatVariationalH_star hΩ o
      (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))
    rw [← hD] at hH
    funext l
    change star (ScaledSup.toFun (χ x) l - ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ)
      L K N Ω o (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l) = _
    rw [star_sub, ScaledSup.toFun_sub, Pi.sub_apply]
    congr 1
    · exact congrFun hχs l
    · exact (congrFun hH l).symm
  have hx₀ : χ (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) = A' :=
    hermitianPartCLM_vec_eq χ hχ A' hs
  have hS : HasFDerivAt (fun x ↦ (Fintype.card n : ℝ) *
      (fun U ↦ ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then
          normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) U p)
        else 0) (Ψ x)) φ (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) := by
    refine hφ.congr_of_eventuallyEq ?_
    have hopen : IsOpen (χ ⁻¹' ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
        (min a₁ a₂)) := isOpen_ball.preimage χ.continuous
    have hmem : (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) ∈
        χ ⁻¹' ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (min a₁ a₂) := by
      rw [Set.mem_preimage, hx₀]
      exact hA'
    filter_upwards [hopen.mem_nhds hmem] with x hx
    rw [Set.mem_preimage] at hx
    have hY := re_card_mul_weightedWilsonActionC_one_eq_sum_normalizedWilsonEnergy
      (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      (fun l ↦ (⟨ScaledSup.toFun (χ x - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
        (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l,
          selfAdjoint.mem_iff.2 (congrFun (hZ x hx) l)⟩ : selfAdjoint (Matrix n n ℂ)))
    have htw : twistField 1 (fun l ↦ (⟨ScaledSup.toFun (χ x -
        towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
          (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o (χ x))) l,
            selfAdjoint.mem_iff.2 (congrFun (hZ x hx) l)⟩ : selfAdjoint (Matrix n n ℂ))) =
        Ψ x := by
      funext l
      apply Subtype.ext
      simp only [twistField, Pi.one_apply, mul_one]
      exact (hΨ x hx l).symm
    rw [htw] at hY
    exact hY.symm
  have key := H3 ϱ hϱ₃ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho'
    hΩ.separated_of_one_le (n × n)
    (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) Dt E j
    (fun U ↦ ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then
        normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) U p)
      else 0) M R V U Ψ (Fintype.card n : ℝ) φ
    (fun y ↦ (Fintype.card n : ℂ) * f ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2)
    (fun y ↦ ScaledSup.toFun A' ⟨y.1.1.1, y.1.1.2⟩ y.1.2.1 y.1.2.2) A₁ Bd
    (Fintype.card n * (C * r ^ 2)) hU hΨU hfib hj hS hφδ hQA hRA hA₁ hfn
  refine ⟨fun x ν i ↦ (key.1 x ν i).trans_eq (by ring),
    fun x ν μ i ↦ (key.2.1 x ν μ i).trans_eq (by ring),
    fun x ν i ↦ (key.2.2.1 x ν i).trans_eq (by ring),
    fun x ν i ↦ (key.2.2.2 x ν i).trans_eq (by ring)⟩

end LatticeGauge
