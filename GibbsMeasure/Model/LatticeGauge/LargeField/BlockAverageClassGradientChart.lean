/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerQuarticGradientChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLayeredChartOfLe

/-!
# CMP 102b P5a and P5b at every step with the bundle and at every member of `IsBlockAverage`

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, (90) (D.md:107–113) and (55) (C.md:13): the first two links of
the chain of Proposition 4, TRANSFERRED to the chart of a member of the averaging class. P5a and
P5b for every chart with the fields of `IsLayeredChart` (lane BAL-P4 r17,
`exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart`,
`exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart`, REDUCTIONS to T1) are
instantiated at the retained rows `Φ_S z j c = -i log towerStepUnits S (exp (i z)) j c` of the
composite of a normalised step `S` with the one-step bundle `IsStepChart L M₀ S r B`, through T1
for a variable step on every torus (`isLayeredChart_towerStepUnits_of_le`). The flat `H` is the
same for every step: the linear part of the composite is that of (0.4) for every step
(`IsStepChart.fderiv_chart_towerStepUnits_zero_apply`), and `H` is its right inverse. The
member's linearising map is `D_S = linearizingMap (Φ_S - Φ_S′(0)) H`, the existing generic
definition: no new definition is made. WEAKER than the print in the constants: they depend on
`d`, `L`, the bundle constants `(r, B)` and the algebra (through T1; S4 COMPILED AT A FIXED GROUP
(a READING); PART against "depend on d and L only"). A member enters
through ONE extension `S` of its normalised step with the agreement clause (LABEL 6: a READING,
not a printed object); `Φ_S` at complex fields is the extension's, pinned by the member on
`SU(n)` fields near the flat field only.

* `exists_norm_sub_towerFlatVariationalH_linearizingMap_le_towerStepUnits`: P5a, uniformly over
  the steps with the bundle at `(r, B)`, on every tower `M₀ ≤ N`;
* `exists_norm_deriv_quarticRemainder_halfSum_le_towerStepUnits`: P5b, the same;
* `IsBlockAverage.exists_norm_sub_linearizingMap_le_and_norm_deriv_quarticRemainder_le`: P5a and
  P5b at every member, for one step carrying the bundle and the agreement clause;
* `exists_norm_sub_linearizingMap_le_and_norm_deriv_quarticRemainder_le_lieMean_separated`: the
  instance at the Lie mean `𝓜` of CMP 109 (0.10) (`M₀ = 3`), on a domain sequence with a
  non-vacuous separation, populated layers and `3 ≤ N`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **CMP 102b P5a at every step with the bundle** ((90), (55); D.md:107–112, C.md:13; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN THE
PRINT IN THE CONSTANTS: `a`, `B₁`, `ϱ₀` depend on `d`, `L ≥ 2`, the bundle constants `(r, B)` and
the algebra `A` (through T1, `isLayeredChart_towerStepUnits_of_le`). Uniformly over every
normalised step `S` with `IsStepChart L M₀ S r B` (every `M₀`), every tower `M₀ ≤ N` (no volume
bound), every depth, domain sequence with `ϱ ≥ ϱ₀` and complete axial order: with `Φ` the retained
rows of the composite of `S`, `D = linearizingMap (Φ - Φ′(0)) H` (`H` the flat `H`) and
`Z = A′ − H D(A′)`, for `‖A′‖ < a`: `‖Z(x, ν)‖ ≤ (1 + B₁ ‖A′‖) ‖A′‖ ℓ(x)⁻¹` and
`‖Z(x + e_μ, ν) − Z(x, ν)‖ ≤ ‖A′(x + e_μ, ν) − A′(x, ν)‖ + B₁ ‖A′‖² ℓ(x)⁻²`. The instance of
`exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart` (a REDUCTION to T1)
at T1 for a variable step: `a = min (ρ / 8) (1 / (4 K η + 1))`, `B₁ = B_H · 2 K`, `K = 24 M / ρ²`
with `(ρ, M, η)` the constants of T1. -/
theorem exists_norm_sub_towerFlatVariationalH_linearizingMap_le_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ a > 0, ∃ B₁ ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r B → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν μ : ι),
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH A L K N Ω o) A')) ⟨x, ν⟩‖ ≤
            (1 + B₁ * ‖A'‖) * ‖A'‖ *
              (Multiscale.layerScale L K Ω x)⁻¹ ∧
          ‖ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH A L K N Ω o) A')) ⟨x + Pi.single μ 1, ν⟩ -
            ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH A L K N Ω o) A')) ⟨x, ν⟩‖ ≤
            ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
              B₁ * ‖A'‖ ^ 2 *
                (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  obtain ⟨BH, hBH, ϱH, HH⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hr hB
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)), lt_min (by linarith) (by positivity),
    BH * (2 * (24 * M / ρ ^ 2)), by positivity, max ϱH ϱc,
    fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ A' hA' x ν μ ↦ ?_⟩
  subst hΦ
  exact HH ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ ρ M η
    (Hc M₀ S hS ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho') A' hA' x ν μ

variable (A L) in
/-- **CMP 102b P5b at every step with the bundle** ((90), first line; D.md:107–113; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN THE
PRINT IN THE CONSTANTS: `a`, `C`, `ϱ₀` depend on `d`, `L ≥ 2`, the bundle constants `(r, B)` and
the algebra `A` (through T1, `isLayeredChart_towerStepUnits_of_le`). Uniformly over every
normalised step `S` with `IsStepChart L M₀ S r B`, every tower `M₀ ≤ N`, every depth, domain
sequence with `ϱ ≥ ϱ₀` and complete axial order: with `Φ` the retained rows of the composite of
`S`, `D = linearizingMap (Φ - Φ′(0)) H`, every `A′` with `‖A′‖ < a` and `Z = A′ − H D(A′)`, every
unitary background `W`, functional `τ`, plaquette set `P`, link `b` and value `z`: the derivative
at `Z` in the direction `z δ_b` of the degree `≥ 4` half-sum is at most
`‖τ‖ C ‖A′‖³ ℓ(b)^{-3} ‖z‖`. The instance of
`exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart` (a REDUCTION to T1) at T1 for a
variable step: `C = (64/3) (d − 1) ((1 + B₁ a) L)³ e^{4 (1 + B₁ a) a L}` with `a`, `B₁` of P5a. -/
theorem exists_norm_deriv_quarticRemainder_halfSum_le_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r B → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          Z = ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
            (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o)
              A')) →
          ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (τ : A →L[ℂ] ℂ)
            (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
            (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : A),
            ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (τ (((((covPathGens (fun μ ↦ Pi.single μ 1) W
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
                List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).map (Complex.I • ·))) *
                ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary A) : A)) +
              τ ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ : unitary A) : A) *
                ((((covPathGens (fun μ ↦ Pi.single μ 1) W
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  (Z + t • (Pi.single b z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
                  p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0‖ ≤
              ‖τ‖ * C * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨BH, hBH, ϱ₀, H⟩ :=
    exists_norm_deriv_quarticRemainder_halfSum_le_of_isLayeredChart (ι := ι) (L := L) hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱc, Hc⟩ := isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hr hB
  have ha : 0 < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) :=
    lt_min (by linarith) (by positivity)
  have hB₁ : 0 ≤ BH * (2 * (24 * M / ρ ^ 2)) := by positivity
  have hY0 : 0 ≤ (1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) * (L : ℝ) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hB₁ ha.le)) (Nat.cast_nonneg _)
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)), ha,
    (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + BH * (2 * (24 * M / ρ ^ 2)) *
      min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) * L) ^ 3 *
      Real.exp (4 * ((1 + BH * (2 * (24 * M / ρ ^ 2)) *
        min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) *
        min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) * L)),
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hY0 3)) (Real.exp_pos _).le,
    max ϱ₀ ϱc, fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ A' hA' Z hZ W τ P b z ↦ ?_⟩
  subst hΦ
  refine (H ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ ρ M η
    (Hc M₀ S hS ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho') _ _ rfl rfl
    A' hA' Z hZ W τ P b z).trans (le_of_eq ?_)
  ring

end Step

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **CMP 102b P5a and P5b TRANSFERRED to every member of `IsBlockAverage`** ((90), (55);
D.md:107–113, C.md:13; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed). WEAKER THAN THE PRINT IN THE CONSTANTS: they depend on `d`, `L`,
the member (through the constants `(r, B)` of its step) and `n`. For every member there is one
step `S` with the bundle `IsStepChart L M₀ S r B` and the agreement clause with the normalised
member (CMP 98 (63), (89) with `𝓐` in place of the printed average; a READING, not a printed
object; LABEL 6) at whose composite P5a and P5b hold on every tower `M₀ ≤ N`, with
`D = linearizingMap (Φ - Φ′(0)) H`, `Φ` the retained rows of the composite of `S` and `H` the flat
`H` (`exists_norm_sub_towerFlatVariationalH_linearizingMap_le_towerStepUnits`,
`exists_norm_deriv_quarticRemainder_halfSum_le_towerStepUnits` at the step of
`IsBlockAverage.exists_isStepChart`).
`Φ` at complex fields is that of the extension `S`; the member pins it on `SU(n)` fields near the
flat field only. -/
theorem IsBlockAverage.exists_norm_sub_linearizingMap_le_and_norm_deriv_quarticRemainder_le
    [Nonempty ι]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L M₀ S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((𝓐 M (specialUnitaryField Z hZ htr) c : Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      (∃ a > 0, ∃ B₁ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
          IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
          ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
          ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →
              (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ,
            Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (j : Fin (K + 1))
                (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω), ‖A'‖ < a →
          ∀ (x : ι → ZMod (towerSize L N K)) (ν μ : ι),
            ‖ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) A')) ⟨x, ν⟩‖ ≤
              (1 + B₁ * ‖A'‖) * ‖A'‖ *
                (Multiscale.layerScale L K Ω x)⁻¹ ∧
            ‖ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) A')) ⟨x + Pi.single μ 1, ν⟩ -
              ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) A')) ⟨x, ν⟩‖ ≤
              ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
                B₁ * ‖A'‖ ^ 2 *
                  (Multiscale.layerScale L K Ω x ^ 2)⁻¹) ∧
      ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
          IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
          ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
          ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →
              (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ,
            Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (j : Fin (K + 1))
                (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω), ‖A'‖ < a →
          ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ),
            Z = ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o)
                A')) →
            ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (τ : Matrix n n ℂ →L[ℂ] ℂ)
              (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
              (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : Matrix n n ℂ),
              ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
                (τ (((((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
                  List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).map (Complex.I • ·))) *
                  ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
                    unitary (Matrix n n ℂ)) : Matrix n n ℂ)) +
                τ ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
                  unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
                  ((((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                  List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0‖ ≤
                ‖τ‖ * C * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨S, r, B, hS, hag⟩ := h𝓐.exists_isStepChart
  have hr := hS.pos
  have hB : 0 ≤ B := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M₀ ≤ M ∧ 0 < M := ⟨M₀ + 1, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hr (hS.norm_le M hM.1)
  obtain ⟨a, ha, B₁, hB₁, ϱ₁, H₁⟩ :=
    exists_norm_sub_towerFlatVariationalH_linearizingMap_le_towerStepUnits (ι := ι)
      (Matrix n n ℂ) L hL hr hB
  obtain ⟨a₂, ha₂, C, hC, ϱ₂, H₂⟩ :=
    exists_norm_deriv_quarticRemainder_halfSum_le_towerStepUnits (ι := ι) (Matrix n n ℂ) L hL hr hB
  exact ⟨S, r, B, hS, hag, ⟨a, ha, B₁, hB₁, ϱ₁, H₁ M₀ S hS⟩, a₂, ha₂, C, hC, ϱ₂, H₂ M₀ S hS⟩

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10), a member that is not the (0.4) average** (at a
threshold `ω` of `IsLieMeanThreshold`, which exists at every rank `n ≥ 1`:
`isLieMeanThreshold_of_lt`; `M₀ = 3`; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): P5a and P5b TRANSFERRED to the member
`lieMeanExtendedBlockAverageMap ω L`, for one step `S` with the bundle and the agreement clause, on
the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` for EVERY `ϱ ≥ ϱ₀`
(depth `1`, a site outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows on both levels,
a complete axial order; its side `N ≥ 4 d + 7` gives `3 ≤ N`,
`not_two_mul_coarsePlaquetteRadius_add_one_le`). That `S` differs from a step of (0.4) is not
asserted. -/
theorem exists_norm_sub_linearizingMap_le_and_norm_deriv_quarticRemainder_le_lieMean_separated
    [Nonempty ι] {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 3 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 3 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((lieMeanExtendedBlockAverageMap ω L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ a > 0, ∃ B₁ ≥ 0, ∃ a₂ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 3 ≤ N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
          ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →
              (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix n n ℂ,
            Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) (j : Fin (1 + 1))
                (c : retainedBonds L N 1 Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
          (∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
          ∀ (x : ι → ZMod (towerSize L N 1)) (ν μ : ι),
            ‖ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o) A')) ⟨x, ν⟩‖ ≤
              (1 + B₁ * ‖A'‖) * ‖A'‖ *
                (Multiscale.layerScale L 1 Ω x)⁻¹ ∧
            ‖ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o) A')) ⟨x + Pi.single μ 1, ν⟩ -
              ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o) A')) ⟨x, ν⟩‖ ≤
              ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ +
                B₁ * ‖A'‖ ^ 2 *
                  (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) ∧
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a₂ →
          ∀ Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → (Matrix n n ℂ),
            Z = ScaledSup.toFun (A' - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
              (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o)
                A')) →
            ∀ (W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
              (τ : Matrix n n ℂ →L[ℂ] ℂ)
              (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι))
              (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (z : Matrix n n ℂ),
              ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
                (τ (((((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
                  List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).map (Complex.I • ·))) *
                  ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
                    unitary (Matrix n n ℂ)) : Matrix n n ℂ)) +
                τ ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
                  unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
                  ((((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                  List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                    (Z + t • (Pi.single b z :
                      LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ))
                    p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0‖ ≤
                ‖τ‖ * C * ‖A'‖ ^ 3 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖z‖ := by
  obtain ⟨S, r, B, hS, hag, ⟨a, ha, B₁, hB₁, ϱ₁, H₁⟩, a₂, ha₂, C, hC, ϱ₂, H₂⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT
      ).exists_norm_sub_linearizingMap_le_and_norm_deriv_quarticRemainder_le hL
  refine ⟨S, r, B, hS, hag, a, ha, B₁, hB₁, a₂, ha₂, C, hC, max ϱ₁ ϱ₂, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  have hN3 : 3 ≤ N := by
    by_contra h
    exact not_two_mul_coarsePlaquetteRadius_add_one_le ι L (by omega) hNg
  exact ⟨N, hN0, Ω, hΩ, hN3, hx, hz, hy, hr0, hr1, o, ho, ho', fun Φ hΦ ↦
    ⟨H₁ ϱ ((le_max_left _ _).trans hϱ) N 1 1 Ω hΩ hN3 o ho ho' Φ hΦ,
      H₂ ϱ ((le_max_right _ _).trans hϱ) N 1 1 Ω hΩ hN3 o ho ho' Φ hΦ⟩⟩

end Member

end LatticeGauge
