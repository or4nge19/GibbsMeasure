/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassGradientChart

/-!
# CMP 102b (73) closed at a member, and its existential form for every chart

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. WEAKER
THAN THE PRINT IN THE CONSTANTS: S4 is COMPILED AT A FIXED GROUP (a READING); PART against "depend
on d and L only" (D.md:163): the constants below depend on `d`, `L`, the rate, the constants of
(161) and, through the chart constants, on the chart (at a step: on the bundle constants and the
algebra). T. Bałaban, CMP 102 (1985) 277, (73) (C.md:201; Proposition 3, C.md:205): the derivative
of the linearising map `D` in the direction of one fine link. "Every chart" is every `Φ` with the
fields (1)–(2) of the bundle `IsLayeredChart` reviewed by RV89, together with T2
(`IsLayeredLinkAveraging`, premise `IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by review RV122 as
a premise only together with T1) and the locality of the rows on the cone of their link.

* `exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart`: the existential form
  of (73) for every chart, the constants explicit in `(ρT, C, ρc, M, η)`, `ϱ₀` chosen before the
  algebra and the chart (a REDUCTION to (161) and, per chart, to T2, T1 and the locality);
* `exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits`: (73) at every normalised step
  with the one-step bundle, with the kernel bound (161) discharged
  (`Multiscale.exists_norm_flatVariationalH_le`): the form of
  `exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le` for every step, a THEOREM on
  `IsStepChart`, proved as the instance of the existential form above;
* `exists_norm_fderiv_linearizingMap_single_le_lieMean_separated`: the witness at the Lie mean `𝓜`
  of CMP 109 (0.10) (`M₀ = 3`, one step with the bundle and the agreement clause, LABEL 6), with
  (161) discharged, on a domain sequence with a non-vacuous separation and two populated levels.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

universe uA

namespace LatticeGauge

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **CMP 102b (73) for every chart, the existential form with the constants explicit** (Proposition
3, C.md:205; (73), C.md:201; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed; uniformity in `N`, `K`, `Ω` is not asserted here: the chart
constants are bound after the tower). WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED
GROUP (a READING); PART against "depend on d and L only": the constants are explicit in the chart
constants `(ρT, C, ρc, M, η)`, `d`, `L`, `δ` and the constants `(B₀, δ₀, ϱH)` of (161); the algebra
enters only through the chart constants. A REDUCTION to the kernel bound (161) of the flat `H` at
`(B₀, δ₀, ϱH)` (premise `hH`) and, for each chart, to T2 (`IsLayeredLinkAveraging Φ ρT C`; premise
`IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by review RV122 as a premise only together with T1),
to T1 (`IsLayeredChart Φ H ρc M η`, the fields (1)–(2) of the bundle reviewed by RV89) and to the
locality of the rows on the cone of their link (assumed at every field; read at `0` and at one field
of the ball). For every rate `δ ∈ (0, δ₀)` there is `ϱ₀`, depending on `d`, `L ≥ 2`, `δ`, `δ₀` and
`ϱH` only (chosen BEFORE the algebra and the chart), such that for every finite-dimensional
C⋆-algebra, every tower (no volume bound), every depth, every domain sequence with `ϱ ≥ ϱ₀`, every
complete axial order and every chart `Φ` with these three properties, with
`D = linearizingMap (Φ - Φ′(0)) H` (`H` the flat `H`), `g = (δ₀ - δ) / 2`, `K = 24 M / ρc²`,
`E = e^{δ (2 (d + 1) L + d)}`, `S = L (2 d (L (1 + 2 / (g / 2)) S_L(g / 8)))`
(`S_L = Multiscale.layerSumConst d L`), `X = d L C E B₀ L S` and `a = min (min (min (ρc / 8) (1 / (4
K η + 1))) (1 / (2 K η + 1))) (min (min ρT ρc / 2) (1 / (8 X + 1)))`, every `A′` of the layered ball
of radius `a` has `‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C E ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`: the
print's `O(1) C₃ ε₃ (L^j η)^{-d+1} e^{-(1/2) δ₀ d(c₋, y)}` at every rate below `δ₀` (the print's
`½ δ₀` among them; the endpoint `δ₀` is not reached on this route). The arithmetic of
`exists_norm_fderiv_towerFlatLinearizingMap_single_le_of_kernel` with the chart constants left free,
then `norm_fderiv_linearizingMap_single_le_of_rate`. Instance with every premise discharged:
`exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits` (every step with the bundle). -/
theorem exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart [Nonempty ι]
    (hL : 2 ≤ L) {B₀ δ₀ ϱH : ℝ} (hB₀ : 0 ≤ B₀)
    (hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) (hδδ₀ : δ < δ₀) :
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (A : Type uA) [CStarAlgebra A] [FiniteDimensional ℂ A] (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling A L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (ρT C ρc M η : ℝ),
        IsLayeredLinkAveraging Φ ρT C → 0 ≤ C →
        IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η →
        (∀ (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ¬ ((towerIndex L N K j l.site = c.1.site ∨
              towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
            (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
              towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
          fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0) →
      ∀ g Kc E S X a : ℝ, g = (δ₀ - δ) / 2 → Kc = 24 * M / ρc ^ 2 →
        E = Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) →
        S = L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))) →
        X = Fintype.card ι * L * C * E * (B₀ * L * S) →
        a = min (min (min (ρc / 8) (1 / (4 * Kc * η + 1))) (1 / (2 * Kc * η + 1)))
          (min (min ρT ρc / 2) (1 / (8 * X + 1))) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
          ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
              (towerFlatVariationalH A L K N Ω o)) A'
              (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
            4 * L * C * E * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨max (max ϱH (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L))
      (max (max (2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L) 2)
        (max (1 + 2 * Real.log L / ((δ₀ - δ) / 2))
          (1 + 32 * Fintype.card ι * Real.log L / ((δ₀ - δ) / 2)))),
    fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρT C ρc M η hT hC hch hloc g Kc E S X a hg hKc hE
      hS hX ha A' hA' l u j c ↦ ?_⟩
  rw [← hg] at hϱ
  have hg0 : 0 < g := by rw [hg]; linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hch.norm_le 0 (mem_ball_self hch.pos))
  have hη : 0 ≤ η := (norm_nonneg _).trans hch.norm_H_le
  have hρc : 0 < ρc := hch.pos
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
      (a := g / 2 / 4) (by linarith)
    have h2 : 0 ≤ 1 + 2 / (g / 2) := by
      have : 0 < g / 2 := by linarith
      positivity
    positivity
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have ha1 : a ≤ min (ρc / 8) (1 / (4 * Kc * η + 1)) := by
    rw [ha]; exact (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : 2 * Kc * η * a ≤ 1 := by
    have h : a ≤ 1 / (2 * Kc * η + 1) := by
      rw [ha]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hp : 0 ≤ 2 * Kc * η := by positivity
    have h' := mul_le_mul_of_nonneg_left h hp
    have h'' : 2 * Kc * η * (1 / (2 * Kc * η + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  have ha34 : 2 * a ≤ min ρT ρc := by
    have h : a ≤ min ρT ρc / 2 := by
      rw [ha]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have ha5 : 2 * Fintype.card ι * L * C * (2 * a) * E * (B₀ * L * S) ≤ 1 / 2 := by
    have h : a ≤ 1 / (8 * X + 1) := by
      rw [ha]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h' : 4 * X * a ≤ 4 * X * (1 / (8 * X + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
    have h'' : 4 * X * (1 / (8 * X + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e : 2 * Fintype.card ι * L * C * (2 * a) * E * (B₀ * L * S) = 4 * X * a := by
      rw [hX]; ring
    linarith
  have hϱH : ϱH ≤ ϱ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hϱ
  have hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hϱ
  have hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hϱ
  have hϱa : 1 + 2 * Real.log L / g ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱb : 1 + 32 * Fintype.card ι * Real.log L / g ≤ ϱ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hθg : Real.log L / (ϱ - 1) ≤ g / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h := (le_sub_iff_add_le'.2 hϱa)
    rw [div_le_iff₀ hg0] at h
    nlinarith
  have hθ : Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) := by
    have e : δ₀ - (δ + g) = g := by rw [hg]; ring
    rw [e]
    linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) := by
    have h := (le_sub_iff_add_le'.2 hϱb)
    rw [div_le_iff₀ hg0] at h
    nlinarith
  rw [hKc] at ha1 ha2
  rw [hE] at ha5
  rw [hS] at ha5
  rw [hE]
  exact norm_fderiv_linearizingMap_single_le_of_rate hL hΩ o hT hC hch hloc hB₀ hδ.le hg0
    (hH ϱ hϱH N K Mc Ω hΩ o ho ho') hϱ1 hϱ' hϱR hθ hθg hcond ha1 (by linarith)
    (ha34.trans (min_le_left _ _)) (ha34.trans (min_le_right _ _)) ha5 hA' l u j c

end Uniform

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **CMP 102b (73) at every rate below the rate of (161), at every step with the bundle**
(Proposition 3, C.md:205; (73), C.md:201; at the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed). WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED
GROUP (a READING); PART against "depend on d and L only": `a`, `K₄`, `ϱ₀` depend on `d`, `L ≥ 2`,
`δ`, the constants of (161), the bundle constants `(rS, BS)` and the algebra `A` (through T1 and T2
for a variable step). There are `B₀ ≥ 0`, `δ₀ > 0` and `ϱH`, the constants of the kernel bound (161)
of the flat `H` (`Multiscale.exists_norm_flatVariationalH_le`, FlatMinimizer.lean:1680), exported
together with (161), such that for every `δ ∈ (0, δ₀)` there are `a > 0`, `K₄ ≥ 0` and `ϱ₀` with:
for every normalised step `S` with `IsStepChart L M₀ S rS BS` (every `M₀`), every tower `M₀ ≤ N` (no
guard `2 (R + 1) ≤ L N`), every depth, domain sequence with `ϱ ≥ ϱ₀` and complete axial order, with
`Φ` the retained rows of the composite of `S` and `D = linearizingMap (Φ - Φ′(0)) H`, every `A′` of
the layered ball of radius `a` has `‖D′(A′) (δ_l u) (j, c)‖ ≤ K₄ ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)}
‖u‖`, `K₄ = 4 L C e^{δ (2 (d + 1) L + d)}`. No hypothesis beyond the bundle: the statement of
`exists_rate_norm_fderiv_towerFlatLinearizingMap_single_le` (TowerLinearizingMapRate) for every step
in place of the (0.4) chart, proved as the instance of
`exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart` at T1
(`isLayeredChart_towerStepUnits_of_le`), T2 (`isLayeredLinkAveraging_towerStepUnits`; premise
`IsLayeredLinkAveraging`: CERTIFIED WITH LABEL by review RV122 as a premise only together with T1;
at a step the rows are differentiable on its ball:
`isLayeredLinkAveraging_towerStepUnits_and_differentiableAt`) and the locality
(`IsStepChart.fderiv_chart_towerStepUnits_single_apply_eq_zero`). A member of `IsBlockAverage`
enters through the step of `IsBlockAverage.exists_isStepChart` (LABEL 6, a READING). -/
theorem exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {rS BS : ℝ} (hrS : 0 < rS) (hBS : 0 ≤ BS) :
    ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
          (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
          ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
            B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω x)
                (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                  else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                    (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
          (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
              LatticeLink (ι → ZMod M) ι → Aˣ),
          IsStepChart L M₀ S rS BS → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
            ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
            ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
                (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
              Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
                  (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                    (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
            ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
            ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j),
              ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                  (towerFlatVariationalH A L K N Ω o)) A'
                  (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
                K₄ * ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
                  Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
                Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                  (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                    towerCorner L N K j c.1.site
                  else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                    (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
                  (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, HH⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  have hH : ∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
          B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ :=
    fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' x ν c ↦
      ((HH ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho'
        hΩ.separated_of_one_le).2.2 x ν c).1
  refine ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨ϱ₀, H⟩ := exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart
    (ι := ι) (L := L) hL hB₀ hH hδ hδδ₀
  obtain ⟨ρT, hρT, C, hC, ϱT, HT⟩ :=
    isLayeredLinkAveraging_towerStepUnits (ι := ι) (A := A) hL hrS hBS
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ :=
    isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hrS hBS
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (δ₀ - δ) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
      Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
      (a := g / 2 / 4) (by linarith)
    have h2 : 0 ≤ 1 + 2 / (g / 2) := by
      have : 0 < g / 2 := by linarith
      positivity
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 24 * M / ρc ^ 2 := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Fintype.card ι * L * C * E * (B₀ * L * S) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (min (min (ρc / 8) (1 / (4 * Kc * η + 1)))
      (1 / (2 * Kc * η + 1))) (min (min ρT ρc / 2) (1 / (8 * X + 1))) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    refine lt_min (lt_min (lt_min (by linarith) (by positivity)) (by positivity))
      (lt_min (by have := lt_min hρT hρc; linarith) (by positivity))
  refine ⟨a, ha0, 4 * L * C * E, by positivity, max ϱ₀ (max ϱT ϱc),
    fun M₀ St hSt ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ A' hA' l u j c ↦ ?_⟩
  subst hΦ
  exact H ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' _ ρT C ρc M η
    (HT M₀ St hSt ϱ (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) N K Mc Ω hΩ hN) hC
    (Hc M₀ St hSt ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) N K Mc Ω hΩ hN
      o ho ho')
    (fun z j c l u hl ↦ hSt.fderiv_chart_towerStepUnits_single_apply_eq_zero hN Ω z j c l u hl)
    g Kc E S X a hg hKc hE hS hX ha A' hA' l u j c

end Step

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

local notation "𝕋 " m => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))

/-- **Witness of (73) with (161) discharged at the Lie mean `𝓜` of CMP 109 (0.10), a member that
is not the (0.4) average** (at a threshold `ω` of `IsLieMeanThreshold`, which exists at every rank
`n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`; at the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed): the (73) of
`exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits` TRANSFERRED to the member
`lieMeanExtendedBlockAverageMap ω L`, for one step `S` with the bundle and the agreement clause
(CMP 98 (63), (89) with `𝓜` in place of the printed average; a READING, not a printed object;
LABEL 6), with the constants `(B₀, δ₀, ϱH)` of (161) and (161) itself exported, at every rate
`δ ∈ (0, δ₀)`, on the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` for
EVERY `ϱ ≥ ϱ₀` (depth `1`, a site outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained
rows on both levels, a complete axial order; its side `N ≥ 4 d + 7` gives `3 ≤ N`). WHAT IT DOES
NOT SHOW: that `S` differs from a step of (0.4) (not asserted; ruling 38 item 4 of the review
RV117); that `D′(A′)` is nonzero or that the bound is attained. The constants are those of the
step form: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only". -/
theorem exists_norm_fderiv_linearizingMap_single_le_lieMean_separated [Nonempty ι] {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (rS BS : ℝ),
      IsStepChart L 3 S rS BS ∧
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
      ∃ B₀ δ₀ ϱH : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧
      (∀ ϱ : ℝ, ϱH ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
          (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
          ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
            B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(δ₀ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω x)
                (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                  else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                    (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ a > 0, ∃ K₄ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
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
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : Matrix n n ℂ) (j : Fin (1 + 1))
            (c : retainedBonds L N 1 Ω j),
            ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
                (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o)) A'
                (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
              K₄ * ‖A'‖ * (Multiscale.layerScale L 1 Ω l.site /
                Multiscale.layerScale L 1 Ω l.site ^ Fintype.card ι) *
              Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N 1)) (L : ℝ) 1 Ω
                (if Multiscale.layer 1 Ω (towerCorner L N 1 j c.1.site) = 1 - j then
                  towerCorner L N 1 j c.1.site
                else towerCorner L N 1 j c.1.site + (L ^ (1 - (j : ℕ))) •
                  (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N 1)))
                (Multiscale.layerCorner L 1 Ω l.site))) * ‖u‖ := by
  obtain ⟨S, rS, BS, hS, hag⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isStepChart
  have hrS := hS.pos
  have hBS : 0 ≤ BS := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 ≤ M ∧ 0 < M := ⟨4, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hrS (hS.norm_le M hM.1)
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, H⟩ :=
    exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits (ι := ι)
      (A := Matrix n n ℂ) hL hrS hBS
  refine ⟨S, rS, BS, hS, hag, B₀, δ₀, ϱH, hB₀, hδ₀, hH, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨a, ha, K₄, hK₄, ϱ₁, H₁⟩ := H δ hδ hδδ₀
  refine ⟨a, ha, K₄, hK₄, ϱ₁, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  have hN3 : 3 ≤ N := by
    by_contra h
    exact not_two_mul_coarsePlaquetteRadius_add_one_le ι L (by omega) hNg
  exact ⟨N, hN0, Ω, hΩ, hN3, hx, hz, hy, hr0, hr1, o, ho, ho',
    H₁ 3 S hS ϱ hϱ N 1 1 Ω hΩ hN3 o ho ho'⟩

end Member

end LatticeGauge
