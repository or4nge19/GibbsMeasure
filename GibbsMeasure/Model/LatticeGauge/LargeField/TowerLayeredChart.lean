/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChart

/-!
# The (0.4) chart of the retained rows is a layered chart

The carrier's chart of CMP 102b (157) at `U₀ = 1` — the retained rows
`Φ₀ = structureNewCoordC contourFamily 1 (retainedBonds …)` of the new averages built on the root
average CMP 109 (0.4) (`contourFamily`, the axis-ordered contours, one per ordering of the
non-zero coordinates, CMP 109 p. 252; centred blocks; DATA-ID of lane BAL-RG) and the flat
variational `H = towerFlatVariationalH` — satisfies every field of `IsLayeredChart` and of
`IsLayeredChart.IsReal`, with `ρ`, `M`, `η` and the separation `ϱ₀` depending on `d`, `L` and `A`
only.
Its linearising map `towerFlatLinearizingMap` is the linearising map of the chart, by `rfl`, so the
theorems of `LayeredChart` hold for it; the present (0.4) theorems are instances.

## Main statements

* `isLayeredChart_structureNewCoordC`: the instance (fields (1): `exists_structureNewCoordC_domain`
  through `exists_structureNewCoordC_star`; (2): `exists_rightInverse_towerFlatVariationalH`;
  `IsReal`: `exists_structureNewCoordC_star`, `towerFlatVariationalH_star`).
* `towerFlatLinearizingMap_eq_linearizingMap`: `rfl`.
* `towerFlatLinearizingMap_spec_via_isLayeredChart`: the statement of `towerFlatLinearizingMap_spec`
  re-derived from the instance (`IsLayeredChart.linearizingMap_spec`,
  `IsLayeredChart.exists_unique_sub_linearizingMap_eq`) with the explicit constants
  `a₃ = β / 2`, `K₂ = 2 K`, `R₀ = 4 K b²` of the chart.
* `exists_isHermitian_towerFlatLinearizingMap_action_via_isLayeredChart`: the statement of
  `exists_isHermitian_towerFlatLinearizingMap_action` re-derived from the instance
  (`IsLayeredChart.isHermitian_of_hasFDerivAt_action`).
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The (0.4) chart of the retained rows is a real layered chart** (CMP 102b (44)–(46) at
`U₀ = 1`, F.md:87–93, F.md:101): there are `ρ > 0`, `M ≥ 0`, `η ≥ 0` and `ϱ₀`, depending on `d`,
`L ≥ 2` and `A` only, such that for every volume with `2 (R + 1) ≤ L N`, depth, domain sequence
separated by `ϱ ≥ ϱ₀` and complete axial order `o` without repetitions, the retained rows
`Φ₀ = structureNewCoordC contourFamily 1 (retainedBonds …)` (as a function on the layered space)
and `H = towerFlatVariationalH` satisfy `IsLayeredChart Φ₀ H ρ M η` and
`IsLayeredChart.IsReal Φ₀ H ρ`. At the flat background, the §F use (CMP 102b Proposition 8, the
regularity clauses (8)–(10)); at a regular background (§§B–E, §G) the chart is owed. -/
theorem isLayeredChart_structureNewCoordC [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        IsLayeredChart (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          (towerFlatVariationalH A L K N Ω o) ρ M η ∧
        IsLayeredChart.IsReal (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          (towerFlatVariationalH A L K N Ω o) ρ := by
  obtain ⟨r, hr, M, hM, Hst⟩ := exists_structureNewCoordC_star (ι := ι) A L hL
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  refine ⟨r, hr, M, hM, η', hη', max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦ ?_⟩
  obtain ⟨hri, -, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  obtain ⟨han, hzero, hbd, hΦs⟩ := Hst contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ
    hN ((le_max_right _ _).trans hϱ)
  exact
    ⟨{ pos := hr
       analyticOnNhd := han
       norm_le := hbd
       map_zero := by simpa only [ScaledSup.toFun_zero] using hzero
       fderiv_apply_H := hri
       norm_H_le := hHn },
     { star_apply := fun z hz ↦ hΦs z hz
       toFun_H_star := fun w ↦ towerFlatVariationalH_star hΩ o w }⟩

/-- **The linearising map of the (0.4) chart** (CMP 102b (49)–(50) at `U₀ = 1`): the carrier's
`towerFlatLinearizingMap` is `linearizingMap (Φ₀ - Φ₀′(0)) H` of the chart
`Φ₀ = structureNewCoordC contourFamily 1 (retainedBonds …)`, `H = towerFlatVariationalH`, by
definition. -/
theorem towerFlatLinearizingMap_eq_linearizingMap [FiniteDimensional ℂ A] {K : ℕ} (N : ℕ)
    [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι) :
    towerFlatLinearizingMap A L K N Ω o =
      linearizingMap (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (ScaledSup.toFun Z) -
            fderiv ℂ (fun Z' : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (retainedBonds L N K Ω) (ScaledSup.toFun Z')) 0 Z)
        (towerFlatVariationalH A L K N Ω o) :=
  rfl

variable (A L) in
/-- **`towerFlatLinearizingMap_spec` as an instance of the layered chart** (CMP 102b (157) at
`U₀ = 1`, Proposition 3, (48), (49), (55), the coverage of F.md:87): the statement of
`towerFlatLinearizingMap_spec`, re-derived from `isLayeredChart_structureNewCoordC`,
`IsLayeredChart.linearizingMap_spec` and `IsLayeredChart.exists_unique_sub_linearizingMap_eq`
with the constants of the chart: `a₃ = β / 2`, `K₂ = 2 K`, `R₀ = 4 K b²`, `K = 24 M / ρ²`,
`b = min (ρ / 8) (1 / (4 K η + 1))`, `β = min b (1 / (8 K η + 1))`; the Landau clause from
`R ∂* H = 0` (`exists_rightInverse_towerFlatVariationalH`). Not a one-line application: the
existential constants of the print's form are produced from `ρ`, `M`, `η`. -/
theorem towerFlatLinearizingMap_spec_via_isLayeredChart [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ a₃ > 0, ∃ K₂ ≥ 0, ∃ R₀ ≥ 0, ∃ ϱ₀ : ℝ, K₂ * a₃ ^ 2 ≤ R₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        AnalyticOnNhd ℂ (towerFlatLinearizingMap A L K N Ω o) (ball 0 a₃) ∧
        (∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a₃,
          structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A'))) =
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 A' ∧
          ‖towerFlatLinearizingMap A L K N Ω o A'‖ ≤ K₂ * ‖A'‖ ^ 2 ∧
          ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A, ‖X‖ ≤ R₀ →
            structureNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (retainedBonds L N K Ω)
                (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o X)) =
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 A' →
              X = towerFlatLinearizingMap A L K N Ω o A') ∧
        (∀ A', towerFlatLandau A L K N Ω o (A' - towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) = towerFlatLandau A L K N Ω o A') ∧
        ∀ c : ℝ, 36 * c ≤ a₃ → ∀ A₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖A₀‖ < 9 * c →
          ∃ A', ‖A'‖ < 36 * c ∧ A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A') = A₀ ∧
            ∀ A'' : ScaledSup (layerCurlScaling A L K N Ω), ‖A''‖ ≤ 36 * c →
              A'' - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A'') = A₀ → A'' = A' := by
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, Hch⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  obtain ⟨η', ϱ₁, -, Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  have hk : 0 ≤ 24 * M / ρ ^ 2 := by positivity
  have hq : 0 ≤ 4 * (24 * M / ρ ^ 2) * η := by positivity
  have hp : 0 ≤ 4 * η * (2 * (24 * M / ρ ^ 2)) := by positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min b (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact lt_min (by positivity) (by positivity)
  have hβ0 : 0 < β := by rw [hβ]; exact lt_min hb0 (by positivity)
  have hβb : β ≤ b := by rw [hβ]; exact min_le_left _ _
  refine ⟨β / 2, by positivity, 2 * (24 * M / ρ ^ 2), by positivity,
    4 * (24 * M / ρ ^ 2) * b ^ 2, by positivity, max ϱ₀ ϱ₁, ?_,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦ ?_⟩
  · have h1 : (β / 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hk, mul_nonneg hk (sq_nonneg b)]
  have hΦ := (Hch ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1
  obtain ⟨-, hRH, -⟩ := Hri ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  obtain ⟨hDan, hD⟩ := hΦ.linearizingMap_spec
  rw [← hb] at hDan hD
  have hsub : ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) (β / 2) ⊆ ball 0 b :=
    ball_subset_ball (by linarith)
  refine ⟨hDan.mono hsub, fun A' hA' ↦ ⟨(hD A' (hsub hA')).1, (hD A' (hsub hA')).2.1,
      fun X hX hXe ↦ (hD A' (hsub hA')).2.2 X hX hXe⟩,
    fun A' ↦ by rw [map_sub, hRH, sub_zero], fun c hc A₀ hA₀ ↦ ?_⟩
  have hc' : 36 * c ≤ min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
      (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)) / 2 := by
    rw [← hb, ← hβ]
    exact hc
  exact hΦ.exists_unique_sub_linearizingMap_eq hc' hA₀

section Hermitian

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

open Classical in
/-- **`exists_isHermitian_towerFlatLinearizingMap_action` as an instance of the layered chart**
((ii) of the interface of CMP 102b (98) at `U₀ = 1`): its statement, re-derived from
`isLayeredChart_structureNewCoordC` and `IsLayeredChart.isHermitian_of_hasFDerivAt_action` with
the radius `b = min (ρ / 8) (1 / (4 K η + 1))` of the chart. -/
theorem exists_isHermitian_towerFlatLinearizingMap_action_via_isLayeredChart [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
      star (ScaledSup.toFun A') = ScaledSup.toFun A' →
      ∀ (ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ)
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
      HasFDerivAt
        (fun B ↦ weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
              (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
          ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
              then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
            (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' →
      (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) → ∀ b, (f b).IsHermitian := by
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, Hch⟩ := isLayeredChart_structureNewCoordC (ι := ι)
    (Matrix n n ℂ) L hL
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)), lt_min (by positivity)
    (by positivity), ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' hs ℓ f hℓ hf ↦ ?_⟩
  obtain ⟨hΦ, hR⟩ := Hch ϱ hϱ N K Mc Ω hΩ hN o ho ho'
  exact hΦ.isHermitian_of_hasFDerivAt_action hR hA' hs hℓ hf

end Hermitian

end LatticeGauge
