/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLayeredChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLayeredChartOfLe
public import GibbsMeasure.Model.LatticeGauge.DomainCubePartition

/-!
# T1 TRANSFERRED to every member on every torus; a witness at a torus the volume bound excluded

T. Bałaban, CMP 98 (1985) 17, §D, Proposition 4 ((127), (130)–(135)), in the form CMP 102 (1985)
277, (44)–(46), for the member's normalised tower: at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed (T1′).

The volume bound `2 (R + 1) ≤ L N` (`R = coarsePlaquetteRadius = 2 d L + 3 L`) of
`IsBlockAverage.exists_isLayeredChart_towerStepUnits` excludes every coarsest torus of side
`N ≤ 4 d + 6` (`not_two_mul_coarsePlaquetteRadius_add_one_le`), among them `N = 2`. It was the
bound of the (0.4) STEP used to identify the linear part, not a property of the member's step:
with `isLayeredChart_towerStepUnits_of_le` the layered chart holds on every torus `N ≥ M₀`.

* `not_two_mul_coarsePlaquetteRadius_add_one_le`: the tori the bound excluded.
* `IsBlockAverage.exists_isStepChart_isLayeredChart_of_le`: for every member, one step with the
  bundle and the agreement clause with the normalised member whose composite is a layered chart on
  every torus `N ≥ M₀`. The member's normalised step and tower are a READING, not a printed object
  (LABEL 6); no new definition is made.
* `exists_isLayeredChart_torusSpecialUnitaryBlockAverageMap_two`: the witness at `N = 2` for the
  member (0.4) (`M₀ = 1`), on every domain sequence (one exists at every depth and separation).
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The tori that the volume bound of the (0.4) step excluded**: for `N ≤ 4 d + 6`,
`2 (R + 1) ≤ L N` fails (`R = 2 d L + 3 L`, `coarsePlaquetteRadius`), at every `L`. -/
theorem not_two_mul_coarsePlaquetteRadius_add_one_le (ι : Type*) [Fintype ι] (L : ℕ) {N : ℕ}
    (hN : N ≤ 4 * Fintype.card ι + 6) : ¬ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N := by
  intro h
  have h1 : L * N ≤ L * (4 * Fintype.card ι + 6) := Nat.mul_le_mul_left L hN
  have h2 : 2 * (coarsePlaquetteRadius ι L + 1) = L * (4 * Fintype.card ι + 6) + 2 := by
    unfold coarsePlaquetteRadius
    ring
  omega

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **T1 at the flat background TRANSFERRED to every member of `IsBlockAverage`, on every torus**
(CMP 98 Proposition 4 in the form CMP 102b (44)–(46); at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed (T1′)): for every member there is one step `S`
with the bundle `IsStepChart L M₀ S r B` and the agreement clause with the normalised member
(CMP 98 (63), (89) with `𝓐` in place of the printed average; a READING, not a printed object)
whose retained rows and the flat variational `H` form a layered chart with constants `ρ`,
`M = 2 L ρ`, `η` uniform in the volume, the depth and the domains, on every tower `M₀ ≤ N` — the
volume bound `2 (R + 1) ≤ L N` of `IsBlockAverage.exists_isLayeredChart_towerStepUnits` removed
(`IsStepChart.isLayeredChart_of_le`). Analyticity and the depth-uniformity of Proposition 4, the
linear part (134) through the right inverse (45); not the sup-norm remainder (135), not
reality. -/
theorem IsBlockAverage.exists_isStepChart_isLayeredChart_of_le [Nonempty ι]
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
      ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
          IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
          ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
            IsLayeredChart (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)))
              (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρ M η := by
  obtain ⟨S, r, B, hS, hag, -⟩ := h𝓐.exists_isLayeredLinkAveraging_towerStepUnits hL
  exact ⟨S, r, B, hS, hag, hS.isLayeredChart_of_le hL⟩

/-- **Witness at a torus the volume bound excluded: `N = 2`** (the member (0.4) of CMP 109,
`M₀ = 1`; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form
is owed (T1′)): `2 (R + 1) ≤ L · 2` fails, and the normalised step `S` of the double-contour
average `torusSpecialUnitaryBlockAverageMap` (a step chart at every torus, tied to the member by
the agreement clause) has a layered composite on the coarsest torus of side `2`, at every depth,
on every domain sequence of separation `ϱ ≥ ϱ₀` and every complete order; the sequence
`Ω₀ = (ℤ/2L^K)^ι`, `Ω_j = ∅` (`j ≥ 1`) is a domain sequence at every depth, cube side and
separation (`isDomainSequence_univ_empty`). -/
theorem exists_isLayeredChart_torusSpecialUnitaryBlockAverageMap_two [Nonempty ι] (hL : 2 ≤ L) :
    ¬ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * 2 ∧
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 1 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ → ∀ (K Mc : ℕ),
        IsDomainSequence L 2 K Mc ϱ
          (fun j ↦ (if j = 0 then univ else ∅ : Finset (ι → ZMod (towerSize L 2 K)))) ∧
        ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L 2 K)), IsDomainSequence L 2 K Mc ϱ Ω →
          ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
            IsLayeredChart (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K 2 Ω))
                (j : Fin (K + 1)) (c : retainedBonds L 2 K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)))
              (towerFlatVariationalH (Matrix n n ℂ) L K 2 Ω o) ρ M η := by
  refine ⟨not_two_mul_coarsePlaquetteRadius_add_one_le ι L (by omega), ?_⟩
  obtain ⟨S, r, B, hS, hag, -⟩ :=
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
      (L := L)).exists_isLayeredLinkAveraging_towerStepUnits hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, H⟩ := hS.isLayeredChart_of_le hL
  exact ⟨S, r, B, hS, hag, ρ, hρ, M, hM, η, hη, ϱ₀, fun ϱ hϱ K Mc ↦
    ⟨isDomainSequence_univ_empty, fun Ω hΩ o ho ho' ↦ H ϱ hϱ 2 K Mc Ω hΩ (by omega) o ho ho'⟩⟩

end Member

end LatticeGauge
