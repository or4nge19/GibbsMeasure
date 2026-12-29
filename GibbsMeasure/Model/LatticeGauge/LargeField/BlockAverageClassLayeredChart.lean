/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLayeredLinkAveraging
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLayeredChart

/-!
# T1 TRANSFERRED to every member of `IsBlockAverage`

T. Bałaban, CMP 98 (1985) 17, §D, Proposition 4 ((127), (130)–(135)), in the form CMP 102 (1985)
277, (44)–(46), for the member's normalised tower: at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed (T1′).

* `IsBlockAverage.exists_isLayeredChart_towerStepUnits` — for every member `𝓐` there is ONE step
  `S` carrying at once: the one-step bundle `IsStepChart`; the agreement clause with the
  normalised member; the tower identification O3 (radius `ρ₁`); T1 (`IsStepChart.isLayeredChart`):
  the retained rows `Φ z j c = -i log towerStepUnits S (exp (i z)) j c` and the flat variational
  `H` satisfy `IsLayeredChart Φ H ρ₂ M η` on every domain sequence of separation `ϱ ≥ ϱ₂` and every
  tower `M₀ ≤ N` with `2 (R + 1) ≤ L N`; and r31's T2 with the per-row cut clause, which says that
  at a field of the layered ball with Hermitian traceless values the row `(j, c)` of `Φ` is the
  level-`j` value at `c` of the member's normalised tower run from the cut field `exp (i Zc)` (O3).
  The member's normalised step and tower are a READING, not a printed object (LABEL 6); no new
  definition is made.
* Witnesses: at the double-contour average (0.4) (`M₀ = 1`) and at the Lie mean (`M₀ = 3`).
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **T1 at the flat background TRANSFERRED to every member of `IsBlockAverage`**: CMP 98
Proposition 4 in the form CMP 102b (44)–(46), at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background form is owed (T1′). For every member there is one step `S` with
the bundle `IsStepChart L M₀ S r B`, the agreement clause with the normalised member (CMP 98 (63),
(89) with `𝓐` in place of the printed average; a READING, not a printed object), the tower
identification O3 with a radius `ρ₁` fixed before the torus, the depth and the level, T1
(`IsStepChart.isLayeredChart`: the retained rows of the composite and the flat variational `H`
form a layered chart with constants `ρ₂`, `M = 2 L ρ₂`, `η` uniform in the volume, the depth and
the domains; analyticity and the depth-uniformity of Proposition 4, the linear part (134) through
the right inverse (45); not the sup-norm remainder (135), not reality), and r31's T2 with the
per-row cut clause: at every `z` of the layered ball with Hermitian traceless values and every
retained row `(j, c)` the row is `towerStepChart S Zc j c`, the level-`j` value at `c` of the
member's normalised tower run from `exp (i Zc)` (by O3). -/
theorem IsBlockAverage.exists_isLayeredChart_towerStepUnits [Nonempty ι]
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
      ∃ ρ₁ > 0, (∀ (N K : ℕ) [NeZero N], M₀ ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ₁ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((𝓐 (towerSize L N m) (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))))) ∧
        (∃ ρ₂ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₂ : ℝ, ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
            2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
            ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
              IsLayeredChart (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                  (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
                -(I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)))
                (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρ₂ M η) ∧
        ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
            IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) ρ C ∧
            ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
              fieldStar (ScaledSup.toFun z) = ScaledSup.toFun z →
              ScaledSup.toFun z ∈
                tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
              ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
                ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
                  (∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
                      towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                    (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                      towerIndex L N K j (l.site + Pi.single l.dir 1) =
                        c.1.site + Pi.single c.1.dir 1)
                    then ScaledSup.toFun z l else 0) ∧
                  fieldStar Zc = Zc ∧
                  Zc ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) ∧
                  (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ ρ₁ ∧
                  -(I • localLog ℂ (Matrix n n ℂ)
                      (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)) =
                    towerStepChart S Zc j c := by
  obtain ⟨S, r, B, hS, hag, ρ₁, hρ₁, hO3, hT2⟩ := h𝓐.exists_isLayeredLinkAveraging_towerStepUnits hL
  obtain ⟨ρ₂, hρ₂, M, hM, η, hη, ϱ₂, H⟩ := hS.isLayeredChart hL
  exact ⟨S, r, B, hS, hag, ρ₁, hρ₁, hO3, ⟨ρ₂, hρ₂, M, hM, η, hη, ϱ₂, H⟩, hT2⟩

/-- **Witness at the double-contour average (0.4) of CMP 109** (`M₀ = 1`; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T1′)): T1 TRANSFERRED to
the member `torusSpecialUnitaryBlockAverageMap`. -/
theorem exists_isLayeredChart_torusSpecialUnitaryBlockAverageMap [Nonempty ι] (hL : 2 ≤ L) :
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
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ₁ > 0, (∀ (N K : ℕ) [NeZero N], 1 ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ₁ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
                       (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))))) ∧
        (∃ ρ₂ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₂ : ℝ, ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → 1 ≤ N →
            2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
            ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
              IsLayeredChart (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                  (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
                -(I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)))
                (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρ₂ M η) ∧
        ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → 1 ≤ N →
            IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) ρ C ∧
            ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
              fieldStar (ScaledSup.toFun z) = ScaledSup.toFun z →
              ScaledSup.toFun z ∈
                tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
              ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
                ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
                  (∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
                      towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                    (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                      towerIndex L N K j (l.site + Pi.single l.dir 1) =
                        c.1.site + Pi.single c.1.dir 1)
                    then ScaledSup.toFun z l else 0) ∧
                  fieldStar Zc = Zc ∧
                  Zc ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) ∧
                  (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ ρ₁ ∧
                  -(I • localLog ℂ (Matrix n n ℂ)
                      (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)) =
                    towerStepChart S Zc j c :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
    (L := L)).exists_isLayeredChart_towerStepUnits hL

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10)** (at a threshold `ω` of `IsLieMeanThreshold`,
which exists at every rank `n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T1′)): T1 TRANSFERRED to
the member `lieMeanExtendedBlockAverageMap ω L`. -/
theorem exists_isLayeredChart_lieMeanExtendedBlockAverageMap [Nonempty ι] {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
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
      ∃ ρ₁ > 0, (∀ (N K : ℕ) [NeZero N], 3 ≤ N → ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ₁ → ∀ m, j ≤ m → m ≤ K →
            fieldStar (towerStepChart S Z m) = towerStepChart S Z m ∧
            towerStepChart S Z m ∈
              tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖towerStepChart S Z m‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerStepUnits S (expField Z) m = expField (towerStepChart S Z m) ∧
            (m < K →
              ∀ (hs : fieldStar (towerStepChart S Z (m + 1)) = towerStepChart S Z (m + 1))
                (ht : towerStepChart S Z (m + 1) ∈
                  tracelessFields n (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι))
                (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
                ((expField (towerStepChart S Z m) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
                  NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) c.site)) *
                    ((lieMeanExtendedBlockAverageMap ω L (towerSize L N m)
                       (specialUnitaryField (towerStepChart S Z (m + 1)) hs ht)
                      c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                    NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                      (expField (towerStepChart S Z (m + 1)))
                      (torusBlockCenter L (towerSize L N m) (c.target (Pi.single · 1)))))) ∧
        (∃ ρ₂ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₂ : ℝ, ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → 3 ≤ N →
            2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
            ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
              IsLayeredChart (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                  (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
                -(I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)))
                (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρ₂ M η) ∧
        ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
          ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
            IsDomainSequence L N K Mc ϱ Ω → 3 ≤ N →
            IsLayeredLinkAveraging (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω))
                (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
              -(I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) ρ C ∧
            ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) ρ,
              fieldStar (ScaledSup.toFun z) = ScaledSup.toFun z →
              ScaledSup.toFun z ∈
                tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
              ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
                ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
                  (∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
                      towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                    (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                      towerIndex L N K j (l.site + Pi.single l.dir 1) =
                        c.1.site + Pi.single c.1.dir 1)
                    then ScaledSup.toFun z l else 0) ∧
                  fieldStar Zc = Zc ∧
                  Zc ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) ∧
                  (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ ρ₁ ∧
                  -(I • localLog ℂ (Matrix n n ℂ)
                      (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ)) =
                    towerStepChart S Zc j c :=
  (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isLayeredChart_towerStepUnits hL

end Member

end LatticeGauge
