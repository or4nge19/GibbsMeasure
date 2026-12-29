/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.FixedRegions

/-!
# The exponentiation of the `𝐑`-operation through the large-field regions

T. Bałaban, CMP 122 (1989) 355, (1.90)–(1.99). After the Mayer expansion, the bracket `{⋯}` of
(1.72) is the polymer gas (1.90) of localization domains `X′` (M-cubes of the torus), incompatible
when their parts outside the new large-field regions `⋃ Y_i = R` touch, with the activities
`F(X′)` of (1.91). Bałaban bounds them by (1.92)–(1.96) and obtains (1.97):

  `|F(X′)| ≤ c₁ exp(-(1 + β) κ d_{k,∪Y_i}(X′))`, `c₁ = e^{-p₀(g_k)}` if `X′ ∩ ⋃ Y_i = ∅`,
  `c₁ = α^{1/3}` otherwise (`IsRegionActivityBound`).

From (1.97) the exponentiated expansion (1.98) `{⋯} = exp ∑_X 𝐑′(X)` converges, with (1.99)
`|𝐑′(X)| ≤ O(1) c₁ exp(-(1 + β/2) κ d_{k,∪Y_i}(X))`
(`exp_regionExponentiation`, `norm_regionExponentiation_le`). Here `O(1) = 2 K_d e^{(2d+1) 3ᵈ}`,
"κ large" is `κ_d + (2d + 1) 3ᵈ ≤ β κ / 2`, "α small" is
`α^{1/3} (2 K_d) e^{(2d+1) 3ᵈ + (1 + β/2) κ √(d + 3)} ≤ 1`, and "g_k small" includes
`e^{-p₀(g_k)} ≤ α^{1/3}`: a cluster through a region may contain polymers away from the regions,
whose activities are `≤ e^{-p₀}`, and (1.99) with `c₁ = α^{1/3}` needs them `≤ α^{1/3}` (left
implicit in the source).

**Status of (1.97).** The activities (1.91) are built from the operations `𝐓′_k(X_j)` and the
terms `V(Y)` of the effective action, which do not exist on the carrier yet (W94, O2). Until they
do, (1.97) is the hypothesis `IsRegionActivityBound` of the statements of this file, literally as
printed, with the witness `isRegionActivityBound_zero`. It is to be discharged by (1.92)–(1.96)
for the activities (1.91), and reaches no final statement.

The regions carry no Kotecký–Preiss budget: polymers sharing a region only are compatible (the
field there is fixed inside `{⋯}`), the count is per cube outside the regions, and the regions'
boundaries enter only through the domain count `sum_exp_neg_mul_torusTreeLengthRel_le_card_mul`
(the `M^{-d+1} |∂Y_i|` of (1.94)).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace LatticeGauge.LargeField

variable {ι : Type*} {N : ℕ}

open Classical in
/-- **The constant `c₁` of CMP 122 (1.97)**: `e^{-p₀(g_k)}` for a domain missing the regions `R`,
`α^{1/3}` otherwise. -/
def regionActivityConst (R : Finset (ι → ZMod N)) (p₀ α : ℝ) (X : Finset (ι → ZMod N)) : ℝ :=
  if Disjoint X R then Real.exp (-p₀) else α ^ (1 / 3 : ℝ)

theorem regionActivityConst_le {R : Finset (ι → ZMod N)} {p₀ α : ℝ}
    (hp₀ : Real.exp (-p₀) ≤ α ^ (1 / 3 : ℝ)) (X : Finset (ι → ZMod N)) :
    regionActivityConst R p₀ α X ≤ α ^ (1 / 3 : ℝ) := by
  unfold regionActivityConst
  split_ifs
  · exact hp₀
  · exact le_rfl

variable [Fintype ι] {𝔸 : Type*} [NormedCommRing 𝔸]

/-- **Bałaban's activity bound** CMP 122 (1989) 355, (1.97): every activity of the polymer gas
(1.90) satisfies `|F(X′)| ≤ c₁ e^{-(1 + β) κ d_{k,∪Y_i}(X′)}`, `c₁ = regionActivityConst`. A
hypothesis of the exponentiation only until the activities (1.91) exist (`𝐓′_k(X_j)`, `V(Y)`;
W94, O2); to be discharged there by (1.92)–(1.96). -/
def IsRegionActivityBound (N : ℕ) (R : Finset (ι → ZMod N)) (Λ : Finset (Finset (ι → ZMod N)))
    (F : Finset (ι → ZMod N) → 𝔸) (p₀ α β κ : ℝ) : Prop :=
  ∀ X ∈ Λ, ‖F X‖ ≤
    regionActivityConst R p₀ α X * Real.exp (-((1 + β) * κ) * (torusTreeLengthRel N X R).toReal)

/-- **Witness**: the zero activities satisfy (1.97). -/
theorem isRegionActivityBound_zero {R : Finset (ι → ZMod N)} {Λ : Finset (Finset (ι → ZMod N))}
    {p₀ α β κ : ℝ} (hα : 0 ≤ α) :
    IsRegionActivityBound N R Λ (0 : Finset (ι → ZMod N) → 𝔸) p₀ α β κ := fun X _ => by
  rw [Pi.zero_apply, norm_zero]
  refine mul_nonneg ?_ (Real.exp_pos _).le
  unfold regionActivityConst
  split_ifs
  · exact (Real.exp_pos _).le
  · exact Real.rpow_nonneg hα _

variable [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [DecidableEq ι]
  {𝒴 : Finset (Finset (ι → ZMod N))} {R : Finset (ι → ZMod N)}
  {Λ : Finset (Finset (ι → ZMod N))} {F : Finset (ι → ZMod N) → 𝔸} {p₀ α β κ : ℝ}

/-- **The exponentiation (1.98)** of the polymer gas (1.90) through the large-field regions: under
(1.97) (`IsRegionActivityBound`, owed), for wall-connected domains equal to the hulls of their
nonempty parts outside the regions, `κ` large (`κ_d + (2d + 1) 3ᵈ ≤ β κ / 2`), `α` small and
`e^{-p₀(g_k)} ≤ α^{1/3}`, the bracket `{⋯}` is `exp ∑_X 𝐑′(X)`, the terms grouped by the stars of
their parts outside the regions. -/
theorem exp_regionExponentiation [CompleteSpace 𝔸]
    (hΛ : ∀ X ∈ Λ, ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected)
    (hhull : ∀ X ∈ Λ, X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R))
    (hout : ∀ X ∈ Λ, (X \ R).Nonempty) (hα : 0 ≤ α) (hp₀ : Real.exp (-p₀) ≤ α ^ (1 / 3 : ℝ))
    (hκ₀ : 0 ≤ (1 + β / 2) * κ)
    (hκ : relativeCountRate (Fintype.card ι) + (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι ≤
      β * κ / 2)
    (hA : α ^ (1 / 3 : ℝ) * (2 * relativeCountConst (Fintype.card ι)) *
      Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι +
        (1 + β / 2) * κ * √(Fintype.card ι + 3)) ≤ 1)
    (hF : IsRegionActivityBound N R Λ F p₀ α β κ) :
    ((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).indepPartitionFunction F Λ =
      NormedSpace.exp (∑ T ∈ (Λ.biUnion fun X =>
          (cubeWallGraph ι (ZMod N)).starFinset (X \ R)).powerset,
        ((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).localClusterSum
          (fun X => (cubeWallGraph ι (ZMod N)).starFinset (X \ R)) F Λ T) :=
  indepPartitionFunction_regionOverlapGraph_eq_exp (κ := (1 + β) * κ) hΛ hhull hout
    (Real.rpow_nonneg hα _) hκ₀ (by linarith) hA fun X hX =>
      (hF X hX).trans (mul_le_mul_of_nonneg_right (regionActivityConst_le hp₀ X)
        (Real.exp_pos _).le)

/-- **The bound (1.99)** on the exponentiated terms: under the hypotheses of
`exp_regionExponentiation`, the term `𝐑′(X_T)`, `X_T = regionHull 𝒴 T.toLeft` the domain whose
outside part is the vertex part of `T`, satisfies
`|𝐑′(X_T)| ≤ c₁(X_T) · 2 K_d e^{(2d + 1) 3ᵈ} · e^{-(1 + β/2) κ d_{k,∪Y_i}(X_T)}`, with the constant
`c₁ = e^{-p₀(g_k)}` of (1.97) when `X_T` misses the regions: the clusters of such a `T` consist of
polymers missing the regions (`localClusterSum_congr`). -/
theorem norm_regionExponentiation_le
    (hΛ : ∀ X ∈ Λ, ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected)
    (hhull : ∀ X ∈ Λ, X = (cubeWallGraph ι (ZMod N)).regionHull 𝒴 (X \ R))
    (hout : ∀ X ∈ Λ, (X \ R).Nonempty) (hα : 0 ≤ α) (hp₀ : Real.exp (-p₀) ≤ α ^ (1 / 3 : ℝ))
    (hκ₀ : 0 ≤ (1 + β / 2) * κ)
    (hκ : relativeCountRate (Fintype.card ι) + (2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι ≤
      β * κ / 2)
    (hA : α ^ (1 / 3 : ℝ) * (2 * relativeCountConst (Fintype.card ι)) *
      Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι +
        (1 + β / 2) * κ * √(Fintype.card ι + 3)) ≤ 1)
    (hF : IsRegionActivityBound N R Λ F p₀ α β κ)
    (T : Finset ((ι → ZMod N) ⊕ Sym2 (ι → ZMod N))) :
    ‖((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).localClusterSum
        (fun X => (cubeWallGraph ι (ZMod N)).starFinset (X \ R)) F Λ T‖ ≤
      regionActivityConst R p₀ α ((cubeWallGraph ι (ZMod N)).regionHull 𝒴 T.toLeft) *
        (2 * relativeCountConst (Fintype.card ι)) *
          Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι) *
            Real.exp (-((1 + β / 2) * κ * regionSize N 𝒴 R T)) := by
  classical
  by_cases hT : Disjoint ((cubeWallGraph ι (ZMod N)).regionHull 𝒴 T.toLeft) R
  · set F₀ : Finset (ι → ZMod N) → 𝔸 := fun X => if Disjoint X R then F X else 0
    have hcongr : ((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).localClusterSum
        (fun X => (cubeWallGraph ι (ZMod N)).starFinset (X \ R)) F Λ T =
        ((cubeWallGraph ι (ZMod N)).regionOverlapGraph R).localClusterSum
          (fun X => (cubeWallGraph ι (ZMod N)).starFinset (X \ R)) F₀ Λ T := by
      refine localClusterSum_congr _ _ T fun X hX hXT => ?_
      have hsub : X \ R ⊆ T.toLeft := fun v hv =>
        Finset.mem_toLeft.2 (hXT (inl_mem_starFinset.2 hv))
      have hXR : Disjoint X R := by
        rw [hhull X hX]
        exact hT.mono_left (regionHull_mono 𝒴 hsub)
      simp only [F₀, hXR, ↓reduceIte]
    have hA₀ : Real.exp (-p₀) * (2 * relativeCountConst (Fintype.card ι)) *
        Real.exp ((2 * Fintype.card ι + 1) * 3 ^ Fintype.card ι +
          (1 + β / 2) * κ * √(Fintype.card ι + 3)) ≤ 1 := by
      refine le_trans ?_ hA
      gcongr
      · have := relativeCountConst_nonneg (Fintype.card ι)
        positivity
    have h := (norm_localClusterSum_regionOverlapGraph_le (κ := (1 + β) * κ) (w := F₀) hΛ hhull
      hout (Real.exp_pos _).le hκ₀ (by linarith) hA₀ fun X hX => ?_).1 T
    · rw [hcongr]
      simp only [regionActivityConst, hT, ↓reduceIte]
      exact h
    · simp only [F₀]
      split_ifs with hXR
      · have := hF X hX
        simp only [regionActivityConst, hXR, ↓reduceIte] at this
        exact this
      · rw [norm_zero]
        positivity
  · have h := (norm_localClusterSum_regionOverlapGraph_le (κ := (1 + β) * κ) (w := F) hΛ hhull
      hout (Real.rpow_nonneg hα _) hκ₀ (by linarith) hA fun X hX =>
        (hF X hX).trans (mul_le_mul_of_nonneg_right (regionActivityConst_le hp₀ X)
          (Real.exp_pos _).le)).1 T
    simp only [regionActivityConst, hT, ↓reduceIte]
    exact h

end LatticeGauge.LargeField
