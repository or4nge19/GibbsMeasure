/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBoundStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateMember

/-!
# CMP 102b Proposition 4 for every chart at the flat background: one statement, a REDUCTION

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:157–169; the extract, not a scan). NOT THE
PROPOSITION OF THE PRINT BUT A REDUCTION OF IT (review RV122, ruling 45): the three properties of
the averaging operations that the print proves are PREMISES here on a variable chart `Φ` — T1
(`IsLayeredChart`), T2 (`IsLayeredLinkAveraging`, read only inside the ball where T1 makes `Φ`
differentiable) and the locality of the rows; uniformity in `N`, `K`, `Ω` is not asserted here:
the chart constants are bound after the tower. The statement the register counts is the instance
at a step with the bundle
(`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_towerStepUnits`) and the
(0.4) statement (`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le`).

* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_of_isLayeredLinkAveraging`:
  the ONE statement for every finite-dimensional C⋆-algebra, (S2) and (98) in functional form;
* `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint_of_isLayeredLinkAveraging`:
  the matrix corollary, the kernel at `n⁻¹ tr` with (98) and (97) at the end points with `C L³`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix

universe uA

namespace LatticeGauge

section Generic

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " m => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **CMP 102b Proposition 4 for every chart of the retained rows, at the flat background: a
REDUCTION, one statement** (D.md:157–169). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. NOT THE PROPOSITION OF THE PRINT BUT A REDUCTION OF IT: the
print proves three properties of its averaging operations, and they are PREMISES here on a variable
chart `Φ` — T1 (`IsLayeredChart Φ H ρc M η`, the fields (1)–(2), `H` the flat `H`; CMP 102b
(44)–(46)), T2 (`IsLayeredLinkAveraging Φ ρT C`, the conclusion of CMP 102b (72), i.e. of CMP 98
(157); a premise certified by review RV122 only together with T1: the bound is read at fields of the
ball of radius `min ρT ρc`, where T1 makes `Φ` differentiable) and the locality of the rows on the
cone of their link (CMP 98 (149); assumed at every field, read at `0` and at one field of that
ball). The kernel bound (161) of the flat `H` and the entry kernel of `Δ₁ H` are theorems, exported.
S4 ("the constants `a₃`, `C₄` depend on `d` and `L` only", D.md:163) IS NOT STATED: the radius `a`
and the constant are explicit functions of `(ρT, C, ρc, M, η)`, `d`, `L`, the rate `δ` and
chart-free constants, and the chart constants are bound AFTER the tower, so no uniformity in `N`,
`K`, `Ω` is asserted here; S4 at a fixed group (a READING; PART against "depend on d and L only") is
the instance at a step with the bundle, where the three premises are theorems with constants before
the tower. S1 PART: fields with values in a finite-dimensional C⋆-algebra (the print's take values
in `𝔤^c`); the ball (77) as hypotheses of the source, with TWO READINGS (review RV117, finding 12):
only the link-and-curl norm is required below `a`, and the first differences enter through `r` with
no smallness (a WEAKER hypothesis than (77), hence a stronger statement there); for `Ω₀` a proper
subset of the torus `H` is that of the torus geometry (Divergences E2-ROUTE). S2: STATED, for every
trace and every plaquette weight, on the layered ball of radius `min (ρc / 8) (1 / (4 K η + 1))` (it
needs T1 only). S5 = (98): STATED in functional form, `‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)⁻³ ‖u‖`,
non-strict. S3 = (97): contained only on the links whose BASE POINT lies in `Ω_j`; the print's bonds
of `Ω_j` are the links with at least one end point in `Ω_j` (Introduction.md:13), and that form,
with `C L³`, is the matrix corollary; the strict inequality of (97) is read as non-strict. The `V`
is that of (80) at `U₀ = 1`, where `J = 0` and its first term is absent. If `ρT ≤ 0` the clause (98)
is empty. -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_of_isLayeredLinkAveraging
    [Nonempty ι] (hL : 2 ≤ L) :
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
    ∃ B₁ δ₁ ϱΔ : ℝ, 0 ≤ B₁ ∧ 0 < δ₁ ∧
      (∀ ϱ : ℝ, ϱΔ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
          (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
          ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
              Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
              fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
                ((x, ν), ())‖ ≤
            B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
              (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω x)
                (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                  else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                    (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ BHc ≥ 0, ∃ BHq ≥ 0, ∃ B₆ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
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
      ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → A,
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
      ∀ g Kc E S X a : ℝ, g = (δ₀ - δ) / 2 → Kc = 24 * M / ρc ^ 2 →
        E = Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) →
        S = L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))) →
        X = Fintype.card ι * L * C * E * (B₀ * L * S) →
        a = min (min (min (ρc / 8) (1 / (4 * Kc * η + 1))) (1 / (2 * Kc * η + 1)))
          (min (min ρT ρc / 2) (1 / (8 * X + 1))) →
      ∀ K₄ : ℝ, K₄ = 4 * L * C * E →
        ∀ Bp : ℝ, Bp =
          (B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
            Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
            ((L : ℝ) ^ (Fintype.card ι + 4) *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) +
            8 * Fintype.card ι * (B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))))))
          →
      ∀ ac Bc Bq : ℝ, ac = min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        Bc = BHc * (2 * (24 * M / ρc ^ 2)) → Bq = BHq * (2 * (24 * M / ρc ^ 2)) →
        ∀ Bt Cq CR : ℝ,
        Bt = B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
          ((L : ℝ) ^ (Fintype.card ι + 4) *
            (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) →
        Cq = 2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) + Bp +
          Bp * (η * (2 * (24 * M / ρc ^ 2))) * ac →
        CR = 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + Bc * ac) ^ 2 *
            (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
            48 * (Fintype.card ι : ℝ) * (1 + Bc * ac) ^ 2 * (L : ℝ) ^ 2 +
          ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * ac) * L) ^ 3 *
            Real.exp (4 * ((1 + Bq * ac) * ac * L)) * ac) →
      (∀ (τ : A →L[ℂ] ℂ) (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ),
        AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
        weightedWilsonActionC (Pi.single · 1) τ c
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o (D B))) -
        ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
          curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
          (ball 0 ac)) ∧
      ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
                (D B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single b u))‖ ≤
              ‖τ‖ * ((Cq + CR + Bt * CR * ac) * r ^ 2 *
                (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖u‖) := by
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
  obtain ⟨B₁, δ₁, ϱΔ, hB₁, hδ₁, HΔ⟩ :=
    Multiscale.exists_norm_curlForm_flatVariationalH_col_le ι hL
  have hKΔ : ∀ ϱ : ℝ, ϱΔ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
            fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ :=
    fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' x ν c ↦
      HΔ ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho' hΩ.separated_of_one_le
        x ν c
  refine ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, B₁, δ₁, ϱΔ, hB₁, hδ₁, hKΔ, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨ϱ₁, H₁⟩ := exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart
    (ι := ι) (L := L) hL hB₀ hH hδ hδδ₀
  obtain ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, ϱ₂, H₂⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_of_rate (ι := ι) (L := L) hL hB₁ hδ₁ hKΔ
      hB₀ hδ₀ hH hδ
  refine ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, max ϱ₁ ϱ₂, fun ϱ hϱ A _ _ N K Mc _ Ω hΩ o ho ho' Φ ρT C
    ρc M η hT hC hch hloc D hD g Kc E S X a hg hKc hE hS hX ha K₄ hK₄ Bp hBp ac Bc Bq hac hBc hBq
    Bt Cq CR hBt hCq hCR ↦ ⟨fun τ c ↦ ?_, fun A' hA' r hr hgrad τ hτ hτs ↦ ?_⟩⟩
  · rw [hac]
    exact analyticOnNhd_fderiv_towerFlatAction_sub_of_isLayeredChart hch hD τ c
  · have hE0 : 0 < E := by
      rw [hE]
      exact Real.exp_pos _
    have hK₀ : 0 ≤ K₄ := by
      rw [hK₄]
      positivity
    have hw0 := H₁ ϱ ((le_max_left _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρT C ρc M η hT hC hch
      hloc g Kc E S X a hg hKc hE hS hX ha A' hA'
    rw [← hD, ← hK₄] at hw0
    have hA2 : ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) := by
      refine hA'.trans_le ?_
      rw [ha, hKc]
      exact (min_le_left _ _).trans (min_le_left _ _)
    exact H₂ ϱ ((le_max_right _ _).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρc M η hch D hD A' K₄ hK₀
      hA2 hw0 Bp hBp ac Bc Bq hac hBc hBq Bt Cq CR hBt hCq hCR r hr hgrad τ hτ hτs

end Generic

section Matrix

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

local notation "𝕋 " m => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **CMP 102b Proposition 4 for every chart of the retained rows, at the flat background: a
REDUCTION, one statement** (D.md:157–169). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. NOT THE PROPOSITION OF THE PRINT BUT A REDUCTION OF IT: the
print proves three properties of its averaging operations, and they are PREMISES here on a variable
chart `Φ` — T1 (`IsLayeredChart Φ H ρc M η`, the fields (1)–(2), `H` the flat `H`; CMP 102b
(44)–(46)), T2 (`IsLayeredLinkAveraging Φ ρT C`, the conclusion of CMP 102b (72), i.e. of CMP 98
(157); a premise certified by review RV122 only together with T1: the bound is read at fields of the
ball of radius `min ρT ρc`, where T1 makes `Φ` differentiable) and the locality of the rows on the
cone of their link (CMP 98 (149); assumed at every field, read at `0` and at one field of that
ball). The kernel bound (161) of the flat `H` and the entry kernel of `Δ₁ H` are theorems, exported.
S4 ("the constants `a₃`, `C₄` depend on `d` and `L` only", D.md:163) IS NOT STATED: the radius `a`
and the constant are explicit functions of `(ρT, C, ρc, M, η)`, `d`, `L`, the rate `δ` and
chart-free constants, and the chart constants are bound AFTER the tower, so no uniformity in `N`,
`K`, `Ω` is asserted here; S4 at a fixed group (a READING; PART against "depend on d and L only") is
the instance at a step with the bundle, where the three premises are theorems with constants before
the tower. S1 PART: fields with values in a finite-dimensional C⋆-algebra (the print's take values
in `𝔤^c`); the ball (77) as hypotheses of the source, with TWO READINGS (review RV117, finding 12):
only the link-and-curl norm is required below `a`, and the first differences enter through `r` with
no smallness (a WEAKER hypothesis than (77), hence a stronger statement there); for `Ω₀` a proper
subset of the torus `H` is that of the torus geometry (Divergences E2-ROUTE). S2: STATED, for every
trace and every plaquette weight, on the layered ball of radius `min (ρc / 8) (1 / (4 K η + 1))` (it
needs T1 only). S5 = (98): STATED in functional form, `‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)⁻³ ‖u‖`,
non-strict. S3 = (97): contained only on the links whose BASE POINT lies in `Ω_j`; the print's bonds
of `Ω_j` are the links with at least one end point in `Ω_j` (Introduction.md:13), and that form,
with `C L³`, is the matrix corollary; the strict inequality of (97) is read as non-strict. The `V`
is that of (80) at `U₀ = 1`, where `J = 0` and its first term is absent. If `ρT ≤ 0` the clause (98)
is empty. Of the sentences above this corollary states only S5 and S3 on the kernel (S3 at the end
points); S2 is not restated here. THE MATRIX COROLLARY of
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_of_isLayeredLinkAveraging`, at
`A = Matrix n n ℂ`, with its premises and its constants and `ϱ₀` raised to at least `1`: the
derivative at `τ = n⁻¹ tr` is `ℓ v = ∑_b tr (v(b) f(b))` (Bałaban's `δV/δA′ = n f`) with
`‖f(b)‖ ≤ C r² ℓ(b)^{-3}` on every link ((98) on the kernel) and `‖f(b)‖ ≤ C L³ r² (L^j)^{-3}` on
every link with AT LEAST ONE end point in `Ω_j`, `j ≤ K` ((97) on the bonds of `Ω_j`,
Introduction.md:13; the strict inequality read as non-strict), `C = C_q + C_R + B_t C_R a_c`. Proof:
CMP 102b (73) for every chart (RateMember:76), then
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le_of_rate` and
`Multiscale.inv_layerScale_pow_three_le_of_endpoint`. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint_of_isLayeredLinkAveraging
    [Nonempty ι] (hL : 2 ≤ L) :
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
    ∃ B₁ δ₁ ϱΔ : ℝ, 0 ≤ B₁ ∧ 0 < δ₁ ∧
      (∀ ϱ : ℝ, ϱΔ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
          (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
          ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
              Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
              fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
                ((x, ν), ())‖ ≤
            B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
              (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
                (Multiscale.layerCorner L K Ω x)
                (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                  else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                    (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
              ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ BHc ≥ 0, ∃ BHq ≥ 0, ∃ B₆ ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →
          (j : Fin (K + 1)) → retainedBonds L N K Ω j → (Matrix n n ℂ)) (ρT C ρc M η : ℝ),
        IsLayeredLinkAveraging Φ ρT C → 0 ≤ C →
        IsLayeredChart Φ (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρc M η →
        (∀ (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
            (u : Matrix n n ℂ),
          ¬ ((towerIndex L N K j l.site = c.1.site ∨
              towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
            (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
              towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
          fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0) →
      ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
          retainedBonds L N K Ω j → (Matrix n n ℂ),
        D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) →
      ∀ g Kc E S X a : ℝ, g = (δ₀ - δ) / 2 → Kc = 24 * M / ρc ^ 2 →
        E = Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) →
        S = L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))) →
        X = Fintype.card ι * L * C * E * (B₀ * L * S) →
        a = min (min (min (ρc / 8) (1 / (4 * Kc * η + 1))) (1 / (2 * Kc * η + 1)))
          (min (min ρT ρc / 2) (1 / (8 * X + 1))) →
      ∀ K₄ : ℝ, K₄ = 4 * L * C * E →
        ∀ Bp : ℝ, Bp =
          (B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
            Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
            ((L : ℝ) ^ (Fintype.card ι + 4) *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) +
            8 * Fintype.card ι * (B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))))))
          →
      ∀ ac Bc Bq : ℝ, ac = min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
        Bc = BHc * (2 * (24 * M / ρc ^ 2)) → Bq = BHq * (2 * (24 * M / ρc ^ 2)) →
        ∀ Bt Cq CR : ℝ,
        Bt = B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
          ((L : ℝ) ^ (Fintype.card ι + 4) *
            (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ / 2 / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) →
        Cq = 2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) + Bp +
          Bp * (η * (2 * (24 * M / ρc ^ 2))) * ac →
        CR = 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + Bc * ac) ^ 2 *
            (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
            48 * (Fintype.card ι : ℝ) * (1 + Bc * ac) ^ 2 * (L : ℝ) ^ 2 +
          ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * ac) * L) ^ 3 *
            Real.exp (4 * ((1 + Bq * ac) * ac * L)) * ac) →
      ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (D B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ v, ℓ v = ∑ b, (ScaledSup.toFun v b * f b).trace) ∧
          (∀ b, ‖f b‖ ≤ (Cq + CR + Bt * CR * ac) * r ^ 2 *
            (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹) ∧
          ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) →
            ‖f b‖ ≤ (Cq + CR + Bt * CR * ac) * (L : ℝ) ^ 3 * r ^ 2 *
              (((L : ℝ) ^ j) ^ 3)⁻¹ := by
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
  obtain ⟨B₁, δ₁, ϱΔ, hB₁, hδ₁, HΔ⟩ :=
    Multiscale.exists_norm_curlForm_flatVariationalH_col_le ι hL
  have hKΔ : ∀ ϱ : ℝ, ϱΔ ≤ ϱ → ∀ (N K Mc : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
        (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)) *ᵥ
            fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₁ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₁ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω x)
              (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ :=
    fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' x ν c ↦
      HΔ ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho' hΩ.separated_of_one_le
        x ν c
  refine ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, B₁, δ₁, ϱΔ, hB₁, hδ₁, hKΔ, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨ϱ₁, H₁⟩ := exists_norm_fderiv_linearizingMap_single_le_of_kernel_of_isLayeredChart
    (ι := ι) (L := L) hL hB₀ hH hδ hδδ₀
  obtain ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, ϱ₂, H₂⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le_of_rate
      (ι := ι) (L := L) (n := n) hL hB₁ hδ₁ hKΔ hB₀ hδ₀ hH hδ
  refine ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, max (max ϱ₁ ϱ₂) 1, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' Φ ρT C
    ρc M η hT hC hch hloc D hD g Kc E S X a hg hKc hE hS hX ha K₄ hK₄ Bp hBp ac Bc Bq hac hBc hBq
    Bt Cq CR hBt hCq hCR A' hA' r hr hgrad ↦ ?_⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hK₀ : 0 ≤ K₄ := by
    rw [hK₄]
    positivity
  have hw0 := H₁ ϱ ((le_max_left _ _).trans ((le_max_left _ _).trans hϱ)) (Matrix n n ℂ) N K Mc Ω
    hΩ o ho ho' Φ ρT C ρc M η hT hC hch hloc g Kc E S X a hg hKc hE hS hX ha A' hA'
  rw [← hD, ← hK₄] at hw0
  have hA2 : ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) := by
    refine hA'.trans_le ?_
    rw [ha, hKc]
    exact (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨-, ℓ, f, hℓ, hf, hfb⟩ := H₂ ϱ ((le_max_right _ _).trans ((le_max_left _ _).trans hϱ))
    N K Mc Ω hΩ o ho ho' Φ ρc M η hch D hD A' K₄ hK₀ hA2 hw0 Bp hBp ac Bc Bq hac hBc hBq Bt Cq CR
    hBt hCq hCR r hr hgrad
  refine ⟨ℓ, f, hℓ, hf, hfb, fun j hj b hb ↦ (hfb b).trans ?_⟩
  have hs : 0 < (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ :=
    inv_pos.2 (pow_pos (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K)
      (Ω := Ω) b.site) 3)
  have h0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hfb b)) hs
  calc (Cq + CR + Bt * CR * ac) * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹
      ≤ (Cq + CR + Bt * CR * ac) * r ^ 2 * ((L : ℝ) ^ 3 * (((L : ℝ) ^ j) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left (Multiscale.inv_layerScale_pow_three_le_of_endpoint hΩ
          ((le_max_right _ _).trans hϱ) hj hb) h0
    _ = (Cq + CR + Bt * CR * ac) * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by ring

end Matrix

end LatticeGauge
