/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBoundFunctionalChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionAnalytic

/-!
# CMP 102b: the analyticity of `δV/δA′` for every chart, and (98) at every step with the bundle

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART against
"depend on d and L only". T. Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:155–167). The
analyticity sentence S2 (D.md:157) at the (0.4) chart (`analyticOnNhd_fderiv_towerFlatAction_sub`,
DomainActionAnalytic) reads the chart only through the analyticity of its linearising map
(`towerFlatLinearizingMap_spec`). Here it is stated for EVERY chart (every `Φ` with the fields
(1)–(2) of the bundle `IsLayeredChart` reviewed by RV89, T1): a REDUCTION to T1 only, on every
domain sequence, order and plaquette weight. Then the every-chart statements are instantiated at
every step with the bundle, where every premise is discharged.

* `analyticOnNhd_fderiv_towerFlatAction_sub_of_isLayeredChart`: S2 for every chart, on the ball
  `min (ρ / 8) (1 / (4 K η + 1))` of `IsLayeredChart.linearizingMap_spec`;
* `analyticOnNhd_fderiv_towerFlatAction_sub_towerStepUnits`: S2 at every step with the bundle;
* `exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_towerStepUnits`: (98) in functional form
  at every step with the bundle, a THEOREM on the bundle (the kernels, T1 at a step and (73) at
  the rate `δ₀ / 2` discharged);
* `exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_lieMean_separated`: the witness at the
  Lie mean `𝓜` of CMP 109 (0.10) (LABEL 6, a READING).
-/

@[expose] public section

open Finset Matrix Metric NormedSpace

namespace LatticeGauge

section Chart

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b, the analyticity of `δV/δA′` for every chart** (sentence S2 of Proposition 4,
D.md:157). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed; uniformity in `N`, `K`, `Ω` is not asserted here: the chart constants are bound after the
tower. A REDUCTION to T1 (`IsLayeredChart Φ H ρ M η`, every `Φ` with the fields (1)–(2) of the
bundle reviewed by RV89) ONLY: no kernel bound, no (73), no separation, no guard. For every tower,
depth, family of domains `Ω`, order `o`, chart with T1 and `D = linearizingMap (Φ - Φ′(0)) H`, every
continuous linear `τ` and every plaquette weight `c`, the derivative of
`V(B) = 𝒜(B − H D(B)) − ½ ∑_p c_p τ (curl B(p)²)`
(`𝒜 = weightedWilsonActionC (Pi.single · 1) τ c 1`, `H` the flat `H`) is analytic on the layered
ball of radius `min (ρ / 8) (1 / (4 K η + 1))`, `K = 24 M / ρ²` (T1 gives `D` analytic there,
`IsLayeredChart.linearizingMap_spec`). GENERALISATION: every `τ`, every `c` (the print's are
`n⁻¹ tr` and `1_{p ⊂ Ω₀}`) and every `Ω` (no domain-sequence hypothesis). The proof of
`analyticOnNhd_fderiv_towerFlatAction_sub` with `D` of the chart. -/
theorem analyticOnNhd_fderiv_towerFlatAction_sub_of_isLayeredChart [FiniteDimensional ℂ A]
    {N K : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {o : List ι}
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    {ρc M η : ℝ} (hch : IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η)
    {D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    (hD : D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o))
    (τ : A →L[ℂ] ℂ) (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ) :
    AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
      weightedWilsonActionC (Pi.single · 1) τ c
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o (D B))) -
      ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
        curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
      (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) := by
  have hDan : AnalyticOnNhd ℂ D (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) := by
    rw [hD]
    exact hch.linearizingMap_spec.1
  have hV : AnalyticOnNhd ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
      weightedWilsonActionC (Pi.single · 1) τ c
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
          (D B))) -
      ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
        curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2))
      (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) := by
    intro B hB
    have hT := (ScaledSup.equiv (layerCurlScaling A L K N Ω)).analyticAt
      (B - towerFlatVariationalH A L K N Ω o (D B))
    have hg : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
        ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
          (D B))) B :=
      AnalyticAt.comp (f := fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          B - towerFlatVariationalH A L K N Ω o (D B)) hT
        (analyticAt_id.sub (((towerFlatVariationalH A L K N Ω o).analyticAt _).comp (hDan B hB)))
    have hW : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
        weightedWilsonActionC (Pi.single · 1) τ c
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
            (D B)))) B :=
      AnalyticAt.comp (g := weightedWilsonActionC (Pi.single · 1) τ c
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
        (f := fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
            (D B)))
        (analyticAt_weightedWilsonActionC _ τ c _ _) hg
    have hq : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
        ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
          curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) B := by
      refine Finset.analyticAt_fun_sum _ fun p _ ↦ analyticAt_const.mul ?_
      have hL : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          curlC (Pi.single · 1) (ScaledSup.toFun B) p) B :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ :
            LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦ A) p).comp
          ((curlCLM (A := A) (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).comp
            (ScaledSup.equiv (layerCurlScaling A L K N Ω)).toContinuousLinearMap)).analyticAt B
      exact ((τ.analyticAt _).comp (hL.mul hL)).div_const
    exact hW.sub hq
  exact hV.fderiv

end Chart

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " m => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b, the analyticity of `δV/δA′` at every step with the bundle** (sentence S2 of
Proposition 4, D.md:157). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED
GROUP (a READING); PART against "depend on d and L only": the radius depends on the bundle
constants `(rS, BS)` and the algebra `A`. For every normalised step `S` with
`IsStepChart L M₀ S rS BS` (every `M₀`), every tower `M₀ ≤ N` (no guard `2 (R + 1) ≤ L N`), every
depth, domain sequence with `ϱ ≥ ϱ₀` and complete axial order, with `Φ` the retained rows of the
composite of `S` and `D = linearizingMap (Φ - Φ′(0)) H`, every `τ` and every plaquette weight `c`:
`δV/δA′` is analytic on the layered ball of radius `a`. A THEOREM on the bundle:
`analyticOnNhd_fderiv_towerFlatAction_sub_of_isLayeredChart` at T1 at a step
(`isLayeredChart_towerStepUnits_of_le`). A member of `IsBlockAverage` enters through the step of
`IsBlockAverage.exists_isStepChart` (LABEL 6, a READING). -/
theorem analyticOnNhd_fderiv_towerFlatAction_sub_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {rS BS : ℝ} (hrS : 0 < rS) (hBS : 0 ≤ BS) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S rS BS → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
        ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
            retainedBonds L N K Ω j → A,
          D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
        ∀ (τ : A →L[ℂ] ℂ) (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ),
          AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          weightedWilsonActionC (Pi.single · 1) τ c
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o (D B))) -
          ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
            (ball 0 a) := by
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ :=
    isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hrS hBS
  refine ⟨min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)), lt_min (by linarith) (by positivity),
    ϱc, fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ D hD τ c ↦ ?_⟩
  have hch : IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η := by
    rw [hΦ]
    exact Hc M₀ S hS ϱ hϱ N K Mc Ω hΩ hN o ho ho'
  exact analyticOnNhd_fderiv_towerFlatAction_sub_of_isLayeredChart hch hD τ c

open Classical in
/-- **CMP 102b (98) in functional form at every step with the bundle** (Proposition 4,
D.md:163–167). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background
form is owed. WEAKER THAN THE PRINT IN THE CONSTANTS: S4 COMPILED AT A FIXED GROUP (a READING); PART
against "depend on d and L only": `a`, `C`, `ϱ₀` depend on `d`, `L ≥ 2`, the kernel constants, the
bundle constants `(rS, BS)` and the algebra `A`; they do not depend on the trace. For every
normalised step `S` with `IsStepChart L M₀ S rS BS` (every `M₀`), every tower `M₀ ≤ N` (no guard
`2 (R + 1) ≤ L N`), every depth, domain sequence with `ϱ ≥ ϱ₀` and complete axial order, with `Φ`
the retained rows of the composite of `S` and `D = linearizingMap (Φ - Φ′(0)) H`, every `A′` of
the ball (77) (layered norm `< a`, `‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`: the hypotheses
of the source) and every trace `τ`, the functional `V(B) = 𝒜_c(B − H D(B)) − q_c(B)` has at `A′` a
derivative `ℓ` with `‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖u‖`. A THEOREM on the bundle (no further
hypothesis): `exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_of_rate` with the entry kernel
of `Δ₁ H` (`Multiscale.exists_norm_curlForm_flatVariationalH_col_le`) and (161) discharged, T1 at a
step (`isLayeredChart_towerStepUnits_of_le`) and the (73) of
`exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits` at the rate `δ₀ / 2`; `C` is the
constant `C_q + C_R + B_t C_R a_c` of that statement at the bundle constants. The statement of
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le` for every step in place of the (0.4)
chart. A member of `IsBlockAverage` enters through the step of `IsBlockAverage.exists_isStepChart`
(LABEL 6, a READING). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_towerStepUnits [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) {rS BS : ℝ} (hrS : 0 < rS) (hBS : 0 ≤ BS) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S rS BS → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling A L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
          Φ = (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ A
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) →
        ∀ D : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
            retainedBonds L N K Ω j → A,
          D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (towerFlatVariationalH A L K N Ω o) →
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
              ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, H⟩ :=
    exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits (ι := ι) (A := A) hL hrS hBS
  obtain ⟨a₁, ha₁, K₄, hK₄, ϱ₁, H₁⟩ := H (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀)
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
      HΔ ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho' hΩ.separated_of_one_le x ν c
  obtain ⟨BHc, hBHc, BHq, hBHq, B₆, hB₆, ϱ₂, HP⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_of_rate (ι := ι) (L := L) hL hB₁ hδ₁ hKΔ
      hB₀ hδ₀ hH (half_pos hδ₀)
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ :=
    isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hrS hBS
  -- the constants of the every-chart statement at the bundle constants and the rate `δ₀ / 2`
  obtain ⟨ac, hac⟩ : ∃ ac : ℝ, ac = min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = BHc * (2 * (24 * M / ρc ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ Bq : ℝ, Bq = BHq * (2 * (24 * M / ρc ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℝ, Bp =
            (B₁ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₁ / 2))) *
              ((L : ℝ) ^ (Fintype.card ι + 4) *
                (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
                  Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4))))) +
              8 * Fintype.card ι * (B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
                Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
                ((L : ℝ) ^ (Fintype.card ι + 4) *
                  (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
                    Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4))))))) :=
    ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ Bt : ℝ, Bt = B₀ * K₄ * (Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 3) *
          Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2))) *
          ((L : ℝ) ^ (Fintype.card ι + 4) *
            (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
              Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4))))) := ⟨_, rfl⟩
  obtain ⟨Cq, hCq⟩ : ∃ Cq : ℝ, Cq = 2 * (24 * M / ρc ^ 2) * (B₆ + 8 * Fintype.card ι * η) + Bp +
          Bp * (η * (2 * (24 * M / ρc ^ 2))) * ac := ⟨_, rfl⟩
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (1 + Bc * ac) ^ 2 *
            (20 * (L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 4) +
            48 * (Fintype.card ι : ℝ) * (1 + Bc * ac) ^ 2 * (L : ℝ) ^ 2 +
          ((64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * ((1 + Bq * ac) * L) ^ 3 *
            Real.exp (4 * ((1 + Bq * ac) * ac * L)) * ac) := ⟨_, rfl⟩
  have hac0 : 0 < ac := by
    rw [hac]
    exact lt_min (by linarith) (by positivity)
  have hBc0 : 0 ≤ Bc := by
    rw [hBc]
    positivity
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    positivity
  have hCR0 : 0 ≤ CR := by
    rw [hCR]
    positivity
  have hCν := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₁ / 2) (by linarith)
  have hC0 := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 2) (by linarith)
  have hCb := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
    (a := δ₀ / 2 / 2 / 2 / 4) (by linarith)
  have h2' : 0 ≤ 1 + 2 / (δ₀ / 2 / 2 / 2) := by
    have : 0 < δ₀ / 2 / 2 / 2 := by linarith
    positivity
  have hBp0 : 0 ≤ Bp := by
    rw [hBp]
    positivity
  have hBt0 : 0 ≤ Bt := by
    rw [hBt]
    positivity
  have hCq0 : 0 ≤ Cq := by
    rw [hCq]
    positivity
  refine ⟨min a₁ ac, lt_min ha₁ hac0, Cq + CR + Bt * CR * ac, by positivity, max ϱ₁ (max ϱ₂ ϱc),
    fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ D hD A' hA' r hr hgrad τ hτ hτs ↦ ?_⟩
  have hch : IsLayeredChart Φ (towerFlatVariationalH A L K N Ω o) ρc M η := by
    rw [hΦ]
    exact Hc M₀ S hS ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) N K Mc Ω hΩ hN
      o ho ho'
  have hw0 := H₁ M₀ S hS ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' Φ hΦ A'
    (hA'.trans_le (min_le_left _ _))
  rw [← hD] at hw0
  have hA2 : ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) := by
    rw [← hac]
    exact hA'.trans_le (min_le_right _ _)
  exact HP ϱ (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) A N K Mc Ω hΩ o ho ho' Φ ρc M η
    hch D hD A' K₄ hK₄ hA2 hw0 Bp hBp ac Bc Bq hac hBc hBq Bt Cq CR hBt hCq hCR r hr hgrad τ hτ hτs

end Step

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **Witness of (98) at the Lie mean `𝓜` of CMP 109 (0.10), a member that is not the (0.4)
average** (at a threshold `ω` of `IsLieMeanThreshold`, which exists at every rank `n ≥ 1`:
`isLieMeanThreshold_of_lt`; `M₀ = 3`). At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. The functional form of (98) of
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_towerStepUnits` TRANSFERRED to the member
`lieMeanExtendedBlockAverageMap ω L`, for one step `S` with the bundle and the agreement clause
(CMP 98 (63), (89) with `𝓜` in place of the printed average; a READING, not a printed object;
LABEL 6), on the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` for EVERY
`ϱ ≥ ϱ₀` (depth `1`, a site outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows on
both levels, a complete axial order; its side `N ≥ 4 d + 7` gives `3 ≤ N`). WHAT IT DOES NOT SHOW:
that `S` differs from a step of (0.4) (not asserted; ruling 38 item 4 of the review RV117); that
the derivative `ℓ` is nonzero, or that the bound is attained. The constants are those of the step
form: S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only". -/
theorem exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_lieMean_separated [Nonempty ι]
    {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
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
      ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ∃ N : ℕ, ∃ _ : NeZero N, ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 3 ≤ N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
          ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →
              (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → (Matrix n n ℂ),
            Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) (j : Fin (1 + 1))
                (c : retainedBonds L N 1 Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                  (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
          ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) → (j : Fin (1 + 1)) →
              retainedBonds L N 1 Ω j → (Matrix n n ℂ),
            D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
              (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o) →
          ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
          ∀ r : ℝ, ‖A'‖ ≤ r →
          (∀ (x : ι → ZMod (towerSize L N 1)) (μ ν : ι),
            ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
              r * (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) →
          ∀ τ : Matrix n n ℂ →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) →
            (∀ u, τ (star u) = star (τ u)) →
          ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →L[ℂ] ℂ,
            HasFDerivAt (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) ↦
              weightedWilsonActionC (Pi.single · 1) τ
                (fun p ↦ if p.corners (Pi.single · 1) ⊆
                  (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
                (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                  (D B))) -
              ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                  then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
            ∀ (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : Matrix n n ℂ),
              ‖ℓ (ScaledSup.ofFun _ (Pi.single b u))‖ ≤
                ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨S, rS, BS, hS, hag⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isStepChart
  have hrS := hS.pos
  have hBS : 0 ≤ BS := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 ≤ M ∧ 0 < M := ⟨4, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hrS (hS.norm_le M hM.1)
  obtain ⟨a, ha, C, hC, ϱ₁, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_towerStepUnits (ι := ι)
      (A := Matrix n n ℂ) hL hrS hBS
  refine ⟨S, rS, BS, hS, hag, a, ha, C, hC, ϱ₁, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  have hN3 : 3 ≤ N := by
    by_contra h
    exact not_two_mul_coarsePlaquetteRadius_add_one_le ι L (by omega) hNg
  exact ⟨N, hN0, Ω, hΩ, hN3, hx, hz, hy, hr0, hr1, o, ho, ho',
    H 3 S hS ϱ hϱ N 1 1 Ω hΩ hN3 o ho ho'⟩

end Member

end LatticeGauge
