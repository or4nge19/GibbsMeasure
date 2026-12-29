/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBoundStep

/-!
# CMP 102b Proposition 4 at every step with the bundle: one statement, and its witness

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. T.
Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:157–169; the extract, not a scan). WEAKER THAN THE
PRINT IN THE CONSTANTS: S4 stays PART (a READING at a fixed group; PART against "depend on d and L
only"). The analyticity S2 and the bound (98) at every step with the bundle were two statements with
separate radii and `ϱ₀` (TowerActionDerivativeBoundStep); here they are ONE statement with one
radius, one constant and one `ϱ₀`, all bound before the tower (ruling 45 of review RV122). It is the
statement the register counts as Proposition 4 at the flat background for a step with the bundle,
beside the (0.4) statement (`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le`).
The count carries the qualifier: for `Ω₀` a proper subset of the torus `H` is that of the torus
geometry and its identification with the print's `H` for the sequence `{Ω_j}` is owed (Divergences
E2-ROUTE); the §F use takes `Ω′₀` a cube (F.md:51, :65). `ϱ₀` is the threshold on `R M₁` of
Introduction (1); the constants are uniform in `Mc`. Members of the bundle compiled: the step of CMP
109 (0.4) and the Lie mean; CMP 98's own average (42) is not compiled as a member.

* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_towerStepUnits`: (S2) and
  (98) in functional form at every step with the bundle, a THEOREM on the bundle;
* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_lieMean_separated`: its
  witness at the Lie mean `𝓜` of CMP 109 (0.10) (LABEL 6, a READING).
-/

@[expose] public section

open Finset Matrix Metric NormedSpace

namespace LatticeGauge

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **CMP 102b Proposition 4 at every step with the bundle, as ONE statement** (D.md:157–169, the
extract; THE STATEMENT THE REGISTER COUNTS as "Proposition 4 at the flat background for a step with
the bundle", ruling 45 item 1 (b)). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. WEAKER THAN THE PRINT IN THE CONSTANTS: S4 stays PART (a READING at
a fixed group; PART against "depend on d and L only", D.md:163): the radius `a`, the constant `C`
and `ϱ₀` are bound BEFORE the tower, the domains and the step, and depend on `d`, `L ≥ 2`, the
kernel constants, the bundle constants `(rS, BS)` and the algebra `A`; they do not depend on the
trace or the plaquette weight. For every normalised step `S` with `IsStepChart L M₀ S rS BS` (every
`M₀`), every tower `M₀ ≤ N` (no guard `2 (R + 1) ≤ L N`), every depth, domain sequence with `ϱ ≥ ϱ₀`
and complete axial order, with `Φ` the retained rows of the composite of `S` and
`D = linearizingMap (Φ - Φ′(0)) H`, and with
`V_{τ,c}(B) = 𝒜_c(B − H D(B)) − ½ ∑_p c_p τ (curl B(p)²)` (the `V` of (80) at `U₀ = 1`, where
`J = 0` and its first term is absent; `H` the flat `H`): (S2) for every `τ` and every plaquette
weight `c`, `fderiv ℂ V_{τ,c}` is analytic on the layered ball of radius `a`; (S5 = (98),
functional) for every `A′` of the ball (77) (layered norm `< a`, `‖A′‖ ≤ r`, first differences at
most `r ℓ⁻²`) and every trace `τ`, `V_τ` at `c = 1_{p ⊂ Ω₀}` has at `A′` a derivative `ℓ` with
`‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖u‖`, non-strict. ONE radius and ONE `ϱ₀`: the minimum of the radii
and the maximum of the `ϱ₀` of `analyticOnNhd_fderiv_towerFlatAction_sub_towerStepUnits` and
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_towerStepUnits`. A THEOREM on the bundle (no
further hypothesis): the three premises of the every-chart REDUCTION
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_of_isLayeredLinkAveraging` — T1
(`isLayeredChart_towerStepUnits_of_le`), T2 (`isLayeredLinkAveraging_towerStepUnits`) and the
locality (`IsStepChart.fderiv_chart_towerStepUnits_single_apply_eq_zero`) — are theorems at a step
with constants before the tower, discharged through
`exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits`; the proof composes the two step
statements of the same chain (it is not an instantiation of that REDUCTION). S1 PART: fields with
values in `A` (the print's take values in `𝔤^c`); the ball (77) with the TWO READINGS of review
RV117, finding 12 (only the link-and-curl norm below `a`; the first differences through `r` with no
smallness); for `Ω₀` a proper subset of the torus `H` is that of the torus geometry and its
identification with the print's `H` for the sequence `{Ω_j}` is owed (Divergences E2-ROUTE); the §F
use takes `Ω′₀` a cube (F.md:51, :65). `ϱ₀` is the threshold on `R M₁` of Introduction (1); the
constants are uniform in `Mc`. Members of the bundle compiled: the step of CMP 109 (0.4) and the Lie
mean; CMP 98's own average (42) is not compiled as a member. S3 = (97): contained only on the links
whose BASE POINT lies in `Ω_j` (a PART: the bonds of `Ω_j` whose base point lies in `Ω_j`); the
end-point form is NOT compiled at a step (it is in the (0.4) statement and in the matrix corollary
for every chart). A member of `IsBlockAverage` enters through the step of
`IsBlockAverage.exists_isStepChart` (LABEL 6, a READING). Witness that the premises are met:
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_lieMean_separated`. -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_towerStepUnits
    [Nonempty ι]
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
        (∀ (τ : A →L[ℂ] ℂ) (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ),
          AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          weightedWilsonActionC (Pi.single · 1) τ c
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o (D B))) -
          ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
            (ball 0 a)) ∧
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
  obtain ⟨a₁, ha₁, ϱ₁, H₁⟩ :=
    analyticOnNhd_fderiv_towerFlatAction_sub_towerStepUnits (ι := ι) (A := A) hL hrS hBS
  obtain ⟨a₂, ha₂, C, hC, ϱ₂, H₂⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_towerStepUnits (ι := ι) (A := A) hL hrS
      hBS
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, C, hC, max ϱ₁ ϱ₂, fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho'
    Φ hΦ D hD ↦ ⟨fun τ c ↦ ?_, fun A' hA' ↦ ?_⟩⟩
  · exact (H₁ M₀ S hS ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' Φ hΦ D hD τ c).mono
      (ball_subset_ball (min_le_left _ _))
  · exact H₂ M₀ S hS ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' Φ hΦ D hD A'
      (hA'.trans_le (min_le_right _ _))

end Step

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **Witness of the step instance of Proposition 4 as ONE statement at the Lie mean `𝓜` of CMP 109
(0.10), a member that is not the (0.4) average** (at a threshold `ω` of `IsLieMeanThreshold`, which
exists at every rank `n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`). At the flat background (U₀ =
1), the §F use of CMP 102b; the regular-background form is owed. The premises of
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_towerStepUnits` are met: a step
`S` with the bundle and the agreement clause (CMP 98 (63), (89) with `𝓜` in place of the printed
average; a READING, not a printed object; LABEL 6), and for EVERY `ϱ ≥ ϱ₀` the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, a site of
`Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows on both levels, a complete axial order; its side
`N ≥ 4 d + 7` gives `3 ≤ N`), on which (S2) and (98) in functional form hold with the ONE radius and
the ONE constant. WHAT IT DOES NOT SHOW: that `S` differs from a step of (0.4) (not asserted; ruling
38 item 4 of the review RV117); that the derivative `ℓ` is nonzero, or that the bound is attained.
The constants are those of the step form: S4 is PART (a READING at a fixed group; PART against
"depend on d and L only"). Its geometry: depth 1; a site outside `Ω₀` (there `H` is that of the
torus geometry and its identification with the print's `H` is owed, Divergences E2-ROUTE). -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_lieMean_separated
    [Nonempty ι]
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
          (∀ (τ : Matrix n n ℂ →L[ℂ] ℂ) (c : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι → ℂ),
            AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ c
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o (D B))) -
            ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
              (ball 0 a)) ∧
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
    exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_towerStepUnits (ι := ι)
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
