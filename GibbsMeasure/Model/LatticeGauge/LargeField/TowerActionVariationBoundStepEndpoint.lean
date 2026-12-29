/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBoundStep

/-!
# CMP 102b Proposition 4 at every step with the bundle at `n × n` matrices: (97) at the end points

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:157–169; the extract, not a scan). WEAKER
THAN THE PRINT IN THE CONSTANTS: S4 stays PART (a READING at a fixed group; PART against "depend
on d and L only"). The statement the register counts as Proposition 4 at the flat background for
a step with the bundle
(`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_towerStepUnits`) contains
(97) only on the links whose BASE POINT lies in `Ω_j` (a PART). This file ADDS alongside it, at
`A = Matrix n n ℂ`, ONE statement with one radius, one constant and one `ϱ₀`, all bound before
the tower, that contains S2, (98) in functional form, the kernel at `n⁻¹ tr` with (98), and (97)
on the print's bonds of `Ω_j` (the links with at least one end point in `Ω_j`,
Introduction.md:13) with the factor `L³`.
The flat `H` of the statement: for `Ω₀` a proper subset of the torus `H` is that of the torus
geometry and its identification with the print's `H` for the sequence `{Ω_j}` is owed (Divergences
E2-ROUTE); the §F use takes `Ω′₀` a cube (F.md:51, :65).

* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits`:
  that statement, a THEOREM on the bundle;
* `exists_notMem_add_single_mem`: a set of sites of a finite torus with a site inside and a site
  outside has a link entering it (base point outside, end point inside);
* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_lieMean_separated`:
  its witness at the Lie mean `𝓜` of CMP 109 (0.10) (the agreement clause with `𝓜` in place of
  the printed average, CMP 98 (63), (89): a READING, not a printed object), with a link of `Ω₁`
  by its end point only.
-/

@[expose] public section

open Finset Matrix Metric NormedSpace

namespace LatticeGauge

section Step

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

local notation "𝕋 " m => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod m))

open Classical in
/-- **CMP 102b Proposition 4 at every step with the bundle at `n × n` matrices, with (97) at the
end points, as ONE statement** (D.md:157–169, the extract; ADDED alongside the counted step
instance `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_towerStepUnits`,
which is not edited). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed; for `Ω₀` a proper subset of the torus `H` is that of the torus
geometry and its identification with the print's `H` for the sequence `{Ω_j}` is owed (Divergences
E2-ROUTE); the §F use takes `Ω′₀` a cube (F.md:51, :65).
WEAKER THAN THE PRINT IN THE CONSTANTS: S4 stays PART (a
READING at a fixed group; PART against "depend on d and L only", D.md:163): the radius `a`, the
constant `C` and `ϱ₀` are bound BEFORE the step, the tower and the domains, and depend on `d`,
`L ≥ 2`, the kernel constants, the bundle constants `(rS, BS)` and `n`. At `A = Matrix n n ℂ`, for
every normalised step `S` with `IsStepChart L M₀ S rS BS` (every `M₀`), every tower `M₀ ≤ N` (no
guard `2 (R + 1) ≤ L N`), every depth, domain sequence with `ϱ ≥ ϱ₀` and complete axial order,
with `Φ` the retained rows of the composite of `S` and `D = linearizingMap (Φ - Φ′(0)) H`: (S2)
for every `τ` and every plaquette weight `c`, `fderiv ℂ V_{τ,c}` is analytic on the layered ball
of radius `a`; at every `A′` of the ball (77) (layered norm `< a`, `‖A′‖ ≤ r`, first differences
at most `r ℓ⁻²`): (S5 = (98), functional) for every trace `τ`, `V_τ` at `c = 1_{p ⊂ Ω₀}` has a
derivative `ℓ` with `‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖u‖`; and at `τ = n⁻¹ tr`, with the SAME
constant, `ℓ v = ∑_b tr (v(b) f(b))` (Bałaban's `δV/δA′ = n f`) with `‖f(b)‖ ≤ C r² ℓ(b)^{-3}`
on every link ((98) on the kernel) and `‖f(b)‖ ≤ C L³ r² (L^j)^{-3}` on every link with AT LEAST
ONE end point in `Ω_j`, `j ≤ K` (S3 = (97) on the bonds of `Ω_j`, Introduction.md:13, with the
factor `L³`; the strict inequality read as non-strict). The (97) clause follows from the (98)
clause and `Multiscale.inv_layerScale_pow_three_le_of_endpoint` (`ϱ₀ ≥ 1`): it adds the print's
index set, not a new estimate. S1 PART: fields with values in `Matrix n n ℂ` (the print's take
values in `𝔤^c`); the ball (77) read in two ways: only the link-and-curl norm is required below
`a`, and the first differences enter through `r` with no smallness (a weaker hypothesis than
(77), so stronger there); the strict "<" of (97) is read as "≤". The `V` is that
of (80) at `U₀ = 1`, where `J = 0` and its first term is absent. A THEOREM on the bundle (no
further hypothesis): T1 (`isLayeredChart_towerStepUnits_of_le`), T2 and the locality at a step
are discharged through `exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits` at the
rate `δ₀ / 2`, as in the counted statement, and the kernel is that of
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le_of_rate`;
`C = C_q + C_R + B_t C_R a_c` at the bundle constants. A member of `IsBlockAverage` enters through
the step of `IsBlockAverage.exists_isStepChart` (the agreement clause: the normalised member
is CMP 98 (63), (89) with the member in place of the printed average; a READING, not a printed
object). Witness:
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_lieMean_separated`. -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits
    [Nonempty ι] (hL : 2 ≤ L) {rS BS : ℝ} (hrS : 0 < rS) (hBS : 0 ≤ BS) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ),
      IsStepChart L M₀ S rS BS → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →
            (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ,
          Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) (j : Fin (K + 1))
              (c : retainedBonds L N K Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
        ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) → (j : Fin (K + 1)) →
            retainedBonds L N K Ω j → Matrix n n ℂ,
          D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
            (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) →
        (∀ (τ : Matrix n n ℂ →L[ℂ] ℂ)
          (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ),
          AnalyticOnNhd ℂ (fderiv ℂ
          (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
          weightedWilsonActionC (Pi.single · 1) τ c
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o (D B))) -
          ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
            curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
            (ball 0 a)) ∧
        ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        (∀ τ : Matrix n n ℂ →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) →
          (∀ u, τ (star u) = star (τ u)) →
          ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
            HasFDerivAt (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
              weightedWilsonActionC (Pi.single · 1) τ
                (fun p ↦ if p.corners (Pi.single · 1) ⊆
                  (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
                (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                  (D B))) -
              ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
            ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : Matrix n n ℂ),
              ‖ℓ (ScaledSup.ofFun _ (Pi.single b u))‖ ≤
                ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖u‖)) ∧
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
          (∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹) ∧
          ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) →
            ‖f b‖ ≤ C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, hH, H⟩ :=
    exists_rate_norm_fderiv_linearizingMap_single_le_towerStepUnits (ι := ι)
      (A := Matrix n n ℂ) hL hrS hBS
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
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le_of_rate (ι := ι)
      (L := L) (n := n) hL hB₁ hδ₁ hKΔ hB₀ hδ₀ hH (half_pos hδ₀)
  obtain ⟨ρc, hρc, M, hM, η, hη, ϱc, Hc⟩ :=
    isLayeredChart_towerStepUnits_of_le (ι := ι) (Matrix n n ℂ) L hL hrS hBS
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
  refine ⟨min a₁ ac, lt_min ha₁ hac0, Cq + CR + Bt * CR * ac, by positivity,
    max (max ϱ₁ (max ϱ₂ ϱc)) 1, fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' Φ hΦ D hD ↦ ?_⟩
  have hϱ' : max ϱ₁ (max ϱ₂ ϱc) ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ1 : 1 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hch : IsLayeredChart Φ (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o) ρc M η := by
    rw [hΦ]
    exact Hc M₀ S hS ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ') N K Mc Ω hΩ hN
      o ho ho'
  refine ⟨fun τ c ↦ ?_, fun A' hA' r hr hgrad ↦ ?_⟩
  · refine (analyticOnNhd_fderiv_towerFlatAction_sub_of_isLayeredChart hch hD τ c).mono
      (ball_subset_ball ?_)
    rw [← hac]
    exact min_le_right _ _
  have hw0 := H₁ M₀ S hS ϱ ((le_max_left _ _).trans hϱ') N K Mc Ω hΩ hN o ho ho' Φ hΦ A'
    (hA'.trans_le (min_le_left _ _))
  rw [← hD] at hw0
  have hA2 : ‖A'‖ < min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) := by
    rw [← hac]
    exact hA'.trans_le (min_le_right _ _)
  obtain ⟨hfun, ℓ, f, hℓ, hf, hfb⟩ := HP ϱ
    (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ') N K Mc Ω hΩ o ho ho' Φ ρc M η hch
    D hD A' K₄ hK₄ hA2 hw0 Bp hBp ac Bc Bq hac hBc hBq Bt Cq CR hBt hCq hCR r hr hgrad
  refine ⟨hfun, ℓ, f, hℓ, hf, hfb, fun j hj b hb ↦ (hfb b).trans ?_⟩
  have hs : 0 < (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ :=
    inv_pos.2 (pow_pos (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K)
      (Ω := Ω) b.site) 3)
  have h0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hfb b)) hs
  calc (Cq + CR + Bt * CR * ac) * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹
      ≤ (Cq + CR + Bt * CR * ac) * r ^ 2 * ((L : ℝ) ^ 3 * (((L : ℝ) ^ j) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left (Multiscale.inv_layerScale_pow_three_le_of_endpoint hΩ hϱ1 hj
          hb) h0
    _ = (Cq + CR + Bt * CR * ac) * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by ring

end Step

section Sites

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- **A set of sites of a finite torus with a site inside and a site outside has a link entering
it**: for `y ∈ S` and `x ∉ S` there are a site `u ∉ S` and a direction `μ` with `u + e_μ ∈ S`, i.e.
the link `⟨u, μ⟩` has its base point outside `S` and its end point in `S`. Otherwise `S` is closed
under `v ↦ v - e_μ` for every `μ`, hence under subtracting every `Pi.single μ t` (`t = t.val · 1`
in `ZMod m`), hence `x = y - ∑_μ Pi.single μ ((y - x) μ) ∈ S`. -/
theorem exists_notMem_add_single_mem {m : ℕ} [NeZero m] {S : Finset (ι → ZMod m)}
    {y x : ι → ZMod m} (hy : y ∈ S) (hx : x ∉ S) :
    ∃ (u : ι → ZMod m) (μ : ι), u ∉ S ∧ u + Pi.single μ 1 ∈ S := by
  cases nonempty_fintype ι
  by_contra h
  have hstep : ∀ v ∈ S, ∀ μ : ι, v - Pi.single μ 1 ∈ S := by
    intro v hv μ
    by_contra hv'
    exact h ⟨v - Pi.single μ 1, μ, hv', by rwa [sub_add_cancel]⟩
  have hnat : ∀ k : ℕ, ∀ v ∈ S, ∀ μ : ι, v - Pi.single μ (k : ZMod m) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro v hv μ
      simpa using hv
    | succ k ih =>
      intro v hv μ
      have h1 := hstep _ (ih v hv μ) μ
      rwa [sub_sub, ← Pi.single_add, ← Nat.cast_succ] at h1
  have hall : ∀ v ∈ S, ∀ (μ : ι) (t : ZMod m), v - Pi.single μ t ∈ S := by
    intro v hv μ t
    have h1 := hnat t.val v hv μ
    rwa [ZMod.natCast_zmod_val] at h1
  have hsum : ∀ s : Finset ι, ∀ d : ι → ZMod m, y - ∑ μ ∈ s, Pi.single μ (d μ) ∈ S := by
    intro s d
    induction s using Finset.induction_on with
    | empty => simpa using hy
    | insert μ s hμ ih =>
      rw [Finset.sum_insert hμ, add_comm, ← sub_sub]
      exact hall _ ih μ (d μ)
  have h1 := hsum Finset.univ (y - x)
  rw [Finset.univ_sum_single, sub_sub_cancel] at h1
  exact hx h1

end Sites

section Member

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

open Classical in
/-- **Witness of the step instance at matrices with (97) at the end points, at the Lie mean `𝓜` of
CMP 109 (0.10), a member that is not the (0.4) average** (at a threshold `ω` of
`IsLieMeanThreshold`, which exists at every rank `n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed;
for `Ω₀` a proper subset of the torus `H` is that of the torus geometry and its identification with
the print's `H` for the sequence `{Ω_j}` is owed (Divergences E2-ROUTE); the §F use takes `Ω′₀` a
cube (F.md:51, :65). The
premises of
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits` are
met: a step `S` with the bundle and the agreement clause (CMP 98 (63), (89) with `𝓜` in place
of the printed average; a READING, not a printed object), and for EVERY `ϱ ≥ ϱ₀` the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside
`Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁`, retained rows on both levels, a complete axial order;
`N ≥ 4 d + 7` gives `3 ≤ N`), WITH A LINK OF `Ω₁` BY ITS END POINT ONLY (base point outside `Ω₁`,
end point in `Ω₁`: a bond of `Ω₁` in the print's sense, Introduction.md:13, that the base-point
form of (97) does not read; `exists_notMem_add_single_mem`), on which S2, (98) in functional form,
the kernel at `n⁻¹ tr` and (97) at the end points hold with the ONE radius and the ONE constant.
WHAT IT DOES NOT SHOW: that `S` differs from a step of (0.4) (not asserted); that `ℓ` or `f` is
nonzero, or that a bound is attained; on the entering link
the (97) clause is implied by the (98) clause (it adds the index set, not an estimate). The
constants are those of the step form: S4 is PART (a READING at a fixed group; PART against "depend
on d and L only"). -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_lieMean_separated
    [Nonempty ι] {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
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
          (∃ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            b.site ∉ Ω 1 ∧ b.target (Pi.single · 1) ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ Φ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →
            (j : Fin (1 + 1)) → retainedBonds L N 1 Ω j → Matrix n n ℂ,
          Φ = (fun (z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) (j : Fin (1 + 1))
              (c : retainedBonds L N 1 Ω j) ↦ -(Complex.I • localLog ℂ (Matrix n n ℂ)
                (towerStepUnits S (expField (ScaledSup.toFun z)) j c : Matrix n n ℂ))) →
        ∀ D : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) → (j : Fin (1 + 1)) →
            retainedBonds L N 1 Ω j → Matrix n n ℂ,
          D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
            (towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o) →
        (∀ (τ : Matrix n n ℂ →L[ℂ] ℂ)
          (c : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι → ℂ),
          AnalyticOnNhd ℂ (fderiv ℂ
          (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) ↦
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
        (∀ τ : Matrix n n ℂ →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) →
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
                ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖u‖)) ∧
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (D B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ v, ℓ v = ∑ b, (ScaledSup.toFun v b * f b).trace) ∧
          (∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹) ∧
          ∀ j ≤ 1, ∀ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            (b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) →
            ‖f b‖ ≤ C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨S, rS, BS, hS, hag⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isStepChart
  have hrS := hS.pos
  have hBS : 0 ≤ BS := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 ≤ M ∧ 0 < M := ⟨4, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hrS (hS.norm_le M hM.1)
  obtain ⟨a, ha, C, hC, ϱ₁, H⟩ :=
    exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_endpoint_towerStepUnits
      (ι := ι) (n := n) hL hrS hBS
  refine ⟨S, rS, BS, hS, hag, a, ha, C, hC, ϱ₁, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  have hN3 : 3 ≤ N := by
    by_contra h
    exact not_two_mul_coarsePlaquetteRadius_add_one_le ι L (by omega) hNg
  have hb : ∃ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
      b.site ∉ Ω 1 ∧ b.target (Pi.single · 1) ∈ Ω 1 := by
    obtain ⟨x, hx0⟩ := hx
    obtain ⟨y, hy1⟩ := hy
    have hx1 : x ∉ Ω 1 := fun h ↦ hx0 (hΩ.antitone 0 (by omega) h)
    obtain ⟨u, μ, hu, hu'⟩ := exists_notMem_add_single_mem hy1 hx1
    exact ⟨⟨u, μ⟩, hu, hu'⟩
  exact ⟨N, hN0, Ω, hΩ, hN3, hx, hz, hy, hb, hr0, hr1, o, ho, ho',
    H 3 S hS ϱ hϱ N 1 1 Ω hΩ hN3 o ho ho'⟩

end Member

end LatticeGauge
