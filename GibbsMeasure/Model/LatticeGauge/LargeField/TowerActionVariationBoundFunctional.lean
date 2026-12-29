/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBoundFunctional
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionAnalytic

/-!
# CMP 102b Proposition 4 at the flat background, without the factor `n`: one guarded statement

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:155–167). A NEW statement alongside the r15
one (`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le`, not edited).
WEAKER THAN THE PRINT IN THE CONSTANTS (S4 COMPILED AT A FIXED GROUP (a READING); PART against
"depend on d and L only"): `a`, `C`, `ϱ₀` depend on `d`, `L` and on `n`
ONLY through the constants of the (0.4) chart at `A = Matrix n n ℂ`
(`towerFlatLinearizingMap_spec`: existential after the algebra; the chart radius is bounded by
the radius of the local logarithm `localLog ℂ A`, a choice of the inverse function theorem, so no
lower bound uniform in `n` is provable for that definition); no explicit factor `n`; uniform in
the trace. The print's constants depend on `d` and `L` (its group is fixed: with `n` fixed they
are constants of `d` and `L`, a READING). THE DOMAIN (S1 PART): `n × n` complex matrix fields (the
print's take values in `𝔤^c`), the ball (77) as hypotheses of the source (layered norm `< a`,
`‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`), the averaging of the tower is `contourFamily`
(CMP 109 (0.4)), and for `Ω₀` a proper subset of the torus `H` is that of the torus geometry
(Divergences E2-ROUTE).

* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le`: S2 for every trace, (98)
  in functional form for every trace, (98) and (97) for the bonds of `Ω_j` (either end point) on
  the kernel at `τ = n⁻¹ tr`, one set of constants;
* `…_separated`: its witness on a domain sequence with a non-vacuous separation.
-/

@[expose] public section

open Finset Metric

namespace LatticeGauge

section Tower

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

open Classical in
/-- **CMP 102b Proposition 4 at the flat background without the factor `n`, as one guarded
statement** (D.md:155–167; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed). WEAKER THAN THE PRINT IN THE CONSTANTS (S4 COMPILED AT A FIXED
GROUP (a READING); PART against "depend on d and L only"): `a`, `C`, `ϱ₀`
depend on `d`, `L` and on `n` ONLY through the constants of the (0.4) chart at
`A = Matrix n n ℂ` (`towerFlatLinearizingMap_spec`, existential after the algebra; its radius is
bounded by the radius of `localLog ℂ (Matrix n n ℂ)`, a choice of the inverse function theorem);
they do not depend on the trace and carry no explicit factor `n` (the r15 statement
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le` has `C = 2 C₁ + n B₆ C₁ a₆`);
the print's depend on `d` and `L` only (with the print's fixed group, `n` fixed: a READING); `C L³`
stands for the print's `C₄` in (97). `ϱ₀` is the print's `R₁ M₁` of (1) (Introduction.md:11–13),
raised to at least `1`. THE DOMAIN (S1 PART): `n × n` complex matrix fields, the ball (77) as
hypotheses of the source. TWO READINGS (review RV117, finding 12): only the link-and-curl norm is
required below `a`, and the first differences enter through `r` with no smallness: a WEAKER
hypothesis than (77), hence a stronger statement there; the strict inequality of (97) is read as
non-strict (`≤`). Statement: there are `a > 0`, `C ≥ 0` and `ϱ₀` such that for every tower
with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀` and every complete axial
order, with `V_τ(B) = 𝒜_c(B − H D(B)) − ½ ∑_{p ⊂ Ω₀} τ (curl B(p)²)` (the `V` of (80) at `U₀ = 1`,
`J = 0`; `D` of (0.4), `H` the flat `H`):
* (S2) for every `τ`, `fderiv ℂ V_τ` is analytic on the layered ball of radius `a`;
* for every `A′` of the ball (77): (S5 = (98), functional) for every trace `τ`, `V_τ` has at `A′`
  a derivative with `‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖u‖`; and at `τ = n⁻¹ tr` the derivative is
  `ℓ δ = ∑_b tr (δ(b) f(b))` (Bałaban's `δV/δA′ = n f`) with (S5 = (98)) `‖f(b)‖ ≤ C r² ℓ(b)^{-3}`
  for every link and (S3 = (97)) `‖f(b)‖ ≤ C L³ r² (L^j)^{-3}` for every link with AT LEAST ONE
  end point in `Ω_j`, `j ≤ K` (the print's bonds of `Ω_j`, Introduction.md:13).
Sentence table: lane BAL-P4 r16 `rv-slice.md`. Witness on a domain sequence with a non-vacuous
separation and a proper first domain:
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_separated`. -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        (∀ τ : Matrix n n ℂ →L[ℂ] ℂ,
          AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
          (ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a)) ∧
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
                  (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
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
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
          (∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹) ∧
          ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) →
            ‖f b‖ ≤ C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a₁, ha₁, C, hC, ϱ₁, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le (ι := ι) (n := n) hL
  obtain ⟨a₃, ha₃, ϱ₃, HS⟩ :=
    analyticOnNhd_fderiv_towerFlatAction_sub (ι := ι) (A := Matrix n n ℂ) hL
  refine ⟨min a₁ a₃, lt_min ha₁ ha₃, C, hC, max (max ϱ₁ ϱ₃) 1,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦ ⟨fun τ ↦ ?_, fun A' hA' r hr hgrad ↦ ?_⟩⟩
  · have hS := HS ϱ ((le_max_right _ _).trans ((le_max_left _ _).trans hϱ)) N K Mc Ω hΩ hN o
      ho ho' τ
      (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then 1 else 0)
    beta_reduce at hS
    exact hS.mono (ball_subset_ball (min_le_right _ _))
  · obtain ⟨hfun, ℓ, f, hℓ, hf, hfb⟩ := H ϱ ((le_max_left _ _).trans ((le_max_left _ _).trans hϱ))
      N K Mc Ω hΩ hN o ho ho' A' (hA'.trans_le (min_le_left _ _)) r hr hgrad
    refine ⟨hfun, ℓ, f, hℓ, hf, hfb, fun j hj b hb ↦ (hfb b).trans ?_⟩
    calc C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹
        ≤ C * r ^ 2 * ((L : ℝ) ^ 3 * (((L : ℝ) ^ j) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (Multiscale.inv_layerScale_pow_three_le_of_endpoint hΩ
            ((le_max_right _ _).trans hϱ) hj hb) (mul_nonneg hC (sq_nonneg r))
      _ = C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by ring

open Classical in
/-- **Witness of** `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, so plaquettes
leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site of `Ω₀ ∖ Ω₁`; a site
of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le_separated
    [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        (∀ τ : Matrix n n ℂ →L[ℂ] ℂ,
          AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L 1 N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
          (ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) a)) ∧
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
                  (towerFlatLinearizingMap (Matrix n n ℂ) L 1 N Ω o B))) -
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
                (towerFlatLinearizingMap (Matrix n n ℂ) L 1 N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
          (∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹) ∧
          ∀ j ≤ 1, ∀ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            (b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) →
            ‖f b‖ ≤ C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_norm_single_le (ι := ι)
      (n := n) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
