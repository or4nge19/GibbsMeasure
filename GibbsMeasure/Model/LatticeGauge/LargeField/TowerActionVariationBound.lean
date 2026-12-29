/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionAnalytic

/-!
# CMP 102b Proposition 4 at the flat background: one guarded statement

T. Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:155–167), at the flat background (U₀ = 1),
the §F use of CMP 102b; the regular-background form is owed. WEAKER THAN THE PRINT IN THE
CONSTANTS (S4 COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only"):
`a`, `C` depend on `d`, `L` and `n`, the print's on `d` and `L` only (with the print's fixed
group, `n` fixed: a READING). THE DOMAIN (S1 PART): `n × n` complex matrix fields
(containing the `𝔤^c`-valued fields of the print), the ball (77) as hypotheses of the source
(layered norm `< a`, `‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`), the averaging of the tower is
`contourFamily` (CMP 109 (0.4)), and for `Ω₀` a proper subset of the torus `H` is that of the
torus geometry (Divergences E2-ROUTE).

Sentence table (D.md:155–167): S1 (the functional on `𝔤^c`-valued `A′` with (77), `ε₃ ≤ a₃`) PART;
S2 (the functional derivative is analytic on this space) COMPILED in the `fderiv` form on the
layered ball (`analyticOnNhd_fderiv_towerFlatAction_sub`); S3 (97) COMPILED per base point
(`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow`); S4 (`a₃`, `C₄` depend on `d` and `L`
only) COMPILED AT A FIXED GROUP (a READING); PART against "depend on d and L only"; S5 (98)
COMPILED (`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le`, `ε₃ ↦ r`; the
print's closed `≤ a₃` is the open ball of radius `a`, take `a₃ = a / 2`).

## Main statements

* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le`: S2, (98) and (97) in one
  statement, with one set of constants.
* `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_separated`: its instance on
  the separated two-layer sequence.
-/

@[expose] public section

open Finset Metric

namespace LatticeGauge

section Tower

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

open Classical in
/-- **CMP 102b Proposition 4 at the flat background, as one guarded statement** (D.md:155–167; at
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed).
WEAKER THAN THE PRINT IN THE CONSTANTS (S4 COMPILED AT A FIXED GROUP (a READING); PART against
"depend on d and L only"): `a`, `C` depend on `d`, `L` and `n` (the
constants of the (0.4) chart at `A = Matrix n n ℂ`, existential after `n`, and the factor `n` of
the trace pairing in the P6 step), the print's on `d` and `L` only; with the print's fixed group
(`n` fixed) they are constants of `d` and `L` — a READING. `ϱ₀` is the print's `R₁ M₁` of (1)
(Introduction.md:11–13), a standing hypothesis; `a`, `C` are chosen before `ϱ`. THE DOMAIN (S1
PART): `n × n` complex matrix fields (the print's take values in `𝔤^c`), the ball (77) as
hypotheses of the source. TWO READINGS (review RV117, finding 12): only the link-and-curl norm is
required below `a`, and the first differences enter through `r` with no smallness: a WEAKER
hypothesis than (77), hence a stronger statement there; the strict inequality of (97) is read as
non-strict (`≤`). Statement: there are `a > 0`, `C ≥ 0` and `ϱ₀` such that for every tower
with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀` and every complete axial
order, the functional `V(B) = 𝒜_c(B − H D(B)) − ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl B(p)²)` (the `V` of (80)
at `U₀ = 1`, `J = 0`; `D` the linearising map of (0.4), `H` the flat `H`) satisfies
* (S2) its derivative `fderiv ℂ V` is analytic on the layered ball of radius `a`;
* for every `A′` of the ball (77) (`‖A′‖ < a`, `‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`),
  `V` has at `A′` the derivative `ℓ δ = ∑_b tr (δ(b) f(b))` (Bałaban's `δV/δA′ = n f`) with
  (S5 = (98)) `‖f(b)‖ ≤ C r² ℓ(b)^{-3}` for every link and (S3 = (97))
  `‖f(b)‖ ≤ C r² (L^j)^{-3}` for every link with base point in `Ω_j`, `j ≤ K`.
Witness on a domain sequence with a non-vacuous separation and a proper first domain:
`exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_separated`. -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
          (ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a) ∧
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
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
          (∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹) ∧
          ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι, b.site ∈ Ω j →
            ‖f b‖ ≤ C * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a₁, ha₁, C, hC, ϱ₁, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le (ι := ι) (n := n) hL
  obtain ⟨a₃, ha₃, ϱ₃, HS⟩ :=
    analyticOnNhd_fderiv_towerFlatAction_sub (ι := ι) (A := Matrix n n ℂ) hL
  refine ⟨min a₁ a₃, lt_min ha₁ ha₃, C, hC, max ϱ₁ ϱ₃,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦ ⟨?_, fun A' hA' r hr hgrad ↦ ?_⟩⟩
  · have hS := HS ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho'
      ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
      (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
        then 1 else 0)
    beta_reduce at hS
    exact hS.mono (ball_subset_ball (min_le_right _ _))
  · obtain ⟨ℓ, f, hℓ, hf, hfb⟩ := H ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A'
      (hA'.trans_le (min_le_left _ _)) r hr hgrad
    refine ⟨ℓ, f, hℓ, hf, hfb, fun j hj b hb ↦ (hfb b).trans ?_⟩
    have hLj : (0 : ℝ) < (L : ℝ) ^ j :=
      pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) j
    have hle := Multiscale.pow_le_layerScale_of_mem (by omega : 1 ≤ L) hj hb
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hLj 3) (pow_le_pow_left₀ hLj.le hle 3))
      (mul_nonneg hC (sq_nonneg r))

open Classical in
/-- **Witness of** `exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside
`Ω₀`, so plaquettes leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site
of `Ω₀ ∖ Ω₁`; a site of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le_separated
    [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L 1 N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
          (ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω)) a) ∧
        ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N 1)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) →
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
          ∀ j ≤ 1, ∀ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι, b.site ∈ Ω j →
            ‖f b‖ ≤ C * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_analyticOnNhd_fderiv_towerFlatAction_sub_and_trace_norm_le (ι := ι)
      (n := n) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
