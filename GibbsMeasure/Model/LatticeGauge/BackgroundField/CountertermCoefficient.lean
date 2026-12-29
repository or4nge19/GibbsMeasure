/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.WeightedWilson
public import GibbsMeasure.Model.LatticeGauge.Abelian.CutoffPotential

/-!
# The coefficient of the diagonal counterterm family through the background field

[CA] Lemma 10.4:lem-coefficient-bounds (iii), `r = r′ = 3`, on the torus `(ℤ/L^k N)^ι`, beyond the
Abelian first order. Let `Z` be any background map in the exponential coordinates of the fine
field, analytic at `0` with `Z 0 = 0` (the background `U_k = exp (i Z(V))` of coarse data `V`),
and let `u` be a direction whose linearised background `Z′(0) u` is colour-diagonal,
`r(l) T`, with `r` the Abelian background of the cut-off constant curvature `f`: a minimiser of
`‖curl x‖²` under the double-contour constraint `Q_W x = Q_W A₀`, `A₀ = cutoffPotential y₀ f D`.
Then the second derivative at `0` of the counterterm family `A³(c, exp (i Z(·)))`, `c` a real
weight supported within `D / 2` of `y₀`, satisfies
`|∂²_u A³ - τ (T²) ∑_p c(p) f(p)²| ≤ |τ (T²)| (∑ |c|) ε (2F + ε)`,
`ε = (6 d + 3) F ∑_{m < k} K e^{-β (D/2) / L^m}`
(`exists_norm_hessian_weightedWilsonActionC_comp_sub_le`).

The second-order part of the non-Abelian background drops out exactly (the flat field is critical
for the plaquette action, `fderiv_fderiv_weightedWilsonActionC_comp_apply_self`); the quadratic
part of the plaquette action is the trace of the square of the curl (`wilsonSecond_eq`); in a
colour-diagonal direction it is the Abelian quadratic form (`sum_mul_trace_curlC_sq_smul_const`),
which is the Abelian evaluation (`exists_abs_sum_mul_curl_sq_sub_le_of_isMin_cutoffPotential`).

**The input that stays a hypothesis of the statement** is the identification of the linearised
background: `Z′(0) u = r T`. For one averaging step it is the carrier's
`IsBackgroundFieldChart.fderiv_eq_abelianBackground` (the Abelian minimiser of the linear average);
for `k` steps it is the linearisation of the `k`-step background field, whose object is the
minimiser `U_k(V)` of CMP 102b Theorem 1 on `k` levels (register HT-C).
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ} [NeZero L]

/-- **The coefficient of `A³` through the background field, on the torus**: for any background map
`Z` analytic at `0` with `Z 0 = 0` and a direction `u` whose linearised background is `r T`, `r`
the Abelian background of the cut-off constant curvature `f` around `y₀`, the Hessian of the
counterterm family of a real weight `c` supported within `D/2` of `y₀` is `τ (T²) ∑ c f²` up to
`|τ (T²)| (∑ |c|) ε (2F + ε)`. -/
theorem exists_norm_hessian_weightedWilsonActionC_comp_sub_le (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (y₀ : ι → ZMod (LatticeGauge.towerSize L N k))
      (c : LatticePlaquette (ι → ZMod (LatticeGauge.towerSize L N k)) ι → ℝ), (∀ μ ν, |f μ ν| ≤ F) →
      1 ≤ D →
      2 * (Fintype.card ι * (3 * D) + 2) ≤ LatticeGauge.towerSize L N k →
      (∀ p, c p ≠ 0 → torusDist p.site y₀ ≤ D / 2) →
      ∀ r : LatticeLink (ι → ZMod (LatticeGauge.towerSize L N k)) ι → ℝ,
        Abelian.iterBlockAverage L N k r =
          Abelian.iterBlockAverage L N k (Abelian.cutoffPotential y₀ f D) →
        (∀ x, Abelian.iterBlockAverage L N k x =
            Abelian.iterBlockAverage L N k (Abelian.cutoffPotential y₀ f D) →
          ∑ q, Abelian.curl (Pi.single · 1) r q ^ 2 ≤
            ∑ q, Abelian.curl (Pi.single · 1) x q ^ 2) →
        ∀ (Z : (LatticeLink (ι → ZMod (LatticeGauge.towerSize L N k)) ι → A) →
            LatticeLink (ι → ZMod (LatticeGauge.towerSize L N k)) ι → A), AnalyticAt ℂ Z 0 →
          Z 0 = 0 →
        ∀ (u : LatticeLink (ι → ZMod (LatticeGauge.towerSize L N k)) ι → A) (T : A),
          fderiv ℂ Z 0 u = (fun l ↦ (r l : ℂ) • T) →
          ‖fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Γ := unitary A) (Pi.single · 1) τ
              (fun p ↦ (c p : ℂ)) 1 ∘ Z)) 0 u u -
            τ (T * T) * ((∑ p, c p * f p.dir1 p.dir2 ^ 2 : ℝ) : ℂ)‖ ≤
            ‖τ (T * T)‖ * ((∑ p, |c p|) * ((6 * Fintype.card ι + 3) * F *
              ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m))) *
              (2 * F + (6 * Fintype.card ι + 3) * F *
                ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)))) := by
  obtain ⟨K, β, hK, hβ, h⟩ :=
    Abelian.exists_abs_sum_mul_curl_sq_sub_le_of_isMin_cutoffPotential (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D y₀ c hF hD hn hc r hr hmin Z hZ hZ0 u T hu ↦ ?_⟩
  have hab := h k N f F D y₀ c hF hD hn hc r hr hmin
  rw [fderiv_fderiv_weightedWilsonActionC_comp_apply_self _ τ hτ _ hZ hZ0, hu,
    sum_mul_trace_curlC_sq_smul_const, ← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : ∑ p, (c p : ℂ) * ((Abelian.curl (Pi.single · 1) r p ^ 2 : ℝ) : ℂ) -
      ((∑ p, c p * f p.dir1 p.dir2 ^ 2 : ℝ) : ℂ) =
      ((∑ p, c p * Abelian.curl (Pi.single · 1) r p ^ 2 - ∑ p, c p * f p.dir1 p.dir2 ^ 2 : ℝ) :
        ℂ) := by
    push_cast
    rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact hab

end LatticeGauge
