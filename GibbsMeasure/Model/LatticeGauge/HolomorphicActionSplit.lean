/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCubicTerm

/-!
# The holomorphic Wilson action at the flat background, split by degree

T. Bałaban, CMP 102 (1985) 277, (24)–(26), (31), (39) (B.md:23–35, :65, :129), for `A` in the
complexified Lie algebra (B.md:61; Proposition 4, D.md:157): at `U₀ = 1` the action of
`exp (i Z)` is the quadratic form `½ ⟨Z, ∂*∂ Z⟩` plus the cubic part plus the remainder of degree
`≥ 4`, EXACTLY, for every complex field `Z` and every plaquette weight `c`:

* `map_covPathGens_one_eq_pathGens`, `sum_covPathGens_one_eq_curlC`: at the flat background the
  covariant generators of a word are the step generators without the factor `i`, and their sum
  around a plaquette is the curl `F_p = curlC e Z p`;
* `weightedWilsonActionC_one_eq_sub_cubic_sub_quartic` (**the complex split**):
  `𝒜(Z) = Σ_p c_p τ (F_p²)/2 − Σ_p c_p ½ (τ ((T₄ − T₃)(y_p)) + τ ((T₄ − T₃)(y′_p)))
  − Σ_p c_p ½ (τ (R₄(y_p) W_p) + τ (W_p⁻¹ R₄(y′_p)))`, `y = i g`, `y′ = −i g^{rev}`, `g` the
  covariant generators of `Z` on `∂p` at `W = 1`, `W_p = 1`, `R₄ = ∏ exp − T₄`: the degrees `0`
  and `1` cancel, the degree-`2` part is `½ τ (F_p²)` (`trace_expProdDeriv₂_complex`). The cubic
  part is the holomorphic flat cubic of `HolomorphicRemainderHessian` (P5c bounds its
  derivative), the quartic part is the half-sum of `HolomorphicQuarticGradient` (P5b).

With `τ = n⁻¹ tr` and `c` the indicator of the plaquettes contained in `Ω₀`, the first sum is the
printed `½ ⟨Z, ∂*∂ Z⟩` restricted to `Ω₀` (the `Δ₁^c` of the flat tier). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

section Split

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] (e : ι → X)

/-- **At the flat background the covariant generators are the step generators without `i`**:
`i • covPathGens e 1 h x w = pathGens e h x w`. -/
theorem map_covPathGens_one_eq_pathGens (h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    (covPathGens e (1 : LatticeLink X ι → unitary A) h x w).map (Complex.I • ·) =
      pathGens e h x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [covPathGens_cons, pathGens_cons, List.map_cons, List.map_map]
    congr 1
    · obtain ⟨μ, _ | _⟩ := s
      · simp [covStepGen_unitary, stepGen, unitaryConj_one_apply]
      · simp [covStepGen_unitary, stepGen]
    · rw [← ih]
      refine List.map_congr_left fun a _ ↦ ?_
      simp [stepTransport, unitaryConj_one_apply]

variable [LinearOrder ι]

/-- **The covariant generators around a plaquette sum to the curl** at the flat background:
`Σ covPathGens e 1 Z (∂p) = F_p = curlC e Z p`. -/
theorem sum_covPathGens_one_eq_curlC (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    (covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site (squareWord p)).sum =
      curlC e Z p := by
  rw [curlC_eq_pathGens]
  change _ = -(Complex.I • (pathGens e Z p.site (squareWord p)).sum)
  rw [← map_covPathGens_one_eq_pathGens, ← List.smul_sum, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg]

variable [Fintype X] [Fintype ι]

/-- **The complex split of the holomorphic Wilson action at the flat background** (CMP 102b
(24)–(26), (31), (39) at `U₀ = 1`, for `A` in the complexified algebra; at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): for a trace `τ`, plaquette
weights `c` and EVERY complex field `Z`,
`𝒜(Z) = Σ_p c_p τ (F_p²)/2 − Σ_p c_p ½ (τ ((T₄ − T₃)(y_p)) + τ ((T₄ − T₃)(y′_p)))
− Σ_p c_p ½ (τ (R₄(y_p) W_p) + τ (W_p⁻¹ R₄(y′_p)))`, `𝒜 = weightedWilsonActionC e τ c 1`,
`F_p = curlC e Z p`, `y = i g`, `y′ = −i g^{rev}`, `g = covPathGens e 1 Z (∂p)`, `W_p = 1`. An
identity, not a bound: the quadratic form, the cubic part (`(39)`'s first term together with the
cubic terms of `V₀′` at `U₀ = 1`, which vanish there) and the remainder of degree `≥ 4` (the part
`V₀′` of (39)–(40) at `U₀ = 1`). -/
theorem weightedWilsonActionC_one_eq_sub_cubic_sub_quartic {Γ : Type*} [Group Γ]
    [MulAction Γ A] [IsScalarTower Γ A A] (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : LatticePlaquette X ι → ℂ) (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) Z =
      ∑ p, c p * (τ (curlC e Z p * curlC e Z p) / 2) -
      ∑ p, c p * ((2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
            (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
              ((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
                (squareWord p)).map (Complex.I • ·))) +
          τ (List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
              ((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·))))) -
      ∑ p, c p * ((2 : ℂ)⁻¹ *
        (τ (((((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
            (squareWord p)).map (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
                (squareWord p)).map (Complex.I • ·))) *
            ((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p)⁻¹ : unitary A) : A) *
            ((((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) := by
  rw [weightedWilsonActionC_flat, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sub, ← mul_sub]
  congr 1
  obtain ⟨g, hg⟩ : ∃ g : List A,
      g = covPathGens e (1 : LatticeLink X ι → unitary A) Z p.site (squareWord p) := ⟨_, rfl⟩
  rw [← hg]
  have hsplit := trace_plaquetteHolonomy_expField_smul_add_inv_eq e τ
    (1 : LatticeLink X ι → unitary A) Z 1 p (y := g.map (Complex.I • ·))
    (y' := g.reverse.map ((-Complex.I) • ·)) (by rw [hg]; rfl) (by rw [hg]; rfl)
  have hW : expField ((1 : ℝ) • Z) * (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) =
      expField Z := by
    have h1 : (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) = 1 :=
      funext fun l ↦ by simp
    rw [one_smul, h1, mul_one]
  have hP : ((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p : unitary A) : A) = 1 := by
    rw [plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_one]
    rfl
  have hP' : (((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p)⁻¹ : unitary A) : A) =
      1 := by
    rw [plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_one, inv_one]
    rfl
  rw [hW, hP, hP'] at hsplit
  rw [hP, hP']
  simp only [mul_one, one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Complex.ofReal_one, one_pow, one_smul, List.map_id', Nat.reduceAdd] at hsplit
  simp only [mul_one, one_mul]
  -- the degrees `0`, `1`, `2`
  have hs2 (a : A) : τ ((2 : ℝ)⁻¹ • a) = (2 : ℂ)⁻¹ * τ a := by
    rw [ContinuousLinearMap.map_smul_of_tower, Complex.real_smul]
    push_cast
    ring
  have hsum : (g.map (Complex.I • ·)).sum = Complex.I • curlC e Z p := by
    rw [← List.smul_sum, hg, sum_covPathGens_one_eq_curlC]
  have hsum' : (g.reverse.map ((-Complex.I) • ·)).sum = -(Complex.I • curlC e Z p) := by
    rw [← List.smul_sum, List.sum_reverse, hg, sum_covPathGens_one_eq_curlC, neg_smul]
  have h0 (y : List A) : τ (List.expProdTaylor 1 y - List.expProdTaylor 0 y) = τ 1 := by
    rw [List.expProdTaylor_one, List.expProdTaylor_zero, sub_zero]
  have h1 (y : List A) : τ (List.expProdTaylor 2 y - List.expProdTaylor 1 y) = τ y.sum := by
    rw [List.expProdTaylor_two, List.expProdTaylor_one, add_sub_cancel_left]
  have h2 (y : List A) : τ (List.expProdTaylor 3 y - List.expProdTaylor 2 y) =
      (2 : ℂ)⁻¹ * τ (y.sum * y.sum) := by
    rw [List.expProdTaylor_three, List.expProdTaylor_two, add_sub_cancel_left, hs2,
      trace_expProdDeriv₂_complex τ hτ]
  have hF : τ ((Complex.I • curlC e Z p) * (Complex.I • curlC e Z p)) =
      -τ (curlC e Z p * curlC e Z p) := by
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, map_neg]
  have hF' : τ (-(Complex.I • curlC e Z p) * -(Complex.I • curlC e Z p)) =
      -τ (curlC e Z p * curlC e Z p) := by
    rw [neg_mul_neg, hF]
  rw [h0, h0, h1, h1, h2, h2, hsum, hsum', hF, hF', map_neg, add_neg_cancel] at hsplit
  rw [hsplit]
  ring

end Split

end LatticeGauge
