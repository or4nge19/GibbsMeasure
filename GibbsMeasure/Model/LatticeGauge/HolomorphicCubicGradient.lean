/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderHessian
public import GibbsMeasure.Model.LatticeGauge.BackgroundCubicCurl
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.CubicPolarization

/-!
# The first derivative of the holomorphic flat cubic at complex fields, on a local stencil

The cubic part of the plaquette action at complex fields (T. Bałaban, CMP 102 (1985) 277,
(91)–(96), D.md:117–153, journal p. 292: the terms "connected with the first expression on the
right-hand side of the equality (39)", whose derivatives the print estimates by
`O(1) |∇A′| |A′|`), as the whole degree-three part
`F(Z) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y_p)) + τ ((T₄ - T₃)(y′_p)))`, `y = i Γ(Z)`, `y′ = -i Γ(Z)^rev`
(`Γ = covPathGens`), of the holomorphic half-sum of the plaquette terms
(`weightedWilsonActionC_one_eq_sub_cubic_sub_quartic`). At the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed. The statements hold at every unitary
background `W` and every plaquette set `P` (GENERALISATION; the flat case is `W = 1`).

* `unitaryConj_coe_realPart`, `norm_unitaryConj_realPart_smul_sub_le`: the Hermitian part of a
  complex multiple `c Z` of a field has its stencil quantities (values and covariant first
  differences) at most `‖c‖` times those of `Z`;
* `norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_selfAdjoint`: at a Hermitian field and a
  Hermitian direction the complex derivative of `F` is the real derivative of the flat-trace cubic
  (`halfSum_flatCubicTerm_eq_re`), bounded by the Hermitian stencil bound
  `abs_deriv_flatCubicTerm_single_le_of_stencil` at `Re τ` and the seminorm `‖τ‖ ‖·‖`;
* `norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_stencil` (**the complex stencil bound**): at
  every complex field `Z` with `‖Z‖ ≤ a` on the links, first differences `≤ g`, holonomy defect
  `≤ δ` on the plaquettes of `P` through `b = (x, μ)` and the pair condition,
  `‖DF(Z)[z δ_b]‖ ≤ 8 ‖τ‖ ‖z‖ ((d - 1)(20 a g + 2 g² + 32 δ a²) + 6 a² β)`, `β` the boundary term
  of the Hermitian bound. ROUTE NOTE (polarisation): `F` is a `ℂ`-homogeneous cubic
  (`sum_halfSum_flatCubicTerm_smul`), so
  `DF(X + i Y) w = DF(X) w - DF(Y) w + (i/2)(DF(X + Y) w - DF(X - Y) w)`
  (`fderiv_add_I_smul_apply_of_homogeneous`) with the Hermitian fields `X = ℜ Z`,
  `Y = ℜ (-i Z)`, `X ± Y = ℜ ((1 ∓ i) Z)`; the bound is quadratic in `(a, g)`, so the factor is
  `1 + 1 + ½ (2 + 2) = 4`, and `z = ℜ z + i ℑ z` doubles it;
* `norm_deriv_sum_halfSum_flatCubicTerm_single_le_of_stencil`: the same along the real line
  `t ↦ F(Z + t z δ_b)` (the form of P5b).
-/

@[expose] public section

open NormedSpace ComplexStarModule

namespace LatticeGauge

section Complex

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- Conjugation by a unitary commutes with the Hermitian part:
`u (ℜ a) u⋆ = ℜ (u a u⋆)`. -/
theorem unitaryConj_coe_realPart (u : unitary A) (a : A) :
    unitaryConj u ((ℜ a : selfAdjoint A) : A) = ((ℜ (unitaryConj u a) : selfAdjoint A) : A) := by
  have hs : unitaryConj u (star a) = star (unitaryConj u a) := by
    simp only [unitaryConj_apply, star_mul, star_star, mul_assoc]
  rw [realPart_apply_coe, realPart_apply_coe, map_smul, map_add, hs]

/-- **The covariant difference of Hermitian parts of a complex multiple**:
`‖u ℜ(c a) u⋆ - ℜ(c b)‖ ≤ ‖c‖ ‖u a u⋆ - b‖`. -/
theorem norm_unitaryConj_realPart_smul_sub_le (u : unitary A) (c : ℂ) (a b : A) :
    ‖unitaryConj u ((ℜ (c • a) : selfAdjoint A) : A) - ((ℜ (c • b) : selfAdjoint A) : A)‖ ≤
      ‖c‖ * ‖unitaryConj u a - b‖ := by
  rw [unitaryConj_coe_realPart, unitaryConj_smul_complex, ← AddSubgroup.coe_sub, ← map_sub,
    ← smul_sub]
  exact (realPart.norm_le _).trans (norm_smul c (unitaryConj u a - b)).le

/-- **The holomorphic flat cubic at a Hermitian field, in a Hermitian direction** (at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; any unitary `W`):
for a trace `τ` (`τ (a b) = τ (b a)`) with `τ (a⋆) = (τ a)⋆`, under the hypotheses of
`abs_deriv_flatCubicTerm_single_le_of_stencil`, the complex derivative of
`F(V) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y_p)) + τ ((T₄ - T₃)(y′_p)))` at `Y` in the direction `w δ_b`,
`b = (x, μ)`, has norm at most
`‖τ‖ ‖w‖ ((d - 1)(20 a g + 2 g² + 32 δ a²) + 6 a² β)`. Proof: along the real line through `Y`
in the direction `w δ_b`, `F` is the real flat-trace cubic at `Re τ`
(`halfSum_flatCubicTerm_eq_re`), whose derivative is bounded by
`abs_deriv_flatCubicTerm_single_le_of_stencil` with the seminorm `‖τ‖ ‖·‖`. -/
theorem norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_selfAdjoint [Finite X]
    [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    (hτs : ∀ u, τ (star u) = star (τ u)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a)
    (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ r ∈ curlIncrements e W Y p, ‖r‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : A)‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : A)‖ ≤ g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖(Y ⟨x, μ⟩ : A)‖ ≤ a ∧ ‖(Y ⟨x, ν⟩ : A)‖ ≤ a ∧ ‖(Y ⟨x - e ν, μ⟩ : A)‖ ≤ a ∧
      ‖(Y ⟨x - e ν, ν⟩ : A)‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : A)‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : A)‖ ≤ g)
    (w : selfAdjoint A) :
    ‖fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))
        (fun l ↦ (Y l : A)) (Pi.single ⟨x, μ⟩ (w : A))‖ ≤
      ‖τ‖ * ‖(w : A)‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) +
        6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
          symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := by
  cases nonempty_fintype X
  obtain ⟨F, hF⟩ : ∃ F : (LatticeLink X ι → A) → ℂ, F = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))) := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨τr, hτr⟩ : ∃ τr : A →L[ℝ] ℝ, ∀ u, τr u = (τ u).re :=
    ⟨Complex.reCLM.comp (τ.restrictScalars ℝ), fun u ↦ rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Seminorm ℂ A, ∀ u, ν u = ‖τ‖ * ‖u‖ :=
    ⟨‖τ‖₊ • normSeminorm ℂ A, fun u ↦ by
      rw [_root_.smul_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul, coe_nnnorm]⟩
  have hνc : Continuous ν := by
    have h : (ν : A → ℝ) = fun u ↦ ‖τ‖ * ‖u‖ := funext hν
    rw [h]
    exact continuous_const.mul continuous_norm
  have hH := abs_deriv_flatCubicTerm_single_le_of_stencil e W hνc
    (fun u v ↦ by
      rw [hν, hν]
      calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖u‖ * (‖τ‖ * ‖v‖) := by ring)
    (fun u v ↦ by
      rw [hν, hν]
      calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖τ‖ * ‖u‖ * ‖v‖ := by ring)
    τr (fun u v ↦ by rw [hτr, hτr, hτ])
    (fun u ↦ by rw [hτr, hτr, hτs, Complex.star_def, Complex.conj_re])
    (fun u ↦ by
      rw [hτr, hν]
      exact (Complex.abs_re_le_norm _).trans (τ.le_opNorm u))
    P Y x μ ha0 hg0 hδ0 ha hg hδ hpair w
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t : ℝ ↦ ∑ p ∈ P, τr
      (List.expProdTaylor 4 (backgroundGenerators e W
          (Y + t • (Pi.single ⟨x, μ⟩ w : LatticeLink X ι → selfAdjoint A)) p.site
            (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
              (Y + t • (Pi.single ⟨x, μ⟩ w : LatticeLink X ι → selfAdjoint A)) p.site
                (squareWord p))) := ⟨_, rfl⟩
  rw [← hG, hν] at hH
  have hFd : Differentiable ℂ F := by
    rw [hF]
    exact (contDiff_sum_halfSum_flatCubicTerm e W (k := 1) τ P).differentiable one_ne_zero
  have hcoe : ∀ t : ℝ, (fun l ↦ (Y l : A)) + t • (Pi.single ⟨x, μ⟩ (w : A) :
      LatticeLink X ι → A) = fun l ↦ (((Y + t •
        (Pi.single ⟨x, μ⟩ w : LatticeLink X ι → selfAdjoint A)) l : selfAdjoint A) : A) := by
    intro t
    funext l
    by_cases hl : l = ⟨x, μ⟩
    · subst hl
      simp
    · simp [hl]
  have hval : (fun t : ℝ ↦ F ((fun l ↦ (Y l : A)) + t • (Pi.single ⟨x, μ⟩ (w : A) :
      LatticeLink X ι → A))) = fun t ↦ ((G t : ℝ) : ℂ) := by
    funext t
    rw [hcoe t, hG]
    simp only [hF]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hτr]
    exact halfSum_flatCubicTerm_eq_re e W τ hτs
      (Y + t • (Pi.single ⟨x, μ⟩ w : LatticeLink X ι → selfAdjoint A)) p rfl rfl
  have hD := hasDerivAt_add_real_smul_of_differentiableAt (hFd (fun l ↦ (Y l : A)))
    (Pi.single ⟨x, μ⟩ (w : A) : LatticeLink X ι → A)
  rw [hval] at hD
  have hGd : HasDerivAt G (fderiv ℂ F (fun l ↦ (Y l : A)) (Pi.single ⟨x, μ⟩ (w : A))).re 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD
    have hfun : (Complex.reCLM ∘ fun t ↦ ((G t : ℝ) : ℂ)) = G := by
      funext t
      simp
    rw [hfun] at h
    exact h
  have hre := hD.unique hGd.ofReal_comp
  rw [hre, Complex.norm_real, Real.norm_eq_abs, ← hGd.deriv]
  exact hH

/-- **The complex stencil bound for the holomorphic flat cubic** (CMP 102b P5c at host level: the
derivative of the cubic part of the action per link, at complex fields; at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; every unitary `W` and
every plaquette set `P`, a GENERALISATION): for a trace `τ` with `τ (a⋆) = (τ a)⋆`, a complex
field `Z` with `‖Z(l)‖ ≤ a` on the links of the plaquettes of `P` through `b = (x, μ)`, covariant
first differences `≤ g` there, holonomy defect `‖W_p - 1‖ ≤ δ` and the pair condition of
`abs_deriv_flatCubicTerm_single_le_of_stencil`, the derivative of
`F(V) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y_p)) + τ ((T₄ - T₃)(y′_p)))` at `Z` in the direction `z δ_b`
has norm at most `8 ‖τ‖ ‖z‖ ((d - 1)(20 a g + 2 g² + 32 δ a²) + 6 a² β)`, `β` the boundary term
(zero when `P` contains every plaquette through `b` and its neighbours in each plane). ROUTE NOTE:
polarisation (`fderiv_add_I_smul_apply_of_homogeneous`, `sum_halfSum_flatCubicTerm_smul`) over
the Hermitian fields `ℜ (c Z)`, `c ∈ {1, -i, 1 - i, 1 + i}`
(`norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_selfAdjoint` at `(‖c‖ a, ‖c‖ g, δ)`). -/
theorem norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_stencil [Finite X] [DecidableEq X]
    [Fintype ι] (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    (hτs : ∀ u, τ (star u) = star (τ u)) (P : Finset (LatticePlaquette X ι))
    (Z : LatticeLink X ι → A) (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a) (hg0 : 0 ≤ g)
    (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Z ⟨p.site + e p.dir1, p.dir2⟩) - Z ⟨p.site, p.dir2⟩‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Z ⟨p.site + e p.dir2, p.dir1⟩) - Z ⟨p.site, p.dir1⟩‖ ≤
          g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖Z ⟨x, μ⟩‖ ≤ a ∧ ‖Z ⟨x, ν⟩‖ ≤ a ∧ ‖Z ⟨x - e ν, μ⟩‖ ≤ a ∧ ‖Z ⟨x - e ν, ν⟩‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Z ⟨x + e μ, ν⟩) - Z ⟨x, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Z ⟨x + e ν, μ⟩) - Z ⟨x, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Z ⟨x - e ν + e μ, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, μ⟩) - Z ⟨x - e ν, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g)
    (z : A) :
    ‖fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))
        Z (Pi.single ⟨x, μ⟩ z)‖ ≤
      8 * ‖τ‖ * ‖z‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) +
        6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
          symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := by
  cases nonempty_fintype X
  obtain ⟨F, hF⟩ : ∃ F : (LatticeLink X ι → A) → ℂ, F = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (V)
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))) := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = (((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) +
        6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
          symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := ⟨_, rfl⟩
  rw [← hBd]
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]
    positivity
  -- the bound at the Hermitian part of `c Z`, in a Hermitian direction
  have hre : ∀ (c : ℂ) (U : LatticeLink X ι → A), (∀ l, U l = ((ℜ (c • Z l) : selfAdjoint A) : A)) →
      ∀ w : selfAdjoint A,
        ‖fderiv ℂ F U (Pi.single ⟨x, μ⟩ (w : A))‖ ≤ ‖c‖ ^ 2 * (‖τ‖ * ‖(w : A)‖ * Bd) := by
    intro c U hU w
    have hUe : U = fun l ↦ ((ℜ (c • Z l) : selfAdjoint A) : A) := funext hU
    have hlink : ∀ l, ‖((ℜ (c • Z l) : selfAdjoint A) : A)‖ ≤ ‖c‖ * ‖Z l‖ := fun l ↦
      (realPart.norm_le _).trans (norm_smul c (Z l)).le
    have hdiff : ∀ (u : unitary A) (l l' : LatticeLink X ι),
        ‖unitaryConj u ((ℜ (c • Z l) : selfAdjoint A) : A) - ((ℜ (c • Z l') : selfAdjoint A) : A)‖
          ≤ ‖c‖ * ‖unitaryConj u (Z l) - Z l'‖ := fun u l l' ↦
      norm_unitaryConj_realPart_smul_sub_le u c _ _
    have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
    have hlk : ∀ l, ‖Z l‖ ≤ a → ‖((ℜ (c • Z l) : selfAdjoint A) : A)‖ ≤ ‖c‖ * a := fun l h ↦
      (hlink l).trans (mul_le_mul_of_nonneg_left h hc0)
    have hdf : ∀ (u : unitary A) (l l' : LatticeLink X ι), ‖unitaryConj u (Z l) - Z l'‖ ≤ g →
        ‖unitaryConj u ((ℜ (c • Z l) : selfAdjoint A) : A) - ((ℜ (c • Z l') : selfAdjoint A) : A)‖
          ≤ ‖c‖ * g := fun u l l' h ↦ (hdiff u l l').trans (mul_le_mul_of_nonneg_left h hc0)
    have h := norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_selfAdjoint e W τ hτ hτs P
      (fun l ↦ ℜ (c • Z l)) x μ (mul_nonneg hc0 ha0) (mul_nonneg hc0 hg0) hδ0
      (fun p hp hb r hr ↦ by
        have hmem : ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a := ha p hp hb
        rw [pathLinks_squareWord] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmem
        simp only [curlIncrements, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [norm_neg, norm_unitaryConj_apply]
          exact hlk _ hmem.2.2.1
        · rw [norm_neg]
          exact hlk _ hmem.2.2.2
        · exact hlk _ hmem.1
        · rw [norm_unitaryConj_apply]
          exact hlk _ hmem.2.1)
      (fun p hp hb ↦ ⟨hdf _ _ _ (hg p hp hb).1, hdf _ _ _ (hg p hp hb).2⟩) hδ
      (fun ν hν ↦ by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpair ν hν
        exact ⟨hlk _ h1, hlk _ h2, hlk _ h3, hlk _ h4, hdf _ _ _ h5, hdf _ _ _ h6, hdf _ _ _ h7,
          hdf _ _ _ h8, hdf _ _ _ h9⟩) w
    rw [← hF] at h
    rw [hUe]
    refine h.trans (le_of_eq ?_)
    rw [hBd]
    ring
  -- polarisation at a Hermitian direction
  have hhom : ∀ (c : ℂ) (V : LatticeLink X ι → A), F (c • V) = c ^ 3 • F V := fun c V ↦ by
    rw [hF]
    exact sum_halfSum_flatCubicTerm_smul e W τ P c V
  have hFc : ContDiff ℂ 3 F := by
    rw [hF]
    exact contDiff_sum_halfSum_flatCubicTerm e W τ P
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : LatticeLink X ι → A, X₁ = fun l ↦ ((ℜ (Z l) : selfAdjoint A) : A) :=
    ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : LatticeLink X ι → A,
      X₂ = fun l ↦ ((ℜ ((-Complex.I) • Z l) : selfAdjoint A) : A) := ⟨_, rfl⟩
  have hZ : Z = X₁ + Complex.I • X₂ := by
    funext l
    rw [hX₁, hX₂, Pi.add_apply, Pi.smul_apply, neg_smul, map_neg, realPart_I_smul, neg_neg,
      realPart_add_I_smul_imaginaryPart]
  have hn1 : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
  have hn2 : ‖-Complex.I‖ ^ 2 = 1 := by simp
  have hn3 : ‖(1 : ℂ) + -Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hn4 : ‖(1 : ℂ) - -Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hherm : ∀ w : selfAdjoint A,
      ‖fderiv ℂ F Z (Pi.single ⟨x, μ⟩ (w : A))‖ ≤ 4 * (‖τ‖ * ‖(w : A)‖ * Bd) := by
    intro w
    have h1 := hre 1 X₁ (fun l ↦ by rw [hX₁, one_smul]) w
    have h2 := hre (-Complex.I) X₂ (fun l ↦ by rw [hX₂]) w
    have h3 := hre (1 + -Complex.I) (X₁ + X₂) (fun l ↦ by
      rw [hX₁, hX₂, Pi.add_apply, add_smul, one_smul, map_add, AddSubgroup.coe_add]) w
    have h4 := hre (1 - -Complex.I) (X₁ - X₂) (fun l ↦ by
      rw [hX₁, hX₂, Pi.sub_apply, sub_smul, one_smul, map_sub, AddSubgroup.coe_sub]) w
    rw [hn1] at h1
    rw [hn2] at h2
    rw [hn3] at h3
    rw [hn4] at h4
    have hK : 0 ≤ ‖τ‖ * ‖(w : A)‖ * Bd := by positivity
    have hI2 : ‖Complex.I / 2‖ = 2⁻¹ := by simp
    rw [hZ, fderiv_add_I_smul_apply_of_homogeneous hFc hhom]
    calc _ ≤ ‖fderiv ℂ F X₁ (Pi.single ⟨x, μ⟩ (w : A))‖ +
          ‖fderiv ℂ F X₂ (Pi.single ⟨x, μ⟩ (w : A))‖ + ‖Complex.I / 2‖ *
            (‖fderiv ℂ F (X₁ + X₂) (Pi.single ⟨x, μ⟩ (w : A))‖ +
              ‖fderiv ℂ F (X₁ - X₂) (Pi.single ⟨x, μ⟩ (w : A))‖) := by
          refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ 1 * (‖τ‖ * ‖(w : A)‖ * Bd) + 1 * (‖τ‖ * ‖(w : A)‖ * Bd) +
            2⁻¹ * (2 * (‖τ‖ * ‖(w : A)‖ * Bd) + 2 * (‖τ‖ * ‖(w : A)‖ * Bd)) := by
          rw [hI2]
          gcongr
      _ = 4 * (‖τ‖ * ‖(w : A)‖ * Bd) := by ring
  -- a complex direction
  have hs : (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → A) =
      (Pi.single ⟨x, μ⟩ ((ℜ z : selfAdjoint A) : A) : LatticeLink X ι → A) +
        Complex.I • (Pi.single ⟨x, μ⟩ ((ℑ z : selfAdjoint A) : A) : LatticeLink X ι → A) := by
    funext l
    by_cases hl : l = ⟨x, μ⟩
    · subst hl
      simp [realPart_add_I_smul_imaginaryPart]
    · simp [hl]
  rw [hs, map_add, map_smul]
  have hr1 := hherm (ℜ z)
  have hr2 := hherm (ℑ z)
  have hz1 : ‖((ℜ z : selfAdjoint A) : A)‖ ≤ ‖z‖ := realPart.norm_le z
  have hz2 : ‖((ℑ z : selfAdjoint A) : A)‖ ≤ ‖z‖ := imaginaryPart.norm_le z
  have hτ0 : 0 ≤ ‖τ‖ := norm_nonneg _
  calc _ ≤ ‖fderiv ℂ F Z (Pi.single ⟨x, μ⟩ ((ℜ z : selfAdjoint A) : A))‖ +
        ‖fderiv ℂ F Z (Pi.single ⟨x, μ⟩ ((ℑ z : selfAdjoint A) : A))‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 4 * (‖τ‖ * ‖z‖ * Bd) + 4 * (‖τ‖ * ‖z‖ * Bd) := by
        refine add_le_add (hr1.trans ?_) (hr2.trans ?_)
        · gcongr
        · gcongr
    _ = 8 * ‖τ‖ * ‖z‖ * Bd := by ring

/-- **The complex stencil bound along the real line** (the form of P5b; at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): under the hypotheses of
`norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_stencil`,
`‖d/dt F(Z + t z δ_b)|₀‖ ≤ 8 ‖τ‖ ‖z‖ ((d - 1)(20 a g + 2 g² + 32 δ a²) + 6 a² β)`, `t` real
(`hasDerivAt_add_real_smul_of_differentiableAt`). -/
theorem norm_deriv_sum_halfSum_flatCubicTerm_single_le_of_stencil [Finite X] [DecidableEq X]
    [Fintype ι] (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    (hτs : ∀ u, τ (star u) = star (τ u)) (P : Finset (LatticePlaquette X ι))
    (Z : LatticeLink X ι → A) (x : X) (μ : ι) {a g δ : ℝ} (ha0 : 0 ≤ a) (hg0 : 0 ≤ g)
    (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Z ⟨p.site + e p.dir1, p.dir2⟩) - Z ⟨p.site, p.dir2⟩‖ ≤ g ∧
        ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Z ⟨p.site + e p.dir2, p.dir1⟩) - Z ⟨p.site, p.dir1⟩‖ ≤
          g)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (hpair : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      ‖Z ⟨x, μ⟩‖ ≤ a ∧ ‖Z ⟨x, ν⟩‖ ≤ a ∧ ‖Z ⟨x - e ν, μ⟩‖ ≤ a ∧ ‖Z ⟨x - e ν, ν⟩‖ ≤ a ∧
      ‖unitaryConj (W ⟨x, μ⟩) (Z ⟨x + e μ, ν⟩) - Z ⟨x, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x, ν⟩) (Z ⟨x + e ν, μ⟩) - Z ⟨x, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, μ⟩) (Z ⟨x - e ν + e μ, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, μ⟩) - Z ⟨x - e ν, μ⟩‖ ≤ g ∧
      ‖unitaryConj (W ⟨x - e ν, ν⟩) (Z ⟨x, ν⟩) - Z ⟨x - e ν, ν⟩‖ ≤ g)
    (z : A) :
    ‖deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W
            (Z + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → A))
            p.site (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (Z + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → A))
            p.site (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W
            (Z + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → A))
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens e W
            (Z + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → A))
            p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) 0‖ ≤
      8 * ‖τ‖ * ‖z‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) *
        (20 * a * g + 2 * g ^ 2 + 32 * δ * a ^ 2) +
        6 * a ^ 2 * ∑ ν, |symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν -
          symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν|) := by
  cases nonempty_fintype X
  have hFd := (contDiff_sum_halfSum_flatCubicTerm e W (k := 1) τ P).differentiable one_ne_zero Z
  rw [(hasDerivAt_add_real_smul_of_differentiableAt hFd
    (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → A)).deriv]
  exact norm_fderiv_sum_halfSum_flatCubicTerm_single_le_of_stencil e W τ hτ hτs P Z x μ ha0 hg0
    hδ0 ha hg hδ hpair z

end Complex

end LatticeGauge
