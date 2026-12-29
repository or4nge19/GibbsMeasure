/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerGradient
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceCurrent

/-!
# The covariant differences of the Ward correction from the plaquettes and the current

T. Bałaban, CMP 99 (1985), 389. The columns of the constrained minimiser of the pulled form are
`H_m e_c + A u - G̃ 𝒲 u` (`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`,
`A = D G′⁻¹ R`, `𝒲 = Δ D G′⁻¹ R`, `u` a solution of `u = s + Θ u`). This file supplies, at the
print's objects and with hypotheses on the background's plaquettes and current only, the inputs
of the covariant differences of the last two terms.

* `exists_pos_forall_add_mul_add_mul_sq_le`: the smallness `ε + C (2 ε_J + K ε²) ≤ ε₂`;
* `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current`: the covariant differences of the
  components of `A u`, with the bound of `D⋆ ∂(𝒜 ∘ W)` of
  `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette` DERIVED from the plaquettes and the
  current of `W` (`norm_plaquetteDivergence_adjointColour_le_of_current`);
* `exists_norm_gaugeDefect_zpow_le_of_plaquette`: `𝒲 : Y_p → X_{p-1}` at the print's objects, the
  value of `𝒲 v` in the scale weight `ℓ^{p-1}` (the source of the covariant differences of
  `G̃ 𝒲 u`);
* the curved witnesses `plaquetteDivergence_adjointColour_le_of_current_curved_witness`,
  `grad_torusDiffMatrix_inv_landau_le_of_current_curved_witness`,
  `gaugeDefect_zpow_le_of_plaquette_curved_witness`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypotheses on the background are the plaquettes, in the
place of (3.35), and the bound `ε_J ℓ⁻³` of the current; the averages of the `1`-forms are a
READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.133), pp. 417–422.
* T. Bałaban, *Renormalization group approach to lattice gauge field theories. I*, Comm. Math.
  Phys. 109 (1987), 249–301, (1.8).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The smallness of the constant of `D⋆ ∂` of the represented background**: for `C, K ≥ 0` and
`ε₂ > 0` there are `ε_* > 0` and `ε_J* > 0` with `ε + C (2 ε_J + K ε²) ≤ ε₂` whenever
`0 ≤ ε ≤ ε_*` and `0 ≤ ε_J ≤ ε_J*` (`ε_* = min 1 (ε₂ / (2 (1 + C K)))`,
`ε_J* = ε₂ / (4 (C + 1))`). -/
theorem exists_pos_forall_add_mul_add_mul_sq_le {C K ε₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hε₂ : 0 < ε₂) :
    ∃ εs εJs : ℝ, 0 < εs ∧ 0 < εJs ∧ ∀ ε εJ : ℝ, 0 ≤ ε → ε ≤ εs → 0 ≤ εJ → εJ ≤ εJs →
      ε + C * (2 * εJ + K * ε ^ 2) ≤ ε₂ := by
  refine ⟨min 1 (ε₂ / (2 * (1 + C * K))), ε₂ / (4 * (C + 1)), lt_min one_pos (by positivity),
    by positivity, fun ε εJ hε hεs hεJ hεJs ↦ ?_⟩
  have h1 : ε ≤ 1 := hεs.trans (min_le_left _ _)
  have h3 : ε * (2 * (1 + C * K)) ≤ ε₂ :=
    (le_div_iff₀ (by positivity)).1 (hεs.trans (min_le_right _ _))
  have h4 : εJ * (4 * (C + 1)) ≤ ε₂ := (le_div_iff₀ (by positivity)).1 hεJs
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h5 : C * K * ε ^ 2 ≤ C * K * ε := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hK)
  have h6 : 0 ≤ C * εJ := mul_nonneg hC hεJ
  linarith

section Corner

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The decay at a site read from the corner of its cell**: on a multiscale geometry, for a rate
`λ ≥ 0`, `e^{-λ D(x, a)} ≤ e^{λ d} e^{-λ D(r(x), a)}`, `r(x)` the corner of the cell of `x`,
`d = |ι|` (the other direction of `exp_neg_mul_layerDist_layerCorner_le`). Proof:
`exp_layerDist_layerCorner_le_mul` at `τ = -λ`. -/
theorem exp_neg_mul_layerDist_le_mul_layerCorner (hgeom : IsMultiscaleGeometry L k Ω)
    {lam : ℝ} (hlam : 0 ≤ lam) (x a : ι → ZMod n) :
    Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x a)) ≤
      Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) a)) := by
  have h := (exp_layerDist_layerCorner_le_mul hgeom (-lam) a x).2
  simpa only [neg_mul, abs_neg, abs_of_nonneg hlam] using h

end Corner

/-- **The constant of the covariant differences of `A u`**: for `C, A₁, x, y ≥ 0`,
`C (2 A' + (A₁ + A')) x y ≤ 3 C (A' + A₁) x y` (the value `2 A'` and the covariant differences
`A₁ + A'` of the solution, at the constant `C` of the Schauder step). -/
theorem mul_two_mul_add_add_le_three_mul {C A' A₁ x y : ℝ} (hC : 0 ≤ C) (hA₁ : 0 ≤ A₁)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C * (2 * A' + (A₁ + A')) * x * y ≤ 3 * C * (A' + A₁) * x * y := by
  have h0 : 0 ≤ C * A₁ := mul_nonneg hC hA₁
  have h : C * (2 * A' + (A₁ + A')) ≤ 3 * C * (A' + A₁) := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy

/-- **The constant of the covariant differences of `G̃ 𝒲 u`**: for nonnegative `C`, `L_p`, `E`,
`C_W`, `ε_J`, `A'`, `x` and `e₁ ≤ E e₂`,
`C L_p (E (C_W ε_J (2 A'))) x e₁ ≤ 2 C L_p E E C_W ε_J A' x e₂` (the source `𝒲 u` at the constant
`C_W ε_J (2 A')` read at the corner of the cell, `G̃` at the constant `C L_p`, and the decay read
back at the site). -/
theorem mul_mul_mul_le_of_le_mul {C Lp E Cw εJ A' x e₁ e₂ : ℝ} (hC : 0 ≤ C) (hLp : 0 ≤ Lp)
    (hE : 0 ≤ E) (hCw : 0 ≤ Cw) (hεJ : 0 ≤ εJ) (hA' : 0 ≤ A') (hx : 0 ≤ x) (he : e₁ ≤ E * e₂) :
    C * Lp * (E * (Cw * εJ * (2 * A'))) * x * e₁ ≤
      2 * C * Lp * E * E * Cw * εJ * A' * x * e₂ := by
  have h0 : 0 ≤ C * Lp * (E * (Cw * εJ * (2 * A'))) * x := by positivity
  calc C * Lp * (E * (Cw * εJ * (2 * A'))) * x * e₁ ≤
        C * Lp * (E * (Cw * εJ * (2 * A'))) * x * (E * e₂) := mul_le_mul_of_nonneg_left he h0
    _ = 2 * C * Lp * E * E * Cw * εJ * A' * x * e₂ := by ring

/-- **A bound read at another decay**: if `0 ≤ a x` and `e₁ ≤ E e₂`, then
`a x e₁ ≤ (E a) x e₂`. -/
theorem mul_mul_le_mul_mul_mul_of_le {a x e₁ E e₂ : ℝ} (hax : 0 ≤ a * x) (he : e₁ ≤ E * e₂) :
    a * x * e₁ ≤ E * a * x * e₂ :=
  (mul_le_mul_of_nonneg_left he hax).trans_eq (by ring)

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417); the background is bounded by its
plaquettes, `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, and by its current with the projection `π`,
`‖J_π(l)‖ ≤ ε_J ℓ(l)⁻³` (`τ (⁅x, y⁆ π z) = τ (⁅x, y⁆ z)`); no bound of `D⋆ ∂(𝒜 ∘ W)` is assumed.

**The covariant differences of the `1`-form `A u = D G′⁻¹ R u` at the print's objects, from the
plaquettes and the current of the background** (the second covariant differences of the
multiscale Green function on the range of the Landau projection, T. Bałaban, CMP 99 (1985), 389,
the Schauder step for `∇_μ ∇_ν G′`): for `L ≥ 2`, `a > 0` and every integer `p` there are `C ≥ 0`,
`λ₀ > 0`, `ϱ₀`, `ε_* > 0`, `ε_J* > 0` and `ν₀`, depending on `d`, `L`, `a`, `p` and the colour
algebra with `b`, `τ`, `π`, bound before the volume, the depth, the geometry, the separation and
the background, such that at every background as above with `ε ≤ ε_*`, `ε_J ≤ ε_J*`, every rate
`0 ≤ λ ≤ λ₀` and every field `u` with `‖u(y)‖ ≤ A₀ ℓ(y)^p e^{-λ D(y, c₀)}` and
`‖(D u)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}`: the `ν`-component of `A u` has
`‖D_μ (A u)(·, ν)(x)‖ ≤ C (A₀ + A₁) ℓ(x)^p e^{-λ D(x, c₀)}`. Proof:
`exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette` at the constant
`ε' = ε + C_b (2 ε_J + (2 ‖π‖ + 4) d L⁴ ε²) ≤ ε₂` (`exists_pos_forall_add_mul_add_mul_sq_le`): the
plaquettes are within `ε' ℓ⁻²` and `‖D⋆ ∂(𝒜 ∘ W)‖ ≤ ε' ℓ⁻³` by
`norm_plaquetteDivergence_adjointColour_le_of_current` (separation `ϱ ≥ 2 L`). -/
theorem exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
    ∃ C lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField u y‖ ≤ A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (y, ξ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (ν : ι) (x : ι → ZMod (towerSize L N K)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                  fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * (A₀ + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
      ha p
  have hCb : 0 ≤ ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hK : 0 ≤ (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 := by positivity
  obtain ⟨εs, εJs, hεs, hεJs, HS⟩ := exists_pos_forall_add_mul_add_mul_sq_le hCb hK hε₂
  refine ⟨C, lam₀, max ϱ₀ (2 * (L : ℝ)), εs, εJs, ν₀, hC0, hlam₀, hεs, hεJs, fun N K _ k Ω hgeom
    hkK hν hsep W ε hε hεε hW εJ hεJ hεJε hJ lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu ν x μ' ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hε' := HS ε εJ hε hεε hεJ hεJε
  have hD := fun l ↦ norm_plaquetteDivergence_adjointColour_le_of_current b
    (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb proj hproj (by omega : 1 ≤ L)
    hgeom.nested hsep (le_max_right _ _) W hε hW hJ l
  have hX : 0 ≤ (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * ε ^ 2) := by positivity
  exact H N K k Ω hgeom hkK hν hsep₀ W _ (add_nonneg hε hX) hε'
    (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hX)
      (sq_nonneg _)))
    (fun l ↦ (hD l).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hε)
      (pow_nonneg (layerScale_pos (by omega : 0 < L) _).le 3)))
    lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu ν x μ'

/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; VALUE norms only.

**The gauge defect `𝒲 = Δ D G′⁻¹ R` at the print's objects, `Y_p → X_{p-1}`** (T. Bałaban,
CMP 99 (1985), 389, (3.116)–(3.120), pp. 418–419; `Δ` the Hessian matrix of the action at `W`,
`D` the covariant differences at `𝒜 ∘ W`, `G′` the multiscale Green function of the contour
averages, `R` the Landau projection): for `L ≥ 2`, `a > 0` and every integer `p` there are
`C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀`, depending on `d`, `L`, `a`, `p` and the colour algebra
with `b`, `τ`, `π`, bound before the volume, the depth, the geometry, the separation and the
background, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε₂`, and
current at most `ε_J ℓ⁻³`, every rate `0 ≤ λ ≤ λ₀` and every site field `s` with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`:
`‖(𝒲 s)(x, μ)‖ ≤ C ε_J A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le` at the contour frame of the adjoint
representation (`exists_isUniformAveragingFrame_contourFrame`, `φ = id`), with
`τ_r(a⋆) = τ_r(a)` from `map_star_of_forall_mul_star_nonneg`. -/
theorem exists_norm_gaugeDefect_zpow_le_of_plaquette [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
            (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
        C * εJ * A' * layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_gaugeDefect_zpow_le b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj
      hproj hγ hε₀ hC hL ha p
  refine ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW
    εJ hεJ hJ lam hlam hlamle c₀ s A' hs x μ ↦ ?_⟩
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hν hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε hεε hW
    εJ hεJ hJ lam hlam hlamle c₀ s A' hs x μ

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; the sources `s` at the weight
`ℓ⁻¹` with covariant differences at `ℓ⁻²` (the columns `𝒲ᴴ H_m e_c` and their covariant
differences).

**The covariant differences of the two terms of the Ward correction `(A - G̃ 𝒲) u` on the solutions
of `u = s + Θ u` at the print's objects, at every small enough rate, with the constants chosen
before the plaquette constant and the bound of the current** (the gradient form of
`exists_norm_wardCorrection_hessianCurlDefect_le`; `A = D G′⁻¹ R`, `𝒲 = Δ D G′⁻¹ R`,
`G̃ = (1 - H Qb) T_c⁻¹`; the two terms of the correction of the constrained minimiser of the pulled
form, T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420): for `L ≥ 3` and `a > 0` there is
`μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C₃, C₄ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and
`ν_*`, depending on `d`, `L`, `a`, `μ` and the colour algebra with `b`, `τ`, `π`, bound before the
volume, the depth, the geometry, the separation and the background, such that at every background
with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`,
every solution of `u = s + Θ u` with `‖s(y)‖ ≤ A' ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}` and
`‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)⁻² e^{-(μ/256) D(y, c₀)}` has, for all directions `ν`, `μ'`,
`‖D_{μ'} (A u)(·, ν)(x)‖ ≤ C₃ (A' + A₁) ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}` and
`‖D_{μ'} (G̃ 𝒲 u)(·, ν)(x)‖ ≤ C₄ ε_J A' ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}`. Proof: the value
`‖u‖ ≤ 2 A' ℓ⁻¹ e^{…}` (`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`) and the covariant
differences `‖D u‖ ≤ (A₁ + A') ℓ⁻² e^{…}` (`exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub`) of
the solution; `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current` at `p = -1` for `A u`;
`exists_norm_gaugeDefect_zpow_le_of_plaquette` at `p = -1` (`‖𝒲 u‖ ≤ C_W ε_J 2 A' ℓ⁻² e^{…}`),
read at the corners of the cells (`exp_neg_mul_layerDist_le_mul_layerCorner`), as the source of
`exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` at `p = -2`, and the decay
read back at the site (`exp_neg_mul_layerDist_layerCorner_le`):
`μ₀ = min(μ₀(u), μ₀(D u), μ₀(G̃), 256 λ₀(A), 256 λ₀(𝒲))`, `C₃ = 3 C_A`,
`C₄ = 2 C_G L² e^{2 (μ/256) d} C_W`. -/
theorem exists_norm_grad_wardCorrection_hessianCurlDefect_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₃ C₄ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' A₁ : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ ((-1 : ℤ) - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν₁), s'.2)) (x, μ')‖ ≤
            C₃ * (A' + A₁) * layerScale L k Ω x ^ (-1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν₁), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
            C₄ * εJ * A' * layerScale L k Ω x ^ (-1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj).elim fun μ₁ h₁ ↦ ?_
  refine (exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub b τ htr hb (ι := ι) (κ := κ) hL ha
    proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun μ₃ h₃ ↦ ?_
  obtain ⟨Cn, lamn, ϱn, εn, εJn, νn, hCn, hlamn, hεn, hεJn, Hn⟩ :=
    exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current b τ htr hb (ι := ι) (κ := κ) hL2 ha
      proj hproj (-1)
  obtain ⟨Cw, lamw, ϱw, εw, νw, hCw, hlamw, hεw, Hw⟩ :=
    exists_norm_gaugeDefect_zpow_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL2 ha proj hproj
      (-1)
  refine ⟨min (min μ₁ μ₂) (min μ₃ (256 * min lamn lamw)), lt_min (lt_min h₁.1 h₂.1)
    (lt_min h₃.1 (mul_pos (by norm_num) (lt_min hlamn hlamw))), fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₁.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  refine (h₃.2 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))).elim
    fun C₅ h ↦ h.elim fun εs₃ h ↦ h.elim fun ϱs₃ h ↦ h.elim fun νs₃ H₃ ↦ ?_
  have hC₅ := H₃.1
  have hr : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hrl : μ / 8 / 32 ≤ min lamn lamw := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hE : 0 ≤ Real.exp (μ / 8 / 32 * Fintype.card ι) := (Real.exp_pos _).le
  have hLp : 0 ≤ (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs := pow_nonneg (Nat.cast_nonneg L) _
  refine ⟨3 * Cn, 2 * C₅ * (L : ℝ) ^ ((-1 : ℤ) - 1).natAbs *
      Real.exp (μ / 8 / 32 * Fintype.card ι) * Real.exp (μ / 8 / 32 * Fintype.card ι) * Cw,
    min (min εs₁ εs₂) (min (min εn εw) εs₃), min (min εs₁ εs₂) εJn,
    max (max ϱs₁ ϱs₂) (max (max ϱn ϱw) ϱs₃), max (max νs₁ νs₂) (max (max νn νw) νs₃),
    mul_nonneg (by norm_num) hCn,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₅) hLp) hE) hE) hCw,
    lt_min (lt_min H₁.1 H₂.1) (lt_min (lt_min hεn hεw) H₃.2.1), lt_min (lt_min H₁.1 H₂.1) hεJn,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb c₀ u s A' A₁ hu hs
      hds x ν₁ μ' ↦ ?_⟩
  have hN₁ : νs₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂ : νs₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNn : νn ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNw : νw ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hN₃ : νs₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hϱ₁ : ϱs₁ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₂ : ϱs₂ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱn : ϱn ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱw : ϱw ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱ₃ : ϱs₃ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hε₁ : ε ≤ εs₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε ≤ εs₂ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεn' : ε ≤ εn :=
    hεs.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hεw' : ε ≤ εw :=
    hεs.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε₃ : ε ≤ εs₃ := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεJ₁ : εJ ≤ εs₁ := hεJs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεJ₂ : εJ ≤ εs₂ := hεJs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεJn' : εJ ≤ εJn := hεJs.trans (min_le_right _ _)
  have hsepn : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱn * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱn (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hsepw : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱw * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱw (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hA' : 0 ≤ A' := by
    have h1 := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _)
      (Real.exp_pos _))
  have hA₁ : 0 ≤ A₁ := by
    have h1 := (norm_nonneg _).trans (hds c₀ (Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _)
      (Real.exp_pos _))
  have hu₁ := H₁.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hεJ₁ hJ Qb hQb c₀ u s A'
    hu hs
  have hdu := H₂.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ hεJ₂ hJ Qb hQb c₀ u s A'
    A₁ hu hs hds
  have hWu := Hw N K k Ω hgeom hkK hNw hsepw W ε hε0 hεw' hW εJ hεJ hJ (μ / 8 / 32) hr
    (hrl.trans (min_le_right _ _)) c₀ u (2 * A') hu₁
  have hAu := Hn N K k Ω hgeom hkK hNn hsepn W ε hε0 hεn' hW εJ hεJ hεJn' hJ (μ / 8 / 32) hr
    (hrl.trans (min_le_left _ _)) c₀ u (2 * A') (A₁ + A') (mul_nonneg zero_le_two hA')
    (add_nonneg hA₁ hA') hu₁ hdu ν₁ x μ'
  have hG := H₃.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb ((-1 : ℤ) - 1)
    (by decide) c₀ (fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
      ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
              fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
    (Real.exp (μ / 8 / 32 * Fintype.card ι) * (Cw * εJ * (2 * A'))) (μ / 8 / 32) le_rfl
    (fun z ν₂ ↦ (hWu z ν₂).trans (mul_mul_le_mul_mul_mul_of_le
      (mul_nonneg (mul_nonneg (mul_nonneg hCw hεJ) (mul_nonneg zero_le_two hA'))
        (zpow_nonneg (layerScale_pos hL0 z).le _))
      (exp_neg_mul_layerDist_le_mul_layerCorner hgeom hr z c₀))) x ν₁ μ'
  refine ⟨hAu.trans (mul_two_mul_add_add_le_three_mul hCn hA₁
    (zpow_nonneg (layerScale_pos hL0 x).le _) (Real.exp_pos _).le), ?_⟩
  refine (hG.trans (mul_mul_mul_le_of_le_mul hC₅ hLp hE hCw hεJ hA'
    (zpow_nonneg (layerScale_pos hL0 x).le _)
    (exp_neg_mul_layerDist_layerCorner_le hgeom hr le_rfl x c₀))).trans_eq ?_
  rw [show ((-1 : ℤ) - 1 + 1) = -1 by norm_num]

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
(the `2 × 2` matrices, depth `K = k = 1`, base `1`).

**The hypotheses of `norm_plaquetteDivergence_adjointColour_le_of_current` hold together at a
curved background, and its conclusion holds there**: the plaquettes within `ε ℓ⁻²` of `1`, not `1`
in the plane `(μ₀, ν₀)` at any site, the current at most `ε_J ℓ⁻³`, a separated geometry of depth
`1`, and the bound of `D⋆ ∂(𝒜 ∘ W)` at every link.

Exercises: (i) premise satisfiability, jointly, at one curved background; (iii) non-degeneracy:
the curvature and `ε > 0` are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
nonzero `D⋆ ∂(𝒜 ∘ W)`. -/
theorem plaquetteDivergence_adjointColour_le_of_current_curved_witness {L : ℕ} [NeZero L]
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ 𝒜 (W l)) l‖ ≤
          (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
            ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) *
            (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * ε ^ 2) /
              layerScale L 1 Ω l.site ^ 3 := by
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, -, hJ0, -, hW, hJ, hcurv, -⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν 0 one_pos proj
  exact ⟨0, Ω, W, ε, εJ, hcurv, hgeom, hε, hJ0, hW, hJ, fun l ↦
    norm_plaquetteDivergence_adjointColour_le_of_current b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb proj hproj NeZero.one_le hgeom.nested
      (hsep (2 * (L : ℝ))) le_rfl W hε.le hW hJ l⟩

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current` hold together at a
curved background, and its conclusion holds there**, for every rate `0 ≤ λ ≤ λ₀` and every field
`u` with the weighted bounds of `u` and `D u`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; the bound
of `D⋆ ∂(𝒜 ∘ W)` is no longer a premise (derived inside the theorem); (iii) non-degeneracy: the
curvature, `ε > 0` and a coarse bond are stated in the same example. Not (ii). NOT shown:
`ε_J > 0`, a nonzero `u` or a lower bound. -/
theorem grad_torusDiffMatrix_inv_landau_le_of_current_curved_witness {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
    ∃ C lam₀ : ℝ, 0 ≤ C ∧ 0 < lam₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (u : (ι → ZMod
        (towerSize L (N + 1) 1)) × κ → ℂ) (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ → (∀ y, ‖euclideanField u y‖
        ≤ A₀ * layerScale L 1 Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y
        c₀))) → (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (y, ξ)‖ ≤ A₁ *
        layerScale L 1 Ω y ^ (p - 1) * Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) → ∀ (ν
        : ι) (x : ι → ZMod (towerSize L (N + 1) 1)) (μ' : ι), ‖euclideanField (torusDiffMatrix (fun
        l ↦ 𝒜 (W l)) *ᵥ fun s ↦ (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ ((multiscaleOperator L 1 Ω
        (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
        contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
        (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1) ⟨q, mem_univ
        _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤ C * (A₀ + A₁) * layerScale L 1 Ω x ^ p * Real.exp (-(lam *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize
        L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, lam₀, ϱ₀, εs, εJs, ν₁, hC, hlam₀, hεs, hεJs, H⟩ :=
    exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj p
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν ν₁ (lt_min hεs hεJs) proj
  refine ⟨C, lam₀, hC, hlam₀, ν₁, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ, ?_⟩
  intro lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu ν x μ'
  exact H (ν₁ + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ ν₁) (hsep ϱ₀) W ε hε.le
    (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ lam hlam hlamle c₀
    u A₀ A₁ hA₀ hA₁ hu hdu ν x μ'

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's `ε₂` (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of `exists_norm_gaugeDefect_zpow_le_of_plaquette` hold together at a curved
background, and its conclusion holds there**, for every rate `0 ≤ λ ≤ λ₀` and every source `s`
with the weighted bound.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not
(ii). NOT shown: `ε_J > 0`, a nonzero `𝒲 s` or a lower bound. -/
theorem gaugeDefect_zpow_le_of_plaquette_curved_witness {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
    ∃ C lam₀ : ℝ, 0 ≤ C ∧ 0 < lam₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (s : (ι → ZMod
        (towerSize L (N + 1) 1)) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1
        Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) → ∀ (x : ι → ZMod
        (towerSize L (N + 1) 1)) (μ : ι), ‖euclideanField ((torusHessianMatrix b τᵣ W *
        torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ (multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤ C * εJ * A' *
        layerScale L 1 Ω x ^ (p - 1) * Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₁, hC, hlam₀, hε₂, H⟩ :=
    exists_norm_gaugeDefect_zpow_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj p
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, -, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν ν₁ hε₂ proj
  refine ⟨C, lam₀, hC, hlam₀, ν₁, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ, ?_⟩
  intro lam hlam hlamle c₀ s A' hs x μ
  exact H (ν₁ + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ ν₁) (hsep ϱ₀) W ε hε.le hεs' hW εJ hJ0 hJ lam
    hlam hlamle c₀ s A' hs x μ

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`), at the
theorem's largest rate `μ = μ₀`.

**The hypotheses of `exists_norm_grad_wardCorrection_hessianCurlDefect_le`
on the background hold together at a curved background, and its conclusion holds there**
for every solution of
`u = s + Θ u` with the weighted bounds of `s` and `D s`.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not (ii).
NOT shown: `ε_J > 0`, a solution `u`, or a lower bound. -/
theorem grad_wardCorrection_hessianCurlDefect_le_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ C₃ C₄ : ℝ, 0 < μ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) (((ι →
        ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ, Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^
        (Fintype.card ι * (r.1.1.1.1 : ℕ)) * LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 -
        r.1.1.1.1)) (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1)) (⟨towerIndex L (N + 1) 1
        (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) → ∀ (c₀ : ι →
        ZMod (towerSize L (N + 1) 1)) (u s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A' A₁ :
        ℝ), u = s + (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) a)⁻¹ *ᵥ ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
        (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩
        - ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z
        ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
        ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ ((torusHessianMatrix b τᵣ
        W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun l' ↦ (((1 - constrainedMinimizer
        (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a + (hessianCurlDefect b τ htr
        hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id (Subtype.val : BondOn (univ :
        Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) * (Qb.submatrix id (Subtype.val : BondOn
        (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))) * (multiscaleOneFormOperator
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val
        Subtype.val)⁻¹) *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
        ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1
        Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
        contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
        ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ
        _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) → (∀ y, ‖euclideanField s y‖ ≤
        A' * layerScale L 1 Ω y ^ (-1 : ℤ) * Real.exp (-(μ / 8 / 32 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1)
        1)))) (L : ℝ) 1 Ω y c₀))) → (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤ A₁ * layerScale L 1 Ω y ^
        ((-1 : ℤ) - 1) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ
        : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) → ∀ (x : ι →
        ZMod (towerSize L (N + 1) 1)) (ν₁ μ' : ι), ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W
        l)) *ᵥ fun s' ↦ (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜
        (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W
        c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ (multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν₁), s'.2)) (x,
        μ')‖ ≤ C₃ * (A' + A₁) * layerScale L 1 Ω x ^ (-1 : ℤ) * Real.exp (-(μ / 8 / 32 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1)
        1)))) (L : ℝ) 1 Ω x c₀)) ∧ ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
        (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
        (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ
        → _)) * Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1)
        1))) κ → _)) * (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1
        Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
        (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ fun j : BondOn
        (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦ ((torusHessianMatrix b τᵣ W *
        torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ (multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨((s'.1, ν₁),
        s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤ C₄ * εJ * A' * layerScale L 1 Ω x ^ (-1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single
        μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_grad_wardCorrection_hessianCurlDefect_le
    b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C₃ h' ↦ h'.elim fun C₄ h' ↦
    h'.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.2.2.1 H.2.2.2.1) proj
  exact ⟨μ, C₃, C₄, h.1, H.1, H.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_pos_forall_add_mul_add_mul_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pos_forall_add_mul_add_mul_sq_le

/-- info:
'LatticeGauge.Multiscale.exp_neg_mul_layerDist_le_mul_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exp_neg_mul_layerDist_le_mul_layerCorner

/-- info:
'LatticeGauge.Multiscale.mul_two_mul_add_add_le_three_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_two_mul_add_add_le_three_mul

/-- info:
'LatticeGauge.Multiscale.mul_mul_mul_le_of_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_mul_le_of_le_mul

/-- info:
'LatticeGauge.Multiscale.mul_mul_le_mul_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_le_mul_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_zpow_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_gaugeDefect_zpow_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.plaquetteDivergence_adjointColour_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.plaquetteDivergence_adjointColour_le_of_current_curved_witness

/-- info:
'LatticeGauge.Multiscale.grad_torusDiffMatrix_inv_landau_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.grad_torusDiffMatrix_inv_landau_le_of_current_curved_witness

/-- info:
'LatticeGauge.Multiscale.gaugeDefect_zpow_le_of_plaquette_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.gaugeDefect_zpow_le_of_plaquette_curved_witness

/-- info:
'LatticeGauge.Multiscale.grad_wardCorrection_hessianCurlDefect_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.grad_wardCorrection_hessianCurlDefect_le_curved_witness
