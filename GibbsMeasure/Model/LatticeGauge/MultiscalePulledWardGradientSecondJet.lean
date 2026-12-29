/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixedFrame

/-!
# The covariant differences of the correction at `Δ_a - Δ^{(2)}`

T. Bałaban, CMP 99 (1985), 389. The columns of the print's `H₁` ((3.129)) are the density kernel
of `T₁ = Δ_a - Δ^{(2)}` plus the correction `A u - G̃₁ 𝒲₁ u` on a solution of `u = s₁ + Θ₁ u`,
`𝒲₁ = (H - Ξ) D G′⁻¹ R`. This file bounds the covariant differences of the two terms of the
correction, one power of the scale below their values, from the transported Hölder bound of the
source (the input of the gradient entry of (3.133)).

* `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder`: the Schauder step for
  `A = D G′⁻¹ R` on a Hölder field at the print's objects;
* `exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le`: the covariant differences of
  `A u` and `G̃₁ 𝒲₁ u`;
* `mul_two_mul_add_add_mul_le`, `mul_mul_add_mul_le_of_le_mul`: their constants.

Readings as in `MultiscalePulledMinimizerSecondJetValue`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.138), pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- A bound `‖v‖ ≤ A x y e` with `x, y, e > 0` forces `A ≥ 0`. -/
theorem nonneg_of_norm_le_mul_mul_mul {E : Type*} [SeminormedAddCommGroup E] {v : E}
    {A x y e : ℝ} (h : ‖v‖ ≤ A * x * y * e) (hx : 0 < x) (hy : 0 < y) (he : 0 < e) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((norm_nonneg v).trans (h.trans_eq (by ring)))
    (mul_pos (mul_pos hx hy) he)

/-- Two bounds at the same weight read at another decay: if `0 ≤ (a + b) x` and `e₁ ≤ E e₂`, then
`a x e₁ + b x e₁ ≤ E (a + b) x e₂`. -/
theorem add_mul_mul_le_mul_mul_mul_of_le {a b x e₁ E e₂ : ℝ} (h : 0 ≤ (a + b) * x)
    (he : e₁ ≤ E * e₂) : a * x * e₁ + b * x * e₁ ≤ E * (a + b) * x * e₂ :=
  (by ring : a * x * e₁ + b * x * e₁ = (a + b) * x * e₁).trans_le
    (mul_mul_le_mul_mul_mul_of_le h he)

/-- **The constant of the covariant differences of `A u` at `H - Ξ`**: for `0 ≤ ε_J ≤ ε_J*`,
`0 ≤ B_φ ≤ B_*` and nonnegative `C`, `C₆`, `C₇`, `A'`, `A₁`, `x`, `y`,
`C (2 A' + (A₁ + (C₆ ε_J + C₇ B_φ) A')) x y ≤ C (2 + C₆ ε_J* + C₇ B_*) (A' + A₁) x y` (the value
`2 A'` and the transported Hölder constant of the solution). -/
theorem mul_two_mul_add_add_mul_le {C C₆ C₇ εJ εJs Bφ Bs A' A₁ x y : ℝ} (hC : 0 ≤ C)
    (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇) (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs) (hBφ : 0 ≤ Bφ)
    (hBs : Bφ ≤ Bs) (hA' : 0 ≤ A') (hA₁ : 0 ≤ A₁) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C * (2 * A' + (A₁ + (C₆ * εJ + C₇ * Bφ) * A')) * x * y ≤
      C * (2 + C₆ * εJs + C₇ * Bs) * (A' + A₁) * x * y := by
  have hK : C₆ * εJ + C₇ * Bφ ≤ C₆ * εJs + C₇ * Bs :=
    add_le_add (mul_le_mul_of_nonneg_left hεJs hC₆) (mul_le_mul_of_nonneg_left hBs hC₇)
  have hK0 : 0 ≤ C₆ * εJs + C₇ * Bs :=
    (add_nonneg (mul_nonneg hC₆ hεJ) (mul_nonneg hC₇ hBφ)).trans hK
  have h1 : (C₆ * εJ + C₇ * Bφ) * A' ≤ (C₆ * εJs + C₇ * Bs) * A' :=
    mul_le_mul_of_nonneg_right hK hA'
  have h2 : 0 ≤ (C₆ * εJs + C₇ * Bs) * A₁ + A₁ := add_nonneg (mul_nonneg hK0 hA₁) hA₁
  have h : 2 * A' + (A₁ + (C₆ * εJ + C₇ * Bφ) * A') ≤ (2 + C₆ * εJs + C₇ * Bs) * (A' + A₁) :=
    calc 2 * A' + (A₁ + (C₆ * εJ + C₇ * Bφ) * A')
        ≤ 2 * A' + (A₁ + (C₆ * εJs + C₇ * Bs) * A') + ((C₆ * εJs + C₇ * Bs) * A₁ + A₁) := by
          linarith
      _ = (2 + C₆ * εJs + C₇ * Bs) * (A' + A₁) := by ring
  have h' := mul_le_mul_of_nonneg_left h hC
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h'.trans_eq (by ring)) hx) hy

/-- **The constant of the covariant differences of `G̃₁ 𝒲₁ u`**: for nonnegative constants and
`e₁ ≤ E e₂`, the source `𝒲₁ u` at the constant `C_W ε_J (2 A') + X C_Ξ B_φ C₃ A'` read at the
corner of the cell, `G̃₁` at the constant `C L_p`, and the decay read back at the site give
`(2 C L_p E E C_W ε_J + C L_p E E X C_Ξ C₃ B_φ) A' x e₂`. -/
theorem mul_mul_add_mul_le_of_le_mul {C Lp E Cw εJ A' X CΞ Bφ C₃ x e₁ e₂ : ℝ} (hC : 0 ≤ C)
    (hLp : 0 ≤ Lp) (hE : 0 ≤ E) (hCw : 0 ≤ Cw) (hεJ : 0 ≤ εJ) (hA' : 0 ≤ A') (hX : 0 ≤ X)
    (hCΞ : 0 ≤ CΞ) (hBφ : 0 ≤ Bφ) (hC₃ : 0 ≤ C₃) (hx : 0 ≤ x) (he : e₁ ≤ E * e₂) :
    C * Lp * (E * (Cw * εJ * (2 * A') + X * (CΞ * Bφ) * (C₃ * A'))) * x * e₁ ≤
      (2 * C * Lp * E * E * Cw * εJ + C * Lp * E * E * X * CΞ * C₃ * Bφ) * A' * x * e₂ := by
  have h0 : 0 ≤ C * Lp * (E * (Cw * εJ * (2 * A') + X * (CΞ * Bφ) * (C₃ * A'))) * x := by
    positivity
  calc C * Lp * (E * (Cw * εJ * (2 * A') + X * (CΞ * Bφ) * (C₃ * A'))) * x * e₁ ≤
        C * Lp * (E * (Cw * εJ * (2 * A') + X * (CΞ * Bφ) * (C₃ * A'))) * x * (E * e₂) :=
        mul_le_mul_of_nonneg_left he h0
    _ = (2 * C * Lp * E * E * Cw * εJ + C * Lp * E * E * X * CΞ * C₃ * Bφ) * A' * x * e₂ := by
        ring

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

/-- **The covariant differences of `A u = D G′⁻¹ R u` at the print's objects, from the value and
the transported Hölder bound of `u`, the plaquettes and the current** (the Hölder form of
`exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current`): for `L ≥ 2`, `a > 0` and every
integer `p` there are `λ₀ > 0`, `ϱ₀`, `ε_* > 0`, `ε_J* > 0` and `ν₀` and, for every `0 < β < 1`, a
`C ≥ 0`, bound before the volume, the depth, the geometry, the separation and the background, such
that at every background with `ε ≤ ε_*`, `ε_J ≤ ε_J*`, every rate `0 ≤ λ ≤ λ₀` and every field
`u` with `‖u(y)‖ ≤ A₀ ℓ(y)^p e^{-λ D(y, c₀)}` and transported differences at most
`A₁ ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D(y, c₀)}` along the words `q` of length at most `ℓ(y)`:
`‖D_μ (A u)(·, ν)(x)‖ ≤ C (A₀ + A₁) ℓ(x)^p e^{-λ D(x, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_covariantStep_inv_landau_le_of_holder` at the contour frame,
with `D⋆ ∂(𝒜 ∘ W)` bounded by `norm_plaquetteDivergence_adjointColour_le_of_current` as there. -/
theorem exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder [Nonempty ι]
    {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
    ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0,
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
      (∀ (y : ι → ZMod (towerSize L N K)) (q : List (ι × Bool)),
        (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) y q :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField u (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y q)) -
          euclideanField u y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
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
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨lam₀, ϱ₀, ε₂, ν₀, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_covariantStep_inv_landau_le_of_holder hγ hε₀ hC hCad hρ hL ha p
  have hCb : 0 ≤ ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hK : 0 ≤ (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 := by positivity
  obtain ⟨εs, εJs, hεs, hεJs, HS⟩ := exists_pos_forall_add_mul_add_mul_sq_le hCb hK hε₂
  refine ⟨lam₀, max ϱ₀ (2 * (L : ℝ)), εs, εJs, ν₀, hlam₀, hεs, hεJs, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC0, HC⟩ := H β hβ0 hβ1
  refine ⟨C, hC0, fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW εJ hεJ hεJε hJ lam hlam hlamle
    c₀ u A₀ A₁ hA₀ hA₁ hu hH ν x μ' ↦ ?_⟩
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
  have key := HC N K k Ω hgeom hkK (Nat.zero_le _) hν hsep₀ univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W _
    (add_nonneg hε hX) hε'
    (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hX)
      (sq_nonneg _)))
    (fun l ↦ (hD l).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hε)
      (pow_nonneg (layerScale_pos (by omega : 0 < L) _).le 3)))
    lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hH ν x μ'
  rw [covariantStep_mulVec_eq_torusDiffMatrix_mulVec] at key
  exact key

open scoped Matrix.Norms.L2Operator in
/-- **The covariant differences of the two terms of the correction `(A - G̃₁ 𝒲₁) u` on the
solutions of `u = s + Θ₁ u` on the whole torus, at every power `p` of the scale** (the gradient
form of `exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow`, at `𝒲₁ = (H - Ξ) D G′⁻¹ R`):
for `L ≥ 3`, `a > 0`, every integer `p` with `|p - 1| ≤ 3` and `0 < β < 1` there is `μ₀ > 0` such
that for every `0 < μ ≤ μ₀` there are `C₃, C₄, C₅ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*`
and `ν_*`, bound before the volume, the depth, the geometry, the separation, the background and
the multiplier, such that under the hypotheses of
`exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow` at `p`, if the transported differences
of `s` are at most `A₁ ℓ(y)^p (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`, then
`‖D_{μ'} (A u)(·, ν)(x)‖ ≤ C₃ (A' + A₁) ℓ(x)^p e^{-(μ/256) D(x, c₀)}` and
`‖D_{μ'} (G̃₁ 𝒲₁ u)(·, ν)(x)‖ ≤ (C₄ ε_J + C₅ B_φ) A' ℓ(x)^p e^{-(μ/256) D(x, c₀)}`. Proof: the
value and the transported Hölder bound of `u`
(`exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub_zpow`),
`exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder` at `p` for `A u`; for
`𝒲₁ u = 𝒲 u - Ξ (A u)`, `exists_norm_gaugeDefect_zpow_le_of_plaquette` at `p` and the sup form
of `Ξ` on the value of `A u` (`exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow`), read
at the corners of the cells as the source of
`exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow` at `p - 1`. -/
theorem exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le_zpow [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₃ C₄ C₅ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 < Bs ∧ 0 < εs ∧
      0 < εJs ∧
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
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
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
                          (((torusHessianMatrix b τᵣ W - Ξ) *
                            torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ)
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ A₁ : ℝ,
        (∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
          (w.length : ℝ) ≤ layerScale L k Ω y →
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
                (fun l ↦ 𝒜 (W l)) y w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
            euclideanField s y‖ ≤
          A₁ * layerScale L k Ω y ^ p * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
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
            C₃ * (A' + A₁) * layerScale L k Ω x ^ p *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν₁), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
            (C₄ * εJ + C₅ * Bφ) * A' * layerScale L k Ω x ^ p *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  refine (exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj p hp hβ1).elim fun μ₁ h₁ ↦ ?_
  refine (exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow b τ htr hb (ι := ι) hL ha
    proj hproj p hp).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha).elim fun μ₃ h₃ ↦ ?_
  obtain ⟨lamn, ϱn, εn, εJn, νn, hlamn, hεn, hεJn, Hn⟩ :=
    exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder b τ htr hb (ι := ι)
      (κ := κ) hL2 ha proj hproj p
  obtain ⟨Cn, hCn, Hn'⟩ := Hn β hβ0 hβ1
  obtain ⟨Cw, lamw, ϱw, εw, νw, hCw, hlamw, hεw, Hw⟩ :=
    exists_norm_gaugeDefect_zpow_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL2 ha proj hproj
      p
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₇, ν₇, hα₁, H7q⟩ := H7 1 one_pos
  refine ⟨min (min μ₁ μ₂) (min μ₃ (256 * min lamn lamw)), lt_min (lt_min h₁.1 h₂.1)
    (lt_min h₃.1 (mul_pos (by norm_num) (lt_min hlamn hlamw))), fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₁.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun C₆ h ↦ h.elim fun C₇ h ↦ h.elim fun Bs₁ h ↦ h.elim fun εs₁ h ↦ h.elim fun εJs₁ h ↦
      h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun C₃ h ↦ h.elim fun _C₄ h ↦ h.elim fun _C₅ h ↦ h.elim fun Bs₂ h ↦ h.elim fun εs₂ h ↦
      h.elim fun εJs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  refine (h₃.2 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))).elim
    fun C₅ h ↦ h.elim fun Bs₃ h ↦ h.elim fun εs₃ h ↦ h.elim fun ϱs₃ h ↦ h.elim fun νs₃ H₃ ↦ ?_
  have hC₆ := H₁.1
  have hC₇ := H₁.2.1
  have hBs₁ := H₁.2.2.1
  have hεs₁ := H₁.2.2.2.1
  have hεJs₁ := H₁.2.2.2.2.1
  have hC₃ := H₂.1
  have hBs₂ := H₂.2.2.2.1
  have hεs₂ := H₂.2.2.2.2.1
  have hεJs₂ := H₂.2.2.2.2.2.1
  have hC₅ := H₃.1
  have hBs₃ := H₃.2.1
  have hεs₃ := H₃.2.2.1
  have hr : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hrl : μ / 8 / 32 ≤ min lamn lamw := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hE : 0 ≤ Real.exp (μ / 8 / 32 * Fintype.card ι) := (Real.exp_pos _).le
  have hLp : 0 ≤ (L : ℝ) ^ (p - 1).natAbs := pow_nonneg (Nat.cast_nonneg L) _
  have hX : 0 ≤ (L : ℝ) ^ (p + 1).natAbs *
      Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) := by positivity
  refine ⟨Cn * (2 + C₆ * min (min εJs₁ εJs₂) εJn + C₇ * min Bs₁ (min Bs₂ Bs₃)),
    2 * C₅ * (L : ℝ) ^ (p - 1).natAbs * Real.exp (μ / 8 / 32 * Fintype.card ι) *
      Real.exp (μ / 8 / 32 * Fintype.card ι) * Cw,
    C₅ * (L : ℝ) ^ (p - 1).natAbs * Real.exp (μ / 8 / 32 * Fintype.card ι) *
      Real.exp (μ / 8 / 32 * Fintype.card ι) * ((L : ℝ) ^ (p + 1).natAbs *
        Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))) * CΞ * C₃,
    min Bs₁ (min Bs₂ Bs₃), min (min εs₁ εs₂) (min εs₃ (min (min εn εw) α₁)),
    min (min εJs₁ εJs₂) εJn,
    max (max ϱs₁ ϱs₂) (max ϱs₃ (max (max ϱn ϱw)
      (max ϱ₇ (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)))),
    max (max νs₁ νs₂) (max νs₃ (max (max νn νw) ν₇)),
    mul_nonneg hCn (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg hC₆ (le_min (le_min hεJs₁.le hεJs₂.le) hεJn.le)))
      (mul_nonneg hC₇ (le_min hBs₁.le (le_min hBs₂.le hBs₃.le)))),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₅) hLp) hE) hE) hCw,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₅ hLp) hE) hE) hX)
      hCΞ) hC₃,
    lt_min hBs₁ (lt_min hBs₂ hBs₃), lt_min (lt_min hεs₁ hεs₂) (lt_min hεs₃
      (lt_min (lt_min hεn hεw) hα₁)), lt_min (lt_min hεJs₁ hεJs₂) hεJn,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb φm Bφ hBφ0 hBφs
      hφ hφr Ξ hΞ c₀ u s A' hu hs A₁ hH x ν₁ μ' ↦ ?_⟩
  have hεJs' := hεJs
  have hBφs' := hBφs
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hBφs hεJs
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃, ⟨hϱn, hϱw⟩, hϱ₇, hϱR⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, ⟨hNn, hNw⟩, hN₇⟩ := hN
  obtain ⟨⟨hε₁, hε₂⟩, hε₃, ⟨hεn', hεw'⟩, hα⟩ := hεs
  obtain ⟨hB₁, hB₂, hB₃⟩ := hBφs
  obtain ⟨⟨hJ₁, hJ₂⟩, hJn⟩ := hεJs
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
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  have hA' : 0 ≤ A' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ((hs c₀).trans_eq
    (mul_assoc _ _ _))) (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _) (Real.exp_pos _))
  have hw1 : (([(Classical.arbitrary ι, true)] : List (ι × Bool)).length : ℝ) ≤
      layerScale L k Ω c₀ := by
    simpa using one_le_layerScale (k := k) (Ω := Ω) (by omega : 1 ≤ L) c₀
  have hA₁ : 0 ≤ A₁ := nonneg_of_norm_le_mul_mul_mul (hH c₀ _ hw1)
    (zpow_pos (layerScale_pos hL0 c₀) _)
    (Real.rpow_pos_of_pos (div_pos (by simp) (layerScale_pos hL0 c₀)) _) (Real.exp_pos _)
  have Hc := H7q N K k Ω hgeom hkK hN₇ ϱ hϱ₇ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  have key₁ := H₁.2.2.2.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hJ₁ hJ Qb hQb
    φm Bφ hBφ0 hB₁ hφ hφr Ξ hΞ c₀ u s A' hu hs
  have H₂' := H₂.2.2.2.2.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ hJ₂ hJ Qb hQb
    φm Bφ hBφ0 hB₂ hφ hφr Ξ hΞ c₀ u s A' hu hs
  have hWu := Hw N K k Ω hgeom hkK hNw hsepw W ε hε0 hεw' hW εJ hεJ hJ (μ / 8 / 32) hr
    (hrl.trans (min_le_right _ _)) c₀ u (2 * A') key₁.1
  have h5 := fun l : (ι → ZMod (towerSize L N K)) × ι ↦
    norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (Nat.cast_nonneg _) hϱR
      (mul_nonneg hCΞ hBφ0) Ξ (by rw [hΞ]; exact Hc.2.2.2.2.1 φm Bφ hBφ0 hφ) (p + 1) hr c₀ _
      (mul_nonneg hC₃ hA') (fun y ↦ (H₂' y.1 y.2).1) l
  have hsplit : ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ)
      (l : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (((torusHessianMatrix b τᵣ W - Ξ) *
        torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ g) l‖ ≤
      ‖euclideanField ((torusHessianMatrix b τᵣ W *
        torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ g) l‖ +
      ‖euclideanField (Ξ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ g)) l‖ := fun g l ↦ by
    rw [Matrix.sub_mul, sub_mulVec, mulVec_mulVec]
    have e1 : ∀ a b : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        euclideanField (a - b) l = euclideanField a l - euclideanField b l := fun a b ↦ by
      ext i
      simp [euclideanField]
    rw [e1]
    exact norm_sub_le _ _
  have hAu := Hn' N K k Ω hgeom hkK hNn hsepn W ε hε0 hεn' hW εJ hεJ hJn hJ (μ / 8 / 32) hr
    (hrl.trans (min_le_left _ _)) c₀ u (2 * A') (A₁ + (C₆ * εJ + C₇ * Bφ) * A')
    (mul_nonneg zero_le_two hA') (add_nonneg hA₁ (mul_nonneg (add_nonneg (mul_nonneg hC₆ hεJ)
      (mul_nonneg hC₇ hBφ0)) hA')) key₁.1 (key₁.2 A₁ β hβ0.le le_rfl hH) ν₁ x μ'
  have hG := H₃.2.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb φm Bφ hBφ0 hB₃ hφ hφr
    Ξ hΞ (p - 1) hp c₀
    (fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
      (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
              fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
    (Real.exp (μ / 8 / 32 * Fintype.card ι) * (Cw * εJ * (2 * A') +
      (L : ℝ) ^ (p + 1).natAbs *
        Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) *
        (CΞ * Bφ) * (C₃ * A'))) (μ / 8 / 32) le_rfl
    (fun z ν₂ ↦ (hsplit _ (z, ν₂)).trans ((add_le_add (hWu z ν₂) ((h5 (z, ν₂)).trans_eq
      (by rw [show p + 1 - 2 = p - 1 by ring]))).trans
      (add_mul_mul_le_mul_mul_mul_of_le (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hCw hεJ)
        (mul_nonneg zero_le_two hA')) (mul_nonneg (mul_nonneg hX (mul_nonneg hCΞ hBφ0))
          (mul_nonneg hC₃ hA'))) (zpow_nonneg (layerScale_pos hL0 z).le _))
        (exp_neg_mul_layerDist_le_mul_layerCorner hgeom hr z c₀)))) x ν₁ μ'
  refine ⟨hAu.trans (mul_two_mul_add_add_mul_le hCn hC₆ hC₇ hεJ hεJs' hBφ0 hBφs' hA' hA₁
    (zpow_nonneg (layerScale_pos hL0 x).le _) (Real.exp_pos _).le), ?_⟩
  refine (hG.trans (mul_mul_add_mul_le_of_le_mul hC₅ hLp hE hCw hεJ hA' hX hCΞ hBφ0 hC₃
    (zpow_nonneg (layerScale_pos hL0 x).le _)
    (exp_neg_mul_layerDist_layerCorner_le hgeom hr le_rfl x c₀))).trans_eq ?_
  rw [show p - 1 + 1 = p by ring]

open scoped Matrix.Norms.L2Operator in
/-- **The covariant differences of the two terms of the correction `(A - G̃₁ 𝒲₁) u` on the
solutions of `u = s + Θ₁ u` on the whole torus** (the gradient form of
`exists_norm_wardCorrection_hessianCurlDefect_sub_le`, at `𝒲₁ = (H - Ξ) D G′⁻¹ R`): for `L ≥ 3`,
`a > 0` and `0 < β < 1` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are
`C₃, C₄, C₅ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background and the multiplier, such that under the
hypotheses of `exists_norm_wardCorrection_hessianCurlDefect_sub_le`, if the transported
differences of `s` are at most `A₁ ℓ(y)⁻¹ (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`, then
`‖D_{μ'} (A u)(·, ν)(x)‖ ≤ C₃ (A' + A₁) ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}` and
`‖D_{μ'} (G̃₁ 𝒲₁ u)(·, ν)(x)‖ ≤ (C₄ ε_J + C₅ B_φ) A' ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}`: the case
`p = -1` of `exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le_zpow`. -/
theorem exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₃ C₄ C₅ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 < Bs ∧ 0 < εs ∧
      0 < εJs ∧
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
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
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
                          (((torusHessianMatrix b τᵣ W - Ξ) *
                            torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ)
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
        ∀ A₁ : ℝ,
        (∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
          (w.length : ℝ) ≤ layerScale L k Ω y →
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
                (fun l ↦ 𝒜 (W l)) y w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
            euclideanField s y‖ ≤
          A₁ * layerScale L k Ω y ^ (-1 : ℤ) * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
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
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν₁), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
            (C₄ * εJ + C₅ * Bφ) * A' * layerScale L k Ω x ^ (-1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  exact exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le_zpow b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj (-1) (by decide) hβ0 hβ1

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.nonneg_of_norm_le_mul_mul_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.nonneg_of_norm_le_mul_mul_mul

/-- info:
'LatticeGauge.Multiscale.add_mul_mul_le_mul_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_mul_mul_le_mul_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.mul_two_mul_add_add_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_two_mul_add_add_mul_le

/-- info:
'LatticeGauge.Multiscale.mul_mul_add_mul_le_of_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_mul_add_mul_le_of_le_mul

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le_zpow
