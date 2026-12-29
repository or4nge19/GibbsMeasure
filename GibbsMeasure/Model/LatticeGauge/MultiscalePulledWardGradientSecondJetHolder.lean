/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixedHolderFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHolderZpowCutoff
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradientSecondJet

/-!
# The transported Hölder norm of the covariant differences of `A u` at a Hölder field

T. Bałaban, CMP 99 (1985), 389. On the solutions of `u = s + Θ₁ u` at `Δ_a - Δ^{(2)}` only the
value and the transported Hölder norm of `u` are bounded, so the term `A u = D G′⁻¹ ℛ u` of the
columns of the print's `H₁` ((3.129)) enters the third entry of (3.133) through the form of (3.45),
p. 398, at a Hölder source: its covariant differences are Hölder at every exponent below the
exponent of `u`.

* `exists_norm_pathHolonomy_grad_inv_landau_le_of_current_of_holder`: at the scale of the base
  point;
* `exists_norm_pathHolonomy_smul_grad_inv_landau_le_of_current_of_holder`: the cut form at the scale
  of an observation site, with one constant for all exponents up to `α₀ < β`;
* `exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_hessianCurlDefect_sub`: the same on the
  solutions of `u = s + Θ₁ u` at `H - Ξ`, from the value and the transported Hölder norm of `s`;
* `add_mul_mul_le_add_mul_mul_of_le`, `mul_mul_two_mul_add_add_mul_le`: their constants.

Readings as in `MultiscalePulledMinimizerSecondJetValue`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), (3.45), pp. 397–398, (3.111)–(3.138), pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

/-- **The transported Hölder bound of the covariant differences of `A u = D G′⁻¹ ℛ u` at the
print's objects, from the value and the transported Hölder bound of `u`** (the Hölder form of
`exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder`: there are `λ₀`, `ϱ₀`,
`ε_*`, `ε_J*`, `ν₀` and, for all `0 ≤ α < β < 1`, a `C ≥ 0` such that): under its hypotheses, with
`β` the Hölder exponent of `u`, for every word `q` from `x` of length at most `ℓ(x)`,
`‖T_q D_μ (A u)(·, ν)(x_q) - D_μ (A u)(·, ν)(x)‖ ≤
C (A₀ + A₁) ℓ(x)^p e^{-λ D(x, c₀)} (|q| / ℓ(x))^α`.
Proof: `IsUniformAveragingFrame.exists_norm_pathHolonomy_covariantStep_inv_landau_of_holder` at the
contour frame, as that theorem. -/
theorem exists_norm_pathHolonomy_grad_inv_landau_le_of_current_of_holder [Nonempty ι]
    {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
    ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ α β : ℝ, 0 ≤ α → α < β → β < 1 → ∃ C ≥ 0,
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
      ∀ (ν : ι) (x : ι → ZMod (towerSize L N K)) (μ' : ι) (q : List (ι × Bool)),
      (q.length : ℝ) ≤ layerScale L k Ω x →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x q :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                  fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
          (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x q, μ')) -
      euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                  fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * (A₀ + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) *
          ((q.length : ℝ) / layerScale L k Ω x) ^ α := by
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
    hΦ.exists_norm_pathHolonomy_covariantStep_inv_landau_of_holder hγ hε₀ hC hCad hρ hL ha p
  have hCb : 0 ≤ ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hK : 0 ≤ (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 := by positivity
  obtain ⟨εs, εJs, hεs, hεJs, HS⟩ := exists_pos_forall_add_mul_add_mul_sq_le hCb hK hε₂
  refine ⟨lam₀, max ϱ₀ (2 * (L : ℝ)), εs, εJs, ν₀, hlam₀, hεs, hεJs,
    fun α β hα0 hαβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC0, HC⟩ := H α β hα0 hαβ hβ1
  refine ⟨C, hC0, fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW εJ hεJ hεJε hJ lam hlam hlamle
    c₀ u A₀ A₁ hA₀ hA₁ hu hH ν x μ' q hq ↦ ?_⟩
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
    lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hH ν x μ' q hq
  rw [covariantStep_mulVec_eq_torusDiffMatrix_mulVec] at key
  exact key

/-- The constant of the cut reading: with `B_H = C_H S`, `B = C_V S` and `E ≤ E'` (nonnegative
data), `(B_H + 4 B) (L_p E) Z' a b (W₁ W₂) ≤ (C_H + 4 C_V) (L_p E') Z' a b (S W₁ W₂)`. -/
theorem add_mul_mul_le_add_mul_mul_of_le {BH B CH CV S Lp E E' Z' a b W₁ W₂ : ℝ}
    (hBH : BH = CH * S) (hB : B = CV * S) (hCH : 0 ≤ CH) (hCV : 0 ≤ CV) (hS : 0 ≤ S)
    (hLp : 0 ≤ Lp) (hE : E ≤ E') (hZ' : 0 ≤ Z') (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W₁ * W₂) :
    (BH + 4 * B) * (Lp * E) * Z' * a * b * (W₁ * W₂) ≤
      (CH + 4 * CV) * (Lp * E') * Z' * a * b * (S * W₁ * W₂) := by
  have hX : 0 ≤ Z' * a * b * (S * (W₁ * W₂)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hZ' ha) hb) (mul_nonneg hS hW)
  calc (BH + 4 * B) * (Lp * E) * Z' * a * b * (W₁ * W₂) =
        (CH + 4 * CV) * (Lp * E) * (Z' * a * b * (S * (W₁ * W₂))) := by rw [hBH, hB]; ring
    _ ≤ (CH + 4 * CV) * (Lp * E') * (Z' * a * b * (S * (W₁ * W₂))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hLp)
        (by linarith)) hX
    _ = _ := by ring

/-- **The transported Hölder bound of the cut covariant differences of `A u = D G′⁻¹ ℛ u` at the
print's objects, from the value and the transported Hölder bound of `u`, with one constant for all
exponents up to `α₀`** (the third entry of T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422, for the
term `A u` of the columns, at a field `u` with a Hölder norm of exponent `β > α₀`: the form of
(3.45), p. 398, `ε = β - α₀`): for `L ≥ 2`, `a > 0`, an observation radius `R` and every integer
`p` there are `λ₀ > 0`, `ϱ₀`, `ε_* > 0`, `ε_J* > 0`, `ν₀` and, for all `0 ≤ α₀ < β < 1`, a
`C ≥ 0`, bound before the volume, the depth, the geometry, the separation and the background, such
that under the hypotheses of `exists_norm_pathHolonomy_grad_inv_landau_le_of_current_of_holder`,
for every `0 ≤ α ≤ α₀`, observation site `y`, cutoff `ζ` as in
`exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current`, directions `ν`, `μ'`, site `x`
and word `w`: `‖T_w (ζ D_{μ'} (A u)(·, ν))(x_w) - (ζ D_{μ'} (A u)(·, ν))(x)‖ ≤
C (Z_β + Z) ℓ(y)^{1-α} |w|^α (A₀ + A₁) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`. Proof: that theorem at
`(α₀, β)` read at the exponent `α ≤ α₀`, the value bound of
`exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder`, and
`norm_apply_smul_sub_smul_le_zpow_of_holder`. -/
theorem exists_norm_pathHolonomy_smul_grad_inv_landau_le_of_current_of_holder [Nonempty ι]
    {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) (p : ℤ) :
    ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ α₀ β : ℝ, 0 ≤ α₀ → α₀ < β → β < 1 → ∃ C ≥ 0,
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
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ α * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ α) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
            (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                    fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * (Zβ + Z) * layerScale L k Ω y ^ (1 - α) * (w.length : ℝ) ^ α *
          ((A₀ + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨lam₁, ϱ₁, ε₁, εJ₁, ν₁, hlam₁, hε₁, hεJ₁, H1⟩ :=
    exists_norm_pathHolonomy_grad_inv_landau_le_of_current_of_holder b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj p
  obtain ⟨lam₂, ϱ₂, ε₂, εJ₂, ν₂, hlam₂, hε₂, hεJ₂, H2⟩ :=
    exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current_of_holder b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj p
  refine ⟨min lam₁ lam₂, max (max ϱ₁ ϱ₂) (2 * ((R : ℝ) + 1) * L), min ε₁ ε₂, min εJ₁ εJ₂,
    max ν₁ ν₂, lt_min hlam₁ hlam₂, lt_min hε₁ hε₂, lt_min hεJ₁ hεJ₂,
    fun α₀ β hα₀ hα₀β hβ1 ↦ ?_⟩
  obtain ⟨CH, hCH, HH⟩ := H1 α₀ β hα₀ hα₀β hβ1
  obtain ⟨CV, hCV, HV⟩ := H2 β (lt_of_le_of_lt hα₀ hα₀β) hβ1
  refine ⟨(CH + 4 * CV) * ((L : ℝ) ^ (p.natAbs + 1) *
      Real.exp (min lam₁ lam₂ * (((R : ℝ) + 1) * L))), by positivity,
    fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW εJ hεJ hεJε hJ lam hlam hlamle c₀ u A₀ A₁ hA₀
      hA₁ hu hH α hα0 hαα₀ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have hsep1 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hsep2 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₂ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hlam1 : lam ≤ lam₁ := hlamle.trans (min_le_left _ _)
  have hlam2 : lam ≤ lam₂ := hlamle.trans (min_le_right _ _)
  have hv := fun z ↦ HV N K k Ω hgeom hkK ((le_max_right _ _).trans hν) hsep2 W ε hε
    (hεε.trans (min_le_right _ _)) hW εJ hεJ (hεJε.trans (min_le_right _ _)) hJ lam hlam hlam2 c₀
    u A₀ A₁ hA₀ hA₁ hu hH ν z μ'
  have hvH : ∀ z (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω z →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) z q :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                  fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
          (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) z q, μ')) -
      euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                  fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (z, μ')‖ ≤
        CH * (A₀ + A₁) * layerScale L k Ω z ^ p * ((q.length : ℝ) / layerScale L k Ω z) ^ α *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
    intro z q hq
    have hℓz := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
    have hr : ((q.length : ℝ) / layerScale L k Ω z) ^ α₀ ≤
        ((q.length : ℝ) / layerScale L k Ω z) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge' (by positivity) ((div_le_one hℓz).2 hq) hα0 hαα₀
    exact (HH N K k Ω hgeom hkK ((le_max_left _ _).trans hν) hsep1 W ε hε
      (hεε.trans (min_le_left _ _)) hW εJ hεJ (hεJε.trans (min_le_left _ _)) hJ lam hlam hlam1 c₀
      u A₀ A₁ hA₀ hA₁ hu hH ν z μ' q hq).trans
      ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring))
  have hE : Real.exp (lam * (((R : ℝ) + 1) * L)) ≤
      Real.exp (min lam₁ lam₂ * (((R : ℝ) + 1) * L)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle (by positivity))
  have key := norm_apply_smul_sub_smul_le_zpow_of_holder hgeom hsep (Nat.cast_nonneg R)
    (le_max_right _ _) p hlam c₀
    (T := fun x w ↦ ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
      (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (fun x w a ↦ (Unitary.norm_map _ a).le) (mul_nonneg hCV (add_nonneg hA₀ hA₁))
    (mul_nonneg hCH (add_nonneg hA₀ hA₁)) hα0 (by linarith) hv hvH hZβ hζZ hζy hζβ x w
  have hℓy := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  exact key.trans (add_mul_mul_le_add_mul_mul_of_le rfl rfl hCH hCV (add_nonneg hA₀ hA₁)
    (by positivity) hE (add_nonneg hZβ ((norm_nonneg _).trans (hζZ x)))
    (Real.rpow_nonneg hℓy.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (zpow_nonneg hℓy.le _) (Real.exp_pos _).le))

/-- The constant of the cut covariant differences of `A u` at `H - Ξ`: the value `2 A'` and the
transported Hölder constant `A₁ + (C₆ ε_J + C₇ B_φ) A'` of the solution, read with `ε_J ≤ ε_J*`,
`B_φ ≤ B_*` (`mul_two_mul_add_add_mul_le`). -/
theorem mul_mul_two_mul_add_add_mul_le {C C₆ C₇ εJ εJs Bφ Bs A' A₁ Z' a b X e : ℝ} (hC : 0 ≤ C)
    (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇) (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs) (hBφ : 0 ≤ Bφ)
    (hBs : Bφ ≤ Bs) (hA' : 0 ≤ A') (hA₁ : 0 ≤ A₁) (hZ' : 0 ≤ Z') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : 0 ≤ X) (he : 0 ≤ e) :
    C * Z' * a * b * ((2 * A' + (A₁ + (C₆ * εJ + C₇ * Bφ) * A')) * X * e) ≤
      C * (2 + C₆ * εJs + C₇ * Bs) * Z' * a * b * ((A' + A₁) * X * e) := by
  have h := mul_two_mul_add_add_mul_le hC hC₆ hC₇ hεJ hεJs hBφ hBs hA' hA₁
    (mul_nonneg (mul_nonneg (mul_nonneg hZ' ha) hb) hX) he
  calc C * Z' * a * b * ((2 * A' + (A₁ + (C₆ * εJ + C₇ * Bφ) * A')) * X * e) =
        C * (2 * A' + (A₁ + (C₆ * εJ + C₇ * Bφ) * A')) * (Z' * a * b * X) * e := by ring
    _ ≤ C * (2 + C₆ * εJs + C₇ * Bs) * (A' + A₁) * (Z' * a * b * X) * e := h
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder bound of the cut covariant differences of `A u` on the solutions of
`u = s + Θ₁ u` at `H - Ξ`, with one constant for all exponents up to `α₀`** (the term `A u` of the
columns of the print's `H₁` ((3.129)) in the third entry of T. Bałaban, CMP 99 (1985), 389,
(3.133), p. 422, from the value and the transported Hölder bound of exponent `β > α₀` of the
source; the Ξ-twin of `exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le`):
for `L ≥ 3`, `a > 0`, an observation radius `R` and `0 ≤ α₀ < β < 1` there is `μ₀ > 0` such that
for every `0 < μ ≤ μ₀` there are `C ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound
before the volume, the depth, the geometry, the separation, the background and the multiplier,
such that under the hypotheses of `exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub`,
if the transported differences of `s` along the words `w` of length at most `ℓ(y)` are at most
`A₁ ℓ(y)⁻¹ (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`, then for every `0 ≤ α ≤ α₀` and cutoff `ζ` near an
observation site `y`: `‖T_w (ζ D_{μ'} (A u)(·, ν))(x_w) - (ζ D_{μ'} (A u)(·, ν))(x)‖ ≤
C (Z_α + Z) ℓ(y)^{1-α} |w|^α (A' + A₁) ℓ(y)⁻² e^{-(μ/256) D(y, c₀)}`. Proof: the value and the
transported Hölder bound of `u` (`exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub`)
in `exists_norm_pathHolonomy_smul_grad_inv_landau_le_of_current_of_holder` at `p = -1`. -/
theorem exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_hessianCurlDefect_sub [Nonempty ι]
    [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) {α₀ β : ℝ} (hα₀ : 0 ≤ α₀) (hα₀β : α₀ < β) (hβ1 : β < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < Bs ∧ 0 < εs ∧ 0 < εJs ∧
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
        ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
        ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
          0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
          (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
          (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
            layerScale L k Ω y ^ α * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ α) →
        ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
                (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                      (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L k Ω
                          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν), s'.2))
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν), s'.2)) (x, μ')‖ ≤
          C * (Zβ + Z) * layerScale L k Ω y ^ (1 - α) * (w.length : ℝ) ^ α *
            ((A' + A₁) * layerScale L k Ω y ^ (-2 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  refine (exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj hβ1).elim fun μ₁ h₁ ↦ ?_
  obtain ⟨lamn, ϱn, εn, εJn, νn, hlamn, hεn, hεJn, Hn⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_landau_le_of_current_of_holder b τ htr hb (ι := ι)
      (κ := κ) hL2 ha proj hproj R (-1)
  obtain ⟨Cn, hCn, Hn'⟩ := Hn α₀ β hα₀ hα₀β hβ1
  refine ⟨min μ₁ (256 * lamn), lt_min h₁.1 (mul_pos (by norm_num) hlamn), fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₁.2 μ hμ (hμ₀.trans (min_le_left _ _))).elim
    fun C₆ h ↦ h.elim fun C₇ h ↦ h.elim fun Bs₁ h ↦ h.elim fun εs₁ h ↦ h.elim fun εJs₁ h ↦
      h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  have hC₆ := H₁.1
  have hC₇ := H₁.2.1
  have hBs₁ := H₁.2.2.1
  have hεs₁ := H₁.2.2.2.1
  have hεJs₁ := H₁.2.2.2.2.1
  have hr : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hrl : μ / 8 / 32 ≤ lamn := by linarith only [hμ₀.trans (min_le_right _ _)]
  refine ⟨Cn * (2 + C₆ * min εJs₁ εJn + C₇ * Bs₁), Bs₁, min εs₁ εn, min εJs₁ εJn, max ϱs₁ ϱn,
    max νs₁ νn, mul_nonneg hCn (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg hC₆ (le_min hεJs₁.le hεJn.le))) (mul_nonneg hC₇ hBs₁.le)),
    hBs₁, lt_min hεs₁ hεn, lt_min hεJs₁ hεJn,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb φm Bφ hBφ0 hBφs
      hφ hφr Ξ hΞ c₀ u s A' hu hs A₁ hH α hα0 hαα₀ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have hεJs' := hεJs
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hεJs
  obtain ⟨hϱ₁, hϱn⟩ := hϱ
  obtain ⟨hN₁, hNn⟩ := hN
  obtain ⟨hε₁, hεn'⟩ := hεs
  obtain ⟨hJ₁, hJn⟩ := hεJs
  have hsepn : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱn * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱn (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hA' : 0 ≤ A' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ((hs c₀).trans_eq
    (mul_assoc _ _ _))) (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _) (Real.exp_pos _))
  have hw1 : (([(Classical.arbitrary ι, true)] : List (ι × Bool)).length : ℝ) ≤
      layerScale L k Ω c₀ := by
    simpa using one_le_layerScale (k := k) (Ω := Ω) (by omega : 1 ≤ L) c₀
  have hA₁ : 0 ≤ A₁ := nonneg_of_norm_le_mul_mul_mul (hH c₀ _ hw1)
    (zpow_pos (layerScale_pos hL0 c₀) _)
    (Real.rpow_pos_of_pos (div_pos (by simp) (layerScale_pos hL0 c₀)) _) (Real.exp_pos _)
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ x)
  have key₁ := H₁.2.2.2.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hJ₁ hJ Qb hQb
    φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ c₀ u s A' hu hs
  have hAu := Hn' N K k Ω hgeom hkK hNn hsepn W ε hε0 hεn' hW εJ hεJ hJn hJ (μ / 8 / 32) hr hrl
    c₀ u (2 * A') (A₁ + (C₆ * εJ + C₇ * Bφ) * A') (mul_nonneg zero_le_two hA')
    (add_nonneg hA₁ (mul_nonneg (add_nonneg (mul_nonneg hC₆ hεJ) (mul_nonneg hC₇ hBφ0)) hA'))
    key₁.1 (key₁.2 A₁ β (hα₀.trans hα₀β.le) le_rfl hH) α hα0 hαα₀ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ'
    x w
  rw [show ((-1 : ℤ) - 1) = -2 by norm_num] at hAu
  exact hAu.trans (mul_mul_two_mul_add_add_mul_le hCn hC₆ hC₇ hεJ hεJs' hBφ0 hBφs hA' hA₁
    (add_nonneg hZβ hZ) (Real.rpow_nonneg (layerScale_pos hL0 y).le _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (zpow_nonneg (layerScale_pos hL0 y).le _)
    (Real.exp_pos _).le)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_landau_le_of_current_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_landau_le_of_current_of_holder

/-- info:
'LatticeGauge.Multiscale.add_mul_mul_le_add_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_mul_mul_le_add_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_landau_le_of_current_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_landau_le_of_current_of_holder

/-- info:
'LatticeGauge.Multiscale.mul_mul_two_mul_add_add_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_mul_two_mul_add_add_mul_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_hessianCurlDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_hessianCurlDefect_sub
