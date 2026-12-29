/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledSolutionZpow
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradient

/-!
# The covariant differences of the Ward correction at every weight `ℓ^p`

T. Bałaban, CMP 99 (1985), 389. On the solutions of `t = s + Θ t` the Ward correction
`(A - G̃ 𝒲) t` (`A = D G′⁻¹ R`, `𝒲 = Δ A`, `G̃ = (1 - H Qb) T_c⁻¹`) maps the weight `ℓ^p` to the
weight `ℓ^{p+1}` (`exists_norm_wardCorrection_hessianCurlDefect_le_zpow`, VALUE norms). Here its
covariant differences, one power of the scale lower, at every `|p - 1| ≤ 3`, at the print's
objects, from the plaquettes and the current of the background.

* `exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow`: for sources with
  `‖s‖ ≤ A ℓ^p e^{…}` and `‖D s‖ ≤ A₁ ℓ^{p-1} e^{…}`, `‖D (A t)‖ ≤ C₃ (A + A₁) ℓ^p e^{…}` and
  `‖D (G̃ 𝒲 t)‖ ≤ C₄ ε_J A ℓ^p e^{…}`, at every small enough rate, with the constants chosen before
  the plaquette constant and the constant of the current (at `p = -1`:
  `exists_norm_grad_wardCorrection_hessianCurlDefect_le`);
  `grad_wardCorrection_hessianCurlDefect_le_zpow_curved_witness`: its hypotheses on the background
  and its conclusion together at a curved background of depth `1`, at every such `p`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypotheses on the background are the plaquettes, in the
place of (3.35), and the bound `ε_J ℓ⁻³` of the current; the averages of the `1`-forms are a
READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.41), p. 397, (3.116)–(3.133), pp. 418–422.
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

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; the sources `s` at the weight
`ℓ^p` with covariant differences at `ℓ^{p-1}`.

**The covariant differences of the two terms of the Ward correction `(A - G̃ 𝒲) u` on the solutions
of `u = s + Θ u` at the print's objects, at every weight `ℓ^p`, at every small enough rate, with the
constants chosen before the plaquette constant and the bound of the current** (the gradient form of
`exists_norm_wardCorrection_hessianCurlDefect_le_zpow`; at `p = -1` this is
`exists_norm_grad_wardCorrection_hessianCurlDefect_le`): for `L ≥ 3`, `a > 0` and every integer
`p` with `|p - 1| ≤ 3` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are
`C₃, C₄ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `p`, `μ` and the
colour algebra with `b`, `τ`, `π`, bound before the volume, the depth, the geometry, the
separation and the background, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, every solution of `u = s + Θ u`
with `‖s(y)‖ ≤ A' ℓ(y)^p e^{-(μ/256) D(y, c₀)}` and
`‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-(μ/256) D(y, c₀)}` has, for all directions `ν`, `μ'`,
`‖D_{μ'} (A u)(·, ν)(x)‖ ≤ C₃ (A' + A₁) ℓ(x)^p e^{-(μ/256) D(x, c₀)}` and
`‖D_{μ'} (G̃ 𝒲 u)(·, ν)(x)‖ ≤ C₄ ε_J A' ℓ(x)^p e^{-(μ/256) D(x, c₀)}`. Proof: as at `p = -1`, at
`p`: the value `‖u‖ ≤ 2 A' ℓ^p e^{…}` (`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow`)
and the covariant differences `‖D u‖ ≤ (A₁ + A') ℓ^{p-1} e^{…}`
(`exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow`) of the solution;
`exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current` at `p` for `A u`;
`exists_norm_gaugeDefect_zpow_le_of_plaquette` at `p` (`‖𝒲 u‖ ≤ C_W ε_J 2 A' ℓ^{p-1} e^{…}`), read
at the corners of the cells, as the source of
`exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` at `p - 1`, and the decay read
back at the site: `μ₀ = min(μ₀(u), μ₀(D u), μ₀(G̃), 256 λ₀(A), 256 λ₀(𝒲))`, `C₃ = 3 C_A`,
`C₄ = 2 C_G L^{|p-1|} e^{2 (μ/256) d} C_W`. -/
theorem exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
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
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ (p - 1) *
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
            C₄ * εJ * A' * layerScale L k Ω x ^ p *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  intro p hp
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj p hp).elim fun μ₁ h₁ ↦ ?_
  refine (exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj p hp).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun μ₃ h₃ ↦ ?_
  obtain ⟨Cn, lamn, ϱn, εn, εJn, νn, hCn, hlamn, hεn, hεJn, Hn⟩ :=
    exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current b τ htr hb (ι := ι) (κ := κ) hL2 ha
      proj hproj p
  obtain ⟨Cw, lamw, ϱw, εw, νw, hCw, hlamw, hεw, Hw⟩ :=
    exists_norm_gaugeDefect_zpow_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL2 ha proj hproj
      p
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
  have hLp : 0 ≤ (L : ℝ) ^ (p - 1).natAbs := pow_nonneg (Nat.cast_nonneg L) _
  refine ⟨3 * Cn, 2 * C₅ * (L : ℝ) ^ (p - 1).natAbs *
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
  have hG := H₃.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb (p - 1)
    hp c₀ (fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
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
  rw [show p - 1 + 1 = p by ring]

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

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`), at the
theorem's largest rate `μ = μ₀`, at every weight `p` with `|p - 1| ≤ 3`.

**The hypotheses of `exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow` on the background
hold together at a curved background, and its conclusion holds there** for every solution of
`u = s + Θ u` with the weighted bounds of `s` and `D s` at `ℓ^p` and `ℓ^{p-1}`.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the
objects, jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not (ii).
NOT shown: `ε_J > 0`, a solution `u`, or a lower bound. -/
theorem grad_wardCorrection_hessianCurlDefect_le_zpow_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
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
        A' * layerScale L 1 Ω y ^ p * Real.exp (-(μ / 8 / 32 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1)
        1)))) (L : ℝ) 1 Ω y c₀))) → (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ξ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤ A₁ * layerScale L 1 Ω y ^
        (p - 1) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ
        : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) → ∀ (x : ι →
        ZMod (towerSize L (N + 1) 1)) (ν₁ μ' : ι), ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W
        l)) *ᵥ fun s' ↦ (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜
        (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W
        c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ (multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν₁), s'.2)) (x,
        μ')‖ ≤ C₃ * (A' + A₁) * layerScale L 1 Ω x ^ p * Real.exp (-(μ / 8 / 32 * layerDist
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
        s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤ C₄ * εJ * A' * layerScale L 1 Ω x ^ p *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single
        μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow
    b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj p hp).elim fun μ h ↦ ?_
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
'LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow

/-- info:
'LatticeGauge.Multiscale.grad_wardCorrection_hessianCurlDefect_le_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.grad_wardCorrection_hessianCurlDefect_le_zpow_curved_witness
