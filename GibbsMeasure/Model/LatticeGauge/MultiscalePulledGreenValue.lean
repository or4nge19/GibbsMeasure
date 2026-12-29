/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumn

/-!
# The values of the constrained Green operator of the pulled form: the Ward correction at `ℓ^p`

T. Bałaban, CMP 99 (1985), 389. The constrained Green operator of the pulled form is
`K - (P - K 𝒲) N (Pᴴ - 𝒲ᴴ K)` (`exists_pullbackGauge_constrainedGreen_eq_of_plaquette`); on a datum
`f` its correction is `(A - G̃ 𝒲) t` at the solution `t` of `t = s₀ + Θ t` with the source
`s₀ = Aᴴ f - 𝒲ᴴ G̃ f`, read at the weight `ℓ¹` for data of size `ℓ⁰`.

* `exists_norm_wardCorrection_hessianCurlDefect_le_zpow`: the correction `(A - G̃ 𝒲) t` on the
  solutions of `t = s + Θ t` from the weight `ℓ^p` to the weight `ℓ^{p+1}`, every `|p - 1| ≤ 3`,
  at every small enough rate, with the constants chosen before the plaquette constant and the
  bound of the current (at `p = -1`, `exists_norm_wardCorrection_hessianCurlDefect_le`).

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the bound `ε_J ℓ⁻³` of the current; the averages of the `1`-forms are a
READING of `Q_j(U)` of (3.15); VALUE norms only.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.116)–(3.126), pp. 418–420.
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
/-- Said first: as for `exists_norm_wardCorrection_hessianCurlDefect_le` (the print's averages
(3.15) read as the carrier's tower block-sum averages, a READING of `Q_j(U)`, T. Bałaban, CMP 99
(1985), 389; all links of the torus in the place of a domain with Dirichlet conditions, p. 417; the
plaquette bound in the place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; VALUE
norms only), the sources at the weight `ℓ^p`.

**The correction `(A - G̃ 𝒲) t` of the Green operators on the solutions of `t = s + Θ t` at the
print's objects, from the weight `ℓ^p` to the weight `ℓ^{p+1}`, at every small enough rate, with the
constants chosen before the plaquette constant and the bound of the current** (the objects of
`exists_norm_wardCorrection_hessianCurlDefect_le`): for `L ≥ 3`, `a > 0` and every integer `p` with
`|p - 1| ≤ 3` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C₃, C₄ ≥ 0`, `ε_* > 0`,
`ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `p`, `μ` and the colour algebra with `b`,
`τ`, `π`, bound before the volume, the depth, the geometry, the separation and the background, such
that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most
`ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, every solution of `t = s + Θ t` with
`‖s(y)‖ ≤ A' ℓ(y)^p e^{-(μ/256) D(y, c₀)}` has
`‖(A t)(x, ν)‖ ≤ C₃ A' ℓ(x)^{p+1} e^{-(μ/256) D(x, c₀)}` and `‖(G̃ 𝒲 t)(x, ν)‖ ≤ C₄ ε_J A'
ℓ(x)^{p+1} e^{-(μ/256) D(x, c₀)}`. At `p = -1` this is
`exists_norm_wardCorrection_hessianCurlDefect_le`; `p = 1` is the weight `ℓ¹` at which the source
`Aᴴ f - 𝒲ᴴ G̃ f` of the correction of the constrained Green operator of the pulled form is read (its
bound is not proved here). Proof: as there,
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub` at `p` and the
bound of `G̃ : X_{p-1} → X_{p+1}` from
`exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` at `p - 1`. -/
theorem exists_norm_wardCorrection_hessianCurlDefect_le_zpow [Nonempty ι] [Nonempty κ]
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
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
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
            C₃ * A' * layerScale L k Ω x ^ (p + 1) * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
          ‖euclideanField (fun l' ↦ (((1 - constrainedMinimizer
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
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                    ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            C₄ * εJ * A' * layerScale L k Ω x ^ (p + 1) * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  intro p hp
  have hL2 : 2 ≤ L := by omega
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
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha p).elim
    fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun lam₀ h ↦
      h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₀ h4 ↦ ?_
  have hC₁ := h4.1
  have hC₂ := h4.2.1
  have hC₃ := h4.2.2.1
  have hC₄ := h4.2.2.2.1
  have hlam₀ := h4.2.2.2.2.1
  have hε₂ := h4.2.2.2.2.2.1
  have H4 := h4.2.2.2.2.2.2
  have hsmall : ∀ X : ℝ, 0 ≤ X → ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, 0 ≤ x → x ≤ e →
      C₁ * x + C₂ * x ^ 2 * X ≤ 1 / 2 := fun X hX ↦
    ⟨min 1 (1 / (4 * (C₁ + C₂ * X + 1))), lt_min one_pos (by positivity), fun x hx0 hx ↦ by
      have hb : x * (4 * (C₁ + C₂ * X + 1)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).1 (hx.trans (min_le_right _ _))
      have hm := mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hx0 (hx.trans (min_le_left _ _)) two_ne_zero) (mul_nonneg hC₂ hX)
      nlinarith [hm, hb, hx0]⟩
  obtain ⟨μ₃, hμ₃, H3⟩ := exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha
  refine ⟨min μ₃ (256 * lam₀), lt_min hμ₃ (by positivity), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C, εs₃, ϱs₃, νs₃, hC0, hεs₃, H3'⟩ := H3 μ hμ (hμ₀.trans (min_le_left _ _))
  have hμl : μ / 8 / 32 ≤ lam₀ := by linarith only [hμ₀.trans (min_le_right _ _)]
  have hCG : 0 ≤ C * (L : ℝ) ^ (p - 1).natAbs :=
    mul_nonneg hC0 (pow_nonneg (Nat.cast_nonneg L) _)
  have hX : 0 ≤ Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ (p - 1).natAbs) := mul_nonneg (Real.exp_pos _).le hCG
  obtain ⟨eJ, heJ, HJ⟩ := hsmall _ hX
  refine ⟨2 * C₃, 2 * Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ (p - 1).natAbs) * C₄, min ε₂ εs₃,
    eJ, max ϱ₀ ϱs₃, max ν₀ νs₃,
    mul_nonneg (by norm_num) hC₃,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCG) hC₄,
    lt_min hε₂ hεs₃, heJ,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb c₀ u s A' hu hs
      x ν ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hϱ)
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have key := H4 N K k Ω hgeom hkK (Nat.zero_le _) ((le_max_left _ _).trans hN) hsep₀
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ hJ c₀ _
    (C * (L : ℝ) ^ (p - 1).natAbs) (μ / 8 / 32) hCG
    (div_nonneg (div_nonneg hμ.le (by norm_num)) (by norm_num)) hμl
    (fun f B r₁ hr₁ hf x' ν' ↦ H3' N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
      ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW Qb hQb
      (p - 1) hp c₀ f B r₁ hr₁ hf x' ν')
    (HJ εJ hεJ hεJs) u s A' hu hs
  have hk := key.2 x ν
  refine ⟨hk.1.trans_eq ?_, hk.2.trans_eq ?_⟩
  · ring
  · rw [show p - 1 + 2 = p + 1 by ring]
    ring

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_le_zpow
