/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenCells
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletWardCorrection

/-!
# The contraction with Dirichlet conditions at the Green function of the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389, pp. 418–419, on `S = Ω₀` with Dirichlet conditions, at the
averages of CMP 109 (0.4): the class bounds of the contraction `Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S` and of
the solutions of `t = s + Θ_S t`, which are reductions on the cell-weighted bound of `G`, hold for
`G = (Δ_a↾S)⁻¹` with that premise discharged by
`exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells` (CMP 99 (3.42) on `Ω₀`).

## Main statements

* `exists_norm_extend_gaugeDefect_on_sub_inv_torusHessianMatrixOn_zpow_le`: `Θ_S` on `Y_p`.
* `exists_norm_le_two_mul_of_eq_add_gaugeDefect_on_inv_torusHessianMatrixOn`: the a priori bound
  of the solutions of `t = s + Θ_S t`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Domain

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
/-- **The contraction `Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S` with Dirichlet conditions on `Y_p`, with `G`
the Green function of the `1`-forms of `S`** (T. Bałaban, CMP 99 (1985), 389, pp. 418–419, on
`Ω₀ = S`, at the averages of CMP 109 (0.4)): the reduction
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le` at the contour frame with
its premise on `G = (Δ_a↾S)⁻¹` discharged by
`exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells` (CMP 99 (3.42) on `Ω₀`
summed over the cells). For `L ≥ 3`, `a > 0`, `r ≥ 0` and every integer `p` there are
`C₁, C₁Ξ, C₂, C₂Ξ, C_G ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that for every `S` whose
complement is `ϱ₀`-far from `Ω₁`, under the plaquette bound, the current bound `ε_J ℓ⁻³` and a
Hermitian `Ξ` in the sup form, every rate `0 ≤ r₀ ≤ λ₀` and source with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖(Θ_S s)(z)‖ ≤ (C₁ ε_J + C₁Ξ e) (1 + (C₂ ε_J + C₂Ξ e) e^{2 r₀ d} C_G) A ℓ(z)^p e^{-r₀ D(z, c₀)}`.
VALUE norms only. -/
theorem exists_norm_extend_gaugeDefect_on_sub_inv_torusHessianMatrixOn_zpow_le [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {r : ℝ} (hr : 0 ≤ r)
    (p : ℤ) :
    ∃ C₁ C₁Ξ C₂ C₂Ξ CG lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧
      0 ≤ CG ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 U l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (fun l ↦ 𝒜 (U l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *
              ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (r₀ : ℝ), 0 ≤ r₀ → r₀ ≤ lam₀ →
      ∀ (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L k Ω
            (fun l ↦ 𝒜 (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ 𝒜 (U l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ U - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ s y.1))))) -
          multiscaleLandauProjection S L k Ω
            (fun l ↦ 𝒜 (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ 𝒜 (U l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ U - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (T *ᵥ (((torusHessianMatrix b τᵣ U - Ξ).submatrix
                    (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                  (torusDiffMatrix
                      (fun l ↦ 𝒜 (U l))).submatrix
                    (Subtype.val : BondOn S κ → _)
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦
                        s y.1)))))))
          0) z‖ ≤
        (C₁ * εJ + C₁Ξ * e) *
          (1 + (C₂ * εJ + C₂Ξ * e) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * A' *
          layerScale L k Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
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
  obtain ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₁, ϱ₂, ε₂₁, ν₁, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₁, hε₂₁, H⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_sub_zpow_le b (fun x y ↦ congrArg Complex.re (htr x y))
      hτs hb proj hproj hγ hε₀ hC hL2 ha hr p
  obtain ⟨CG, rmax, hCG, hrmax, ϱT, εT, νT, hεT, HT⟩ :=
    exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells b τ htr hb (ι := ι)
      (κ := κ) hL ha (p - 1).natAbs
  refine ⟨C₁, C₁Ξ, C₂, C₂Ξ, CG, min lam₁ rmax, max (max ϱ₂ ϱT) 1, min ε₂₁ εT,
    max (max ν₁ νT) (2 * (8 * Fintype.card ι + 6 + 1) + 2 * (2 * Fintype.card ι + 3) + 6), hC₁,
    hC₁Ξ, hC₂, hC₂Ξ, hCG, lt_min hlam₁ hrmax, lt_min hε₂₁ hεT, fun N K _ k Ω hgeom hkK hν hsep S
      hSΩ o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh he hΞ Q hQ T hT c₀ r₀ hr₀ hr₀l s A' hs
      z ↦ ?_⟩
  have hϱ₂ : ϱ₂ ≤ max (max ϱ₂ ϱT) 1 := (le_max_left _ _).trans (le_max_left _ _)
  have hϱT : ϱT ≤ max (max ϱ₂ ϱT) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have hϱ1 : (1 : ℝ) ≤ max (max ϱ₂ ϱT) 1 := le_max_right _ _
  have hsep' {t : ℝ} (ht : t ≤ max (max ϱ₂ ϱT) 1) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hν₁ : ν₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hνT : νT ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  have hνN : 2 * (8 * Fintype.card ι + 6 + 1) + 2 * (2 * Fintype.card ι + 3) + 6 ≤ N :=
    (le_max_right _ _).trans hν
  have hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by
    have h1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * (2 * (2 * Fintype.card ι + 3) + 2) := by
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left L (by omega))
  have hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc 4 * L ^ k ≤ N * L ^ K := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    by_contra h
    have h0 := hSΩ y h y hy
    rw [SimpleGraph.dist_self, Nat.cast_zero] at h0
    linarith
  have hUS : ∀ pl ∈ (univ.filter fun pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) pl.site (squareWord pl),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary A) : A) - 1‖ ≤
        εT / layerScale L k Ω pl.site ^ 2 := fun pl _ ↦
    (hU pl).trans (div_le_div_of_nonneg_right (hεε.trans (min_le_right _ _)) (sq_nonneg _))
  have hp1 : |p - 1| ≤ (((p - 1).natAbs : ℕ) : ℤ) := (Int.abs_eq_natAbs (p - 1)).le
  have hTb := HT N K hN1 hN2 hνT k Ω o hkK hgeom h4L ho ho' (max (max ϱ₂ ϱT) 1) hϱT hsep F hF U S
    hΩS hSΩ hUS Q hQ (p - 1) hp1 r₀ hr₀ (hr₀l.trans (min_le_right _ _)) c₀ T hT
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hν₁ (hsep' hϱ₂) S
    (fun x hx y hy ↦ hϱ₂.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU εJ hεJ hJ Ξ e hΞh he hΞ c₀ T CG r₀ hCG hr₀
    (hr₀l.trans (min_le_left _ _)) hTb s A' hs z

open scoped Matrix.Norms.L2Operator in
/-- **The a priori bound `‖t‖ ≤ 2 ‖s‖` for `t = s + Θ_S t` with Dirichlet conditions, with `G` the
Green function of the `1`-forms of `S`** (T. Bałaban, CMP 99 (1985), 389, pp. 418–419, on
`Ω₀ = S`, at the averages of CMP 109 (0.4); the form on `S` of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_rows` for `N₀`): the
reduction `IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub` at
the contour frame with its premise on `G = (Δ_a↾S)⁻¹` discharged by
`exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells`. With the constants of the
statement, if `θ = (C₁ ε_J + C₁Ξ e) (1 + (C₂ ε_J + C₂Ξ e) e^{2 r₀ d} C_G) ≤ 1/2`, every solution of
`t = s + Θ_S t` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖t(z)‖ ≤ 2 A ℓ(z)^p e^{-r₀ D(z, c₀)}`. An a priori bound: the existence of `(1 - Θ_S)⁻¹` is not
stated here. VALUE norms only. -/
theorem exists_norm_le_two_mul_of_eq_add_gaugeDefect_on_inv_torusHessianMatrixOn [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {r : ℝ} (hr : 0 ≤ r)
    (p : ℤ) :
    ∃ C₁ C₁Ξ C₂ C₂Ξ CG lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧
      0 ≤ CG ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 U l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (fun l ↦ 𝒜 (U l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *
              ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (r₀ : ℝ), 0 ≤ r₀ → r₀ ≤ lam₀ →
      (C₁ * εJ + C₁Ξ * e) *
          (1 + (C₂ * εJ + C₂Ξ * e) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L k Ω
            (fun l ↦ 𝒜 (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ 𝒜 (U l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ U - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ t y.1))))) -
          multiscaleLandauProjection S L k Ω
            (fun l ↦ 𝒜 (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ 𝒜 (U l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ U - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (T *ᵥ (((torusHessianMatrix b τᵣ U - Ξ).submatrix
                    (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                  (torusDiffMatrix
                      (fun l ↦ 𝒜 (U l))).submatrix
                    (Subtype.val : BondOn S κ → _)
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ 𝒜 (U l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦
                        t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
      ‖euclideanField t z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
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
  obtain ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₁, ϱ₂, ε₂₁, ν₁, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₁, hε₂₁, H⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub b
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha hr p
  obtain ⟨CG, rmax, hCG, hrmax, ϱT, εT, νT, hεT, HT⟩ :=
    exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells b τ htr hb (ι := ι)
      (κ := κ) hL ha (p - 1).natAbs
  refine ⟨C₁, C₁Ξ, C₂, C₂Ξ, CG, min lam₁ rmax, max (max ϱ₂ ϱT) 1, min ε₂₁ εT,
    max (max ν₁ νT) (2 * (8 * Fintype.card ι + 6 + 1) + 2 * (2 * Fintype.card ι + 3) + 6), hC₁,
    hC₁Ξ, hC₂, hC₂Ξ, hCG, lt_min hlam₁ hrmax, lt_min hε₂₁ hεT, fun N K _ k Ω hgeom hkK hν hsep S
      hSΩ o ho ho' F hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh he hΞ Q hQ T hT c₀ r₀ hr₀ hr₀l hθ t s A'
      hts hs z ↦ ?_⟩
  have hϱ₂ : ϱ₂ ≤ max (max ϱ₂ ϱT) 1 := (le_max_left _ _).trans (le_max_left _ _)
  have hϱT : ϱT ≤ max (max ϱ₂ ϱT) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have hϱ1 : (1 : ℝ) ≤ max (max ϱ₂ ϱT) 1 := le_max_right _ _
  have hsep' {t : ℝ} (ht : t ≤ max (max ϱ₂ ϱT) 1) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hν₁ : ν₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hνT : νT ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hν
  have hνN : 2 * (8 * Fintype.card ι + 6 + 1) + 2 * (2 * Fintype.card ι + 3) + 6 ≤ N :=
    (le_max_right _ _).trans hν
  have hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by
    have h1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * (2 * (2 * Fintype.card ι + 3) + 2) := by
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left L (by omega))
  have hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc 4 * L ^ k ≤ N * L ^ K := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    by_contra h
    have h0 := hSΩ y h y hy
    rw [SimpleGraph.dist_self, Nat.cast_zero] at h0
    linarith
  have hUS : ∀ pl ∈ (univ.filter fun pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) pl.site (squareWord pl),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary A) : A) - 1‖ ≤
        εT / layerScale L k Ω pl.site ^ 2 := fun pl _ ↦
    (hU pl).trans (div_le_div_of_nonneg_right (hεε.trans (min_le_right _ _)) (sq_nonneg _))
  have hp1 : |p - 1| ≤ (((p - 1).natAbs : ℕ) : ℤ) := (Int.abs_eq_natAbs (p - 1)).le
  have hTb := HT N K hN1 hN2 hνT k Ω o hkK hgeom h4L ho ho' (max (max ϱ₂ ϱT) 1) hϱT hsep F hF U S
    hΩS hSΩ hUS Q hQ (p - 1) hp1 r₀ hr₀ (hr₀l.trans (min_le_right _ _)) c₀ T hT
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hν₁ (hsep' hϱ₂) S
    (fun x hx y hy ↦ hϱ₂.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU εJ hεJ hJ Ξ e hΞh he hΞ c₀ T CG r₀ hCG hr₀
    (hr₀l.trans (min_le_left _ _)) hTb hθ t s A' hts hs z

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_extend_gaugeDefect_on_sub_inv_torusHessianMatrixOn_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_extend_gaugeDefect_on_sub_inv_torusHessianMatrixOn_zpow_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_on_inv_torusHessianMatrixOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_le_two_mul_of_eq_add_gaugeDefect_on_inv_torusHessianMatrixOn
