/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerInverse

/-!
# The gauge-fixed block-sum form at the constant curvature backgrounds: the Landau assembly

The Landau assembly (rs21 §9) at the backgrounds `U_s = curvatureBackground L N K t₀ θ c s`, with
`D = X` the matrix of the gauge directions, `T = m^{d/2} P'`, `P'` the matrix of the average of
gauge functions `towerGaugeAverage F U_s (K - k)`, `m = L^k`, and the energy
`S x = xᵀ H x + m^{d-4} ‖Q^B x‖²`. Its data are proved at `U_s`: the right inverse (b2,
`exists_matrix_rightInverse_towerGaugeAverage_curvatureBackground`), `‖T‖ ≤ 1`
(`toMatrix_towerGaugeAverage_mulVec_dotProduct_le`), the Poincaré inequality (c,
`exists_dotProduct_le_of_toMatrix_towerGaugeAverage_curvatureBackground_mulVec_eq_zero`), the gauge
invariance of `S` (a, `exists_gaugeFixedEnergy_sub_curvatureBackground`) and the curl form of the
Hessian ((7.1), `abs_dotProduct_towerHessianMatrix_curvatureBackground_sub_curl_le`); the slice step
is `Matrix.inv_sq_mul_dotProduct_le_of_forall_exists_dist` ((7.4)).

* `exists_forall_le_gaugeFixed_curvatureBackground_of_dist`: **reduction of rs21 (T-Us), (9.3), to
  the distance estimate (6.5)**: for any constants `C_d > 0` and `C_ε` there are `κ₀ > 0` and
  `K' > 0`, depending on `d`, `L`, `τ`, `b`, `C_d`, `C_ε` only, such that for
  `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀` and every `k ≤ K` at which every field `a` is within
  `C_d (m² ∑_p τ (C_p(a)²) + m^{d-2} ‖Q^B a‖² + (C_ε |s| Θ ‖t₀‖ m²)² ‖a‖²)` of a gauge direction
  `X ν`, `Q' ν = 0`, the Landau projection `R` exists and
  `m⁻² ‖x‖² ≤ K' (xᵀ H x + ‖R Xᵀ x‖² + m^{d-4} ‖Q^B x‖²)` for every `x`. The distance estimate at
  `U_s` itself (rs21 (5.2) on the cubes of `3^d` cells and the gluing (6.5)) is
  `exists_dist_curvatureBackground` (`CurvatureTowerGlue`, `F = contourFamily`); the
  unconditional statement is `exists_forall_le_gaugeFixed_curvatureBackground` there, with
  `m^{d-4} = 1` for `d = 4` (the source).
-/

@[expose] public section

open Matrix

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

/-- **Reduction of rs21 (T-Us), (9.3), to the distance estimate (6.5)** (T. Bałaban, CMP 99 (1985),
389, (3.26)–(3.30), at the constant curvature backgrounds): for any `C_d > 0` and `C_ε` there are
`κ₀ > 0` and `K' > 0` such that for `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, every `k ≤ K`, `m = L^k`, at which
every `a` is within `C_d (m² ∑_p τ (C_p(a)²) + m^{d-2} ‖Q^B a‖² + (C_ε |s| Θ ‖t₀‖ m²)² ‖a‖²)` of a
gauge direction `X ν` with `Q'_{K-k}(U_s) ν = 0` (rs21 (6.5); `C_p` the covariant curl), the
orthogonal projection `R` onto `XᵀX (ker Q')` satisfies
`m⁻² ‖x‖² ≤ K' (xᵀ H x + ‖R Xᵀ x‖² + m^{d-4} ‖Q^B x‖²)` for every `x`: the Landau assembly
`Matrix.exists_projection_laplacian_forall_le_gaugeFixed` with the slice step (7.4),
`C_s = 4 C_d`. The distance estimate at `U_s` (rs21 §§5–6) is `exists_dist_curvatureBackground`
(`CurvatureTowerGlue`, `F = contourFamily`). -/
theorem exists_forall_le_gaugeFixed_curvatureBackground_of_dist (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {Cd Cε : ℝ}
    (hCd : 0 < Cd) :
    ∃ κ₀ > 0, ∃ K' > 0, ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ U, U = curvatureBackground L N K t₀ θ c s →
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage F U (K - k)) →
      ∀ H, H = towerHessianMatrix b τ Finset.univ U k 0 →
      (∀ a : levelCoordIndex ι κ L N K → ℝ, ∃ ν : (ι → ZMod (towerSize L N K)) × κ → ℝ,
        towerGaugeAverage F U (K - k) (fun y ↦ ∑ a', ν (y, a') • b a') = 0 ∧
        (a - X *ᵥ ν) ⬝ᵥ (a - X *ᵥ ν) ≤ Cd * (((L : ℝ) ^ k) ^ 2 *
          ∑ p, τ (covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p *
            covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p) +
          ((L : ℝ) ^ Fintype.card ι) ^ k / ((L : ℝ) ^ k) ^ 2 * ((QB *ᵥ a) ⬝ᵥ (QB *ᵥ a)) +
          (Cε * (|s| * Θ * ‖t₀‖ * ((L : ℝ) ^ k) ^ 2)) ^ 2 * (a ⬝ᵥ a))) →
      ∃ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
        (∀ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
        (∀ f, ∃ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
          Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
        (∀ v, (∀ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
        ∀ x, (((L : ℝ) ^ k) ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ K' * (x ⬝ᵥ (H *ᵥ x) +
          (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) +
          ((L : ℝ) ^ Fintype.card ι) ^ k / (((L : ℝ) ^ k) ^ 2) ^ 2 * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x))) := by
  classical
  obtain ⟨κ₂, hκ₂, J₀, J₁, J₂, HJ⟩ :=
    exists_matrix_rightInverse_towerGaugeAverage_curvatureBackground (A := A) hL hτ hb hF
  obtain ⟨κP, hκP, HP⟩ :=
    exists_dotProduct_le_of_toMatrix_towerGaugeAverage_curvatureBackground_mulVec_eq_zero
      (A := A) hL hτ hb hF
  obtain ⟨κa, hκa, Ha⟩ := exists_gaugeFixedEnergy_sub_curvatureBackground (ι := ι) L b τ hτ hF
  set h := 2 * ‖τ‖ * (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
    ∑ a, ‖(b a : A)‖ ^ 2 with hh
  have h0 : 0 ≤ h := by positivity
  set D := 2 * Cd * (Cε ^ 2 + 1) + 4 * Cd * h + 1 with hD
  have hD0 : 0 < D := by positivity
  set P := 2 * Real.sqrt (Fintype.card ι) with hP
  set CL := 6 + 4 * (4 * P ^ 2 * (1 + J₁ ^ 2) + 2 * J₀ ^ 2 + 1) ^ 4 * (2 * (J₂ ^ 2 + 1)) ^ 2
    with hCL
  refine ⟨min (min κ₂ κP) (min κa (1 / D)), by positivity, 2 * CL * (4 * Cd) + 2 * P ^ 2,
    by positivity, fun N K _ hN t₀ θ c s Θ hq hΘ hκ k hk U hU X hX QB hQB H hH hdist ↦ ?_⟩
  have h₂ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₂ :=
    hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hP' : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κP :=
    hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha' : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κa :=
    hκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR' : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ 1 / D :=
    hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨J, hTJ, hJ, hDJ, hΔJ⟩ := HJ N K hN t₀ θ c s Θ hq hΘ h₂ k hk
  rw [← hU] at hTJ hDJ hΔJ
  rw [← hX] at hDJ hΔJ
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  obtain ⟨B, hB⟩ : ∃ B, B = |s| * Θ * ‖t₀‖ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (L : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨ad, had⟩ : ∃ ad, ad = ((L : ℝ) ^ Fintype.card ι) ^ k := ⟨_, rfl⟩
  rw [← hm] at hDJ hΔJ hdist
  rw [← had] at hTJ
  rw [← had, ← hm]
  rw [← hB] at hR' hdist
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmK : m ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 := by
    rw [hm]
    have := pow_le_pow_right₀ hL1 hk
    gcongr
  have hβ : B * m ^ 2 ≤ 1 / D := (mul_le_mul_of_nonneg_left hmK hB0).trans hR'
  have hβ0 : 0 ≤ B * m ^ 2 := by positivity
  have hD1 : 1 / D ≤ 1 := by
    rw [div_le_one hD0]
    have : 0 ≤ 2 * Cd * (Cε ^ 2 + 1) + 4 * Cd * h := by positivity
    linarith
  have hDβ : D * (B * m ^ 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hβ hD0.le
    rwa [mul_one_div_cancel hD0.ne'] at this
  have ha0 : 0 < ad := by rw [had]; positivity
  have hsa : Real.sqrt ad ≠ 0 := (Real.sqrt_pos.2 ha0).ne'
  obtain ⟨P', hP'def⟩ : ∃ P', P' = LinearMap.toMatrix (levelSiteBasis (L := L) (N := N) b K)
      (levelSiteBasis (L := L) (N := N) b (K - k)) (towerGaugeAverage F U (K - k)) := ⟨_, rfl⟩
  rw [← hP'def] at hTJ
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt ad • P' := ⟨_, rfl⟩
  rw [← hT] at hTJ
  have hTP (f : (ι → ZMod (towerSize L N K)) × κ → ℝ) : T *ᵥ f = 0 ↔
      towerGaugeAverage F U (K - k) (fun y ↦ ∑ a, f (y, a) • b a) = 0 := by
    rw [hT, smul_mulVec, smul_eq_zero, or_iff_right hsa, hP'def, toMatrix_mulVec_eq_equivFun,
      levelSiteBasis_equivFun_symm_apply, LinearEquiv.map_eq_zero_iff]
  have hTle (f : (ι → ZMod (towerSize L N K)) × κ → ℝ) : (T *ᵥ f) ⬝ᵥ (T *ᵥ f) ≤ f ⬝ᵥ f := by
    rw [hT, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt ha0.le, had, hP'def]
    exact toMatrix_towerGaugeAverage_mulVec_dotProduct_le hτ hb hF U hk f
  -- the Poincaré inequality on the kernel (c)
  have hPc (f : (ι → ZMod (towerSize L N K)) × κ → ℝ) (hf : T *ᵥ f = 0) :
      f ⬝ᵥ f ≤ (P * m) ^ 2 * ((X *ᵥ f) ⬝ᵥ (X *ᵥ f)) := by
    have hf' : P' *ᵥ f = 0 := by
      rw [hT, smul_mulVec, smul_eq_zero, or_iff_right hsa] at hf
      exact hf
    rw [hP'def, hU] at hf'
    have := HP N K hN t₀ θ c s Θ hq hΘ hP' k hk f hf'
    rw [← hU, ← hX, ← hm] at this
    refine this.trans_eq ?_
    rw [hP, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  -- the energy and its gauge invariance (a)
  obtain ⟨S, hS⟩ : ∃ S : (levelCoordIndex ι κ L N K → ℝ) → ℝ,
      S = fun x ↦ x ⬝ᵥ (H *ᵥ x) + ad / (m ^ 2) ^ 2 * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x)) := ⟨_, rfl⟩
  have hSD (x : levelCoordIndex ι κ L N K → ℝ) (ν : (ι → ZMod (towerSize L N K)) × κ → ℝ)
      (hν : T *ᵥ ν = 0) : S (x - X *ᵥ ν) = S x := by
    have hν' := (hTP ν).1 hν
    rw [hU] at hν'
    have := Ha N K t₀ θ c s Θ hq hΘ ha' k hk (ad / (m ^ 2) ^ 2) x ν hν'
    rw [← hU, ← hX, ← hQB, ← hH] at this
    rw [hS]
    exact this
  -- the slice step (7.4)
  have hDsplit : D * (B * m ^ 2) = 2 * Cd * ((Cε ^ 2 + 1) * (B * m ^ 2)) +
      4 * Cd * (h * B) * m ^ 2 + B * m ^ 2 := by
    rw [hD]
    ring
  have hε : 2 * Cd * (Cε * (B * m ^ 2)) ^ 2 ≤ 1 := by
    have hβ1 : B * m ^ 2 ≤ 1 := hβ.trans hD1
    have e0 : (B * m ^ 2) ^ 2 ≤ B * m ^ 2 := pow_le_of_le_one hβ0 hβ1 two_ne_zero
    have e1 : (Cε * (B * m ^ 2)) ^ 2 ≤ (Cε ^ 2 + 1) * (B * m ^ 2) := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left e0 (sq_nonneg Cε)
      linarith only [this, hβ0]
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * Cd)
    have e3 : 0 ≤ 4 * Cd * (h * B) * m ^ 2 := by positivity
    linarith only [e2, e3, hDsplit, hDβ, hβ0]
  have hh' : 4 * Cd * (h * B) * m ^ 2 ≤ 1 := by
    have e3 : 0 ≤ 2 * Cd * ((Cε ^ 2 + 1) * (B * m ^ 2)) := by positivity
    linarith only [e3, hDsplit, hDβ, hβ0]
  have hcurl (a : levelCoordIndex ι κ L N K → ℝ) : |a ⬝ᵥ (H *ᵥ a) - ∑ p, τ (covariantCurlC
      (Pi.single · 1) U (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p *
        covariantCurlC (Pi.single · 1) U (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p)| ≤
      h * B * (a ⬝ᵥ a) := by
    have := abs_dotProduct_towerHessianMatrix_curvatureBackground_sub_curl_le b τ hτ (c := c) hq
      hΘ k a
    rw [← hU, ← hH, ← hB] at this
    refine this.trans_eq ?_
    rw [hh]
  have hslice (z : levelCoordIndex ι κ L N K → ℝ)
      (hz : ∀ ν, T *ᵥ ν = 0 → z ⬝ᵥ (X *ᵥ ν) = 0) : (m ^ 2)⁻¹ * (z ⬝ᵥ z) ≤ 4 * Cd * S z := by
    have H74 := Matrix.inv_sq_mul_dotProduct_le_of_forall_exists_dist X T H
      (fun a ↦ ∑ p, τ (covariantCurlC (Pi.single · 1) U
          (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p *
        covariantCurlC (Pi.single · 1) U (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p))
      (fun a ↦ ad / m ^ 2 * ((QB *ᵥ a) ⬝ᵥ (QB *ᵥ a))) hm0 hCd hε hh'
      (fun a ↦ by
        obtain ⟨ν, hν, hd⟩ := hdist a
        refine ⟨ν, (hTP ν).2 hν, hd.trans_eq ?_⟩
        rw [had])
      hcurl z hz
    refine H74.trans_eq ?_
    rw [hS]
    ring
  obtain ⟨R, hRN, hsol, hkill, hLS⟩ := Matrix.exists_projection_laplacian_forall_le_gaugeFixed
    X T J hm0 (by positivity : (0 : ℝ) < 4 * Cd) hTJ hTle hJ hDJ hΔJ hPc S hSD hslice
  refine ⟨R, fun μ hμ ↦ hRN μ ((hTP μ).2 hμ), fun f ↦ ?_,
    fun v hv ↦ hkill v fun μ hμ ↦ hv μ ((hTP μ).1 hμ), fun x ↦ ?_⟩
  · obtain ⟨μ, hμ, e⟩ := hsol f
    exact ⟨μ, (hTP μ).1 hμ, e⟩
  · refine (hLS x).trans_eq ?_
    rw [hS]
    ring

end LatticeGauge
