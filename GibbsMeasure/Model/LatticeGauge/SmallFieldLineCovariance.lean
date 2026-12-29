/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormOperator

/-!
# The line covariance at a small-field background

On the tower of tori with a background `U` whose plaquettes are small at the finest scale,
`‖U_p - 1‖ ≤ α₀ η²`, `η = L^{-K}`, let `T_U = multiscaleOneFormOperator univ L (K - i) … Q' Q a` be
the operator of the `1`-forms at level `i`, with `Q'` the corner tower gauge average at `U` and
`Q = m^d · toMatrix Q^B_i(U)` the line sums of the tower (`m = L^{K-i}`). This file proves the
background analogue of rs17 (14.15) (the lower bound of T. Bałaban, CMP 99 (1985), 389,
Proposition 2.7, at the background), with the constant `towerLiftEnergyConst`:

  `(1 - χ² ε)² ∑_c ‖y_c‖²_b ≤ C m^{-(d+4)} ⟨ỹ, Q T_U⁻¹ Qᴴ ỹ⟩`

(`exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec_of_towerGaugeAverage`),
uniformly in `N` and `K`, for `α₀ ≤ κ₀` and `a > 0`. It is the reduction
`exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec` (the lift of rs17 (14.14)
and its energy) with the invertibility of `T_U` discharged by the covariant principal coercivity
`exists_posDef_multiscaleOneFormOperator` (rs17 (19.4) at `U`, O-1 / N1.1) and the loops of the
tower near `1` discharged by the plaquette bound
(`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`, `towerLoopsNear_of_plaquettes`; `κ₀`
shrunk accordingly).

**Source strength.** The constants `C = towerLiftEnergyConst ι A L χ α₀ a i` and the defect
`ε = towerLiftDefectConst ι A L α₀ i` are those of the reduction; at `U = 1` this `C` is not the
printed `C_J = 4 K_d + a` of rs17 (14.15) (rs17 `solution-r7.md` l. 2621–2623), which is proved at
`U = 1` as the second conjunct of `exists_blockNorm_inv_lineCovariance_le`
(`MultiscaleLineCovarianceDecay`). The coupling is `a > 0`: at `a = 0` the operator has no
averaging term and `exists_posDef_multiscaleOneFormOperator` does not apply. `T_U` depends on `Q'`
only through its kernel; `Q'` is the corner tower gauge average at `U` of
`exists_posDef_multiscaleOneFormOperator`.

## References

* rs17 `solution-r7.md`, §14.4, (14.14), (14.15); §19, (19.4).
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389,
  Proposition 2.7.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

/-- **The background analogue of rs17 (14.15)** (the lower bound of T. Bałaban, CMP 99 (1985),
389, Proposition 2.7, at a small-field background `U`), with the constant `towerLiftEnergyConst`:
there are `χ, κ₀ > 0` such that, for the corner tower gauge average `Q'` at `U`, the line sums
`Q = m^d · toMatrix Q^B_i(U)` and `a > 0`, under the hypotheses of
`exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec` other than the loops of
the tower near `1` (discharged by the plaquette bound) and `α₀ ≤ κ₀`,
`(1 - χ² ε)² ∑_c ‖y_c‖²_b ≤ C m^{-(d+4)} ⟨ỹ, Q T_U⁻¹ Qᴴ ỹ⟩`, `m = L^{K-i}`,
`C = towerLiftEnergyConst ι A L χ α₀ a i`, `ε = towerLiftDefectConst ι A L α₀ i`, uniformly in `N`
and `K`. `T_U` is invertible by `exists_posDef_multiscaleOneFormOperator` (rs17 (19.4) at `U`). -/
theorem exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec_of_towerGaugeAverage
    [Nonempty ι] (b : Module.Basis κ ℝ (selfAdjoint A)) (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      4 * (3 * Fintype.card ι + 2) + 2 * (7 * Fintype.card ι + 5) ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ α₀ : ℝ, 0 ≤ α₀ → α₀ ≤ κ₀ → 2 * α₀ < stepCompareRadius ι A L →
      432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i, i ≤ K → χ ^ 2 * towerLiftDefectConst ι A L α₀ i ≤ 1 →
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
        Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
          ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
            (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
          else 0) →
        Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
          LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
            (towerBlockSumAverage contourFamily U i)
              (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
        ∀ a : ℝ, 0 < a → ∀ y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
        (1 - χ ^ 2 * towerLiftDefectConst ι A L α₀ i) ^ 2 * ∑ c, ∑ α, b.repr (y c) α ^ 2 ≤
          towerLiftEnergyConst ι A L χ α₀ a i * (((L : ℝ) ^ (K - i))⁻¹) ^ (Fintype.card ι + 4) *
            RCLike.re (star (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
                (K - i) (fun _ ↦ univ) × κ ↦
                ((b.repr (y ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
              ((Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
                  κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *
                (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a)⁻¹ *
                (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
                  κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ) *ᵥ
                fun r ↦ ((b.repr (y ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ))) := by
  obtain ⟨r, hr, χ, hχ, H⟩ :=
    exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec (ι := ι) b hL hτ hb
  obtain ⟨κ₀, hκ₀, P⟩ := exists_posDef_multiscaleOneFormOperator (ι := ι) hL hτ hb
  set m' : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hm'
  have hm'0 : 0 ≤ m' := by positivity
  have hr' : 0 < r / (m' + 1) := by positivity
  refine ⟨χ, hχ, min κ₀ (r / (m' + 1) / 4), lt_min hκ₀ (by positivity),
    fun N K _ hN hNb U α₀ hα₀ hακ hρ hκ hUp i hi hχε Q' Q hQ' hQ a ha y ↦ ?_⟩
  have hακ₀ := hακ.trans (min_le_left _ _)
  have hαr := hακ.trans (min_le_right _ _)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast one_le_two.trans hL
  -- the loops of the tower are near `1`: every level's plaquettes are within `2 α₀`
  have hloops : TowerLoopsNear A L N K r U := by
    refine towerLoopsNear_of_plaquettes U (a := 2 * α₀) (by positivity) (by linarith)
      fun j hj p ↦ (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ hUp hj
        p).trans ?_
    have h0 : 0 ≤ (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ := by positivity
    have h1 : (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hL1 (Nat.sub_le K j)
    calc 2 * α₀ * ((L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 2 * α₀ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) (by positivity)
      _ = 2 * α₀ := mul_one _
  exact H N K hN hNb U hloops α₀ hα₀ hρ hκ hUp i hi hχε Q' Q hQ a ha.le
    (P N K hN U α₀ hα₀ hακ₀ hUp i hi Q' Q hQ' hQ a ha).2 y

end LatticeGauge
