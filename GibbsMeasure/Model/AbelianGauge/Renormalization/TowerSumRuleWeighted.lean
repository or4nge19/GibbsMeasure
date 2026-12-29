/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseSumRule
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerFieldWeighted

/-!
# The terms of the sum rule of the photon tower are integrable against the weight `det B`

QED3_supplement.tex l.4571-4575 (Theorem 5.16, proof, Step 6), used at a general block field in
Proposition 6.2, proof, Step 1 (l.5144-5161): "the function `det B ‖B⁻¹ 𝓡^* Ψ_u‖²` is bounded,
and therefore `‖ψ‖²`, `‖Φ‖²` and `(ψ, ∇^*∇ψ)` are integrable", `ψ = b_⋆ B⁻¹ 𝓡^* Ψ_u`,
`Φ = 𝒟 Ψ_u`. The Lean route for the last two: by the pointwise sum rule (SR)
(`TowerCoarseSumRule`) and the nonnegativity of the Wilson energy,
`b⁻¹ det B ‖Φ‖² ≤ det B Re (Ψ, 𝒟 Ψ) + L^k |m| det B ‖ψ‖²` off the null set `{det B = 0}`; the
right side is integrable (`TowerCoarseWeighted`, `TowerFieldWeighted`), and `det B ‖Φ‖²` is
almost everywhere a measurable function of the continuous representative of `det B · 𝒟`; then
`det B (ρ/2)(ψ, ∇^*∇ψ)` is the remaining term of (SR).

* `AbelianGauge.towerCoarseOperator_sumRule_of_circle`: (SR) at a given `U(1)` link field equal
  to the fine link field of the tower;
* `AbelianGauge.integrableOn_norm_det_mul_towerSumRule_terms`: for a Hermitian family `σ`,
  balanced nonnegative weights, `ρ ≥ 0`, `L > 1`, depth `k ≥ 1`, at every real mass, terminal
  field and coarse vector, wherever `det B` is a unit almost everywhere on the box: the three
  functions `det B ‖ψ‖²`, `det B ‖Φ‖²`, `det B (ρ/2)(ψ, ∇^*∇ψ)` are integrable on the box;
* `AbelianGauge.integrableOn_norm_det_mul_towerSumRule_terms_of_constCoeff_ne_zero`: at the
  chamber spin matrices and the standard weights, at every real added mass and terminal field
  at which the scalar part of the density of the tower is nonzero.

The fields are those of `exists_circle_towerCoarseOperator_sumRule`: `ψ` is the mean field with
its dilation factor `L^{-3k/2}`, the chamber inner product has the weight `1/48`. The print's
hypotheses `Σ_3 u = u` and `|Ψ_u(y)|² = ℓ_⋆⁻³` are not needed: the statements hold for every
coarse vector.

## References

* QED3_supplement.tex: Theorem 5.16, statement (l.4444-4480) and proof, Steps 6 and 11
  (l.4559-4575, l.4625-4632); Proposition 6.2, proof, Step 1 (l.5139-5184).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

section Weighted

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The pointwise sum rule at a given `U(1)` link field** (QED3_supplement.tex l.4474-4478,
(SR)): `exists_circle_towerCoarseOperator_sumRule` with the link field named. For a Hermitian
spin family and balanced weights, at every depth, real mass, terminal field and fluctuation at
which `det B` is a unit, for the `U(1)` field `u` whose coercion is the fine link field of the
tower, and every coarse vector `v`. -/
theorem towerCoarseOperator_sumRule_of_circle (γ : Fin 3 → Matrix s s ℂ)
    (hγ : ∀ ν, (γ ν).IsHermitian) (w : Fin 4 → ℝ)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ) (k N : ℕ) [NeZero N]
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hF : IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det)
    (u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : towerSeamLinkField L k N q αχ A ζ = fun c ↦ (u c : ℂ))
    (v : (Fin 3 → ZMod N) × s → ℂ) :
    let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ) *ᵥ v)
    let Φ := towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v
    (star v ⬝ᵥ Φ).re = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖Φ i‖ ^ 2 +
      (L : ℝ) ^ k * (m * (1 / 48 * ∑ i, ‖ψ i‖ ^ 2) +
        ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) u w ψ)) := by
  obtain ⟨u', hu', h⟩ :=
    exists_circle_towerCoarseOperator_sumRule L γ hγ w hwb ρ k N q αχ m A ζ hF
  have huu : u' = u := funext fun c ↦ Circle.coe_injective (congrFun (hu'.symm.trans hu) c)
  subst huu
  exact h v

/-- **`det B ‖ψ‖²`, `det B ‖Φ‖²` and `det B (ρ/2)(ψ, ∇^*∇ψ)` are integrable on the box**
(QED3_supplement.tex l.4571-4575; l.5144: the means under the measure proportional to
`det B mup`): for a Hermitian family `σ`, balanced nonnegative weights, `ρ ≥ 0` and `L > 1`, at
the doubled family `diag(σ, -σ)`, at every depth `k ≥ 1`, real mass, terminal field and radii
at which `det B(A, E z)` is a unit for almost every `z` of the box, for the `U(1)` fields `u z`
whose coercion is the fine link field of the tower at `z`, and every coarse vector `v`. Here
`ψ` and `Φ = 𝒟 v` are the fields of the pointwise sum rule
`towerCoarseOperator_sumRule_of_circle`, and `1/48` is the weight of the chamber inner
product. -/
theorem integrableOn_norm_det_mul_towerSumRule_terms {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (qb : Fin k → ℝ)
    (hae : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb)),
      IsUnit (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det)
    (u : (TowerBasisIndex (Fin 3) L κb N k → ℝ) →
      CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (hu : ∀ z, towerSeamLinkField L k N q αχ A
      (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) = fun c ↦ (u z c : ℂ))
    (v : (Fin 3 → ZMod N) × (s ⊕ s) → ℂ) :
    let γ : Fin 3 → Matrix (s ⊕ s) (s ⊕ s) ℂ := fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)
    let ζ : (TowerBasisIndex (Fin 3) L κb N k → ℝ) → TowerFluct (Fin 3) L N k :=
      fun z i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
    let B := fun z ↦ towerBlockedOperator L γ w ρ k N q αχ m A (ζ z)
    let 𝒟 := fun z ↦ towerCoarseOperator L γ w ρ k N q αχ m A (ζ z)
    let ψ := fun z ↦ ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (towerSeamLinkField L k N q αχ A (ζ z)) (towerSitePhase L k N q αχ A (ζ z)) *ᵥ v)
    IntegrableOn (fun z ↦ ‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2))
        (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
      IntegrableOn (fun z ↦ ‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2)
        (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
      IntegrableOn (fun z ↦ ‖(B z).det‖ * (ρ / 2 * (1 / 48 *
          chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z))))
        (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  intro γ ζ B 𝒟 ψ
  have hγ : ∀ ν, (γ ν).IsHermitian := fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hL)))
      (sub_le_blockPenaltyCoeff (by exact_mod_cast hL) hk)
  have hc : 0 < (L : ℝ) ^ k := pow_pos (by exact_mod_cast NeZero.pos L) k
  have hBnn : ∀ z, 0 ≤ (B z).det := fun z ↦
    det_towerBlockedOperator_nonneg L hσ w hwb ρ k N q αχ m A (ζ z)
  have hre : ∀ (c X : ℂ), 0 ≤ c → (c * X).re = ‖c‖ * X.re := fun c X h0 ↦ by
    have h := Complex.eq_coe_norm_of_nonneg h0
    calc (c * X).re = ((‖c‖ : ℂ) * X).re := by rw [← h]
      _ = ‖c‖ * X.re := Complex.re_ofReal_mul _ _
  -- the squared norm of `ψ` in the squared norm of `B⁻¹ 𝓡^* v`
  obtain ⟨S, hS, hSint⟩ : ∃ S : (TowerBasisIndex (Fin 3) L κb N k → ℝ) → ℝ,
      (∀ z, ∑ i, ‖ψ z i‖ ^ 2 = (((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ))) ^ 2 *
        (blockPenaltyCoeff (L : ℝ) k ^ 2 * S z)) ∧
      IntegrableOn (fun z ↦ ‖(B z).det‖ * S z)
        (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    refine ⟨fun z ↦ ∑ a, ‖((B z)⁻¹ *ᵥ (blockLiftUnits (s := s ⊕ s)
        (fun v' : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
          towerBlockMap L k N v'.1)
        (fun v' ↦ towerSitePhase L k N q αχ A (ζ z) v'.1) *ᵥ v)) a‖ ^ 2, fun z ↦ ?_,
      integrableOn_norm_det_mul_sum_norm_sq_inv_towerBlockedOperator_mulVec L w ρ hσ hwb bE k N
        q αχ m A qb hae v⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      ((((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) • ((B z)⁻¹ * blockLiftUnits (s := s ⊕ s)
        (fun v' : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
          towerBlockMap L k N v'.1)
        (fun v' ↦ towerSitePhase L k N q αχ A (ζ z) v'.1))) *ᵥ v) i‖ ^ 2 = _
    rw [Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.mulVec_mulVec, smul_eq_mul, norm_mul,
      norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
  have h2 : IntegrableOn (fun z ↦ ‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2))
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    refine Integrable.congr (Integrable.const_mul hSint
      (1 / 48 * ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ))) ^ 2 * blockPenaltyCoeff (L : ℝ) k ^ 2)))
      (Filter.Eventually.of_forall fun z ↦ ?_)
    change 1 / 48 * ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ))) ^ 2 * blockPenaltyCoeff (L : ℝ) k ^ 2) *
      (‖(B z).det‖ * S z) = ‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2)
    rw [hS z]
    ring
  -- the entries of `det B · 𝒟` and the form `det B Re (v, 𝒟 v)`
  have hD : ∀ a c, IntegrableOn (fun z ↦ (B z).det * 𝒟 z a c)
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := fun a c ↦
    integrableOn_det_mul_towerCoarseOperator_apply L γ w ρ bE k N q αχ m A qb hae a c
  have hg : IntegrableOn (fun z ↦ ‖(B z).det‖ * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re)
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    have h : IntegrableOn (fun z ↦ ∑ a, star v a * ∑ c, (B z).det * 𝒟 z a c * v c)
        (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
      integrable_finsetSum _ fun a _ ↦ Integrable.const_mul
        (integrable_finsetSum _ fun c _ ↦ Integrable.mul_const (hD a c) (v c)) (star v a)
    refine Integrable.congr (Integrable.re h) (Filter.Eventually.of_forall fun z ↦ ?_)
    change (star v ⬝ᵥ (((B z).det • 𝒟 z) *ᵥ v)).re = ‖(B z).det‖ * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hre _ _ (hBnn z)
  -- the sum rule multiplied by `det B`
  have hE : ∀ z, 0 ≤ chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z) := fun z ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hw i) zero_le_two)
      (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
  have hSR : ∀ z, IsUnit (B z).det →
      ‖(B z).det‖ * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re =
        (blockPenaltyCoeff (L : ℝ) k)⁻¹ * (‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2) +
          (L : ℝ) ^ k * (m * (‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2)) +
            ‖(B z).det‖ * (ρ / 2 * (1 / 48 *
              chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z)))) := by
    intro z hz
    have h : (star v ⬝ᵥ (𝒟 z *ᵥ v)).re =
        (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2 +
          (L : ℝ) ^ k * (m * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2) + ρ / 2 * (1 / 48 *
            chamberEnergy (ZMod.torusCast (towerSize L N k)) (u z) w (ψ z))) :=
      towerCoarseOperator_sumRule_of_circle L γ hγ w hwb ρ k N q αχ m A (ζ z) hz (u z) (hu z) v
    rw [h]
    ring
  have key : ∀ F R S' W : ℝ, 0 ≤ S' → 0 ≤ W →
      R = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * F + (L : ℝ) ^ k * (m * S' + W) →
      F ≤ blockPenaltyCoeff (L : ℝ) k * (R + (L : ℝ) ^ k * |m| * S') := by
    intro F R S' W hS' hW h
    have hF : F = blockPenaltyCoeff (L : ℝ) k * (R - (L : ℝ) ^ k * (m * S' + W)) := by
      rw [h, add_sub_cancel_right, mul_inv_cancel_left₀ hb.ne']
    rw [hF]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    have hm : 0 ≤ m + |m| := by linarith only [neg_abs_le m]
    nlinarith only [mul_nonneg hc.le (add_nonneg (mul_nonneg hm hS') hW)]
  have key' : ∀ F R S' W : ℝ,
      R = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * F + (L : ℝ) ^ k * (m * S' + W) →
      ((L : ℝ) ^ k)⁻¹ * (R - (blockPenaltyCoeff (L : ℝ) k)⁻¹ * F - (L : ℝ) ^ k * m * S') =
        W := by
    intro F R S' W h
    rw [h, show (blockPenaltyCoeff (L : ℝ) k)⁻¹ * F + (L : ℝ) ^ k * (m * S' + W) -
        (blockPenaltyCoeff (L : ℝ) k)⁻¹ * F - (L : ℝ) ^ k * m * S' = (L : ℝ) ^ k * W by ring,
      inv_mul_cancel_left₀ hc.ne']
  -- measurability of `det B ‖Φ‖²`
  have hfl : Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ((A, ζ z) : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k) :=
    continuous_const.prodMk (continuous_pi fun i ↦ continuous_pi fun l ↦
      (continuous_apply (⟨i, l⟩ : TowerFluctCoord (Fin 3) L N k)).comp
        (continuous_towerFluctOfBasis bE k N))
  have hdc : Continuous fun z ↦ (B z).det :=
    ((continuous_towerBlockedOperator L γ w ρ k N q αχ m).comp hfl).matrix_det
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2)
      ((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb)) := by
    have h0 : AEMeasurable (fun z ↦ ‖(B z).det‖ *
        ∑ i, ‖∑ c, ((B z).det)⁻¹ * ((B z).det * 𝒟 z i c) * v c‖ ^ 2)
        ((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
          (towerBox (Fin 3) L (κ := κb) k N qb)) :=
      hdc.measurable.norm.aemeasurable.mul (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (AEMeasurable.norm (Finset.aemeasurable_fun_sum _ fun c _ ↦
          (hdc.measurable.inv.aemeasurable.mul (Integrable.aemeasurable (hD i c))).mul_const
            (v c))).pow_const 2)
    refine (h0.congr (hae.mono fun z hz ↦ ?_)).aestronglyMeasurable
    have hz' : (B z).det ≠ 0 := IsUnit.ne_zero hz
    change ‖(B z).det‖ * ∑ i, ‖∑ c, ((B z).det)⁻¹ * ((B z).det * 𝒟 z i c) * v c‖ ^ 2 =
      ‖(B z).det‖ * ∑ i, ‖∑ c, 𝒟 z i c * v c‖ ^ 2
    simp only [inv_mul_cancel_left₀ hz']
  have h1 : IntegrableOn (fun z ↦ ‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2)
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    refine Integrable.mono' (Integrable.const_mul (Integrable.add hg
      (Integrable.const_mul h2 ((L : ℝ) ^ k * |m|))) (blockPenaltyCoeff (L : ℝ) k)) hmeas
      (hae.mono fun z hz ↦ ?_)
    have hF0 : 0 ≤ ‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2 :=
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg hF0]
    change _ ≤ blockPenaltyCoeff (L : ℝ) k * (‖(B z).det‖ * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re +
      (L : ℝ) ^ k * |m| * (‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2)))
    exact key _ _ _ _
      (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)))
      (mul_nonneg (norm_nonneg _) (mul_nonneg (div_nonneg hρ zero_le_two)
        (mul_nonneg (by norm_num) (hE z)))) (hSR z hz)
  refine ⟨h2, h1, ?_⟩
  refine Integrable.congr (Integrable.const_mul (Integrable.sub (Integrable.sub hg
    (Integrable.const_mul h1 (blockPenaltyCoeff (L : ℝ) k)⁻¹))
    (Integrable.const_mul h2 ((L : ℝ) ^ k * m))) ((L : ℝ) ^ k)⁻¹) (hae.mono fun z hz ↦ ?_)
  change ((L : ℝ) ^ k)⁻¹ * (‖(B z).det‖ * (star v ⬝ᵥ (𝒟 z *ᵥ v)).re -
      (blockPenaltyCoeff (L : ℝ) k)⁻¹ * (‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2) -
      (L : ℝ) ^ k * m * (‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2))) = _
  exact key' _ _ _ _ (hSR z hz)

end Weighted

section Tuned

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **`det B ‖ψ‖²`, `det B ‖Φ‖²` and `det B (ρ/2)(ψ, ∇^*∇ψ)` are integrable on the box wherever
the scalar part of the density is nonzero** (QED3_supplement.tex l.4571-4575, l.5144, l.5162):
for `L > 1` and `ρ ≥ 0`, at the chamber spin matrices and the standard weights, at every real
added mass `m` of either sign and every terminal field at which `𝓕(A; 0) ≠ 0`, for the `U(1)`
fields `u z` whose coercion is the fine link field of the tower and every coarse vector `v`;
the lattice mass is `μ + m`. -/
theorem integrableOn_norm_det_mul_towerSumRule_terms_of_constCoeff_ne_zero (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    (u : (TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ) →
      CubicalCell (Fin 3 → ZMod (towerSize L N (j + 1))) (Fin 3) 1 → Circle)
    (hu : ∀ z, towerSeamLinkField L (j + 1) N q αχ A
      (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) = fun c ↦ (u z c : ℂ))
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    let ζ : (TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ) → TowerFluct (Fin 3) L N (j + 1) :=
      fun z i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩
    let B := fun z ↦ towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q
      αχ (μ + m) A (ζ z)
    let 𝒟 := fun z ↦ towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q
      αχ (μ + m) A (ζ z)
    let ψ := fun z ↦ ((((L : ℝ) ^ (j + 1)) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (towerBlockMap L (j + 1) N) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * (μ + m))
        (towerSeamLinkField L (j + 1) N q αχ A (ζ z))
        (towerSitePhase L (j + 1) N q αχ A (ζ z)) *ᵥ v)
    IntegrableOn (fun z ↦ ‖(B z).det‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2))
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
      IntegrableOn (fun z ↦ ‖(B z).det‖ * ∑ i, ‖(𝒟 z *ᵥ v) i‖ ^ 2)
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
      IntegrableOn (fun z ↦ ‖(B z).det‖ * (ρ / 2 * (1 / 48 *
          chamberEnergy (ZMod.torusCast (towerSize L N (j + 1))) (u z)
            ![6, 6 * √2, 6 * √2, 6] (ψ z))))
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  integrableOn_norm_det_mul_towerSumRule_terms L isHermitian_pauli ![6, 6 * √2, 6 * √2, 6]
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL bE
    (Nat.succ_le_succ (Nat.zero_le j)) N q αχ (μ + m) A qb
    (ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero L bE ρ q αχ μ εv hL hρ m j N qb A
      hF) u hu v

end Tuned

/-- WITNESS of the hypotheses of `integrableOn_norm_det_mul_towerSumRule_terms` at the chamber
spin matrices and the standard weights: at every positive lattice mass, for every terminal
field `A` (the constant ones and all others), the `U(1)` fields `u z` exist and `det B(A, E z)`
is a unit for almost every `z` of the box. -/
example (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (j N : ℕ) [NeZero N]
    (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    (∃ u : (TowerBasisIndex (Fin 3) L κ N (j + 1) → ℝ) →
        CubicalCell (Fin 3 → ZMod (towerSize L N (j + 1))) (Fin 3) 1 → Circle,
      ∀ z, towerSeamLinkField L (j + 1) N q αχ A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩) = fun c ↦ (u z c : ℂ)) ∧
    ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κ) (j + 1) N qb)),
      IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ m A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩)).det :=
  ⟨⟨fun z ↦ (exists_circle_towerSeamLinkField L (j + 1) N q αχ A
      (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩)).choose, fun z ↦
      (exists_circle_towerSeamLinkField L (j + 1) N q αχ A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩)).choose_spec⟩,
    ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma ![6, 6 * √2, 6 * √2, 6]
      ρ b (j + 1) N q αχ m A qb (z₀ := 0)
      (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L hρ hL
        (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) N q αχ hm A _).1.ne_zero⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerCoarseOperator_sumRule_of_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_sumRule_of_circle

/-- info:
'AbelianGauge.integrableOn_norm_det_mul_towerSumRule_terms'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_norm_det_mul_towerSumRule_terms

/-- info:
'AbelianGauge.integrableOn_norm_det_mul_towerSumRule_terms_of_constCoeff_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_norm_det_mul_towerSumRule_terms_of_constCoeff_ne_zero
