/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorCoercive
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.WeightedMeanRe
public import GibbsMeasure.Mathlib.Algebra.Order.Field.HarmonicInversion

/-!
# The reading of the photon tower is coercive; the upper mass bound from the reading

QED3_supplement.tex Theorem 5.16 (b) (l.4466–4470) and Step 10 of its proof (l.4611–4623):
"Taking the mean in (a), one finds `(b_⋆⁻¹ + (L^{k⋆} 𝛍_N)⁻¹)⁻¹ ≤ Re z̄ ≤ d_⋆ (1 + t)`", hence
`L^{k⋆} 𝛍_N ≤ μ_⋆ (1 + 6 t)`. This file owns, at the reading number of the tower (`towerReading`,
the `det B`-weighted mean of `⟨v, 𝒟 v⟩` over the box, `towerReading_eq`):

* `AbelianGauge.continuous_det_towerBlockedOperator_mul_towerCoarseOperator_towerFluctOfBasis`:
  the integrand `det B ⟨v, 𝒟 v⟩` of the mean is continuous in the box coordinates;
* `AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerReading`: the lower half of the display,
  `Re z ≥ (b_{j+1}⁻¹ + (L^{j+1} (μ + m))⁻¹)⁻¹ ‖v‖²` at every vector, for `ρ ≥ 0`, `L > 1`, positive
  radii, a positive reference mass `μ` and a positive lattice mass `μ + m`;
* `AbelianGauge.le_six_mul_mul_of_re_towerReading_le`: REDUCTION of the upper bound to the upper
  half of the display. PREMISE, named first: `Re z ≤ d (1 + t)` at a unit vector,
  `d = (b_{j+1}⁻¹ + (L^{j+1} μ)⁻¹)⁻¹`, whenever `μ + m > 0` (Steps 7–9 of the print deliver it
  with `t = δ_⋆ / d_⋆`; not proved here). Conclusion at EVERY real added mass `m`:
  `m ≤ 6 t μ`; the case `μ + m ≤ 0` is the print's "nothing to prove";
* `AbelianGauge.le_mul_mul_of_re_towerReading_le`: the same with `t ≤ 10⁻⁵ x`, `0 ≤ x ≤ 1`:
  `m ≤ 10⁻⁴ x μ`, the coefficient of the print with `x = e_⋆^{3/4 - 10ε}`.

In the print's units the reference mass is `μ = m̄ η`, the added mass is `m_{0,N}(e)` and the
lattice mass is `𝛍_N = μ + m`; `L^{j+1} μ ≤ 1` is `μ_⋆ ≤ 1` (l.4418).

## References

* QED3_supplement.tex: Theorem 5.16 (l.4410–4470) and its proof, Steps 3 and 10 (l.4517–4534,
  l.4611–4623).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

section Integrand

variable (L : ℕ) [NeZero L] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ)

/-- **The integrand of the mean of the reading is continuous in the box coordinates**: for
`ρ ≥ 0`, `L > 1`, `k ≥ 1` and a positive lattice mass `M`, at the chamber spin matrices and the
standard weights, `z ↦ det B(z) ⟨v, 𝒟(z) v⟩` is continuous, at every charge, character, terminal
field and vector. -/
theorem continuous_det_towerBlockedOperator_mul_towerCoarseOperator_towerFluctOfBasis
    (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {M : ℝ} (hM : 0 < M)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ M A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det *
        (star v ⬝ᵥ (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ M A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) *ᵥ v)) := by
  have hfl : Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ((A, fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) :
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k) :=
    continuous_const.prodMk (continuous_pi fun i ↦ continuous_pi fun l ↦
      (continuous_apply (⟨i, l⟩ : TowerFluctCoord (Fin 3) L N k)).comp
        (continuous_towerFluctOfBasis bE k N))
  have hD := (continuous_towerCoarseOperator_of_pos L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun ν ↦ (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N q αχ
    hM).comp hfl
  have hv1 : Continuous fun _ : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦ star v := continuous_const
  have hv2 : Continuous fun _ : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦ v := continuous_const
  have h := (continuous_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ bE q αχ M k N A).mul (hv1.dotProduct (hD.matrix_mulVec hv2))
  exact h

end Integrand

section Reading

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)

/-- **The reading number of the tower is coercive** (QED3_supplement.tex l.4614–4616, the lower
half: "Taking the mean in (a), one finds `(b_⋆⁻¹ + (L^{k⋆} 𝛍_N)⁻¹)⁻¹ ≤ Re z̄`"): for `ρ ≥ 0`,
`L > 1`, positive radii, a positive reference mass `μ` and a positive lattice mass `μ + m`, at
every charge, character, vacuum energy, depth, terminal field and vector `v`,
`Re z_{j+1}(v) ≥ (b_{j+1}⁻¹ + (L^{j+1} (μ + m))⁻¹)⁻¹ ‖v‖²`. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_towerReading (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hm : 0 < μ + m) (j N : ℕ) [NeZero N] {qb : Fin (j + 1) → ℝ} (hqb : ∀ i, 0 < qb i)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * (μ + m))⁻¹)⁻¹ *
        ∑ i, ‖v i‖ ^ 2 ≤ (towerReading L bE ρ q αχ μ εv m j N qb A v).re := by
  have hk : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
  have hK : IsCompact (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have key := le_re_setIntegral_mul_div_setIntegral
    (ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1)
    ((continuous_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ bE q αχ (μ + m) (j + 1) N A).continuousOn.integrableOn_compact
      hK)
    ((continuous_det_towerBlockedOperator_mul_towerCoarseOperator_towerFluctOfBasis L bE ρ q αχ
      hρ hL hk N hm A v).continuousOn.integrableOn_compact hK)
    (Filter.Eventually.of_forall fun _ ↦
      det_towerBlockedOperator_chamberGamma_standard_pos L hρ hL hk N q αχ hm A _)
    (Filter.Eventually.of_forall fun _ ↦
      inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_chamberGamma_standard L hρ hL hk N q
        αχ hm A _ v)
    (measure_towerBox_ne_zero (j + 1) N hqb)
  exact key.trans_eq
    (congrArg Complex.re (towerReading_eq L bE ρ q αχ μ εv m hL hρ hμ hm j N qb A v).symm)

/-- **The upper bound of the added mass from the reading** (QED3_supplement.tex l.4466–4470,
Theorem 5.16 (b), and Step 10, l.4611–4623). REDUCTION, NOT the print's statement. PREMISE,
named first: `hup`, the upper half of Step 10's display, `Re z ≤ d (1 + t)` at a unit vector,
`d = (b_{j+1}⁻¹ + (L^{j+1} μ)⁻¹)⁻¹`, whenever the lattice mass `μ + m` is positive (the print's
Steps 7–9 give it with `t = δ_⋆ / d_⋆`). For `ρ ≥ 0`, `L > 1`, positive radii, a reference mass
`0 < μ` with `L^{j+1} μ ≤ 1`, `0 ≤ t` and `3 t ≤ 1/2`: at every real added mass `m`,
`m ≤ 6 t μ`. At `μ + m ≤ 0` this holds with no premise ("there is nothing to prove"). -/
theorem le_six_mul_mul_of_re_towerReading_le (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (j N : ℕ)
    [NeZero N] {qb : Fin (j + 1) → ℝ} (hqb : ∀ i, 0 < qb i)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hμ1 : (L : ℝ) ^ (j + 1) * μ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht3 : 3 * t ≤ 1 / 2)
    (hup : 0 < μ + m → (towerReading L bE ρ q αχ μ εv m j N qb A v).re ≤
      ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * μ)⁻¹)⁻¹ * (1 + t)) :
    m ≤ 6 * t * μ := by
  by_cases hm : 0 < μ + m
  · have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (hL : 2 ≤ L)
    have hLp : 0 < (L : ℝ) ^ (j + 1) := pow_pos (by linarith) _
    have hk : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    have hb1 := sub_le_blockPenaltyCoeff hL1 hk
    have hb : 0 < blockPenaltyCoeff (L : ℝ) (j + 1) :=
      lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) hb1
    have hinv : (L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hL2
    have hlow := inv_add_inv_mul_sum_norm_sq_le_re_towerReading L bE ρ q αχ μ εv m hL hρ hμ hm
      j N hqb A v
    rw [hv, mul_one] at hlow
    have H := le_mul_one_add_six_mul_of_inv_add_inv_inv_le hb (mul_pos hLp hμ)
      (mul_pos hLp hm) ht ht3 (by linarith) (hlow.trans (hup hm))
    nlinarith [H, hLp]
  · have hm' := not_lt.1 hm
    nlinarith [mul_nonneg ht hμ.le, hm']

/-- **The upper bound of the added mass with the print's coefficient** (QED3_supplement.tex
l.4466–4470: `m_{0,N}(e) ≤ 10⁻⁴ e_⋆^{3/4 - 10ε} m̄ η`; Step 9, l.4607, gives
`t ≤ 10⁻⁵ e_⋆^{3/4 - 10ε}`). REDUCTION with the premise `hup` of
`le_six_mul_mul_of_re_towerReading_le`, named first. For `0 ≤ x ≤ 1` and `0 ≤ t ≤ 10⁻⁵ x`: at
every real added mass `m`, `m ≤ 10⁻⁴ x μ`. -/
theorem le_mul_mul_of_re_towerReading_le (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (j N : ℕ)
    [NeZero N] {qb : Fin (j + 1) → ℝ} (hqb : ∀ i, 0 < qb i)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hμ1 : (L : ℝ) ^ (j + 1) * μ ≤ 1) {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht : 0 ≤ t)
    (htx : t ≤ 1 / 10 ^ 5 * x)
    (hup : 0 < μ + m → (towerReading L bE ρ q αχ μ εv m j N qb A v).re ≤
      ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * μ)⁻¹)⁻¹ * (1 + t)) :
    m ≤ 1 / 10 ^ 4 * x * μ := by
  have ht3 : 3 * t ≤ 1 / 2 := by nlinarith
  have h6 := le_six_mul_mul_of_re_towerReading_le L bE ρ q αχ μ εv m hL hρ hμ j N hqb A v hv
    hμ1 ht ht3 hup
  nlinarith [mul_le_mul_of_nonneg_right htx hμ.le, mul_nonneg hx0 hμ.le]

end Reading

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.continuous_det_towerBlockedOperator_mul_towerCoarseOperator_towerFluctOfBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.continuous_det_towerBlockedOperator_mul_towerCoarseOperator_towerFluctOfBasis

/-- info:
'AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerReading' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerReading

/-- info:
'AbelianGauge.le_six_mul_mul_of_re_towerReading_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.le_six_mul_mul_of_re_towerReading_le

/-- info:
'AbelianGauge.le_mul_mul_of_re_towerReading_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.le_mul_mul_of_re_towerReading_le
