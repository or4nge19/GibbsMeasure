/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Mathlib.Algebra.Order.Field.LinearRecurrenceBound

/-!
# The twists of the averaged constant curvature fields

The block average of the constant curvature field `B_{θ,c}(x, μ) = θ(x, e_μ) + c_μ` on `ℤ^ι` is
`B_{L²θ, c'}` with the twist `c' = blockTwist L θ c` (`blockAverage_linearCurvatureField`), and the
tower of averages carries the twists `c^{(e+1)} = blockTwist L ((L²)^e θ) c^{(e)}`
(`towerTwist`). This file bounds them in terms of a bound `Θ` on the entries `θ(e_ν, e_κ)`; the
form `θ` need not be antisymmetric.

* `blockTwist_eq_mul_add`: the twist is affine in `c`, `c' = L c + blockTwist L θ 0` (the constant
  field `c` is the gradient of `x ↦ ∑ c_ν x_ν`, whose block average is `L c_μ`);
* `abs_linearCurvatureField_zero_le`: `|θ(x, e_μ)| ≤ |ι| r Θ` when `|x_ν| ≤ r`;
* `abs_blockTwist_zero_le`: `|blockTwist L θ 0 μ| ≤ (2 |ι| L² + 2 c_L) Θ`,
  `c_L = loopFluxConst ι L`:
  the centre term `θ(h, L e_μ)` and the straight transport are at most `|ι| L² Θ` each, every
  loop of the double-contour average at most `c_L · 2Θ` (`abs_loopFlux_le`), and the averaging
  weights sum to one;
* `abs_towerTwist_le`: for `L ≥ 2`,
  `|c^{(e)}_μ| ≤ L^e |c_μ| + (2 |ι| L² + 2 c_L) Θ L^{2e} / (L (L - 1))`
  (`abs_le_pow_mul_add_of_eq_mul_add`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- **The twist of the averaged field is affine in the twist**:
`blockTwist L θ c = L c + blockTwist L θ 0` (the constant field `c` is the gradient of
`x ↦ ∑ c_ν x_ν`, `Abelian.blockAverage_gradient`). -/
theorem blockTwist_eq_mul_add {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (μ : ι) :
    blockTwist L θ c μ = L * c μ + blockTwist L θ 0 μ := by
  have hsplit : linearCurvatureField θ c = linearCurvatureField θ 0 +
      Abelian.gradient (Pi.single · 1) (fun x : ι → ℤ ↦ ∑ ν, c ν * (x ν : ℝ)) := by
    funext l
    simp only [linearCurvatureField, Pi.add_apply, Pi.zero_apply, add_zero,
      Abelian.gradient_apply, LatticeLink.target, Pi.add_apply]
    rw [← Finset.sum_sub_distrib]
    simp only [Int.cast_add, mul_add, add_sub_cancel_left, Pi.single_apply, Int.cast_ite,
      Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hgrad : Abelian.blockAverage (Pi.single · 1) L
      (Abelian.gradient (Pi.single · 1) (fun x : ι → ℤ ↦ ∑ ν, c ν * (x ν : ℝ))) 0 μ =
        L * c μ := by
    rw [Abelian.blockAverage_gradient, ← Finset.sum_sub_distrib, Finset.sum_eq_single μ]
    · simp only [zero_add, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero, Pi.smul_apply,
        Pi.single_eq_same]
      simp only [nsmul_eq_mul, mul_one, Int.cast_natCast]
      ring
    · intro ν _ hν
      simp [hν]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  unfold blockTwist
  rw [hsplit, Abelian.blockAverage_add, hgrad]
  ring

/-- **The constant curvature field without twist is bounded by the entries of `θ`**: if
`|θ(e_ν, e_κ)| ≤ Θ` for all `ν, κ` and the site `x` of `l` has `|x_ν| ≤ r`, then
`|B_{θ,0}(l)| = |θ(x, e_μ)| ≤ |ι| r Θ`. -/
theorem abs_linearCurvatureField_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {Θ : ℝ}
    (hΘ : ∀ ν κ : ι, |θ (Pi.single ν 1) (Pi.single κ 1)| ≤ Θ) {r : ℝ}
    (l : LatticeLink (ι → ℤ) ι) (hl : ∀ ν, |(l.site ν : ℝ)| ≤ r) :
    |linearCurvatureField θ 0 l| ≤ Fintype.card ι * (r * Θ) := by
  have hexp := LinearMap.pi_apply_eq_sum_univ (θ.flip (Pi.single l.dir 1)).toIntLinearMap l.site
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.flip_apply, zsmul_eq_mul] at hexp
  have hsingle (ν : ι) : (fun j ↦ if ν = j then (1 : ℤ) else 0) = Pi.single ν 1 := by
    funext j
    simp [Pi.single_apply, eq_comm]
  simp only [hsingle] at hexp
  simp only [linearCurvatureField, Pi.zero_apply, add_zero]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ν ∈ (Finset.univ : Finset ι),
      |(l.site ν : ℝ) * θ (Pi.single ν 1) (Pi.single l.dir 1)| ≤ r * Θ := by
    intro ν _
    rw [abs_mul]
    exact mul_le_mul (hl ν) (hΘ ν l.dir) (abs_nonneg _) ((abs_nonneg _).trans (hl ν))
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The twist of the average of `B_{θ,0}`**: for `L > 0` and `|θ(e_ν, e_κ)| ≤ Θ`,
`|blockTwist L θ 0 μ| ≤ (2 |ι| L² + 2 c_L) Θ`, `c_L = loopFluxConst ι L`: the centre term
`θ(h, L e_μ)` (`|h_ν| ≤ L`) and the straight transport from `0` (length `L`) are at most
`|ι| L² Θ` each, and every loop of the double-contour average is at most `c_L · 2Θ`
(`abs_loopFlux_le`; the curvatures `θ(e_ν, e_κ) - θ(e_κ, e_ν)` are at most `2Θ`), averaged with
weights summing to one. -/
theorem abs_blockTwist_zero_le {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} (hL : 0 < L)
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {Θ : ℝ}
    (hΘ : ∀ ν κ : ι, |θ (Pi.single ν 1) (Pi.single κ 1)| ≤ Θ) (μ : ι) :
    |blockTwist L θ 0 μ| ≤ (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) * Θ := by
  have hΘ2 : ∀ ν κ : ι,
      |θ (Pi.single ν 1) (Pi.single κ 1) - θ (Pi.single κ 1) (Pi.single ν 1)| ≤ 2 * Θ :=
    fun ν κ ↦ (abs_sub _ _).trans (by linarith [hΘ ν κ, hΘ κ ν])
  have ha : |θ (fun _ ↦ ((L / 2 : ℕ) : ℤ)) (L • Pi.single μ 1)| ≤
      L * (Fintype.card ι * (L * Θ)) := by
    have e : θ (fun _ ↦ ((L / 2 : ℕ) : ℤ)) (L • Pi.single μ 1) =
        L * linearCurvatureField θ 0 ⟨fun _ ↦ ((L / 2 : ℕ) : ℤ), μ⟩ := by
      rw [map_nsmul, nsmul_eq_mul]
      simp only [linearCurvatureField, Pi.zero_apply, add_zero]
    rw [e, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left (abs_linearCurvatureField_zero_le hΘ _ fun ν ↦ ?_)
      (Nat.cast_nonneg _)
    change |(((L / 2 : ℕ) : ℤ) : ℝ)| ≤ L
    rw [Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.div_le_self L 2
  have hb : |Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ 0) 0
      (List.replicate L (μ, true))| ≤ L * (Fintype.card ι * (L * Θ)) := by
    have hl : ∀ l ∈ pathLinks (Pi.single · 1) (0 : ι → ℤ) (List.replicate L (μ, true)),
        ‖linearCurvatureField θ 0 l‖ ≤ Fintype.card ι * (L * Θ) := by
      intro l hl
      rw [Real.norm_eq_abs]
      refine abs_linearCurvatureField_zero_le hΘ l fun ν ↦ ?_
      have h := abs_site_sub_le_of_mem_pathLinks hl ν
      rw [Pi.zero_apply, sub_zero, List.length_replicate] at h
      exact_mod_cast h
    have h := Abelian.norm_pathSum_le hl
    rwa [Real.norm_eq_abs, List.length_replicate] at h
  have hc : |∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ 0) 0
            (blockLoopWord L μ Γ Γ')| ≤ loopFluxConst ι L * (2 * Θ) := by
    calc _ ≤ ∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ _Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
            ∑ _Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
              (loopFluxConst ι L * (2 * Θ)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ hΓ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ' hΓ' ↦ ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          gcongr
          exact abs_loopFlux_le hΘ2 μ (t := ⟨n, Γ, Γ'⟩) (mem_loopIndex.2 ⟨hn, hΓ, hΓ'⟩)
      _ = loopFluxConst ι L * (2 * Θ) := by
          have hw := Abelian.sum_blockAverage_weights (ι := ι) hL
          calc _ = (∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ _Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
                  ∑ _Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ * (1 : ℝ)) *
                    (loopFluxConst ι L * (2 * Θ)) := by
                simp only [sum_mul, mul_assoc, one_mul]
            _ = _ := by rw [hw, one_mul]
  unfold blockTwist Abelian.blockAverage
  refine (abs_add_le _ _).trans ((add_le_add ha ((abs_add_le _ _).trans
    (add_le_add hc hb))).trans (le_of_eq ?_))
  ring

/-- **The twists of the tower of averages**: for `L ≥ 2` and `|θ(e_ν, e_κ)| ≤ Θ`, the twist of
the `e`-th average of `B_{θ,c}` has
`|c^{(e)}_μ| ≤ L^e |c_μ| + (2 |ι| L² + 2 c_L) Θ L^{2e} / (L (L - 1))`, `c_L = loopFluxConst ι L`:
`c^{(e+1)} = L c^{(e)} + blockTwist L ((L²)^e θ) 0` (`blockTwist_eq_mul_add`), the inputs
bounded by `abs_blockTwist_zero_le` at `(L²)^e θ`, and `abs_le_pow_mul_add_of_eq_mul_add`. -/
theorem abs_towerTwist_le {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} (hL : 2 ≤ L)
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {Θ : ℝ}
    (hΘ : ∀ ν κ : ι, |θ (Pi.single ν 1) (Pi.single κ 1)| ≤ Θ) (c : ι → ℝ) (e : ℕ) (μ : ι) :
    |towerTwist L θ c e μ| ≤ (L : ℝ) ^ e * |c μ| +
      (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) * Θ * (L : ℝ) ^ (2 * e) /
        (L * (L - 1)) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hrec : ∀ d, towerTwist L θ c (d + 1) μ =
      L * towerTwist L θ c d μ + blockTwist L (((L : ℝ) ^ 2) ^ d • θ) 0 μ := fun d ↦ by
    rw [towerTwist, blockTwist_eq_mul_add]
  have hb : ∀ d, |blockTwist L (((L : ℝ) ^ 2) ^ d • θ) 0 μ| ≤
      (2 * Fintype.card ι * L ^ 2 + 2 * loopFluxConst ι L) * Θ * (L : ℝ) ^ (2 * d) := fun d ↦ by
    have hΘd : ∀ ν κ : ι, |(((L : ℝ) ^ 2) ^ d • θ) (Pi.single ν 1) (Pi.single κ 1)| ≤
        ((L : ℝ) ^ 2) ^ d * Θ := fun ν κ ↦ by
      rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hΘ ν κ) (by positivity)
    refine (abs_blockTwist_zero_le (by omega) hΘd μ).trans (le_of_eq ?_)
    rw [← pow_mul]
    ring
  exact abs_le_pow_mul_add_of_eq_mul_add hL1 (a := fun d ↦ towerTwist L θ c d μ)
    (b := fun d ↦ blockTwist L (((L : ℝ) ^ 2) ^ d • θ) 0 μ) hrec hb e

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.blockTwist_eq_mul_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockTwist_eq_mul_add

/-- info:
'LatticeGauge.abs_linearCurvatureField_zero_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_linearCurvatureField_zero_le

/-- info:
'LatticeGauge.abs_blockTwist_zero_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_blockTwist_zero_le

/-- info:
'LatticeGauge.abs_towerTwist_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_towerTwist_le
