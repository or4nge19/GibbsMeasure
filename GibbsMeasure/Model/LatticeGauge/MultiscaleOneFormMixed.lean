/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventLocal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCodiffValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletPointwise

/-!
# The mixed endpoint `∇ G ∇*` of the flat multiscale one-form Green operator

Research note rs17 §29.4, (29.16) (the ε-input mixed bound of CMP 96 (2.138); YM3_main
Proposition I-17-5, eq:global-dirichlet-mixed, YM3/YM3_main.tex L13850–13857, at `Ω₀ = T`):
the first differences of `G Dᴴ J` are bounded, with exponential decay in the layer distance,
by the supremum and the scaled `β`-Hölder seminorm of the source, `0 < β < 1`. On the supremum
alone the bound fails logarithmically (rs17 §20). This is the operator form of the steps
"kernel bound, cancellation for constant inputs, Hölder summation": the scalar core is
`LatticeResolvent.norm_latticeDerivCLM_mul_ringInverse_mul_apply_le` (rs17 (24.5)); this file
transfers it to the multiscale operator by the cutoff identity (rs17 (24.9)) on a patch of the
local scale. No pointwise kernel bound of `∇_x ∇*_z G(x, z)` is used.

* `torusDist_add_sum_le`, `prod_erase_smoothWindow_add_single_sub`,
  `abs_torusCutoff_mixed_second_le` (every mixed second difference of the cutoff is at most
  `2 W⁻²`), `abs_torusCutoff_add_sum_sub_le`, `abs_torusCutoff_diff_add_sum_sub_le`: the cutoff
  and its differences are Hölder along paths (rs17 §29.4: `[χ]_β`, `[D_νχ]_β`).
* `norm_latticeDerivCLM_apply_le_of_torusCutoff_holder` (reduction of rs17 (29.16) to local
  values on one torus patch of scale `m`): the constant depends on `d` and `β` only.
* `Multiscale.exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_le`
  (**rs17 (29.16)**, every `L ≥ 2`): uniformly in the volume, the depth, the domains and the
  colour type, `‖(K⁻¹ Dᴴ J)_ν(x + e_μ) - (K⁻¹ Dᴴ J)_ν(x)‖ ≤ C (M + H) e^{-t ρ_c(x)}` for a source on
  the cell `c` with `‖J‖ ≤ M` and Hölder constant `H` at the scale of its cell, from the value
  endpoint (`exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_le`), the
  residual (`exists_norm_euclideanField_nonlocal_componentwise_inv_le`) and the exact component
  equation (`laplacian_componentwise_inv_multiscaleOneFormOperator_codiff`).
* `norm_sub_le_mul_rpow_of_norm_le`: witness of the Hölder hypothesis — every bounded source
  satisfies it with `H = 2 M ℓ_c^β`.
* Sources on a neighbourhood of a cell (YM3's cubes `Δ̃(y′)`): a neighbourhood of radius `R ℓ_c`
  meets at most `e 4^d (R + d L + 1)^d L^d` cells (`card_image_layerCorner_filter_torusDist_le`),
  each within layer distance `R L + 2 d`
  (`layerDist_le_add_and_infLayerDist_le_add_of_torusDist_le`);
  the value and residual inputs follow by linearity over these cells
  (`exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_near_le`,
  `exists_norm_euclideanField_nonlocal_componentwise_inv_near_le`), and every mixed theorem below
  has a `_near` form for such sources (the Hölder input is used on the whole source, never cut); the
  one-cell theorems are its case `R = d`.
* `layerDist_layerCorner_le_infLayerDist_add` (`D(r(x), c) ≤ ρ_c(x) + 2 d`),
  `layerScale_mul_exp_le_of_layer_eq_zero` (the scale of a read is paid by the layer crossings to
  layer `0`, CMP 96 (2.60)).
* `Multiscale.exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_le` (**rs17 O-7** at
  `U = 1`, the Dirichlet version): for `S ⊇ Ω 1` with `Sᶜ` at graph distance `> 1` from `Ω 1`,
  the zero extension of `K_S⁻¹ (Dᴴ J)|_S` has every first difference, also across the boundary,
  bounded by `C (M + H) e^{-t D(r(x), c)}`. The Schur identity of the compression
  (`exists_multiscaleOneFormOperator_one_dirichlet_schur`) reduces it to the periodic theorem and
  periodic solutions with sources on omitted bonds, which have layer `0`: no boundary regularity
  enters (the unit line mass of layer `0`; YM3 treats its boundary cubes the same way,
  YM3_main.tex L15685–15738).

**Source strength.** YM3's operator `Δ_a(Ω₀)` (I-16-64) is not identified with
`multiscaleOneFormOperator` here (REG-X / I-64-13); YM3's `Ω₀` is a union of cubes with
`dist(Ω₀ᶜ, Ω₁) > R₁ 𝔐 ξ`, which implies the carrier's `S`-hypotheses. YM3's input seminorm
`‖J‖_{ε,ξ_{y'}} + |J|` implies the path hypothesis here (`norm_apply_add_sum_sub_le_of_holderNorm`);
its sources on the cubes `Δ̃(y')` are the `_near` theorems with `R ≥ 3 d / 2`.

## References

* rs17 `solution-r7.md`, §20, §24, §29.2–29.4; YM3/YM3_main.tex L13818–13867, L17281–17318.
-/

@[expose] public section

open Finset Matrix LatticeResolvent

namespace LatticeGauge

section Cutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- A step `± e_ν` moves a site by torus distance at most `1`; a path by at most its length. -/
theorem torusDist_add_sum_le [NeZero n] (y : ι → ZMod n) {l : List (ι → ZMod n)}
    (hl : ∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) :
    torusDist y (y + l.sum) ≤ l.length := by
  induction l generalizing y with
  | nil => simp [torusDist_self]
  | cons v l ih =>
    obtain ⟨ν, hν⟩ := hl v List.mem_cons_self
    have ih' := ih (y + v) fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
    have hstep : torusDist y (y + v) ≤ 1 := by
      rcases hν with rfl | rfl
      · exact torusDist_add_single_le y ν
      · have h := torusDist_add_single_le (y + -Pi.single ν 1) ν
        rwa [neg_add_cancel_right, torusDist_comm] at h
    rw [List.sum_cons, ← add_assoc, List.length_cons, Nat.cast_succ]
    linarith [torusDist_triangle y (y + v) (y + v + l.sum)]

/-- **YM3's input norm gives the path hypothesis** (YM3/YM3_main.tex L13806–13811: the seminorm
`‖f‖_{β,r} = sup_{0 < |x - x'| ≤ r} (r / |x - x'|)^β |f(x) - f(x')|` and the supremum `|f|`): if
`‖f‖ ≤ M` and `‖f(y') - f(y)‖ ≤ F (d(y, y') / r)^β` whenever `d(y, y') ≤ r` (the torus `ℓ¹`
distance), then along every lattice path `‖f(y + Σ l) - f(y)‖ ≤ (F + 2 M) (|l| / r)^β`, the
hypothesis of `Multiscale.exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_le`
at `r = ℓ_c`. -/
theorem norm_apply_add_sum_sub_le_of_holderNorm [NeZero n] {E : Type*}
    [SeminormedAddCommGroup E] {f : (ι → ZMod n) → E} {M F r β : ℝ} (hf : ∀ y, ‖f y‖ ≤ M)
    (hr : 0 < r) (hβ : 0 ≤ β) (hF : 0 ≤ F)
    (hH : ∀ y y', torusDist y y' ≤ r → ‖f y' - f y‖ ≤ F * (torusDist y y' / r) ^ β)
    (y : ι → ZMod n) {l : List (ι → ZMod n)}
    (hl : ∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) :
    ‖f (y + l.sum) - f y‖ ≤ (F + 2 * M) * ((l.length : ℝ) / r) ^ β := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf y)
  have hd := torusDist_add_sum_le y hl
  have hd0 : 0 ≤ torusDist y (y + l.sum) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ ((l.length : ℝ) / r) ^ β := Real.rpow_nonneg (by positivity) _
  rcases le_or_gt (torusDist y (y + l.sum)) r with hle | hlt
  · have hmono : (torusDist y (y + l.sum) / r) ^ β ≤ ((l.length : ℝ) / r) ^ β :=
      Real.rpow_le_rpow (div_nonneg hd0 hr.le) (div_le_div_of_nonneg_right hd hr.le) hβ
    calc _ ≤ F * (torusDist y (y + l.sum) / r) ^ β := hH _ _ hle
      _ ≤ F * ((l.length : ℝ) / r) ^ β := mul_le_mul_of_nonneg_left hmono hF
      _ ≤ _ := by nlinarith only [hp, hM]
  · have h1 : 1 ≤ (l.length : ℝ) / r := by
      rw [le_div_iff₀ hr, one_mul]
      exact (hlt.trans_le hd).le
    have hone : 1 ≤ ((l.length : ℝ) / r) ^ β := Real.one_le_rpow h1 hβ
    calc _ ≤ ‖f (y + l.sum)‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hf _) (hf y)
      _ ≤ (F + 2 * M) * ((l.length : ℝ) / r) ^ β := by nlinarith only [hone, hM, hF, hp]

/-- The product of the windows off one coordinate `ν` changes by one window difference when a
different coordinate `ρ` moves. -/
theorem prod_erase_smoothWindow_add_single_sub (W r : ℕ) (x z : ι → ZMod n) {ρ ν : ι}
    (h : ρ ≠ ν) :
    ∏ κ ∈ univ.erase ν, smoothWindow W r ((z + Pi.single ρ 1 : ι → ZMod n) κ - x κ) -
      ∏ κ ∈ univ.erase ν, smoothWindow W r (z κ - x κ) =
    (smoothWindow W r (z ρ - x ρ + 1) - smoothWindow W r (z ρ - x ρ)) *
      ∏ κ ∈ (univ.erase ν).erase ρ, smoothWindow W r (z κ - x κ) := by
  have hρ : ρ ∈ univ.erase ν := mem_erase.2 ⟨h, mem_univ _⟩
  have e1 := (mul_prod_erase (univ.erase ν)
    (fun κ ↦ smoothWindow W r ((z + Pi.single ρ 1 : ι → ZMod n) κ - x κ)) hρ).symm
  have e2 := (mul_prod_erase (univ.erase ν) (fun κ ↦ smoothWindow W r (z κ - x κ)) hρ).symm
  have hrest : ∏ κ ∈ (univ.erase ν).erase ρ,
      smoothWindow W r ((z + Pi.single ρ 1 : ι → ZMod n) κ - x κ) =
      ∏ κ ∈ (univ.erase ν).erase ρ, smoothWindow W r (z κ - x κ) :=
    prod_congr rfl fun κ hκ ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hκ), add_zero]
  rw [e1, e2, hrest, Pi.add_apply, Pi.single_eq_same, add_sub_right_comm]
  ring

/-- **The mixed second differences of the cutoff are at most `2 W⁻²`**, for every pair of
directions (`abs_sum_torusCutoff_second_le` bounds only their trace). -/
theorem abs_torusCutoff_mixed_second_le {W : ℕ} (hW : 0 < W) (r : ℕ) (x z : ι → ZMod n)
    (ρ ν : ι) :
    |(torusCutoff W r x (z + Pi.single ρ 1 + Pi.single ν 1) -
        torusCutoff W r x (z + Pi.single ρ 1)) -
      (torusCutoff W r x (z + Pi.single ν 1) - torusCutoff W r x z)| ≤
      2 * ((W : ℝ) ^ 2)⁻¹ := by
  have hφ := abs_smoothWindow_add_one_sub_le (n := n) hW r
  by_cases hρν : ρ = ν
  · subst hρν
    have h2 : z + Pi.single ρ (1 : ZMod n) + Pi.single ρ 1 = z + Pi.single ρ (2 : ZMod n) := by
      rw [add_assoc, ← Pi.single_add, one_add_one_eq_two]
    rw [h2, torusCutoff_add_single W r x z ρ 2, torusCutoff_add_single W r x z ρ 1,
      torusCutoff_eq_mul_prod_erase W r x z ρ]
    obtain ⟨h0, h1⟩ := prod_erase_smoothWindow_mem hW r x z (univ.erase ρ)
    have key := abs_smoothWindow_second_le hW r (z ρ - x ρ + 1)
    rw [add_assoc, one_add_one_eq_two, add_sub_cancel_right] at key
    have heq : smoothWindow W r (z ρ - x ρ + 2) * ∏ κ ∈ univ.erase ρ,
          smoothWindow W r (z κ - x κ) -
        smoothWindow W r (z ρ - x ρ + 1) * ∏ κ ∈ univ.erase ρ, smoothWindow W r (z κ - x κ) -
        (smoothWindow W r (z ρ - x ρ + 1) * ∏ κ ∈ univ.erase ρ,
          smoothWindow W r (z κ - x κ) -
          smoothWindow W r (z ρ - x ρ) * ∏ κ ∈ univ.erase ρ, smoothWindow W r (z κ - x κ)) =
        (smoothWindow W r (z ρ - x ρ + 2) + smoothWindow W r (z ρ - x ρ) -
          2 * smoothWindow W r (z ρ - x ρ + 1)) *
          ∏ κ ∈ univ.erase ρ, smoothWindow W r (z κ - x κ) := by ring
    rw [heq, abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul key h1 h0 (by positivity)).trans_eq (mul_one _)
  · have hz : (z + Pi.single ρ (1 : ZMod n) : ι → ZMod n) ν = z ν := by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hρν), add_zero]
    rw [torusCutoff_add_single W r x (z + Pi.single ρ 1) ν 1,
      torusCutoff_add_single W r x z ν 1, torusCutoff_eq_mul_prod_erase W r x _ ν,
      torusCutoff_eq_mul_prod_erase W r x z ν, hz]
    have hdiff := prod_erase_smoothWindow_add_single_sub W r x z hρν
    have heq : smoothWindow W r (z ν - x ν + 1) *
          ∏ κ ∈ univ.erase ν, smoothWindow W r ((z + Pi.single ρ 1 : ι → ZMod n) κ - x κ) -
        smoothWindow W r (z ν - x ν) *
          ∏ κ ∈ univ.erase ν, smoothWindow W r ((z + Pi.single ρ 1 : ι → ZMod n) κ - x κ) -
        (smoothWindow W r (z ν - x ν + 1) * ∏ κ ∈ univ.erase ν, smoothWindow W r (z κ - x κ) -
          smoothWindow W r (z ν - x ν) * ∏ κ ∈ univ.erase ν, smoothWindow W r (z κ - x κ)) =
        (smoothWindow W r (z ν - x ν + 1) - smoothWindow W r (z ν - x ν)) *
          ((smoothWindow W r (z ρ - x ρ + 1) - smoothWindow W r (z ρ - x ρ)) *
            ∏ κ ∈ (univ.erase ν).erase ρ, smoothWindow W r (z κ - x κ)) := by
      rw [← hdiff]
      ring
    rw [heq, abs_mul, abs_mul]
    obtain ⟨h0, h1⟩ := prod_erase_smoothWindow_mem hW r x z ((univ.erase ν).erase ρ)
    rw [abs_of_nonneg h0]
    have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
    calc _ ≤ (W : ℝ)⁻¹ * ((W : ℝ)⁻¹ * 1) :=
          mul_le_mul (hφ _) (mul_le_mul (hφ _) h1 h0 (by positivity)) (by positivity)
            (by positivity)
      _ ≤ 2 * ((W : ℝ) ^ 2)⁻¹ := by
          rw [mul_one, ← mul_inv, ← sq]
          linarith [inv_pos.2 (pow_pos hW0 2)]

/-- **The cutoff is Hölder along paths**: `|χ(y + Σ l) - χ(y)| ≤ (|l| / W)^β`, `0 ≤ β ≤ 1`
(rs17 §29.4: `[χ]_β ≤ 2 m^{-β}`). -/
theorem abs_torusCutoff_add_sum_sub_le [NeZero n] {W : ℕ} (hW : 0 < W) (r : ℕ)
    (x y : ι → ZMod n) {l : List (ι → ZMod n)}
    (hl : ∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    |torusCutoff W r x (y + l.sum) - torusCutoff W r x y| ≤ ((l.length : ℝ) / W) ^ β := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hsup : |torusCutoff W r x (y + l.sum) - torusCutoff W r x y| ≤ 1 := by
    have a1 := torusCutoff_nonneg W r x (y + l.sum)
    have a2 := torusCutoff_le_one hW r x (y + l.sum)
    have a3 := torusCutoff_nonneg W r x y
    have a4 := torusCutoff_le_one hW r x y
    rw [abs_le]
    constructor <;> linarith
  have hlip : |torusCutoff W r x (y + l.sum) - torusCutoff W r x y| ≤ l.length * (W : ℝ)⁻¹ := by
    have h := norm_apply_add_sum_sub_le_of_forall_step (E := ℝ)
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (w := torusCutoff W r x) (a := (W : ℝ)⁻¹)
      (fun ν z ↦ by rw [Real.norm_eq_abs]; exact abs_torusCutoff_add_single_sub_le hW r x z ν)
      y hl
    rwa [Real.norm_eq_abs] at h
  have h := le_mul_rpow_of_le_of_le_mul (A := 1) (t := (l.length : ℝ) / W) hsup
    (by rw [one_mul, div_eq_mul_inv]; exact hlip) zero_le_one (by positivity) hβ0 hβ1
  rwa [one_mul] at h

/-- **The differences of the cutoff are Hölder along paths**:
`|D_νχ(y + Σ l) - D_νχ(y)| ≤ 2/W (|l| / W)^β`, `0 ≤ β ≤ 1` (rs17 §29.4: `[D_νχ]_β ≤ 16 d m^{-1-β}`),
from `|D_νχ| ≤ W⁻¹` and the mixed second differences. -/
theorem abs_torusCutoff_diff_add_sum_sub_le [NeZero n] {W : ℕ} (hW : 0 < W) (r : ℕ)
    (x y : ι → ZMod n) (ν : ι) {l : List (ι → ZMod n)}
    (hl : ∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    |(torusCutoff W r x (y + l.sum + Pi.single ν 1) - torusCutoff W r x (y + l.sum)) -
      (torusCutoff W r x (y + Pi.single ν 1) - torusCutoff W r x y)| ≤
      2 / W * ((l.length : ℝ) / W) ^ β := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hsup : |(torusCutoff W r x (y + l.sum + Pi.single ν 1) - torusCutoff W r x (y + l.sum)) -
      (torusCutoff W r x (y + Pi.single ν 1) - torusCutoff W r x y)| ≤ 2 / W := by
    have a1 := abs_torusCutoff_add_single_sub_le hW r x (y + l.sum) ν
    have a2 := abs_torusCutoff_add_single_sub_le hW r x y ν
    refine (abs_sub _ _).trans ?_
    rw [div_eq_mul_inv]
    linarith
  have hlip : |(torusCutoff W r x (y + l.sum + Pi.single ν 1) - torusCutoff W r x (y + l.sum)) -
      (torusCutoff W r x (y + Pi.single ν 1) - torusCutoff W r x y)| ≤
      l.length * (2 * ((W : ℝ) ^ 2)⁻¹) := by
    have h := norm_apply_add_sum_sub_le_of_forall_step (E := ℝ)
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (w := fun z ↦ torusCutoff W r x (z + Pi.single ν 1) - torusCutoff W r x z)
      (a := 2 * ((W : ℝ) ^ 2)⁻¹)
      (fun ρ z ↦ by rw [Real.norm_eq_abs]; exact abs_torusCutoff_mixed_second_le hW r x z ρ ν)
      y hl
    rwa [Real.norm_eq_abs] at h
  have h := le_mul_rpow_of_le_of_le_mul (A := 2 / W) (t := (l.length : ℝ) / W) hsup
    (hlip.trans_eq (by field_simp)) (by positivity) (by positivity) hβ0 hβ1
  exact h

end Cutoff

section Patch

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **rs17 (29.16) and (29.17) on one torus patch of scale `m`** (reduction of the multiscale
instances to local values): if `Δ u = ∑_ν D_ν^* J_ν + g` on the unit torus, `‖u‖ ≤ U₁ m` and
`‖g‖ ≤ G₁ / m` within `ℓ¹` distance `(d (4 d + 3) + 1) m` of `x`, `‖J_ν‖ ≤ M`, and `J_ν` is
`β`-Hölder at scale `m` from the points within `4 d m` of `x`
(`‖J_ν(y + Σ l) - J_ν(y)‖ ≤ H₁ (|l| / m)^β`), then
`‖D_μ u(x)‖ ≤ 4/β d (M + H₁ + 4 U₁ + 2 K) + 6 (U₁ + G₁ + 2 d U₁ + d M)`,
`K = 32/(1-β) d (M + 2 U₁) + 6 (U₁ + G₁ + 2 d U₁ + d M)`, `0 < β < 1`; and for `0 ≤ α < β` and
every path `l` of length `|l| ≤ m`, `‖D_μ u(x + Σ l) - D_μ u(x)‖ ≤
(|l|/m)^α ((8/β + 11/(1-β)) d (M + H₁ + 4 U₁ + 2 K) + 32/(1-α) (U₁ + G₁ + 2 d U₁ + d M))`.
No constant depends on `m`. The cutoffs are `torusCutoff m (3 m) x`, equal to `1` within
distance `2 m + 1` of `x` (`norm_latticeDerivCLM_apply_le_of_cutoff_holder`,
`norm_latticeDerivCLM_apply_add_sum_sub_le_of_cutoff_holder`), and `torusCutoff m ((4 d + 2) m) x`
(the Hölder bound of `u`, `norm_apply_add_sum_sub_le_of_cutoff_eq`). -/
theorem norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder {m : ℕ}
    (hm : 0 < m) {α β U₁ G₁ M H₁ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ0 : 0 < β) (hβ1 : β < 1)
    {u g : (ι → ZMod n) → E}
    {J : ι → (ι → ZMod n) → E}
    (hu : ∀ y, latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 u y =
      ∑ ν, latticeDerivCLM E (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ν (J ν) y + g y)
    (x : ι → ZMod n)
    (hU : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖u y‖ ≤ U₁ * m)
    (hg : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖g y‖ ≤ G₁ / m)
    (hJ : ∀ ν y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖J ν y‖ ≤ M)
    (hJH : ∀ ν y (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      torusDist x y ≤ 4 * Fintype.card ι * m → torusDist x (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖J ν (y + l.sum) - J ν y‖ ≤ H₁ * ((l.length : ℝ) / m) ^ β) (μ : ι) :
    ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u x‖ ≤
      4 / β * Fintype.card ι * (M + H₁ + 4 * U₁ + 2 * (32 / (1 - β) * Fintype.card ι *
        (M + 2 * U₁) + 6 * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M))) +
      6 * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M) ∧
    ∀ l : List (ι → ZMod n), (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      (l.length : ℝ) ≤ m →
      ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u (x + l.sum) -
          latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u x‖ ≤
        ((l.length : ℝ) / m) ^ α * ((8 / β + 11 / (1 - β)) * Fintype.card ι *
          (M + H₁ + 4 * U₁ + 2 * (32 / (1 - β) * Fintype.card ι * (M + 2 * U₁) +
            6 * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M))) +
          32 / (1 - α) * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hmc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hneg : ∀ (y : ι → ZMod n) ν, torusDist y (y + -Pi.single ν 1) ≤ 1 := fun y ν ↦ by
    have h := torusDist_add_single_le (y + -Pi.single ν 1) ν
    rwa [neg_add_cancel_right, torusDist_comm] at h
  have hstep : ∀ (y : ι → ZMod n) ν, torusDist x (y + Pi.single ν 1) ≤ torusDist x y + 1 ∧
      torusDist x (y + -Pi.single ν 1) ≤ torusDist x y + 1 := fun y ν ↦
    ⟨(torusDist_triangle x y _).trans (add_le_add le_rfl (torusDist_add_single_le y ν)),
      (torusDist_triangle x y _).trans (add_le_add le_rfl (hneg y ν))⟩
  let χ := torusCutoff m (3 * m) x
  let χ' := torusCutoff m ((4 * Fintype.card ι + 2) * m) x
  let P : Set (ι → ZMod n) := {y | torusDist x y ≤ 4 * Fintype.card ι * m + 1}
  let P' : Set (ι → ZMod n) :=
    {y | torusDist x y ≤ Fintype.card ι * (4 * Fintype.card ι + 3) * m + 1}
  have hsuppχ : ∀ y, χ y ≠ 0 → torusDist x y ≤ 4 * Fintype.card ι * m := by
    intro y hy
    have h := torusDist_le_of_torusCutoff_ne_zero hy
    have h' : ((3 * m + (m - 1) : ℕ) : ℝ) ≤ 4 * m := by
      exact_mod_cast (show 3 * m + (m - 1) ≤ 4 * m by omega)
    nlinarith only [h, h', hd0]
  have hsuppχ' : ∀ y, χ' y ≠ 0 →
      torusDist x y ≤ Fintype.card ι * (4 * Fintype.card ι + 3) * m := by
    intro y hy
    have h := torusDist_le_of_torusCutoff_ne_zero hy
    have h' : (((4 * Fintype.card ι + 2) * m + (m - 1) : ℕ) : ℝ) ≤
        (4 * Fintype.card ι + 3) * m := by
      have : (4 * Fintype.card ι + 2) * m + (m - 1) ≤ (4 * Fintype.card ι + 3) * m := by
        have := Nat.sub_le m 1
        nlinarith only [this]
      exact_mod_cast this
    nlinarith only [h, h', hd0]
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h := hsuppχ y hy
    exact ⟨show torusDist x y ≤ _ by linarith, fun ν ↦
      ⟨show torusDist x _ ≤ _ by linarith [(hstep y ν).1],
        show torusDist x _ ≤ _ by linarith [(hstep y ν).2]⟩⟩
  have hP' : ∀ y, χ' y ≠ 0 →
      y ∈ P' ∧ ∀ ν, y + Pi.single ν 1 ∈ P' ∧ y + -Pi.single ν 1 ∈ P' := by
    intro y hy
    have h := hsuppχ' y hy
    exact ⟨show torusDist x y ≤ _ by linarith, fun ν ↦
      ⟨show torusDist x _ ≤ _ by linarith [(hstep y ν).1],
        show torusDist x _ ≤ _ by linarith [(hstep y ν).2]⟩⟩
  have hχ1 : ∀ y ∈ P, χ' y = 1 := by
    intro y hy
    apply torusCutoff_eq_one hm
    have hy' : torusDist x y ≤ 4 * Fintype.card ι * m + 1 := hy
    rw [hmc]
    push_cast
    nlinarith only [hy', hm1, hd0]
  have hχx : χ x = 1 := by
    apply torusCutoff_eq_one hm
    rw [hmc, torusDist_self]
    push_cast
    linarith
  have hχxμ : χ (x + Pi.single μ 1) = 1 := by
    apply torusCutoff_eq_one hm
    rw [hmc]
    push_cast
    linarith [torusDist_add_single_le x μ]
  have hR : ∀ y, torusDist x y ≤ Fintype.card ι * (4 * Fintype.card ι + 3) * m + 1 →
      torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by
    intro y hy
    nlinarith only [hy, hm1]
  have hR₀ : ∀ y, torusDist x y ≤ 4 * Fintype.card ι * m + 1 →
      torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by
    intro y hy
    refine hR y (hy.trans ?_)
    have hdd : (Fintype.card ι : ℝ) ≤ Fintype.card ι * Fintype.card ι := by
      exact_mod_cast Nat.le_mul_self _
    nlinarith only [mul_le_mul_of_nonneg_right hdd hm0.le,
      mul_nonneg (mul_nonneg hd0 hd0) hm0.le]
  have hUP' : ∀ y ∈ P', ‖u y‖ ≤ U₁ * m := fun y hy ↦ hU y (hR y hy)
  have hUP : ∀ y ∈ P, ‖u y‖ ≤ U₁ * m := fun y hy ↦ hU y (hR₀ y hy)
  have hx0 : torusDist x x ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m := by
    rw [torusDist_self]
    positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hJ μ x hx0)
  have hG0 : 0 ≤ G₁ := by
    have := (norm_nonneg _).trans (hg x hx0)
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hm0)
  have hgχ' : ∀ y, ‖χ' y • g y‖ ≤ G₁ / m := by
    intro y
    by_cases hy : χ' y = 0
    · rw [hy, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_of_nonneg (torusCutoff_nonneg _ _ _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (torusCutoff_le_one hm _ _ _)).trans
        (hg y (hR y (by linarith [hsuppχ' y hy])))
  have hgχ : ∀ y, ‖χ y • g y‖ ≤ G₁ / m := by
    intro y
    by_cases hy : χ y = 0
    · rw [hy, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_of_nonneg (torusCutoff_nonneg _ _ _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (torusCutoff_le_one hm _ _ _)).trans
        (hg y (hR₀ y (by linarith [hsuppχ y hy])))
  have hcut1 : ∀ y, |χ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact torusCutoff_le_one hm _ _ _
  have hcut1' : ∀ y, |χ' y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact torusCutoff_le_one hm _ _ _
  have hUH : ∀ y (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) → y ∈ P → y + l.sum ∈ P →
      ‖u (y + l.sum) - u y‖ ≤
        (32 / (1 - β) * (m : ℝ) ^ (1 - β) * (Fintype.card ι * (M + 2 * (m : ℝ)⁻¹ * (U₁ * m))) +
          6 * (m : ℝ) ^ (2 - β) * (((m : ℝ) ^ 2)⁻¹ * (U₁ * m) + G₁ / m +
            2 * Fintype.card ι / (m : ℝ) ^ 2 * (U₁ * m) +
              Fintype.card ι * ((m : ℝ)⁻¹ * M))) * (1 * l.length) ^ β :=
    fun y l hl hy hy' ↦ norm_apply_add_sum_sub_le_of_cutoff_eq (fun ν ↦ Pi.single ν 1)
      one_pos hm0 hβ0.le hβ1 χ' P' (fun y _ ↦ hu y) hcut1'
      (fun ν y ↦ abs_latticeDerivCLM_torusCutoff_le hm _ x y ν)
      (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hm _ x y) hP' hUP'
      (fun ν y hy ↦ hJ ν y (hR y hy)) hM0 hgχ' hl
      (hχ1 y hy) (hχ1 _ hy')
  have hlμ : ∀ v : ι → ZMod n, v ∈ [Pi.single μ (1 : ZMod n)] →
      ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1 :=
    fun v hv ↦ ⟨μ, Or.inl (List.mem_singleton.1 hv)⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨μ⟩
  have hH0 : 0 ≤ H₁ := by
    have h := (norm_nonneg _).trans (hJH μ x _ hlμ (by rw [torusDist_self]; positivity)
      (by
        simp only [List.sum_cons, List.sum_nil, add_zero]
        nlinarith only [torusDist_add_single_le x μ, hd1, hm1]))
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by simp [hm0]) β)
  have hconv : ∀ l : List (ι → ZMod n),
      ((l.length : ℝ) / m) ^ β = (1 * (l.length : ℝ)) ^ β / (m : ℝ) ^ β := fun l ↦ by
    rw [one_mul, Real.div_rpow (Nat.cast_nonneg _) hm0.le]
  have hJH' : ∀ ν y (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      ‖χ (y + l.sum) • J ν (y + l.sum) - χ y • J ν y‖ ≤
        (M + H₁) / (m : ℝ) ^ β * (1 * l.length) ^ β := by
    intro ν y l hl
    have hc := abs_torusCutoff_add_sum_sub_le hm (3 * m) x y hl hβ0.le hβ1.le
    have hr : 0 ≤ ((l.length : ℝ) / m) ^ β := Real.rpow_nonneg (by positivity) _
    have hJn : ∀ z, χ z ≠ 0 → ‖J ν z‖ ≤ M := fun z hz ↦ hJ ν z (hR₀ z (by
      linarith [hsuppχ z hz]))
    have hfin : ‖χ (y + l.sum) • J ν (y + l.sum) - χ y • J ν y‖ ≤
        (M + H₁) * ((l.length : ℝ) / m) ^ β := by
      by_cases hy : χ y = 0 <;> by_cases hy' : χ (y + l.sum) = 0
      · rw [hy, hy', zero_smul, zero_smul, sub_zero, norm_zero]
        positivity
      · rw [hy, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
        have hc' : |χ (y + l.sum)| ≤ ((l.length : ℝ) / m) ^ β := by
          have h := hc
          rw [show torusCutoff m (3 * m) x y = 0 from hy, sub_zero] at h
          exact h
        nlinarith only [mul_le_mul hc' (hJn _ hy') (norm_nonneg _) hr, hr, hH0]
      · rw [hy', zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
        have hc' : |χ y| ≤ ((l.length : ℝ) / m) ^ β := by
          have h := hc
          rw [show torusCutoff m (3 * m) x (y + l.sum) = 0 from hy', zero_sub, abs_neg] at h
          exact h
        nlinarith only [mul_le_mul hc' (hJn _ hy) (norm_nonneg _) hr, hr, hH0]
      · have hsplit : χ (y + l.sum) • J ν (y + l.sum) - χ y • J ν y =
            (χ (y + l.sum) - χ y) • J ν (y + l.sum) + χ y • (J ν (y + l.sum) - J ν y) := by
          rw [sub_smul, smul_sub]
          abel
        have h2 : |χ y| * ‖J ν (y + l.sum) - J ν y‖ ≤ H₁ * ((l.length : ℝ) / m) ^ β :=
          (mul_le_mul (hcut1 y) (hJH ν y l hl (hsuppχ y hy) (hsuppχ _ hy')) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        rw [hsplit]
        calc _ ≤ |χ (y + l.sum) - χ y| * ‖J ν (y + l.sum)‖ +
              |χ y| * ‖J ν (y + l.sum) - J ν y‖ := by
              refine (norm_add_le _ _).trans_eq ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ((l.length : ℝ) / m) ^ β * M + H₁ * ((l.length : ℝ) / m) ^ β :=
              add_le_add (mul_le_mul hc (hJn _ hy') (norm_nonneg _) hr) h2
          _ = _ := by ring
    refine hfin.trans_eq ?_
    rw [hconv]
    ring
  have hDχH : ∀ ν y (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      |latticeDerivCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 ν χ (y + l.sum) -
        latticeDerivCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 ν χ y| ≤
        2 / m / (m : ℝ) ^ β * (1 * l.length) ^ β := by
    intro ν y l hl
    have h := abs_torusCutoff_diff_add_sum_sub_le hm (3 * m) x y ν hl hβ0.le hβ1.le
    simp only [latticeDerivCLM_apply, inv_one, one_smul]
    refine h.trans_eq ?_
    rw [hconv]
    ring
  have hq : (m : ℝ) ^ (1 - β) = m / m ^ β := by rw [Real.rpow_sub hm0, Real.rpow_one]
  have hr : (m : ℝ) ^ (2 - β) = m ^ 2 / m ^ β := by rw [Real.rpow_sub hm0, Real.rpow_two]
  have hp : (0 : ℝ) < (m : ℝ) ^ β := Real.rpow_pos_of_pos hm0 β
  have hβ1' : (1 : ℝ) - β ≠ 0 := by linarith
  refine ⟨?_, fun l hl hlm ↦ ?_⟩
  · have hmain := norm_latticeDerivCLM_apply_le_of_cutoff_holder (fun ν ↦ Pi.single ν 1)
      one_pos hm0 hβ0 hβ1.le μ χ P (fun y _ ↦ hu y) hcut1
      (fun ν y ↦ abs_latticeDerivCLM_torusCutoff_le hm _ x y ν)
      (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hm _ x y) hDχH hP hUP hUH
      (fun ν y hy ↦ hJ ν y (hR₀ y hy)) hJH' hgχ
      hχx hχxμ
    refine hmain.trans (le_of_eq ?_)
    rw [hq, hr]
    field_simp
    ring
  · have hdl := torusDist_add_sum_le x hl
    have hy : χ (x + l.sum) = 1 := by
      apply torusCutoff_eq_one hm
      rw [hmc]
      push_cast
      linarith
    have hy' : χ (x + l.sum + Pi.single μ 1) = 1 := by
      apply torusCutoff_eq_one hm
      rw [hmc]
      push_cast
      linarith [torusDist_triangle x (x + l.sum) (x + l.sum + Pi.single μ 1),
        torusDist_add_single_le (x + l.sum) μ]
    have hmain := norm_latticeDerivCLM_apply_add_sum_sub_le_of_cutoff_holder
      (fun ν ↦ Pi.single ν 1) one_pos hm0 hα0 hαβ hβ1 μ χ P (fun y _ ↦ hu y) hcut1
      (fun ν y ↦ abs_latticeDerivCLM_torusCutoff_le hm _ x y ν)
      (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hm _ x y) hDχH hP hUP hUH
      (fun ν y hy ↦ hJ ν y (hR₀ y hy)) hJH' hgχ hl hχx hχxμ hy hy'
    refine hmain.trans (le_of_eq ?_)
    have hpα : (0 : ℝ) < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm0 α
    have hα1 : (m : ℝ) ^ (β - α) = m ^ β / m ^ α := Real.rpow_sub hm0 _ _
    have hα2 : (m : ℝ) ^ (1 - α) = m / m ^ α := by rw [Real.rpow_sub hm0, Real.rpow_one]
    have hl' : ((1 : ℝ) * l.length) ^ α = ((l.length : ℝ) / m) ^ α * m ^ α := by
      rw [one_mul, Real.div_rpow (Nat.cast_nonneg _) hm0.le, div_mul_cancel₀ _ hpα.ne']
    have hα1' : (1 : ℝ) - α ≠ 0 := by linarith
    rw [hq, hr, hα1, hα2, hl']
    field_simp
    ring

/-- **rs17 (29.16) on one torus patch of scale `m`**: the first conjunct of
`norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder` (at `α = 0`). -/
theorem norm_latticeDerivCLM_apply_le_of_torusCutoff_holder {m : ℕ} (hm : 0 < m)
    {β U₁ G₁ M H₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {u g : (ι → ZMod n) → E}
    {J : ι → (ι → ZMod n) → E}
    (hu : ∀ y, latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 u y =
      ∑ ν, latticeDerivCLM E (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ν (J ν) y + g y)
    (x : ι → ZMod n)
    (hU : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖u y‖ ≤ U₁ * m)
    (hg : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖g y‖ ≤ G₁ / m)
    (hJ : ∀ ν y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
      ‖J ν y‖ ≤ M)
    (hJH : ∀ ν y (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      torusDist x y ≤ 4 * Fintype.card ι * m → torusDist x (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖J ν (y + l.sum) - J ν y‖ ≤ H₁ * ((l.length : ℝ) / m) ^ β) (μ : ι) :
    ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u x‖ ≤
      4 / β * Fintype.card ι * (M + H₁ + 4 * U₁ + 2 * (32 / (1 - β) * Fintype.card ι *
        (M + 2 * U₁) + 6 * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M))) +
      6 * (U₁ + G₁ + 2 * Fintype.card ι * U₁ + Fintype.card ι * M) :=
  (norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder hm le_rfl hβ0 hβ0
    hβ1 hu x hU hg hJ hJH μ).1

end Patch

namespace Multiscale

universe v

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

omit [Nonempty ι] in
/-- **A neighbourhood of a cell is a bounded layer distance from it**: if `ϱ ≥ 2 R L` and
`torusDist(c, z) ≤ R ℓ_c` for the corner `c` of a cell, then `ρ_c(z) ≤ R L` and the layer of `z`
is that of `c` up to one (`local_layers_radius`). -/
theorem infLayerDist_cellSites_le_of_torusDist_le {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ R : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) {c z : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (hz : torusDist c z ≤ R * layerScale L k Ω c) :
    infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z ≤ R * L ∧
      layer k Ω c - 1 ≤ layer k Ω z ∧ layer k Ω z ≤ layer k Ω c + 1 := by
  have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱ hz
  refine ⟨(infLayerDist_cellSites_le hc z).trans ?_, hloc.1, hloc.2.1⟩
  rw [layerDist_comm (Nat.cast_nonneg L)]
  exact hloc.2.2

omit [Nonempty ι] in
/-- **A neighbourhood of a cell meets boundedly many cells**: if `ϱ ≥ 2 R L`, the sites within
`R ℓ_c` of the corner `c` lie in at most `e 4^d (R + d L + 1)^d L^d` cells, uniformly in the
volume, the depth and the domains. The cells are disjoint, lie within `(R + d L) ℓ_c` of `c`
(`card_filter_torusDist_le_pow`) and have at least `(ℓ_c / L)^d` sites each
(`card_filter_layerCorner_eq`). -/
theorem card_image_layerCorner_filter_torusDist_le {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ R : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (c : ι → ZMod n) :
    (((univ.filter fun z ↦ torusDist c z ≤ R * layerScale L k Ω c).image
      (layerCorner L k Ω)).card : ℝ) ≤
      Real.exp 1 * 4 ^ Fintype.card ι * (R + Fintype.card ι * L + 1) ^ Fintype.card ι *
        (L : ℝ) ^ Fintype.card ι := by
  classical
  set ℓ := layerScale L k Ω c with hℓdef
  set Cs := (univ.filter fun z ↦ torusDist c z ≤ R * ℓ).image (layerCorner L k Ω) with hCs
  set R' : ℝ := R + Fintype.card ι * L + 1 with hR'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ1 : 1 ≤ ℓ := one_le_layerScale hgeom.one_le c
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hR'1 : 1 ≤ R' := by
    have : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
    linarith only [this, hR]
  set X : ℝ := (L : ℝ) ^ (layer k Ω c - 1) with hX
  have hX0 : 0 < X := pow_pos (by linarith only [hL1]) _
  have hℓX : ℓ ≤ L * X := by
    rw [hℓdef, layerScale, hX, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have hmem : ∀ c' ∈ Cs, cellSites L k Ω c' ⊆
      univ.filter (fun w ↦ torusDist c w ≤ R' * ℓ) ∧
      X ^ Fintype.card ι ≤ ((cellSites L k Ω c').card : ℝ) := by
    intro c' hc'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hc'
    have hzN : torusDist c z ≤ R * ℓ := (mem_filter.1 hz).2
    have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱ hzN
    constructor
    · intro w hw
      have hwc : layerCorner L k Ω w = layerCorner L k Ω z := (mem_filter.1 hw).2
      have hzw := torusDist_le_of_layerCorner_eq hgeom hwc.symm
      have hlz : (L : ℝ) ^ layer k Ω z ≤ L * ℓ := by
        calc (L : ℝ) ^ layer k Ω z ≤ (L : ℝ) ^ (layer k Ω c + 1) :=
              pow_le_pow_right₀ hL1 hloc.2.1
          _ = L * ℓ := by rw [pow_succ', hℓdef, layerScale]
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 : torusDist z w ≤ Fintype.card ι * (L * ℓ) :=
        hzw.trans (mul_le_mul_of_nonneg_left hlz hd0)
      have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ1]
      calc torusDist c w ≤ torusDist c z + torusDist z w := torusDist_triangle c z w
        _ ≤ R * ℓ + Fintype.card ι * (L * ℓ) := add_le_add hzN h2
        _ ≤ R' * ℓ := by rw [hR']; nlinarith only [hℓ0]
    · rw [cellSites, card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested
        hgeom.block (layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block z),
        layerScale, layer_layerCorner hgeom.one_le hgeom.nested hgeom.block z]
      exact pow_le_pow_left₀ hX0.le (pow_le_pow_right₀ hL1 hloc.1) _
  have hdisj : (Cs : Set (ι → ZMod n)).PairwiseDisjoint (cellSites L k Ω) := by
    intro a _ b _ hab
    exact disjoint_filter.2 fun w _ hwa hwb ↦ hab (hwa.symm.trans hwb)
  have hsub : Cs.biUnion (cellSites L k Ω) ⊆ univ.filter (fun w ↦ torusDist c w ≤ R' * ℓ) :=
    biUnion_subset.2 fun c' hc' ↦ (hmem c' hc').1
  have hcard : ((Cs.biUnion (cellSites L k Ω)).card : ℝ) ≤
      Real.exp 1 * 4 ^ Fintype.card ι * (R' * ℓ) ^ Fintype.card ι :=
    (Nat.cast_le.2 (card_le_card hsub)).trans
      (card_filter_torusDist_le_pow c (one_le_mul_of_one_le_of_one_le hR'1 hℓ1))
  rw [card_biUnion hdisj, Nat.cast_sum] at hcard
  have hlow : (Cs.card : ℝ) * X ^ Fintype.card ι ≤
      ∑ c' ∈ Cs, ((cellSites L k Ω c').card : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun c' hc' ↦ (hmem c' hc').2
  have hpow : (R' * ℓ) ^ Fintype.card ι ≤ (R' * L * X) ^ Fintype.card ι := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc R' * ℓ ≤ R' * (L * X) := mul_le_mul_of_nonneg_left hℓX (by linarith only [hR'1])
      _ = R' * L * X := by ring
  have hXd : 0 < X ^ Fintype.card ι := pow_pos hX0 _
  have key : (Cs.card : ℝ) * X ^ Fintype.card ι ≤
      (Real.exp 1 * 4 ^ Fintype.card ι * R' ^ Fintype.card ι * (L : ℝ) ^ Fintype.card ι) *
        X ^ Fintype.card ι := by
    calc _ ≤ _ := hlow
      _ ≤ _ := hcard
      _ ≤ Real.exp 1 * 4 ^ Fintype.card ι * (R' * L * X) ^ Fintype.card ι := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  exact le_of_mul_le_mul_right key hXd

omit [Nonempty ι] in
/-- **Cells meeting a neighbourhood of a cell are close to it**: if `torusDist(c, z) ≤ R ℓ_c` and
`ϱ ≥ 2 R L`, then for the cell `c'` of `z`, `D(y, c) ≤ D(y, c') + R L + d` for every `y` and
`ρ_c(x) ≤ ρ_{c'}(x) + R L + 2 d` for every `x`. -/
theorem layerDist_le_add_and_infLayerDist_le_add_of_torusDist_le {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ R : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) {c z : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (hz : torusDist c z ≤ R * layerScale L k Ω c) :
    (∀ y, layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c ≤
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y (layerCorner L k Ω z) +
          (R * L + Fintype.card ι)) ∧
    ∀ x, infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x ≤
      infLayerDist L k Ω (cellSites L k Ω (layerCorner L k Ω z))
        (cellSites_nonempty (layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block z))
          x + (R * L + 2 * Fintype.card ι) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱ hz
  have hzc := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  have hcc : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c ≤
        R * L + Fintype.card ι := by
    have t := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 (layerCorner L k Ω z) z c
    rw [layerDist_comm hL0 z c] at t
    linarith only [t, hzc, hloc.2.2]
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have t := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y (layerCorner L k Ω z) c
    linarith only [t, hcc]
  · have hne := cellSites_nonempty
      (layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block z)
    obtain ⟨w, hw, hwx⟩ := exists_mem_eq_inf' hne fun w ↦
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω w x
    have hρ' : infLayerDist L k Ω (cellSites L k Ω (layerCorner L k Ω z)) hne x =
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω w x := hwx
    have hwc : layerCorner L k Ω w = layerCorner L k Ω z := (mem_filter.1 hw).2
    have hlip := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
      (cellSites_nonempty hc) x w
    have hρw := infLayerDist_cellSites_le hc w
    have hww := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block w
    rw [hwc, layerDist_comm hL0] at hww
    have t := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 w (layerCorner L k Ω z) c
    rw [layerDist_comm hL0 x w] at hlip
    rw [hρ']
    linarith only [le_abs_self (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x -
      infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) w), hlip, hρw, hww, t, hcc]

/-- **The value endpoint for sources on a neighbourhood of a cell** (linearity over the cells the
source meets): `exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_le` for a
source `J` supported within `R ℓ_c` of the corner `c` (YM3's cubes `Δ̃(y′)` with `R = 2 d`):
`‖(K⁻¹ Dᴴ J)_ν(x)‖ ≤ C M ℓ(x) e^{-t ρ_c(x)}`, with the cell constant multiplied by the count
`card_image_layerCorner_filter_torusDist_le` and the shift `e^{t (R L + 2 d)}`. Only the supremum
of `J` enters. -/
theorem exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_near_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C t ϱ : ℝ, 0 < C ∧ 0 < t ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type v) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c (hc : layerCorner L k Ω c = c),
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → torusDist c r.2.1.1 ≤ R * layerScale L k Ω c) →
      ∀ M : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * M * layerScale L k Ω x *
          Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) x)) := by
  obtain ⟨C₀, t, ϱ₀, hC₀, ht, hϱ₀, H₀⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_le (ι := ι) hL ha
  have hR1 : 0 < R + Fintype.card ι * L + 1 := by
    have : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
    linarith only [this, hR]
  let N₀ : ℝ := Real.exp 1 * 4 ^ Fintype.card ι * (R + Fintype.card ι * L + 1) ^ Fintype.card ι *
    (L : ℝ) ^ Fintype.card ι
  have hN₀ : 0 < N₀ := mul_pos (mul_pos (mul_pos (Real.exp_pos 1) (by positivity))
    (pow_pos hR1 _)) (by positivity)
  let e₂ := Real.exp (t * (R * L + 2 * Fintype.card ι))
  refine ⟨C₀ * N₀ * e₂, t, max ϱ₀ (2 * R * L), mul_pos (mul_pos hC₀ hN₀) (Real.exp_pos _), ht,
    hϱ₀.trans_le (le_max_left _ _), fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D c hc J hJ M hJM x ν u
  classical
  have hsep' (r : ℝ) (hr : r ≤ max ϱ₀ (2 * R * L)) : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j,
      ∀ y ∈ Ω (j + 1), r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hsepR := hsep' (2 * R * L) (le_max_right _ _)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJM ν (x, ν))
  let Cs := (univ.filter fun z ↦ torusDist c z ≤ R * layerScale L k Ω c).image
    (layerCorner L k Ω)
  let Jc : (ι → ZMod n) → ι × (((ι → ZMod n) × ι) × κ) → ℂ :=
    fun c' r ↦ if layerCorner L k Ω r.2.1.1 = c' then J r else 0
  have hJsum : J = ∑ c' ∈ Cs, Jc c' := by
    funext r
    rw [Finset.sum_apply]
    by_cases hr : J r = 0
    · rw [hr]
      exact (sum_eq_zero fun c' _ ↦ by simp only [Jc, hr, ite_self]).symm
    · rw [sum_eq_single_of_mem (layerCorner L k Ω r.2.1.1)
        (mem_image.2 ⟨r.2.1.1, mem_filter.2 ⟨mem_univ _, hJ r hr⟩, rfl⟩)
        fun c' _ hc' ↦ ite_eq_right fun h ↦ hc' h.symm]
      exact (ite_eq_left rfl).symm
  have hu : (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) = ∑ c' ∈ Cs,
      fun b ↦ (K⁻¹ *ᵥ (Dᴴ *ᵥ Jc c')) ⟨b, Or.inl (mem_univ _)⟩ := by
    funext b
    rw [Finset.sum_apply]
    change (K⁻¹ *ᵥ (Dᴴ *ᵥ J)) _ = _
    rw [hJsum, mulVec_sum, mulVec_sum, Finset.sum_apply]
  rw [hu, euclideanField_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c' ∈ Cs, ‖euclideanField (fun b ↦ (K⁻¹ *ᵥ (Dᴴ *ᵥ Jc c'))
      ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ C₀ * M * layerScale L k Ω x * (e₂ *
        Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x))) := by
    intro c' hc'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hc'
    have hzc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block z
    have hJc : ∀ r, Jc (layerCorner L k Ω z) r ≠ 0 →
        layerCorner L k Ω r.2.1.1 = layerCorner L k Ω z := fun r hr ↦ by
      by_contra h
      exact hr (ite_eq_right h)
    have hJcM : ∀ μ b, ‖euclideanField (fun q ↦ Jc (layerCorner L k Ω z) (μ, q)) b‖ ≤ M := by
      intro μ b
      by_cases h : layerCorner L k Ω b.1 = layerCorner L k Ω z
      · have he : euclideanField (fun q ↦ Jc (layerCorner L k Ω z) (μ, q)) b =
            euclideanField (fun q ↦ J (μ, q)) b := by
          ext j
          change Jc (layerCorner L k Ω z) (μ, (b, j)) = J (μ, (b, j))
          exact ite_eq_left h
        rw [he]
        exact hJM μ b
      · have he : euclideanField (fun q ↦ Jc (layerCorner L k Ω z) (μ, q)) b = 0 := by
          ext j
          change Jc (layerCorner L k Ω z) (μ, (b, j)) = 0
          exact ite_eq_right h
        rw [he, norm_zero]
        exact hM
    have h := H₀ n k Ω o hgeom ho ho' (hsep' ϱ₀ (le_max_left _ _)) κ (layerCorner L k Ω z) hzc
      (Jc (layerCorner L k Ω z)) hJc M hJcM x ν
    refine h.trans ?_
    have hcmp := (layerDist_le_add_and_infLayerDist_le_add_of_torusDist_le hgeom hsepR hR le_rfl
      hc (mem_filter.1 hz).2).2 x
    have he : Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω (layerCorner L k Ω z))
        (cellSites_nonempty hzc) x)) ≤
        e₂ * Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [hcmp, ht]
    exact mul_le_mul_of_nonneg_left he
      (mul_nonneg (mul_nonneg hC₀.le hM) (layerScale_pos hgeom.one_le x).le)
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hcard := card_image_layerCorner_filter_torusDist_le hgeom hsepR hR le_rfl c
  have hB : 0 ≤ C₀ * M * layerScale L k Ω x * (e₂ *
      Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hM) (layerScale_pos hgeom.one_le x).le)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  calc (Cs.card : ℝ) * (C₀ * M * layerScale L k Ω x * (e₂ *
        Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x))))
      ≤ N₀ * (C₀ * M * layerScale L k Ω x * (e₂ *
        Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)))) :=
        mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by ring

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The residual for sources on a neighbourhood of a cell** (linearity over the cells the source
meets): `exists_norm_euclideanField_nonlocal_componentwise_inv_le` for a source `J` supported
within `R ℓ_c` of the corner `c`: `ℓ(x) ‖((P - M) K⁻¹ Dᴴ J)_ν(x)‖ ≤ C M e^{-σ D(r(x), c)}`, with
the cell constant multiplied by the count `card_image_layerCorner_filter_torusDist_le` and the
shift `e^{σ (R L + d)}`. Only the supremum of `J` enters. -/
theorem exists_norm_euclideanField_nonlocal_componentwise_inv_near_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C σ ϱ : ℝ, 0 < C ∧ 0 < σ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type v) [Fintype κ] [DecidableEq κ],
      let Q := layerCellSumMatrix (κ := κ) o L k Ω 1
      let Ql := levelLineSumMatrix (κ := κ) univ o L k Ω 1
      let K := multiscaleOneFormOperator univ L k Ω 1 Q Ql a
      let X := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : {z : (ι → ZMod n) × κ // z.1 ∈ (univ : Finset (ι → ZMod n))} → _)
      let V := X * (1 - multiscaleLandauProjection univ L k Ω 1 Q a) * Xᴴ -
        Qlᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Ql
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → torusDist c r.2.1.1 ≤ R * layerScale L k Ω c) →
      ∀ M : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      layerScale L k Ω x *
        ‖euclideanField (V *ᵥ fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
          C * M * Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  obtain ⟨C₁, σ, ϱ₁, hC₁, hσ, hϱ₁, H₁⟩ :=
    exists_norm_euclideanField_nonlocal_componentwise_inv_le (ι := ι) hL ha
  have hR1 : 0 < R + Fintype.card ι * L + 1 := by
    have : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
    linarith only [this, hR]
  let N₀ : ℝ := Real.exp 1 * 4 ^ Fintype.card ι * (R + Fintype.card ι * L + 1) ^ Fintype.card ι *
    (L : ℝ) ^ Fintype.card ι
  have hN₀ : 0 < N₀ := mul_pos (mul_pos (mul_pos (Real.exp_pos 1) (by positivity))
    (pow_pos hR1 _)) (by positivity)
  let e₂ := Real.exp (σ * (R * L + Fintype.card ι))
  refine ⟨C₁ * N₀ * e₂, σ, max ϱ₁ (2 * R * L), mul_pos (mul_pos hC₁ hN₀) (Real.exp_pos _), hσ,
    hϱ₁.trans_le (le_max_left _ _), fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro Q Ql K X V D c hc J hJ M hJM x ν u
  classical
  have hsep' (r : ℝ) (hr : r ≤ max ϱ₁ (2 * R * L)) : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j,
      ∀ y ∈ Ω (j + 1), r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hsepR := hsep' (2 * R * L) (le_max_right _ _)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJM ν (x, ν))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  let Cs := (univ.filter fun z ↦ torusDist c z ≤ R * layerScale L k Ω c).image
    (layerCorner L k Ω)
  let Jc : (ι → ZMod n) → ι × (((ι → ZMod n) × ι) × κ) → ℂ :=
    fun c' r ↦ if layerCorner L k Ω r.2.1.1 = c' then J r else 0
  have hJsum : J = ∑ c' ∈ Cs, Jc c' := by
    funext r
    rw [Finset.sum_apply]
    by_cases hr : J r = 0
    · rw [hr]
      exact (sum_eq_zero fun c' _ ↦ by simp only [Jc, hr, ite_self]).symm
    · rw [sum_eq_single_of_mem (layerCorner L k Ω r.2.1.1)
        (mem_image.2 ⟨r.2.1.1, mem_filter.2 ⟨mem_univ _, hJ r hr⟩, rfl⟩)
        fun c' _ hc' ↦ ite_eq_right fun h ↦ hc' h.symm]
      exact (ite_eq_left rfl).symm
  have hu : (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) = ∑ c' ∈ Cs,
      fun b ↦ (K⁻¹ *ᵥ (Dᴴ *ᵥ Jc c')) ⟨b, Or.inl (mem_univ _)⟩ := by
    funext b
    rw [Finset.sum_apply]
    change (K⁻¹ *ᵥ (Dᴴ *ᵥ J)) _ = _
    rw [hJsum, mulVec_sum, mulVec_sum, Finset.sum_apply]
  rw [hu, mulVec_sum, euclideanField_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hℓ.le).trans ?_
  rw [mul_sum]
  have hterm : ∀ c' ∈ Cs, layerScale L k Ω x * ‖euclideanField (V *ᵥ fun b ↦
      (K⁻¹ *ᵥ (Dᴴ *ᵥ Jc c')) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ C₁ * M * (e₂ *
        Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c))) := by
    intro c' hc'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hc'
    have hzc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block z
    have hJc : ∀ r, Jc (layerCorner L k Ω z) r ≠ 0 →
        layerCorner L k Ω r.2.1.1 = layerCorner L k Ω z := fun r hr ↦ by
      by_contra h
      exact hr (ite_eq_right h)
    have hJcM : ∀ μ b, ‖euclideanField (fun q ↦ Jc (layerCorner L k Ω z) (μ, q)) b‖ ≤ M := by
      intro μ b
      by_cases h : layerCorner L k Ω b.1 = layerCorner L k Ω z
      · have he : euclideanField (fun q ↦ Jc (layerCorner L k Ω z) (μ, q)) b =
            euclideanField (fun q ↦ J (μ, q)) b := by
          ext j
          change Jc (layerCorner L k Ω z) (μ, (b, j)) = J (μ, (b, j))
          exact ite_eq_left h
        rw [he]
        exact hJM μ b
      · have he : euclideanField (fun q ↦ Jc (layerCorner L k Ω z) (μ, q)) b = 0 := by
          ext j
          change Jc (layerCorner L k Ω z) (μ, (b, j)) = 0
          exact ite_eq_right h
        rw [he, norm_zero]
        exact hM
    have h := H₁ n k Ω o hgeom ho ho' (hsep' ϱ₁ (le_max_left _ _)) κ (layerCorner L k Ω z) hzc
      (Jc (layerCorner L k Ω z)) hJc M hJcM x ν
    refine h.trans ?_
    have hcmp := (layerDist_le_add_and_infLayerDist_le_add_of_torusDist_le hgeom hsepR hR le_rfl
      hc (mem_filter.1 hz).2).1 (layerCorner L k Ω x)
    have he : Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (layerCorner L k Ω z))) ≤ e₂ * Real.exp (-(σ * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [hcmp, hσ]
    exact mul_le_mul_of_nonneg_left he (mul_nonneg hC₁.le hM)
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hcard := card_image_layerCorner_filter_torusDist_le hgeom hsepR hR le_rfl c
  have hB : 0 ≤ C₁ * M * (e₂ * Real.exp (-(σ * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        (layerCorner L k Ω x) c))) :=
    mul_nonneg (mul_nonneg hC₁.le hM) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  calc (Cs.card : ℝ) * (C₁ * M * (e₂ * Real.exp (-(σ * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) c))))
      ≤ N₀ * (C₁ * M * (e₂ * Real.exp (-(σ * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) c)))) := mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by ring

/-- **The mixed endpoint of the flat periodic one-form Green operator and its Hölder line, sources
on a neighbourhood of a cell** (rs17 (29.16), (29.17); YM3 eq:global-dirichlet-mixed and
eq:global-dirichlet-mixed-holder, YM3/YM3_main.tex L13850–13866, at `Ω₀ = T` and `U = 1`;
reduction: the identification of YM3's `Δ_a(Ω₀)` with `multiscaleOneFormOperator` is owed in
REG-X). On the torus `(ℤ/n)^ι` with a multiscale geometry, `K` the flat one-form operator and `D`
the componentwise tensor difference, for a source `J` supported within `ℓ¹` distance `R ℓ_c` of the
corner `c` of a cell (this contains YM3's cube `Δ̃(y′) = {|x − y′|_∞ ≤ ξ_{y′}}` around the centre
`y′` of the cell when `R ≥ 3 d / 2`) with `‖J‖ ≤ M` that is `β`-Hölder along every lattice path at
the scale `ℓ_c`, `‖J(y + Σ l) - J(y)‖ ≤ H (|l| / ℓ_c)^β` (zero extension included), every first
difference of `u = K⁻¹ Dᴴ J` satisfies `‖u_ν(x + e_μ) - u_ν(x)‖ ≤ C (M + H) e^{-t ρ_c(x)}`, and
for `0 ≤ α < β` and every path `l` of length `|l| ≤ ℓ(x)` the first differences are `α`-Hölder at
the scale of `x`: `‖∇_μ u_ν(x + Σ l) - ∇_μ u_ν(x)‖ ≤ C (M + H) (|l| / ℓ(x))^α e^{-t ρ_c(x)}`
(YM3's `ξ_y^{-α} ‖J‖_{α+ε, ξ_{y'}}` with `β = α + ε`). The rate `t` and the separation `ϱ` are
chosen before `β` and `α`; `C` depends on `α`, `β`, `d`, `L`, `a`, `R` only — not on the volume,
the depth, the domains or the colour type. Proof: the one-patch lemma
`norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder` on the whole source, with
the value and residual inputs
`exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_near_le` and
`exists_norm_euclideanField_nonlocal_componentwise_inv_near_le` (linearity over the cells the
source meets; a hard cut of `J` by cells is used only for these supremum inputs, never for the
Hölder input). Sup-input alone does not suffice (rs17 §20: logarithmic mixed difference);
`norm_sub_le_mul_rpow_of_norm_le` shows the Hölder hypothesis holds for every bounded `J` with
`H = 2 M ℓ_c^β`. -/
theorem exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_near_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ α : ℝ, 0 ≤ α → α < β →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type v) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c (hc : layerCorner L k Ω c = c),
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → torusDist c r.2.1.1 ≤ R * layerScale L k Ω c) →
      ∀ M H : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          ‖euclideanField (fun q ↦ J (μ, q)) (y + l.sum, ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            H * ((l.length : ℝ) / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
          euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * (M + H) * Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) ∧
      ∀ l : List (ι → ZMod n), (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
        (l.length : ℝ) ≤ layerScale L k Ω x →
        ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + l.sum + Pi.single μ 1, ν) -
            euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + l.sum, ν) -
          (euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
            euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν))‖ ≤
        C * (M + H) * ((l.length : ℝ) / layerScale L k Ω x) ^ α *
          Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) x)) := by
  obtain ⟨C₀, t₀, ϱ₀, hC₀, ht₀, hϱ₀, H₀⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_near_le (ι := ι) hL ha
      hR
  obtain ⟨C₁, σ, ϱ₁, hC₁, hσ, -, HR⟩ :=
    exists_norm_euclideanField_nonlocal_componentwise_inv_near_le (ι := ι) hL ha hR
  obtain ⟨ϱ₂, H₂⟩ :=
    exists_isUnit_multiscaleOneFormOperator_layerCellSumMatrix_one (ι := ι)
      (show 1 ≤ L by omega) ha
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  let R₁ : ℝ := Fintype.card ι * (4 * Fintype.card ι + 3) + 1
  have hR₁ : 0 ≤ R₁ := by positivity
  let t := min t₀ σ
  have ht : 0 < t := lt_min ht₀ hσ
  let ϱ := max ϱ₀ (max ϱ₁ (max ϱ₂ (2 * (R₁ + R) * L)))
  refine ⟨t, ϱ, ht, hϱ₀.trans_le (le_max_left _ _), fun β hβ0 hβ1 α hα0 hαβ ↦ ?_⟩
  let e₁ := Real.exp (t * (R₁ + R) * L)
  let A_U := C₀ * L * e₁
  let A_G := L * C₁ * Real.exp (σ * Fintype.card ι) * e₁
  let C_M := 4 / β * (Fintype.card ι : ℝ) * (e₁ + 4 * A_U + 2 * (32 / (1 - β) *
      (Fintype.card ι : ℝ) * (e₁ + 2 * A_U) + 6 * (A_U + A_G + 2 * (Fintype.card ι : ℝ) * A_U +
        (Fintype.card ι : ℝ) * e₁))) +
    6 * (A_U + A_G + 2 * (Fintype.card ι : ℝ) * A_U + (Fintype.card ι : ℝ) * e₁)
  let C_H := 4 / β * (Fintype.card ι : ℝ) * (((L : ℝ) ^ 2) ^ β * e₁)
  let C_M2 := (8 / β + 11 / (1 - β)) * (Fintype.card ι : ℝ) * (e₁ + 4 * A_U + 2 * (32 / (1 - β) *
      (Fintype.card ι : ℝ) * (e₁ + 2 * A_U) + 6 * (A_U + A_G + 2 * (Fintype.card ι : ℝ) * A_U +
        (Fintype.card ι : ℝ) * e₁))) +
    32 / (1 - α) * (A_U + A_G + 2 * (Fintype.card ι : ℝ) * A_U + (Fintype.card ι : ℝ) * e₁)
  let C_H2 := (8 / β + 11 / (1 - β)) * (Fintype.card ι : ℝ) * (((L : ℝ) ^ 2) ^ β * e₁)
  have hq : 0 < 1 - β := by linarith
  have hqα : 0 < 1 - α := by linarith
  have hCM : 0 ≤ C_M := by positivity
  have hCH : 0 ≤ C_H := by positivity
  have hCM2 : 0 ≤ C_M2 := by positivity
  have hCH2 : 0 ≤ C_H2 := by positivity
  refine ⟨C_M + C_H + C_M2 + C_H2 + 1, by positivity,
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D c hc J hJ M H hJM hJH x ν μ u
  have hsep' (r : ℝ) (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hϱ₀' : ϱ₀ ≤ ϱ := le_max_left _ _
  have hϱ₁' : ϱ₁ ≤ ϱ := (le_max_left _ _).trans (le_max_right _ _)
  have hϱ₂' : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hϱRR : 2 * (R₁ + R) * L ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRL : 0 ≤ R * L := mul_nonneg hR (Nat.cast_nonneg L)
  have hϱR : 2 * R₁ * L ≤ ϱ := le_trans (by linarith only [hRL]) hϱRR
  have hϱRc : 2 * R * L ≤ ϱ := le_trans (by nlinarith only [hR₁, hRL, hL1]) hϱRR
  have hK := H₂ n k Ω o hgeom ho ho' (hsep' ϱ₂ hϱ₂') κ
  have heq := laplacian_componentwise_inv_multiscaleOneFormOperator_codiff o hK J ν
  let u' : (ι → ZMod n) → EuclideanSpace ℂ κ :=
    fun z ↦ euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, ν)
  let J' : ι → (ι → ZMod n) → EuclideanSpace ℂ κ :=
    fun ρ z ↦ euclideanField (fun b ↦ J (ν, b)) (z, ρ)
  let g' : (ι → ZMod n) → EuclideanSpace ℂ κ := fun y ↦
    LatticeResolvent.latticeLaplacianCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 u' y -
      ∑ ρ, latticeDerivCLM (EuclideanSpace ℂ κ) (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ρ
        (J' ρ) y
  have hcod : ∀ y, CubicalCochain.codiff (Pi.single · 1) 0
      (fun c ↦ euclideanField (fun b ↦ J (ν, b)) (CubicalCell.linkEquiv.symm c))
      (CubicalCell.vertexEquiv y) =
      ∑ ρ, latticeDerivCLM (EuclideanSpace ℂ κ) (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ρ
        (J' ρ) y := by
    intro y
    rw [CubicalCochain.codiff_zero_apply]
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp only [Equiv.symm_apply_apply, latticeDerivCLM_apply, inv_one, one_smul, Pi.neg_apply,
      sub_eq_add_neg, J']
  dsimp only at heq
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hJM μ (x, ν))
  have hgb : ∀ y, layerScale L k Ω y * ‖g' y‖ ≤ C₁ * M * Real.exp (-(σ * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        (layerCorner L k Ω y) c)) := by
    intro y
    have h := HR n k Ω o hgeom ho ho' (hsep' ϱ₁ hϱ₁') κ c hc J hJ M hJM y ν
    refine (le_of_eq ?_).trans h
    congr 2
    have hy := congrFun heq y
    simp only [Pi.add_apply] at hy
    change LatticeResolvent.latticeLaplacianCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 u' y -
      _ = _
    rw [hy, hcod y, add_sub_cancel_left]
  -- the patch of `x`
  let m : ℕ := L ^ layer k Ω x
  have hm : 0 < m := pow_pos (by omega) _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmcast : (m : ℝ) = layerScale L k Ω x := by simp only [m, layerScale, Nat.cast_pow]
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let E₀ := Real.exp (-(t * ρ x))
  have hE₀ : 0 < E₀ := Real.exp_pos _
  have hpatch : ∀ y, torusDist x y ≤ R₁ * m →
      layerScale L k Ω y ≤ L * m ∧ (m : ℝ) ≤ L * layerScale L k Ω y ∧ ρ x ≤ ρ y + R₁ * L := by
    intro y hy
    have hy' : torusDist x y ≤ R₁ * (L : ℝ) ^ layer k Ω x := by
      rw [← Nat.cast_pow]
      exact hy
    have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep hR₁ hϱR hy'
    have hρ := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
      (cellSites_nonempty hc) x y
    refine ⟨?_, ?_, ?_⟩
    · rw [hmcast, layerScale, layerScale, ← pow_succ']
      exact pow_le_pow_right₀ hL1 hloc.2.1
    · rw [hmcast, layerScale, layerScale]
      exact (pow_le_mul_pow_sub_one hL1 _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hloc.1) (by positivity))
    · linarith [le_abs_self (ρ x - ρ y), hloc.2.2]
  have hexp : ∀ y, torusDist x y ≤ R₁ * m → Real.exp (-(t * ρ y)) ≤ e₁ * E₀ := by
    intro y hy
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [(hpatch y hy).2.2, ht, mul_nonneg ht.le hRL]
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y ↦ infLayerDist_nonneg _ y
  have hU : ∀ y, torusDist x y ≤ R₁ * m → ‖u' y‖ ≤ A_U * (M * E₀) * m := by
    intro y hy
    have h := H₀ n k Ω o hgeom ho ho' (hsep' ϱ₀ hϱ₀') κ c hc J hJ M hJM y ν
    have h1 : Real.exp (-(t₀ * ρ y)) ≤ Real.exp (-(t * ρ y)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (hρ0 y)))
    have h2 := (hpatch y hy).1
    calc ‖u' y‖ ≤ C₀ * M * layerScale L k Ω y * Real.exp (-(t₀ * ρ y)) := h
      _ ≤ C₀ * M * (L * m) * (e₁ * E₀) := by
          gcongr
          exact h1.trans (hexp y hy)
      _ = A_U * (M * E₀) * m := by dsimp only [A_U]; ring
  have hg : ∀ y, torusDist x y ≤ R₁ * m → ‖g' y‖ ≤ A_G * (M * E₀) / m := by
    intro y hy
    obtain ⟨h1, h2, -⟩ := hpatch y hy
    have hℓy : 0 < layerScale L k Ω y := layerScale_pos (by omega) y
    have hρy : ρ y ≤ Fintype.card ι + layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c := by
      have hi := infLayerDist_cellSites_le hc y
      have hcorner := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y
      have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L)
        y (layerCorner L k Ω y) c
      rw [layerDist_comm (Nat.cast_nonneg L) y (layerCorner L k Ω y)] at htri
      linarith
    have hσe : Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) ≤
        Real.exp (σ * Fintype.card ι) * (e₁ * E₀) := by
      have h3 : Real.exp (-(σ * ρ y)) ≤ Real.exp (-(t * ρ y)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (hρ0 y)))
      calc _ ≤ Real.exp (σ * Fintype.card ι) * Real.exp (-(σ * ρ y)) := by
            rw [← Real.exp_add, Real.exp_le_exp]
            nlinarith only [hρy, hσ]
        _ ≤ _ := by gcongr; exact h3.trans (hexp y hy)
    have hgy := (hgb y).trans (mul_le_mul_of_nonneg_left hσe (by positivity))
    rw [le_div_iff₀ hm0]
    calc ‖g' y‖ * m ≤ ‖g' y‖ * (L * layerScale L k Ω y) := by gcongr
      _ = L * (layerScale L k Ω y * ‖g' y‖) := by ring
      _ ≤ L * (C₁ * M * (Real.exp (σ * Fintype.card ι) * (e₁ * E₀))) := by gcongr
      _ = A_G * (M * E₀) := by dsimp only [A_G]; ring
  have hsrc : ∀ ρ' z, J' ρ' z ≠ 0 → torusDist c z ≤ R * layerScale L k Ω c := by
    intro ρ' z hz
    by_contra hn
    apply hz
    ext j
    by_contra hj
    exact hn (hJ (ν, ((z, ρ'), j)) hj)
  have hJb : ∀ ρ' y, torusDist x y ≤ R₁ * m → ‖J' ρ' y‖ ≤ e₁ * M * E₀ := by
    intro ρ' y hy
    by_cases h0 : J' ρ' y = 0
    · rw [h0, norm_zero]
      positivity
    have hρy := (infLayerDist_cellSites_le_of_torusDist_le hgeom hsep hR hϱRc hc
      (hsrc ρ' y h0)).1
    have hone : 1 ≤ e₁ * E₀ := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith only [(hpatch y hy).2.2, hρy, ht]
    calc ‖J' ρ' y‖ ≤ M := hJM ν (y, ρ')
      _ ≤ e₁ * M * E₀ := by nlinarith only [hone, hM0]
  have hℓc : 0 < layerScale L k Ω c := layerScale_pos (by omega) c
  have hH0 : 0 ≤ H := by
    have hl1 : ∀ v ∈ [(Pi.single μ (1 : ZMod n) : ι → ZMod n)],
        ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1 :=
      fun v hv ↦ ⟨μ, Or.inl (List.mem_singleton.1 hv)⟩
    have h := (norm_nonneg _).trans (hJH ν μ c _ hl1)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by simp [hℓc]) β)
  have hJHb : ∀ ρ' y (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      torusDist x y ≤ 4 * Fintype.card ι * m → torusDist x (y + l.sum) ≤ 4 * Fintype.card ι * m →
      ‖J' ρ' (y + l.sum) - J' ρ' y‖ ≤
        ((L : ℝ) ^ 2) ^ β * e₁ * H * E₀ * ((l.length : ℝ) / m) ^ β := by
    intro ρ' y l hl hy hy'
    have hr : 0 ≤ ((l.length : ℝ) / m) ^ β := Real.rpow_nonneg (by positivity) _
    by_cases h0 : J' ρ' y = 0 ∧ J' ρ' (y + l.sum) = 0
    · rw [h0.1, h0.2, sub_zero, norm_zero]
      positivity
    have hR4 : ∀ z, torusDist x z ≤ 4 * Fintype.card ι * m → torusDist x z ≤ R₁ * m := by
      intro z hz
      refine hz.trans ?_
      have hdd : (Fintype.card ι : ℝ) ≤ Fintype.card ι * Fintype.card ι := by
        exact_mod_cast Nat.le_mul_self _
      dsimp only [R₁]
      nlinarith only [mul_le_mul_of_nonneg_right hdd hm0.le,
        mul_nonneg (mul_nonneg hd0 hd0) hm0.le, hm0]
    obtain ⟨z, hz, hzx⟩ : ∃ z, J' ρ' z ≠ 0 ∧ torusDist x z ≤ R₁ * m := by
      by_cases hy0 : J' ρ' y = 0
      · exact ⟨_, fun h ↦ h0 ⟨hy0, h⟩, hR4 _ hy'⟩
      · exact ⟨y, hy0, hR4 _ hy⟩
    have hzc := hsrc ρ' z hz
    obtain ⟨-, hmz, hρz⟩ := hpatch z hzx
    obtain ⟨hρzc, -, hlz⟩ :=
      infLayerDist_cellSites_le_of_torusDist_le hgeom hsep hR hϱRc hc hzc
    have hℓz : layerScale L k Ω z ≤ L * layerScale L k Ω c := by
      rw [layerScale, layerScale, ← pow_succ']
      exact pow_le_pow_right₀ hL1 hlz
    have hone : 1 ≤ e₁ * E₀ := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith only [hρz, hρzc, ht]
    have hmc : (m : ℝ) ≤ (L : ℝ) ^ 2 * layerScale L k Ω c := by
      calc (m : ℝ) ≤ L * layerScale L k Ω z := hmz
        _ ≤ L * (L * layerScale L k Ω c) := mul_le_mul_of_nonneg_left hℓz (Nat.cast_nonneg L)
        _ = _ := by ring
    have hdiv : (l.length : ℝ) / layerScale L k Ω c ≤ (L : ℝ) ^ 2 * ((l.length : ℝ) / m) := by
      rw [div_le_iff₀ hℓc]
      calc (l.length : ℝ) = ((l.length : ℝ) / m) * m := by field_simp
        _ ≤ ((l.length : ℝ) / m) * ((L : ℝ) ^ 2 * layerScale L k Ω c) := by gcongr
        _ = _ := by ring
    have hpow : ((l.length : ℝ) / layerScale L k Ω c) ^ β ≤
        ((L : ℝ) ^ 2) ^ β * ((l.length : ℝ) / m) ^ β := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hdiv hβ0.le
    calc _ ≤ H * ((l.length : ℝ) / layerScale L k Ω c) ^ β := hJH ν ρ' y l hl
      _ ≤ H * (((L : ℝ) ^ 2) ^ β * ((l.length : ℝ) / m) ^ β) := by gcongr
      _ ≤ H * (((L : ℝ) ^ 2) ^ β * ((l.length : ℝ) / m) ^ β) * (e₁ * E₀) :=
          le_mul_of_one_le_right (by positivity) hone
      _ = _ := by ring
  have hu : ∀ y, LatticeResolvent.latticeLaplacianCLM (EuclideanSpace ℂ κ)
      (Pi.single · 1 : ι → ι → ZMod n) 1 u' y =
      ∑ ρ, latticeDerivCLM (EuclideanSpace ℂ κ) (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ρ
        (J' ρ) y + g' y := fun y ↦ by
    simp only [g']
    abel
  have hT := norm_latticeDerivCLM_apply_le_and_add_sum_sub_le_of_torusCutoff_holder
    (E := EuclideanSpace ℂ κ) hm hα0 hαβ hβ0 hβ1 (U₁ := A_U * (M * E₀)) (G₁ := A_G * (M * E₀))
    (M := e₁ * M * E₀) (H₁ := ((L : ℝ) ^ 2) ^ β * e₁ * H * E₀) hu x hU hg hJb hJHb μ
  have hD : ∀ z, u' (z + Pi.single μ 1) - u' z = latticeDerivCLM (EuclideanSpace ℂ κ)
      (Pi.single · 1 : ι → ι → ZMod n) 1 μ u' z := fun z ↦ by
    rw [latticeDerivCLM_apply, inv_one, one_smul]
  have hMH : 0 ≤ M + H := add_nonneg hM0 hH0
  refine ⟨?_, fun l hl hlm ↦ ?_⟩
  · change ‖u' (x + Pi.single μ 1) - u' x‖ ≤ _
    rw [hD]
    refine hT.1.trans ?_
    have hkey : C_M * M + C_H * H ≤ (C_M + C_H + C_M2 + C_H2 + 1) * (M + H) := by
      nlinarith only [mul_nonneg hCM hH0, mul_nonneg hCH hM0, hM0, hH0, mul_nonneg hCM2 hMH,
        mul_nonneg hCH2 hMH]
    calc _ = E₀ * (C_M * M + C_H * H) := by dsimp only [C_M, C_H]; ring
      _ ≤ E₀ * ((C_M + C_H + C_M2 + C_H2 + 1) * (M + H)) :=
          mul_le_mul_of_nonneg_left hkey hE₀.le
      _ = _ := by ring
  · change ‖u' (x + l.sum + Pi.single μ 1) - u' (x + l.sum) - (u' (x + Pi.single μ 1) - u' x)‖ ≤ _
    rw [hD, hD, ← hmcast]
    refine (hT.2 l hl (by rw [hmcast]; exact hlm)).trans ?_
    have hr : 0 ≤ ((l.length : ℝ) / m) ^ α := Real.rpow_nonneg (by positivity) _
    have hkey : C_M2 * M + C_H2 * H ≤ (C_M + C_H + C_M2 + C_H2 + 1) * (M + H) := by
      nlinarith only [mul_nonneg hCM2 hH0, mul_nonneg hCH2 hM0, hM0, hH0, mul_nonneg hCM hMH,
        mul_nonneg hCH hMH]
    calc _ = ((l.length : ℝ) / m) ^ α * E₀ * (C_M2 * M + C_H2 * H) := by
          dsimp only [C_M2, C_H2]; ring
      _ ≤ ((l.length : ℝ) / m) ^ α * E₀ * ((C_M + C_H + C_M2 + C_H2 + 1) * (M + H)) :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg hr hE₀.le)
      _ = _ := by ring

/-- **The mixed endpoint of the flat periodic one-form Green operator and its Hölder line**
(rs17 (29.16), (29.17); YM3 eq:global-dirichlet-mixed and eq:global-dirichlet-mixed-holder,
YM3/YM3_main.tex L13850–13866, at `Ω₀ = T` and `U = 1`, reduction: the identification of YM3's
`Δ_a(Ω₀)` with `multiscaleOneFormOperator` is owed in REG-X): sources on one cell, the case
`R = d` of `exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_near_le` (a cell
lies within `ℓ¹` distance `d ℓ_c` of its corner, `torusDist_le_of_layerCorner_eq`). For a source
`J` on the cell of corner `c` with `‖J‖ ≤ M` that is `β`-Hölder along every lattice path at the
scale `ℓ_c` of its cell, `‖J(y + Σ l) - J(y)‖ ≤ H (|l| / ℓ_c)^β` (zero extension included), every
first difference of `u = K⁻¹ Dᴴ J` satisfies `‖u_ν(x + e_μ) - u_ν(x)‖ ≤ C (M + H) e^{-t ρ_c(x)}`,
and for `0 ≤ α < β` and every path `l` of length `|l| ≤ ℓ(x)`:
`‖∇_μ u_ν(x + Σ l) - ∇_μ u_ν(x)‖ ≤ C (M + H) (|l| / ℓ(x))^α e^{-t ρ_c(x)}`. The rate `t` and the
separation `ϱ` are chosen before `β` and `α`; `C` depends on `α`, `β`, `d`, `L`, `a` only. -/
theorem exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ α : ℝ, 0 ≤ α → α < β →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type v) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c (hc : layerCorner L k Ω c = c),
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M H : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          ‖euclideanField (fun q ↦ J (μ, q)) (y + l.sum, ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            H * ((l.length : ℝ) / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
          euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * (M + H) * Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) ∧
      ∀ l : List (ι → ZMod n), (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
        (l.length : ℝ) ≤ layerScale L k Ω x →
        ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + l.sum + Pi.single μ 1, ν) -
            euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + l.sum, ν) -
          (euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
            euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν))‖ ≤
        C * (M + H) * ((l.length : ℝ) / layerScale L k Ω x) ^ α *
          Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) x)) := by
  obtain ⟨t, ϱ, ht, hϱ, H⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_near_le (ι := ι) hL ha
      (R := Fintype.card ι) (Nat.cast_nonneg _)
  refine ⟨t, ϱ, ht, hϱ, fun β hβ0 hβ1 α hα0 hαβ ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := H β hβ0 hβ1 α hα0 hαβ
  refine ⟨C, hC, fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D c hc J hJ M H' hJM hJH x ν μ u
  exact HC n k Ω o hgeom ho ho' hsep κ c hc J
    (fun r hr ↦ torusDist_le_of_layerCorner_eq hgeom (hc.trans (hJ r hr).symm)) M H' hJM hJH
    x ν μ

/-- **The mixed endpoint of the flat periodic one-form Green operator** (rs17 (29.16); YM3
eq:global-dirichlet-mixed at `Ω₀ = T` and `U = 1`, reduction: the identification of YM3's
`Δ_a(Ω₀)` with `multiscaleOneFormOperator` is owed in REG-X): the first conjunct of
`exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_le` at `α = 0`. For a
source `J` on the cell of corner `c` with `‖J‖ ≤ M` that is `β`-Hölder along every lattice path at
the scale `ℓ_c` of its cell, `‖J(y + Σ l) - J(y)‖ ≤ H (|l| / ℓ_c)^β` (zero extension included),
every first difference of `u = K⁻¹ Dᴴ J` satisfies
`‖u_ν(x + e_μ) - u_ν(x)‖ ≤ C (M + H) e^{-t ρ_c(x)}`. The rate `t` and the separation `ϱ` are
chosen before `β ∈ (0, 1)`; `C` depends on `β`, `d`, `L`, `a` only — not on the volume, the depth,
the domains or the colour type. Sup-input alone does not suffice (rs17 §20: logarithmic mixed
difference); `norm_sub_le_mul_rpow_of_norm_le` shows the Hölder hypothesis holds for every
bounded `J` with `H = 2 M ℓ_c^β`. -/
theorem exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type v) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c (hc : layerCorner L k Ω c = c),
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M H : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          ‖euclideanField (fun q ↦ J (μ, q)) (y + l.sum, ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            H * ((l.length : ℝ) / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
          euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * (M + H) * Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) := by
  obtain ⟨t, ϱ, ht, hϱ, H⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_le (ι := ι) hL ha
  refine ⟨t, ϱ, ht, hϱ, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := H β hβ0 hβ1 0 le_rfl hβ0
  refine ⟨C, hC, fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D c hc J hJ M H' hJM hJH x ν μ u
  exact (HC n k Ω o hgeom ho ho' hsep κ c hc J hJ M H' hJM hJH x ν μ).1

omit [LinearOrder ι] [Nonempty ι] in
/-- **Witness of the Hölder hypothesis**: a function bounded by `M` satisfies
`‖f(y + Σ l) - f(y)‖ ≤ 2 M ℓ^β (|l| / ℓ)^β` for every list `l` (a nonempty list has `|l| ≥ 1`),
`ℓ > 0`, `β ≥ 0`. So the hypothesis of
`exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_le` holds for every bounded
source with `H = 2 M ℓ_c^β`. -/
theorem norm_sub_le_mul_rpow_of_norm_le {X E : Type*} [AddCommGroup X]
    [SeminormedAddCommGroup E] {f : X → E} {M ℓ β : ℝ} (hf : ∀ y, ‖f y‖ ≤ M) (hℓ : 0 < ℓ)
    (hβ : 0 ≤ β) (y : X) (l : List X) :
    ‖f (y + l.sum) - f y‖ ≤ 2 * M * ℓ ^ β * ((l.length : ℝ) / ℓ) ^ β := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf y)
  rcases l with _ | ⟨v, l⟩
  · simp only [List.sum_nil, add_zero, sub_self, norm_zero]
    positivity
  · have h1 : (1 : ℝ) ≤ (v :: l).length := by
      rw [List.length_cons, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) l.length]
    have heq : 2 * M * ℓ ^ β * (((v :: l).length : ℝ) / ℓ) ^ β =
        2 * M * ((v :: l).length : ℝ) ^ β := by
      rw [mul_assoc (2 * M), ← Real.mul_rpow hℓ.le (by positivity), mul_div_cancel₀ _ hℓ.ne']
    rw [heq]
    calc _ ≤ ‖f (y + (v :: l).sum)‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hf _) (hf y)
      _ = 2 * M * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 hβ) (by positivity)


omit [Nonempty ι] in
/-- The layer distance from the corner of `x` to the corner `c` exceeds the distance `ρ_c(x)` from
the cell of `c` by at most `2 d`. -/
theorem layerDist_layerCorner_le_infLayerDist_add {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω x) c ≤
      infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x +
        2 * Fintype.card ι := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hx := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  have key : ∀ z ∈ cellSites L k Ω c, layerDist (SimpleGraph.addCayley (Set.range
      fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c -
      2 * Fintype.card ι ≤ layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z x := by
    intro z hz
    have hcz : layerCorner L k Ω z = c := (mem_filter.1 hz).2
    have hzc := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
    rw [hcz] at hzc
    have t1 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0
      (layerCorner L k Ω x) x c
    have t2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x z c
    rw [layerDist_comm hL0 x z] at t2
    rw [layerDist_comm hL0 c z] at hzc
    linarith
  have := Finset.le_inf' (cellSites_nonempty hc) _ key
  change _ - _ ≤ infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x at this
  linarith

omit [Nonempty ι] in
/-- **The scale of a read is paid by the layer crossings to layer `0`**: if `log L ≤ σ/2 (ϱ - 1)`
and `z` has layer `0`, then `ℓ(x) e^{-σ D(r(x), z)} ≤ L e^{-σ/2 D(r(x), z)}` (CMP 96 (2.60),
`mul_sub_one_le_layerDist`). -/
theorem layerScale_mul_exp_le_of_layer_eq_zero {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ σ : ℝ}
    (hϱ : 1 ≤ ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hσ : 0 ≤ σ) (hcount : Real.log L ≤ σ / 2 * (ϱ - 1)) (x z : ι → ZMod n)
    (hz : layer k Ω z = 0) :
    layerScale L k Ω x * Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range
      fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) ≤
      L * Real.exp (-(σ / 2 * layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  set Dz := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z
  have hcross := mul_sub_one_le_layerDist (k := k) torus_connected hL1 hϱ hgeom.nested hsep
    (layerCorner L k Ω x) z
  rw [layer_layerCorner (by have := hgeom.one_le; omega) hgeom.nested hgeom.block x, hz,
    Nat.dist_zero_right] at hcross
  set j := layer k Ω x
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hj : ((j - 1 : ℕ) : ℝ) * Real.log L ≤ σ / 2 * Dz := by
    have h0 : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hcount h0, hcross, hσ, h0]
  have hpow : (L : ℝ) ^ (j - 1) = Real.exp (((j - 1 : ℕ) : ℝ) * Real.log L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL0, mul_comm]
  have hscale : layerScale L k Ω x ≤ L * Real.exp (σ / 2 * Dz) := by
    rw [layerScale]
    refine (pow_le_mul_pow_sub_one hL1 j).trans (mul_le_mul_of_nonneg_left ?_ hL0.le)
    rw [hpow]
    exact Real.exp_le_exp.2 hj
  calc _ ≤ L * Real.exp (σ / 2 * Dz) * Real.exp (-(σ * Dz)) :=
        mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

omit [Nonempty ι] in
/-- **The square of the scale of a read is paid by the layer crossings to layer `0`**: if
`log L ≤ σ/4 (ϱ - 1)` and `z` has layer `0`, then `ℓ(x)² e^{-σ D(r(x), z)} ≤ L² e^{-σ/4 D(r(x), z)}`
(`layerScale_mul_exp_le_of_layer_eq_zero` twice). -/
theorem layerScale_sq_mul_exp_le_of_layer_eq_zero {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ σ : ℝ}
    (hϱ : 1 ≤ ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hσ : 0 ≤ σ) (hcount : Real.log L ≤ σ / 4 * (ϱ - 1)) (x z : ι → ZMod n)
    (hz : layer k Ω z = 0) :
    layerScale L k Ω x ^ 2 * Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range
      fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) ≤
      (L : ℝ) ^ 2 * Real.exp (-(σ / 4 * layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) := by
  have hc1 : Real.log L ≤ σ / 2 * (ϱ - 1) :=
    hcount.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have h1 := layerScale_mul_exp_le_of_layer_eq_zero hgeom hϱ hsep hσ hc1 x z hz
  have h2 := layerScale_mul_exp_le_of_layer_eq_zero hgeom hϱ hsep (σ := σ / 2) (by positivity)
    (by rw [show σ / 2 / 2 = σ / 4 by ring]; exact hcount) x z hz
  rw [show σ / 2 / 2 = σ / 4 by ring] at h2
  have hℓ0 : 0 ≤ layerScale L k Ω x := (layerScale_pos (by have := hgeom.one_le; omega) x).le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc _ = layerScale L k Ω x * (layerScale L k Ω x * Real.exp (-(σ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ)
          k Ω (layerCorner L k Ω x) z))) := by ring
    _ ≤ layerScale L k Ω x * (L * Real.exp (-(σ / 2 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ)
          k Ω (layerCorner L k Ω x) z))) := mul_le_mul_of_nonneg_left h1 hℓ0
    _ = L * (layerScale L k Ω x * Real.exp (-(σ / 2 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ)
          k Ω (layerCorner L k Ω x) z))) := by ring
    _ ≤ L * (L * Real.exp (-(σ / 4 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ)
          k Ω (layerCorner L k Ω x) z))) := mul_le_mul_of_nonneg_left h2 hL0
    _ = _ := by ring

omit [Nonempty ι] in
/-- **A read within the scale of `x`**: if `2 L ≤ ϱ` and `y` is within torus distance `ℓ(x)` of
`x`, then `D(r(x), z) ≤ D(r(y), z) + 2 d + L` for every `z` and `ℓ(x) ≤ L ℓ(y)`
(`local_layers_radius`, `layerDist_layerCorner_le`). -/
theorem layerDist_layerCorner_le_add_and_layerScale_le {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱL : 2 * (L : ℝ) ≤ ϱ) {x y : ι → ZMod n} (hy : torusDist x y ≤ layerScale L k Ω x)
    (z : ι → ZMod n) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω x) z ≤
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω y) z + (2 * Fintype.card ι + L) ∧
    layerScale L k Ω x ≤ L * layerScale L k Ω y := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hy' : torusDist x y ≤ 1 * (L : ℝ) ^ layer k Ω x := by
    rw [one_mul]
    exact hy
  obtain ⟨h1, -, h3⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep zero_le_one
    (by linarith only [hϱL]) hy'
  refine ⟨?_, ?_⟩
  · have a1 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
    have a2 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y
    have t1 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 (layerCorner L k Ω x) x z
    have t2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x y z
    have t3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y (layerCorner L k Ω y) z
    rw [layerDist_comm hL0 y (layerCorner L k Ω y)] at t3
    linarith
  · rw [layerScale, layerScale]
    exact (pow_le_mul_pow_sub_one hL1 _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h1) (by positivity))

/-- **Two first-difference reads against a Hölder weight** (the real inequality of the Dirichlet
Hölder line): if `a ≤ H₀ ℓ_y e^{-σ D_y} m`, `b ≤ H₀ ℓ_x e^{-σ D_x} m`, `ℓ_x ≤ L ℓ_y`,
`ℓ² e^{-σ D} ≤ L² e^{-σ/4 D}` at both points, `D_x ≤ D_y + d₁` and `ℓ_x⁻¹ ≤ ω`, then
`a + b ≤ H₀ (L³ e^{σ/4 d₁} + L²) ω e^{-σ/4 D_x} m`. -/
theorem add_le_mul_exp_of_layerScale_sq {H₀ m ℓx ℓy L σ d₁ Dx Dy ω a b : ℝ} (hℓx : 0 < ℓx)
    (hℓy : 0 < ℓy) (hℓ : ℓx ≤ L * ℓy) (hL0 : 0 ≤ L) (hH₀ : 0 ≤ H₀) (hm : 0 ≤ m) (hσ : 0 ≤ σ)
    (hsq1 : ℓy ^ 2 * Real.exp (-(σ * Dy)) ≤ L ^ 2 * Real.exp (-(σ / 4 * Dy)))
    (hsq2 : ℓx ^ 2 * Real.exp (-(σ * Dx)) ≤ L ^ 2 * Real.exp (-(σ / 4 * Dx)))
    (hD : Dx ≤ Dy + d₁) (hinv : ℓx⁻¹ ≤ ω)
    (ha : a ≤ H₀ * ℓy * Real.exp (-(σ * Dy)) * m)
    (hb : b ≤ H₀ * ℓx * Real.exp (-(σ * Dx)) * m) :
    a + b ≤ H₀ * (L ^ 3 * Real.exp (σ / 4 * d₁) + L ^ 2) * ω * Real.exp (-(σ / 4 * Dx)) * m := by
  have hEy : 0 ≤ Real.exp (-(σ * Dy)) := (Real.exp_pos _).le
  have hEx : 0 ≤ Real.exp (-(σ / 4 * Dx)) := (Real.exp_pos _).le
  have hshift : Real.exp (-(σ / 4 * Dy)) ≤ Real.exp (σ / 4 * d₁) * Real.exp (-(σ / 4 * Dx)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [hD, hσ]
  have hb1 : ℓy * Real.exp (-(σ * Dy)) ≤
      ℓx⁻¹ * (L ^ 3 * Real.exp (σ / 4 * d₁) * Real.exp (-(σ / 4 * Dx))) := by
    rw [le_inv_mul_iff₀ hℓx]
    calc ℓx * (ℓy * Real.exp (-(σ * Dy))) ≤ (L * ℓy) * (ℓy * Real.exp (-(σ * Dy))) :=
          mul_le_mul_of_nonneg_right hℓ (mul_nonneg hℓy.le hEy)
      _ = L * (ℓy ^ 2 * Real.exp (-(σ * Dy))) := by ring
      _ ≤ L * (L ^ 2 * Real.exp (-(σ / 4 * Dy))) := mul_le_mul_of_nonneg_left hsq1 hL0
      _ ≤ L * (L ^ 2 * (Real.exp (σ / 4 * d₁) * Real.exp (-(σ / 4 * Dx)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift (by positivity)) hL0
      _ = _ := by ring
  have hb2 : ℓx * Real.exp (-(σ * Dx)) ≤ ℓx⁻¹ * (L ^ 2 * Real.exp (-(σ / 4 * Dx))) := by
    rw [le_inv_mul_iff₀ hℓx]
    calc ℓx * (ℓx * Real.exp (-(σ * Dx))) = ℓx ^ 2 * Real.exp (-(σ * Dx)) := by ring
      _ ≤ _ := hsq2
  have hHm : 0 ≤ H₀ * m := mul_nonneg hH₀ hm
  have hK : 0 ≤ H₀ * (L ^ 3 * Real.exp (σ / 4 * d₁) + L ^ 2) := by positivity
  calc a + b ≤ H₀ * ℓy * Real.exp (-(σ * Dy)) * m + H₀ * ℓx * Real.exp (-(σ * Dx)) * m :=
        add_le_add ha hb
    _ = H₀ * m * (ℓy * Real.exp (-(σ * Dy)) + ℓx * Real.exp (-(σ * Dx))) := by ring
    _ ≤ H₀ * m * (ℓx⁻¹ * (L ^ 3 * Real.exp (σ / 4 * d₁) * Real.exp (-(σ / 4 * Dx))) +
          ℓx⁻¹ * (L ^ 2 * Real.exp (-(σ / 4 * Dx)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hHm
    _ = H₀ * (L ^ 3 * Real.exp (σ / 4 * d₁) + L ^ 2) * ℓx⁻¹ * Real.exp (-(σ / 4 * Dx)) * m := by
        ring
    _ ≤ H₀ * (L ^ 3 * Real.exp (σ / 4 * d₁) + L ^ 2) * ω * Real.exp (-(σ / 4 * Dx)) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv hK) hEx) hm

/-- A common separation scale for two decay rates and a loss in the exponent.
The lower bound on the scale can be prescribed independently. -/
theorem exists_separation_of_decay_rates {σ r η w : ℝ} (hσ : w < σ)
    (hr : w < r) (hη : w < η) (hη0 : 0 < η) (b d u : ℝ) :
    ∃ ϱ : ℝ, b ≤ ϱ ∧ d ≤ (σ - w) / 2 * (ϱ - 1) ∧ d ≤ (r - w) / 2 * (ϱ - 1) ∧
      d ≤ (η - w) / 2 * (ϱ - 1) ∧ u ≤ η * (ϱ - 1) := by
  have hshift : Filter.Tendsto (fun ϱ : ℝ ↦ ϱ - 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun a ↦ ?_
    exact (Filter.eventually_ge_atTop (a + 1)).mono fun x hx ↦ by linarith only [hx]
  have h (c : ℝ) (hc : 0 < c) (a : ℝ) :=
    (Filter.Tendsto.const_mul_atTop hc hshift).eventually_ge_atTop a
  exact ((Filter.eventually_ge_atTop b).and
    ((h _ (half_pos (sub_pos.mpr hσ)) d).and
      ((h _ (half_pos (sub_pos.mpr hr)) d).and
        ((h _ (half_pos (sub_pos.mpr hη)) d).and (h _ hη0 u))))).exists

open scoped Classical Matrix.Norms.L2Operator in
/-- Applying the adjoint torus difference enlarges the support of a local source by
at most one in layer distance, and costs at most twice the dimension in norm. -/
theorem norm_and_support_euclideanField_conjTranspose_mulVec_near
    {κ : Type v} [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ R : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱRc : 2 * R * L ≤ ϱ) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ)
    (hJ : ∀ r, J r ≠ 0 → torusDist c r.2.1.1 ≤ R * layerScale L k Ω c)
    {M : ℝ} (hJM : ∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) :
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      let ρc := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
      let q : BondOn univ κ → ℂ := Dᴴ *ᵥ J
      ∀ b : (ι → ZMod n) × ι,
        ‖euclideanField (fun z ↦ q ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ 2 * Fintype.card ι * M ∧
        (euclideanField (fun z ↦ q ⟨z, Or.inl (mem_univ _)⟩) b ≠ 0 → ρc b.1 ≤ R * L + 1) := by
  intro D ρc q
  have hsrc : ∀ ν' ρ' z, euclideanField (fun b ↦ J (ν', b)) (z, ρ') ≠ 0 →
      torusDist c z ≤ R * layerScale L k Ω c := by
    intro ν' ρ' z hz
    by_contra hn
    apply hz
    ext j
    by_contra hj
    exact hn (hJ (ν', ((z, ρ'), j)) hj)
  intro b
  have hcd := euclideanField_componentwise_conjTranspose_mulVec J b.1 b.2
  rw [CubicalCochain.codiff_zero_apply] at hcd
  simp only [Equiv.symm_apply_apply] at hcd
  change euclideanField (fun z ↦ q ⟨z, Or.inl (mem_univ _)⟩) (b.1, b.2) = _ at hcd
  constructor
  · rw [hcd]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : ι, (M + M) := sum_le_sum fun j _ ↦
          (norm_sub_le _ _).trans (add_le_add (hJM _ _) (hJM _ _))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  · intro hne
    rw [hcd] at hne
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hne
    by_cases h1 : euclideanField (fun b' ↦ J (b.2, b')) (b.1, j) = 0
    · have h2 : euclideanField (fun b' ↦ J (b.2, b')) (b.1 - Pi.single j 1, j) ≠ 0 := by
        intro h2
        apply hj
        rw [h1, h2, sub_zero]
      have hz := hsrc _ _ _ h2
      have hρz := (infLayerDist_cellSites_le_of_torusDist_le hgeom hsep hR hϱRc hc hz).1
      change ρc (b.1 - Pi.single j 1) ≤ R * L at hρz
      have hlip := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
        (cellSites_nonempty hc) b.1 (b.1 - Pi.single j 1)
      have hstep := (layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le
        (b.1 - Pi.single j 1) j).1
      rw [sub_add_cancel] at hstep
      have hℓ : (layerScale L k Ω (b.1 - Pi.single j 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le _)
      rw [layerDist_comm (Nat.cast_nonneg L)] at hstep
      change |ρc b.1 - ρc (b.1 - Pi.single j 1)| ≤ _ at hlip
      linarith [le_abs_self (ρc b.1 - ρc (b.1 - Pi.single j 1))]
    · have hz := hsrc _ _ _ h1
      have hρz := (infLayerDist_cellSites_le_of_torusDist_le hgeom hsep hR hϱRc hc hz).1
      change ρc b.1 ≤ R * L at hρz
      linarith

open scoped Classical Matrix.Norms.L2Operator in
/-- **The mixed endpoint of the flat Dirichlet one-form Green operator, sources on a neighbourhood
of a cell** (rs17 O-7 at `U = 1`; YM3 eq:global-dirichlet-mixed, YM3/YM3_main.tex L13850–13857, at
`U = 1`; reduction: the identification of YM3's `Δ_a(Ω₀)` with `multiscaleOneFormOperator S …` is
owed in REG-X). For `S ⊇ Ω 1` whose complement is at graph distance `> 1` from `Ω 1`, `K` the flat
Dirichlet operator on `BondOn S κ`, a source `J` supported within `ℓ¹` distance `R ℓ_c` of the
corner `c` of a cell (YM3's `Δ̃(y′)` when `R ≥ 3 d / 2`), `‖J‖ ≤ M`, `β`-Hölder at the scale `ℓ_c`
with constant `H`, and the input `(Dᴴ J)` restricted to `BondOn S κ` (YM3: `∇^*` takes values in
`𝒜` by restriction), the zero extension `u` of `K⁻¹ (Dᴴ J)|_S` satisfies
`‖u_ν(x + e_μ) - u_ν(x)‖ ≤ C (M + H) e^{-t D(r(x), c)}` for every `x`, including differences
across the Dirichlet boundary; `C` depends on `β, d, L, a, R` (and the colour type, through the
Schur and omitted-covariance constants). Proof: the Schur identity of the compression
(`exists_multiscaleOneFormOperator_one_dirichlet_schur`) writes `u` as the periodic solution
(`exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_near_le` at `α = 0`)
minus periodic solutions with sources on omitted bonds; these have layer `0` (scale `1`), so only
supremum bounds enter
(`exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_near_le` and the source
within layer distance `R L + 1` of the cell), and the scale `ℓ(x)` of a difference
read is absorbed by the layer-crossing cost (`mul_sub_one_le_layerDist`). No boundary regularity is
needed: layer `0` carries the unit line mass. -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_le
    {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → torusDist c r.2.1.1 ≤ R * layerScale L k Ω c) →
      ∀ M H : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          ‖euclideanField (fun q ↦ J (μ, q)) (y + l.sum, ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            H * ((l.length : ℝ) / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
        let u := euclideanField (fun z ↦
          Function.extend e (K⁻¹ *ᵥ fun b ↦ (Dᴴ *ᵥ J) (e b)) 0 ⟨z, Or.inl (mem_univ _)⟩)
        ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤ C * (M + H) * Real.exp (-(t * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  have : NeZero L := ⟨by omega⟩
  obtain ⟨tM, ϱM, htM, hϱM, HM⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_near_le (ι := ι) hL ha
      hR
  obtain ⟨C₀, t₀, ϱ₀, hC₀, ht₀, -, HV⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_near_le (ι := ι) hL ha
      hR
  obtain ⟨H₀, σ, ϱ₁, hH₀, hσ, -, HP⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_cell_le (ι := ι) hL ha
  obtain ⟨r, ϱ₂, hr, -, HO⟩ :=
    exists_blockNorm_inv_omittedCovariance_one_uniform_le (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₃, HS⟩ :=
    exists_multiscaleOneFormOperator_one_dirichlet_schur (ι := ι) (κ := κ) hL ha
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  let w := min (σ / 4) (min (r / 2) (t₀ / 2))
  have hw : 0 < w := by positivity
  have hwσ : w ≤ σ / 4 := min_le_left _ _
  have hwr : w ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hwt : w ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ϱ, hϱ, c1, c3, c2, c4⟩ :=
    exists_separation_of_decay_rates (show w < σ by linarith only [hwσ, hσ])
      (show w < r by linarith only [hwr, hr])
      (show w < σ / 2 by linarith only [hwσ, hσ]) (by positivity)
      (max (max 2 (2 * R * L)) (max ϱM (max ϱ₀ (max ϱ₁ (max ϱ₂ ϱ₃)))))
      (2 * Fintype.card ι * Real.log L) (Real.log L)
  have hϱ2 : 2 ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱRc : 2 * R * L ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱM : ϱM ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ₀' : ϱ₀ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hϱ))
  have hϱ₁' : ϱ₁ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)))
  have hϱ₂' : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))
  have hϱ₃' : ϱ₃ ≤ ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))
  refine ⟨min w tM, ϱ, lt_min hw htM, by linarith only [hϱ2], fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨Cm, hCm, HMβ⟩ := HM β hβ0 hβ1 0 le_rfl hβ0
  let CS : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hCS : 0 ≤ CS := by
    have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
      sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
    dsimp only [CS]
    positivity
  let BO := 2 * Fintype.card ι * Real.exp (w * (3 * Fintype.card ι + 1 + R * L))
  let κ₁ := layerSumConst (Fintype.card ι) L (σ - w)
  let κ₂ := layerSumConst (Fintype.card ι) L (σ / 2 - w)
  let BH := 2 * CS * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
  let A := C₀ * Real.exp (2 * Fintype.card ι * t₀) + H₀ * BO * κ₁
  have hκ₁ : 0 ≤ κ₁ := layerSumConst_nonneg _ _ _
  have hκ₂ : 0 ≤ κ₂ := layerSumConst_nonneg _ _ _
  have hBH : 0 ≤ BH := mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hA : 0 ≤ A := by positivity
  let C := Cm * Real.exp (2 * Fintype.card ι * tM) + H₀ * L * BO * κ₂ +
    H₀ * L * (BH * A) * κ₂ + 1
  refine ⟨C, by positivity, fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  intro K_S e D c hc J hJ M H hJM hJH x ν μ u
  have hsep' (r' : ℝ) (hr' : r' ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r' * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hr' (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  let Kp := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  have he : Function.Injective e := fun b b' h ↦
    Subtype.ext (congrArg (fun z : BondOn univ κ ↦ z.1) h)
  let O := {z : BondOn (univ : Finset (ι → ZMod n)) κ // z ∉ Set.range e}
  let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
  let jj : O → (((ι → ZMod n) × ι) × κ) := fun z ↦ z.1.1
  let F : Matrix O O ℂ := Kp⁻¹.submatrix Subtype.val Subtype.val
  let Dl := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  have hDl0 : ∀ y z, 0 ≤ Dl y z := fun y z ↦ layerDist_nonneg (Nat.cast_nonneg L) y z
  have hSch := (HS n k Ω o hgeom ho ho' (hsep' ϱ₃ hϱ₃') S hS houter).2.2.2
  have hpoint := (HO n k Ω o hgeom ho ho' (hsep' ϱ₂ hϱ₂') S hS houter).1
  have hlayerO : ∀ y : ι → ZMod n, y ∉ S → layer k Ω y = 0 := fun y hy ↦ by
    by_contra h
    exact hy (hS (mem_of_le_layer hgeom.nested (by omega) (by omega)))
  have hcorner (z : O) : layerCorner L k Ω (p z).1 = (p z).1 := by
    have hx : (p z).1 ∉ S := fun hz ↦ z.2 ⟨⟨z.1.1, Or.inl hz⟩, Subtype.ext rfl⟩
    have hz := hlayerO _ hx
    change blockCorner L (layer k Ω (p z).1) (p z).1 = (p z).1
    rw [hz]
    funext μ
    simp only [blockCorner, pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val]
  have hH : (blockSchurNorm (expWeight w fun b b' : (ι → ZMod n) × ι ↦ Dl b.1 b'.1)
      p p F⁻¹ : ℝ) ≤ BH :=
    blockSchurNorm_expWeight_bond_layerDist_le (m := O) (m' := O) (A := F⁻¹) (p := p)
      (q := p) hgeom hϱ1 hsep (by linarith only [hwr, hr]) le_rfl c3
      (mul_nonneg (by norm_num) hCS) hcorner hcorner (fun b b' _ _ ↦ hpoint b b')
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hJM μ (x, ν))
  let ρc := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let q : BondOn univ κ → ℂ := Dᴴ *ᵥ J
  have hq := norm_and_support_euclideanField_conjTranspose_mulVec_near hgeom hsep hR hϱRc hc J hJ hJM
  -- the omitted part of the source
  let f : BondOn S κ → ℂ := fun b ↦ q (e b)
  let fT := Function.extend e f 0
  let gO : BondOn univ κ → ℂ := fun i ↦ if i ∈ Set.range e then 0 else q i
  have hfT : fT = q - gO := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hi
      simp only [fT, gO, Pi.sub_apply, he.extend_apply, ite_eq_left (Set.mem_range_self b),
        sub_zero, f]
    · simp only [fT, gO, Pi.sub_apply, Function.extend_apply' _ _ _ hi, ite_eq_right hi,
        Pi.zero_apply, sub_self]
  have hrange : ∀ (b : (ι → ZMod n) × ι) (i : κ),
      (⟨(b, i), Or.inl (mem_univ _)⟩ : BondOn univ κ) ∈ Set.range e ↔
        (b.1 ∈ S ∨ b.1 + Pi.single b.2 1 ∈ S) := by
    intro b i
    constructor
    · rintro ⟨b', hb'⟩
      have h := b'.2
      have hv : b'.1 = (b, i) := congrArg Subtype.val hb'
      rw [hv] at h
      exact h
    · intro h
      exact ⟨⟨(b, i), h⟩, rfl⟩
  let wO : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ :=
    euclideanField (fun z ↦ gO ⟨z, Or.inl (mem_univ _)⟩)
  have hwO : ∀ b, wO b = if (b.1 ∈ S ∨ b.1 + Pi.single b.2 1 ∈ S) then 0 else
      euclideanField (fun z ↦ q ⟨z, Or.inl (mem_univ _)⟩) b := by
    intro b
    split_ifs with hb
    · ext i
      change gO ⟨(b, i), Or.inl (mem_univ _)⟩ = 0
      exact ite_eq_left ((hrange b i).2 hb)
    · ext i
      change gO ⟨(b, i), Or.inl (mem_univ _)⟩ = q ⟨(b, i), Or.inl (mem_univ _)⟩
      exact ite_eq_right fun h ↦ hb ((hrange b i).1 h)
  have hwO_supp : ∀ b, wO b ≠ 0 → layer k Ω b.1 = 0 := by
    intro b hb
    rw [hwO] at hb
    split_ifs at hb with h
    · exact absurd rfl hb
    · exact hlayerO _ fun hs ↦ h (Or.inl hs)
  have hwO_bd : ∀ b, ‖wO b‖ ≤ BO * Real.exp (-(w * Dl b.1 c)) * M := by
    intro b
    have hpos : 0 ≤ BO * Real.exp (-(w * Dl b.1 c)) * M := by positivity
    rw [hwO]
    split_ifs with h
    · rw [norm_zero]
      exact hpos
    · by_cases h0 : euclideanField (fun z ↦ q ⟨z, Or.inl (mem_univ _)⟩) b = 0
      · rw [h0, norm_zero]
        exact hpos
      · have hρb := (hq b).2 h0
        have hDl : Dl b.1 c ≤ 3 * Fintype.card ι + 1 + R * L := by
          have h1 := layerDist_layerCorner_le_infLayerDist_add hgeom hc b.1
          have h2 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block b.1
          have h3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L)
            b.1 (layerCorner L k Ω b.1) c
          rw [layerDist_comm (Nat.cast_nonneg L) b.1 (layerCorner L k Ω b.1)] at h3
          change _ ≤ ρc b.1 + _ at h1
          change Dl b.1 c ≤ _ at h3
          linarith only [h1, h2, h3, hρb]
        have hone : 1 ≤ Real.exp (w * (3 * Fintype.card ι + 1 + R * L)) *
            Real.exp (-(w * Dl b.1 c)) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith only [hDl, hw]
        calc _ ≤ 2 * Fintype.card ι * M := (hq b).1
          _ = 2 * Fintype.card ι * M * 1 := by ring
          _ ≤ 2 * Fintype.card ι * M * (Real.exp (w * (3 * Fintype.card ι + 1 + R * L)) *
              Real.exp (-(w * Dl b.1 c))) :=
            mul_le_mul_of_nonneg_left hone (by positivity)
          _ = _ := by dsimp only [BO]; ring
  -- the periodic operator on vector fields of the bonds
  let P : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+
      (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) :=
    { toFun v := euclideanField (fun z ↦
        (Kp⁻¹ *ᵥ fun b ↦ v b.1.1 b.1.2) ⟨z, Or.inl (mem_univ _)⟩)
      map_zero' := by ext b i; exact congrFun (mulVec_zero Kp⁻¹) ⟨(b, i), Or.inl (mem_univ _)⟩
      map_add' v v' := by
        ext b i
        exact congrFun (mulVec_add Kp⁻¹ (fun b ↦ v b.1.1 b.1.2)
          (fun b ↦ v' b.1.1 b.1.2)) ⟨(b, i), Or.inl (mem_univ _)⟩ }
  have hPcell : ∀ z, layerCorner L k Ω z = z →
      ∀ (g' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (m : ℝ),
      (∀ b, g' b ≠ 0 → layerCorner L k Ω b.1 = z) → (∀ b, ‖g' b‖ ≤ m) → ∀ y ν',
        ‖P g' (y, ν')‖ ≤ H₀ * layerScale L k Ω y ^ 2 *
          Real.exp (-(σ * Dl (layerCorner L k Ω y) z)) * m ∧
        ∀ μ', ‖P g' (y + Pi.single μ' 1, ν') - P g' (y, ν')‖ ≤ H₀ * layerScale L k Ω y *
          Real.exp (-(σ * Dl (layerCorner L k Ω y) z)) * m :=
    fun z hz g' m hg' hm y ν' ↦ HP n k Ω o hgeom ho ho' (hsep' ϱ₁ hϱ₁') κ z hz
      (fun b ↦ g' b.1.1 b.1.2)
      (fun b hb ↦ hg' b.1.1 (fun h ↦ hb (congrArg (fun v : EuclideanSpace ℂ κ ↦ v b.1.2) h)))
      m hm y ν'
  have hcD : ∀ y, Real.exp (-(t₀ * ρc y)) ≤ Real.exp (2 * Fintype.card ι * t₀) *
      Real.exp (-(w * Dl (layerCorner L k Ω y) c)) := by
    intro y
    have h1 := layerDist_layerCorner_le_infLayerDist_add hgeom hc y
    change Dl _ c ≤ ρc y + _ at h1
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [h1, hwt, hDl0 (layerCorner L k Ω y) c, ht₀]
  let g := fun z ↦ (Kp⁻¹ *ᵥ fT) ⟨z, Or.inl (mem_univ _)⟩
  have hgfun : g = (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) -
      (fun z ↦ (Kp⁻¹ *ᵥ fun b ↦ wO b.1.1 b.1.2) ⟨z, Or.inl (mem_univ _)⟩) := by
    funext z
    simp only [g, Pi.sub_apply]
    rw [hfT, mulVec_sub]
    rfl
  have hgsplit : euclideanField g =
      euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) - P wO := by
    funext b
    rw [hgfun, euclideanField_sub]
    rfl
  have hg : ∀ b, ‖euclideanField g b‖ ≤ A * layerScale L k Ω b.1 ^ 2 *
      Real.exp (-(w * Dl (layerCorner L k Ω b.1) c)) * M := by
    intro b
    have hℓ1 := one_le_layerScale (k := k) (Ω := Ω) hgeom.one_le b.1
    have h1 : ‖euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤
        C₀ * Real.exp (2 * Fintype.card ι * t₀) * layerScale L k Ω b.1 ^ 2 *
          Real.exp (-(w * Dl (layerCorner L k Ω b.1) c)) * M := by
      have h := HV n k Ω o hgeom ho ho' (hsep' ϱ₀ hϱ₀') κ c hc J hJ M hJM b.1 b.2
      refine h.trans ?_
      calc _ ≤ C₀ * M * layerScale L k Ω b.1 ^ 2 * (Real.exp (2 * Fintype.card ι * t₀) *
            Real.exp (-(w * Dl (layerCorner L k Ω b.1) c))) := by
            gcongr
            · nlinarith only [hℓ1]
            · exact hcD b.1
        _ = _ := by ring
    have h2 : ‖P wO b‖ ≤ H₀ * layerScale L k Ω b.1 ^ 2 * BO * κ₁ *
        Real.exp (-(w * Dl (layerCorner L k Ω b.1) c)) * M :=
      norm_apply_layerZero_source_le hgeom hϱ1 hsep
        ((Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) b).comp P) (layerCorner L k Ω b.1)
        c hH₀.le (sq_nonneg _) (by positivity) hM0 hw.le (by linarith only [hwσ, hσ]) c1
        (fun z hz g' m hg' hm ↦ (hPcell z hz g' m hg' hm b.1 b.2).1) wO hwO_supp hwO_bd
    rw [hgsplit, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by dsimp only [A]; ring
  obtain ⟨-, hv⟩ := norm_euclideanField_extend_omitted_mulVec_le hgeom hS c hw.le hA hM0
    g hg F⁻¹ hH
  let v := euclideanField (Function.extend jj (F⁻¹ *ᵥ (g ∘ jj)) 0)
  have hvsupp : ∀ b, v b ≠ 0 → layer k Ω b.1 = 0 :=
    (norm_euclideanField_extend_omitted_mulVec_le hgeom hS c hw.le hA hM0 g hg F⁻¹ hH).1
  -- the Schur identity
  have hact := congrArg (fun A ↦ A *ᵥ f) hSch
  rw [extend_mulVec e he, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    submatrix_id_mulVec_eq_mulVec_extend he,
    submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective,
    submatrix_mulVec_eq_mulVec_extend he] at hact
  let hO := F⁻¹ *ᵥ (g ∘ jj)
  have hjj : Function.Injective jj := fun z z' h ↦ Subtype.ext (Subtype.ext h)
  have hev (z : (((ι → ZMod n) × ι) × κ)) : Function.extend jj hO 0 z =
      Function.extend (Subtype.val : O → BondOn univ κ) hO 0
        ⟨z, Or.inl (mem_univ _)⟩ := by
    by_cases hz : (⟨z, Or.inl (mem_univ _)⟩ : BondOn univ κ) ∈
        Set.range (Subtype.val : O → BondOn univ κ)
    · obtain ⟨u', hu'⟩ := hz
      have hz' : jj u' = z := congrArg Subtype.val hu'
      rw [← hz', hjj.extend_apply]
      exact (Subtype.val_injective.extend_apply hO 0 u').symm
    · have hz' : z ∉ Set.range jj := by
        rintro ⟨u', hu'⟩
        exact hz ⟨u', Subtype.ext hu'⟩
      rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hz']
      rfl
  have hvraw : (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v b.1.1 b.1.2) =
      Function.extend (Subtype.val : O → BondOn univ κ) hO 0 := by
    ext b
    exact hev b.1
  have hu : u = euclideanField g - P v := by
    ext b i
    change Function.extend e (K_S⁻¹ *ᵥ f) 0 ⟨(b, i), Or.inl (mem_univ _)⟩ =
      (Kp⁻¹ *ᵥ fT) ⟨(b, i), Or.inl (mem_univ _)⟩ -
        (Kp⁻¹ *ᵥ (fun b ↦ v b.1.1 b.1.2)) ⟨(b, i), Or.inl (mem_univ _)⟩
    rw [hvraw]
    exact congrFun hact ⟨(b, i), Or.inl (mem_univ _)⟩
  -- difference reads of periodic solutions with layer-0 sources: the scale is absorbed
  let R : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ :=
    Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x + Pi.single μ 1, ν) -
      Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x, ν)
  let res : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+
      (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) :=
    { toFun s' b := if layer k Ω b.1 = 0 then s' b else 0
      map_zero' := by
        funext b
        split_ifs <;> rfl
      map_add' s₁ s₂ := by
        funext b
        simp only [Pi.add_apply]
        split_ifs
        · rfl
        · exact (add_zero 0).symm }
  have hres : ∀ (s' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ),
      (∀ b, s' b ≠ 0 → layer k Ω b.1 = 0) → res s' = s' := by
    intro s' hs'
    funext b
    change (if layer k Ω b.1 = 0 then s' b else 0) = s' b
    split_ifs with hb
    · rfl
    · by_contra hne
      exact hb (hs' b (Ne.symm hne))
  have hT : ∀ z, layerCorner L k Ω z = z →
      ∀ (g' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (m : ℝ),
      (∀ b, g' b ≠ 0 → layerCorner L k Ω b.1 = z) → (∀ b, ‖g' b‖ ≤ m) →
      ‖(R.comp (P.comp res)) g'‖ ≤ H₀ * L * 1 *
        Real.exp (-(σ / 2 * Dl (layerCorner L k Ω x) z)) * m := by
    intro z hz g' m hg' hm
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (x, ν))
    by_cases hz0 : layer k Ω z = 0
    · have hsupp : ∀ b, g' b ≠ 0 → layer k Ω b.1 = 0 := fun b hb ↦ by
        rw [← layer_layerCorner (by omega) hgeom.nested hgeom.block b.1, hg' b hb, hz0]
      have heq : (R.comp (P.comp res)) g' = P g' (x + Pi.single μ 1, ν) - P g' (x, ν) := by
        simp only [AddMonoidHom.comp_apply, hres g' hsupp]
        rfl
      rw [heq]
      have hd := (hPcell z hz g' m hg' hm x ν).2 μ
      have hab := layerScale_mul_exp_le_of_layer_eq_zero hgeom (by linarith only [hϱ1]) hsep
        hσ.le c4 x z hz0
      calc _ ≤ _ := hd
        _ = H₀ * m * (layerScale L k Ω x * Real.exp (-(σ * Dl (layerCorner L k Ω x) z))) := by
            ring
        _ ≤ H₀ * m * (L * Real.exp (-(σ / 2 * Dl (layerCorner L k Ω x) z))) :=
            mul_le_mul_of_nonneg_left hab (mul_nonneg hH₀.le hm0)
        _ = _ := by ring
    · have hzero : res g' = 0 := by
        funext b
        change (if layer k Ω b.1 = 0 then g' b else 0) = 0
        split_ifs with hb
        · by_contra hne
          apply hz0
          rw [← hg' b hne, layer_layerCorner (by omega) hgeom.nested hgeom.block b.1,
            hb]
        · rfl
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hzero, map_zero, map_zero,
        norm_zero]
      positivity
  have hcorr : ∀ (s' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (B : ℝ), 0 ≤ B →
      (∀ b, s' b ≠ 0 → layer k Ω b.1 = 0) →
      (∀ b, ‖s' b‖ ≤ B * Real.exp (-(w * Dl b.1 c)) * M) →
      ‖P s' (x + Pi.single μ 1, ν) - P s' (x, ν)‖ ≤
        H₀ * L * 1 * B * κ₂ * Real.exp (-(w * Dl (layerCorner L k Ω x) c)) * M := by
    intro s' B hB hs' hbd
    have h := norm_apply_layerZero_source_le hgeom hϱ1 hsep (R.comp (P.comp res))
      (layerCorner L k Ω x) c (by positivity) zero_le_one hB hM0 hw.le
      (by linarith only [hwσ, hσ]) c2 hT
      s' hs' hbd
    have heq : (R.comp (P.comp res)) s' = P s' (x + Pi.single μ 1, ν) - P s' (x, ν) := by
      simp only [AddMonoidHom.comp_apply, hres s' hs']
      rfl
    rwa [heq] at h
  have h1 := hcorr wO BO (by positivity) hwO_supp hwO_bd
  have h2 := hcorr v (BH * A) (mul_nonneg hBH hA) hvsupp hv
  have h0 := (HMβ n k Ω o hgeom ho ho' (hsep' ϱM hϱM) κ c hc J hJ M H hJM hJH x ν μ).1
  -- assembly
  have hH0 : 0 ≤ H := by
    have hl1 : ∀ v ∈ [(Pi.single μ (1 : ZMod n) : ι → ZMod n)],
        ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1 :=
      fun v hv ↦ ⟨μ, Or.inl (List.mem_singleton.1 hv)⟩
    have h := (norm_nonneg _).trans (hJH ν μ c _ hl1)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by
      simp [layerScale_pos (k := k) (Ω := Ω) (show 0 < L by omega) c]) β)
  set Dx := Dl (layerCorner L k Ω x) c
  have hDx0 : 0 ≤ Dx := hDl0 _ _
  have hρx : Real.exp (-(tM * ρc x)) ≤ Real.exp (2 * Fintype.card ι * tM) *
      Real.exp (-(min w tM * Dx)) := by
    have hl := layerDist_layerCorner_le_infLayerDist_add hgeom hc x
    change Dx ≤ ρc x + _ at hl
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [hl, min_le_right w tM, hDx0, htM]
  have hwx : Real.exp (-(w * Dx)) ≤ Real.exp (-(min w tM * Dx)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hDx0))
  have hsplit : u (x + Pi.single μ 1, ν) - u (x, ν) =
      (euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
        euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) (x, ν)) -
      (P wO (x + Pi.single μ 1, ν) - P wO (x, ν)) - (P v (x + Pi.single μ 1, ν) - P v (x, ν)) := by
    rw [hu, hgsplit]
    simp only [Pi.sub_apply]
    abel
  rw [hsplit]
  have hE : 0 ≤ Real.exp (-(min w tM * Dx)) := (Real.exp_pos _).le
  calc _ ≤ ‖euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
          euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) (x, ν)‖ +
        ‖P wO (x + Pi.single μ 1, ν) - P wO (x, ν)‖ + ‖P v (x + Pi.single μ 1, ν) - P v (x, ν)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Cm * (M + H) * (Real.exp (2 * Fintype.card ι * tM) * Real.exp (-(min w tM * Dx))) +
        H₀ * L * 1 * BO * κ₂ * Real.exp (-(min w tM * Dx)) * M +
        H₀ * L * 1 * (BH * A) * κ₂ * Real.exp (-(min w tM * Dx)) * M := by
      gcongr
      · exact h0.trans (mul_le_mul_of_nonneg_left hρx (by positivity))
      · exact h1.trans (by gcongr)
      · exact h2.trans (by gcongr)
    _ ≤ C * (M + H) * Real.exp (-(min w tM * Dx)) := by
      have hMH : M ≤ M + H := le_add_of_nonneg_right hH0
      have hX : 0 ≤ H₀ * L * BO * κ₂ := by positivity
      have hY : 0 ≤ H₀ * L * (BH * A) * κ₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg hH₀.le (Nat.cast_nonneg L)) (mul_nonneg hBH hA)) hκ₂
      have hME : M * Real.exp (-(min w tM * Dx)) ≤ (M + H) * Real.exp (-(min w tM * Dx)) :=
        mul_le_mul_of_nonneg_right hMH hE
      have t2 := mul_le_mul_of_nonneg_left hME hX
      have t3 := mul_le_mul_of_nonneg_left hME hY
      have t4 : 0 ≤ (M + H) * Real.exp (-(min w tM * Dx)) := mul_nonneg (add_nonneg hM0 hH0) hE
      dsimp only [C]
      linarith only [t2, t3, t4]

open scoped Classical Matrix.Norms.L2Operator in
/-- **The mixed endpoint of the flat Dirichlet one-form Green operator** (rs17 O-7 at `U = 1`;
YM3 eq:global-dirichlet-mixed, YM3/YM3_main.tex L13850–13857, at `U = 1`; reduction: the
identification of YM3's `Δ_a(Ω₀)` with `multiscaleOneFormOperator S …` is owed in REG-X): sources on
one cell, the case `R = d` of
`exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_le`.
For `S ⊇ Ω 1` whose complement is at graph distance `> 1` from `Ω 1`, the zero extension `u` of
`K_S⁻¹ (Dᴴ J)|_S` satisfies `‖u_ν(x + e_μ) - u_ν(x)‖ ≤ C (M + H) e^{-t D(r(x), c)}` for every `x`,
including differences across the Dirichlet boundary. -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_le
    {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M H : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          ‖euclideanField (fun q ↦ J (μ, q)) (y + l.sum, ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            H * ((l.length : ℝ) / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
        let u := euclideanField (fun z ↦
          Function.extend e (K⁻¹ *ᵥ fun b ↦ (Dᴴ *ᵥ J) (e b)) 0 ⟨z, Or.inl (mem_univ _)⟩)
        ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤ C * (M + H) * Real.exp (-(t * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  obtain ⟨t, ϱ, ht, hϱ, H⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_le (ι := ι) (κ := κ) hL ha
      (R := Fintype.card ι) (Nat.cast_nonneg _)
  refine ⟨t, ϱ, ht, hϱ, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := H β hβ0 hβ1
  refine ⟨C, hC, fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  intro K_S e D c hc J hJ M H' hJM hJH x ν μ u
  exact HC n k Ω o hgeom ho ho' hsep S hS houter c hc J
    (fun r hr ↦ torusDist_le_of_layerCorner_eq hgeom (hc.trans (hJ r hr).symm)) M H' hJM hJH
    x ν μ

open scoped Classical Matrix.Norms.L2Operator in
/-- **The Hölder line of the mixed endpoint of the flat Dirichlet one-form Green operator, sources
on a neighbourhood of a cell** (rs17 (29.17) with O-7 at `U = 1`; YM3
eq:global-dirichlet-mixed-holder, YM3/YM3_main.tex L13858–13866, at `U = 1`; reduction: the
identification of YM3's `Δ_a(Ω₀)` with `multiscaleOneFormOperator S …` is owed in REG-X). Under the
hypotheses of `exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_le` and
`0 ≤ α < β < 1`, for every path `l` with `|l| ≤ ℓ(x)` the zero extension `u` of `K_S⁻¹ (Dᴴ J)|_S`
satisfies `‖∇_μ u_ν(x + Σ l) - ∇_μ u_ν(x)‖ ≤ C (M + H) (|l| / ℓ(x))^α e^{-t D(r(x), c)}`, also
across the Dirichlet boundary (YM3's `ξ_y^{-α} ‖J‖_{α+ε, ξ_{y'}}` with `β = α + ε`). Proof: the
Schur split read at four points; the main part is the periodic Hölder line
(`exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_near_le`), and each periodic
solution with a layer-`0` source costs two first-difference reads, i.e. at most `ℓ(x)²` against
`(|l|/ℓ(x))^α ≥ ℓ(x)⁻¹`, paid by the layer crossings (`layerScale_sq_mul_exp_le_of_layer_eq_zero`,
`layerDist_layerCorner_le_add_and_layerScale_le`, `add_le_mul_exp_of_layerScale_sq`). -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_holder_near_le
    {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ α : ℝ, 0 ≤ α → α < β →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → torusDist c r.2.1.1 ≤ R * layerScale L k Ω c) →
      ∀ M H : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          ‖euclideanField (fun q ↦ J (μ, q)) (y + l.sum, ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            H * ((l.length : ℝ) / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
        let u := euclideanField (fun z ↦
          Function.extend e (K⁻¹ *ᵥ fun b ↦ (Dᴴ *ᵥ J) (e b)) 0 ⟨z, Or.inl (mem_univ _)⟩)
        ∀ l : List (ι → ZMod n), (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          (l.length : ℝ) ≤ layerScale L k Ω x →
          ‖u (x + l.sum + Pi.single μ 1, ν) - u (x + l.sum, ν) -
              (u (x + Pi.single μ 1, ν) - u (x, ν))‖ ≤
            C * (M + H) * ((l.length : ℝ) / layerScale L k Ω x) ^ α * Real.exp (-(t * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
                (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  have : NeZero L := ⟨by omega⟩
  obtain ⟨tM, ϱM, htM, hϱM, HM⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_mixed_holder_near_le (ι := ι) hL ha
      hR
  obtain ⟨C₀, t₀, ϱ₀, hC₀, ht₀, -, HV⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_near_le (ι := ι) hL ha
      hR
  obtain ⟨H₀, σ, ϱ₁, hH₀, hσ, -, HP⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_cell_le (ι := ι) hL ha
  obtain ⟨r, ϱ₂, hr, -, HO⟩ :=
    exists_blockNorm_inv_omittedCovariance_one_uniform_le (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₃, HS⟩ :=
    exists_multiscaleOneFormOperator_one_dirichlet_schur (ι := ι) (κ := κ) hL ha
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  let w := min (σ / 8) (min (r / 2) (t₀ / 2))
  have hw : 0 < w := by positivity
  have hwσ : w ≤ σ / 8 := min_le_left _ _
  have hwr : w ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hwt : w ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ϱ, hϱbig, c1, c3, c5, c6⟩ :=
    exists_separation_of_decay_rates (show w < σ by linarith only [hwσ, hσ])
      (show w < r by linarith only [hwr, hr])
      (show w < σ / 4 by linarith only [hwσ, hσ]) (by positivity)
      (max (max (max 2 (2 * R * L)) (max ϱM (max ϱ₀ (max ϱ₁ (max ϱ₂ ϱ₃))))) (2 * (L : ℝ)))
      (2 * Fintype.card ι * Real.log L) (Real.log L)
  obtain ⟨hϱ, c7⟩ := max_le_iff.mp hϱbig
  have hϱ2 : 2 ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱRc : 2 * R * L ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱM : ϱM ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ₀' : ϱ₀ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hϱ))
  have hϱ₁' : ϱ₁ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)))
  have hϱ₂' : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))
  have hϱ₃' : ϱ₃ ≤ ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))
  refine ⟨min w tM, ϱ, lt_min hw htM, by linarith only [hϱ2], fun β hβ0 hβ1 α hα0 hαβ ↦ ?_⟩
  obtain ⟨Cm, hCm, HMβ⟩ := HM β hβ0 hβ1 α hα0 hαβ
  let CS : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hCS : 0 ≤ CS := by
    have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
      sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
    dsimp only [CS]
    positivity
  let BO := 2 * Fintype.card ι * Real.exp (w * (3 * Fintype.card ι + 1 + R * L))
  have hBO : 0 ≤ BO := by positivity
  let κ₁ := layerSumConst (Fintype.card ι) L (σ - w)
  let κ₃ := layerSumConst (Fintype.card ι) L (σ / 4 - w)
  let L₃ : ℝ := (L : ℝ) ^ 3 * Real.exp (σ / 4 * (2 * Fintype.card ι + L)) + (L : ℝ) ^ 2
  have hL₃ : 0 ≤ L₃ := by positivity
  let BH := 2 * CS * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
  let A := C₀ * Real.exp (2 * Fintype.card ι * t₀) + H₀ * BO * κ₁
  have hκ₁ : 0 ≤ κ₁ := layerSumConst_nonneg _ _ _
  have hκ₃ : 0 ≤ κ₃ := layerSumConst_nonneg _ _ _
  have hBH : 0 ≤ BH := mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  have hA : 0 ≤ A := by positivity
  let C := Cm * Real.exp (2 * Fintype.card ι * tM) + H₀ * L₃ * BO * κ₃ +
    H₀ * L₃ * (BH * A) * κ₃ + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  intro K_S e D c hc J hJ M H hJM hJH x ν μ u
  have hsep' (r' : ℝ) (hr' : r' ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r' * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hr' (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  let Kp := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  have he : Function.Injective e := fun b b' h ↦
    Subtype.ext (congrArg (fun z : BondOn univ κ ↦ z.1) h)
  let O := {z : BondOn (univ : Finset (ι → ZMod n)) κ // z ∉ Set.range e}
  let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
  let jj : O → (((ι → ZMod n) × ι) × κ) := fun z ↦ z.1.1
  let F : Matrix O O ℂ := Kp⁻¹.submatrix Subtype.val Subtype.val
  let Dl := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  have hDl0 : ∀ y z, 0 ≤ Dl y z := fun y z ↦ layerDist_nonneg (Nat.cast_nonneg L) y z
  have hSch := (HS n k Ω o hgeom ho ho' (hsep' ϱ₃ hϱ₃') S hS houter).2.2.2
  have hpoint := (HO n k Ω o hgeom ho ho' (hsep' ϱ₂ hϱ₂') S hS houter).1
  have hlayerO : ∀ y : ι → ZMod n, y ∉ S → layer k Ω y = 0 := fun y hy ↦ by
    by_contra h
    exact hy (hS (mem_of_le_layer hgeom.nested (by omega) (by omega)))
  have hcorner (z : O) : layerCorner L k Ω (p z).1 = (p z).1 := by
    have hx : (p z).1 ∉ S := fun hz ↦ z.2 ⟨⟨z.1.1, Or.inl hz⟩, Subtype.ext rfl⟩
    have hz := hlayerO _ hx
    change blockCorner L (layer k Ω (p z).1) (p z).1 = (p z).1
    rw [hz]
    funext μ
    simp only [blockCorner, pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val]
  have hH : (blockSchurNorm (expWeight w fun b b' : (ι → ZMod n) × ι ↦ Dl b.1 b'.1)
      p p F⁻¹ : ℝ) ≤ BH :=
    blockSchurNorm_expWeight_bond_layerDist_le (m := O) (m' := O) (A := F⁻¹) (p := p)
      (q := p) hgeom hϱ1 hsep (by linarith only [hwr, hr]) le_rfl c3
      (mul_nonneg (by norm_num) hCS) hcorner hcorner (fun b b' _ _ ↦ hpoint b b')
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hJM μ (x, ν))
  let ρc := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let q : BondOn univ κ → ℂ := Dᴴ *ᵥ J
  have hq := norm_and_support_euclideanField_conjTranspose_mulVec_near hgeom hsep hR hϱRc hc J hJ hJM
  -- the omitted part of the source
  let f : BondOn S κ → ℂ := fun b ↦ q (e b)
  let fT := Function.extend e f 0
  let gO : BondOn univ κ → ℂ := fun i ↦ if i ∈ Set.range e then 0 else q i
  have hfT : fT = q - gO := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hi
      simp only [fT, gO, Pi.sub_apply, he.extend_apply, ite_eq_left (Set.mem_range_self b),
        sub_zero, f]
    · simp only [fT, gO, Pi.sub_apply, Function.extend_apply' _ _ _ hi, ite_eq_right hi,
        Pi.zero_apply, sub_self]
  have hrange : ∀ (b : (ι → ZMod n) × ι) (i : κ),
      (⟨(b, i), Or.inl (mem_univ _)⟩ : BondOn univ κ) ∈ Set.range e ↔
        (b.1 ∈ S ∨ b.1 + Pi.single b.2 1 ∈ S) := by
    intro b i
    constructor
    · rintro ⟨b', hb'⟩
      have h := b'.2
      have hv : b'.1 = (b, i) := congrArg Subtype.val hb'
      rw [hv] at h
      exact h
    · intro h
      exact ⟨⟨(b, i), h⟩, rfl⟩
  let wO : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ :=
    euclideanField (fun z ↦ gO ⟨z, Or.inl (mem_univ _)⟩)
  have hwO : ∀ b, wO b = if (b.1 ∈ S ∨ b.1 + Pi.single b.2 1 ∈ S) then 0 else
      euclideanField (fun z ↦ q ⟨z, Or.inl (mem_univ _)⟩) b := by
    intro b
    split_ifs with hb
    · ext i
      change gO ⟨(b, i), Or.inl (mem_univ _)⟩ = 0
      exact ite_eq_left ((hrange b i).2 hb)
    · ext i
      change gO ⟨(b, i), Or.inl (mem_univ _)⟩ = q ⟨(b, i), Or.inl (mem_univ _)⟩
      exact ite_eq_right fun h ↦ hb ((hrange b i).1 h)
  have hwO_supp : ∀ b, wO b ≠ 0 → layer k Ω b.1 = 0 := by
    intro b hb
    rw [hwO] at hb
    split_ifs at hb with h
    · exact absurd rfl hb
    · exact hlayerO _ fun hs ↦ h (Or.inl hs)
  have hwO_bd : ∀ b, ‖wO b‖ ≤ BO * Real.exp (-(w * Dl b.1 c)) * M := by
    intro b
    have hpos : 0 ≤ BO * Real.exp (-(w * Dl b.1 c)) * M :=
      mul_nonneg (mul_nonneg hBO (Real.exp_pos _).le) hM0
    rw [hwO]
    split_ifs with h
    · rw [norm_zero]
      exact hpos
    · by_cases h0 : euclideanField (fun z ↦ q ⟨z, Or.inl (mem_univ _)⟩) b = 0
      · rw [h0, norm_zero]
        exact hpos
      · have hρb := (hq b).2 h0
        have hDl : Dl b.1 c ≤ 3 * Fintype.card ι + 1 + R * L := by
          have h1 := layerDist_layerCorner_le_infLayerDist_add hgeom hc b.1
          have h2 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block b.1
          have h3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L)
            b.1 (layerCorner L k Ω b.1) c
          rw [layerDist_comm (Nat.cast_nonneg L) b.1 (layerCorner L k Ω b.1)] at h3
          change _ ≤ ρc b.1 + _ at h1
          change Dl b.1 c ≤ _ at h3
          linarith only [h1, h2, h3, hρb]
        have hone : 1 ≤ Real.exp (w * (3 * Fintype.card ι + 1 + R * L)) *
            Real.exp (-(w * Dl b.1 c)) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith only [hDl, hw]
        calc _ ≤ 2 * Fintype.card ι * M := (hq b).1
          _ = 2 * Fintype.card ι * M * 1 := by ring
          _ ≤ 2 * Fintype.card ι * M * (Real.exp (w * (3 * Fintype.card ι + 1 + R * L)) *
              Real.exp (-(w * Dl b.1 c))) :=
            mul_le_mul_of_nonneg_left hone (mul_nonneg (mul_nonneg zero_le_two hd0) hM0)
          _ = _ := by dsimp only [BO]; ring
  -- the periodic operator on vector fields of the bonds
  let P : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+
      (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) :=
    { toFun v := euclideanField (fun z ↦
        (Kp⁻¹ *ᵥ fun b ↦ v b.1.1 b.1.2) ⟨z, Or.inl (mem_univ _)⟩)
      map_zero' := by ext b i; exact congrFun (mulVec_zero Kp⁻¹) ⟨(b, i), Or.inl (mem_univ _)⟩
      map_add' v v' := by
        ext b i
        exact congrFun (mulVec_add Kp⁻¹ (fun b ↦ v b.1.1 b.1.2)
          (fun b ↦ v' b.1.1 b.1.2)) ⟨(b, i), Or.inl (mem_univ _)⟩ }
  have hPcell : ∀ z, layerCorner L k Ω z = z →
      ∀ (g' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (m : ℝ),
      (∀ b, g' b ≠ 0 → layerCorner L k Ω b.1 = z) → (∀ b, ‖g' b‖ ≤ m) → ∀ y ν',
        ‖P g' (y, ν')‖ ≤ H₀ * layerScale L k Ω y ^ 2 *
          Real.exp (-(σ * Dl (layerCorner L k Ω y) z)) * m ∧
        ∀ μ', ‖P g' (y + Pi.single μ' 1, ν') - P g' (y, ν')‖ ≤ H₀ * layerScale L k Ω y *
          Real.exp (-(σ * Dl (layerCorner L k Ω y) z)) * m :=
    fun z hz g' m hg' hm y ν' ↦ HP n k Ω o hgeom ho ho' (hsep' ϱ₁ hϱ₁') κ z hz
      (fun b ↦ g' b.1.1 b.1.2)
      (fun b hb ↦ hg' b.1.1 (fun h ↦ hb (congrArg (fun v : EuclideanSpace ℂ κ ↦ v b.1.2) h)))
      m hm y ν'
  have hcD : ∀ y, Real.exp (-(t₀ * ρc y)) ≤ Real.exp (2 * Fintype.card ι * t₀) *
      Real.exp (-(w * Dl (layerCorner L k Ω y) c)) := by
    intro y
    have h1 := layerDist_layerCorner_le_infLayerDist_add hgeom hc y
    change Dl _ c ≤ ρc y + _ at h1
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [h1, hwt, hDl0 (layerCorner L k Ω y) c, ht₀]
  let g := fun z ↦ (Kp⁻¹ *ᵥ fT) ⟨z, Or.inl (mem_univ _)⟩
  have hgfun : g = (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) -
      (fun z ↦ (Kp⁻¹ *ᵥ fun b ↦ wO b.1.1 b.1.2) ⟨z, Or.inl (mem_univ _)⟩) := by
    funext z
    simp only [g, Pi.sub_apply]
    rw [hfT, mulVec_sub]
    rfl
  have hgsplit : euclideanField g =
      euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) - P wO := by
    funext b
    rw [hgfun, euclideanField_sub]
    rfl
  have hg : ∀ b, ‖euclideanField g b‖ ≤ A * layerScale L k Ω b.1 ^ 2 *
      Real.exp (-(w * Dl (layerCorner L k Ω b.1) c)) * M := by
    intro b
    have hℓ1 := one_le_layerScale (k := k) (Ω := Ω) hgeom.one_le b.1
    have h1 : ‖euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤
        C₀ * Real.exp (2 * Fintype.card ι * t₀) * layerScale L k Ω b.1 ^ 2 *
          Real.exp (-(w * Dl (layerCorner L k Ω b.1) c)) * M := by
      have h := HV n k Ω o hgeom ho ho' (hsep' ϱ₀ hϱ₀') κ c hc J hJ M hJM b.1 b.2
      refine h.trans ?_
      calc _ ≤ C₀ * M * layerScale L k Ω b.1 ^ 2 * (Real.exp (2 * Fintype.card ι * t₀) *
            Real.exp (-(w * Dl (layerCorner L k Ω b.1) c))) := by
            gcongr
            · nlinarith only [hℓ1]
            · exact hcD b.1
        _ = _ := by ring
    have h2 : ‖P wO b‖ ≤ H₀ * layerScale L k Ω b.1 ^ 2 * BO * κ₁ *
        Real.exp (-(w * Dl (layerCorner L k Ω b.1) c)) * M :=
      norm_apply_layerZero_source_le hgeom hϱ1 hsep
        ((Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) b).comp P) (layerCorner L k Ω b.1)
        c hH₀.le (sq_nonneg _) hBO hM0 hw.le (by linarith only [hwσ, hσ]) c1
        (fun z hz g' m hg' hm ↦ (hPcell z hz g' m hg' hm b.1 b.2).1) wO hwO_supp hwO_bd
    rw [hgsplit, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by dsimp only [A]; ring
  obtain ⟨-, hv⟩ := norm_euclideanField_extend_omitted_mulVec_le hgeom hS c hw.le hA hM0
    g hg F⁻¹ hH
  let v := euclideanField (Function.extend jj (F⁻¹ *ᵥ (g ∘ jj)) 0)
  have hvsupp : ∀ b, v b ≠ 0 → layer k Ω b.1 = 0 :=
    (norm_euclideanField_extend_omitted_mulVec_le hgeom hS c hw.le hA hM0 g hg F⁻¹ hH).1
  -- the Schur identity
  have hact := congrArg (fun A ↦ A *ᵥ f) hSch
  rw [extend_mulVec e he, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    submatrix_id_mulVec_eq_mulVec_extend he,
    submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective,
    submatrix_mulVec_eq_mulVec_extend he] at hact
  let hO := F⁻¹ *ᵥ (g ∘ jj)
  have hjj : Function.Injective jj := fun z z' h ↦ Subtype.ext (Subtype.ext h)
  have hev (z : (((ι → ZMod n) × ι) × κ)) : Function.extend jj hO 0 z =
      Function.extend (Subtype.val : O → BondOn univ κ) hO 0
        ⟨z, Or.inl (mem_univ _)⟩ := by
    by_cases hz : (⟨z, Or.inl (mem_univ _)⟩ : BondOn univ κ) ∈
        Set.range (Subtype.val : O → BondOn univ κ)
    · obtain ⟨u', hu'⟩ := hz
      have hz' : jj u' = z := congrArg Subtype.val hu'
      rw [← hz', hjj.extend_apply]
      exact (Subtype.val_injective.extend_apply hO 0 u').symm
    · have hz' : z ∉ Set.range jj := by
        rintro ⟨u', hu'⟩
        exact hz ⟨u', Subtype.ext hu'⟩
      rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hz']
      rfl
  have hvraw : (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v b.1.1 b.1.2) =
      Function.extend (Subtype.val : O → BondOn univ κ) hO 0 := by
    ext b
    exact hev b.1
  have hu : u = euclideanField g - P v := by
    ext b i
    change Function.extend e (K_S⁻¹ *ᵥ f) 0 ⟨(b, i), Or.inl (mem_univ _)⟩ =
      (Kp⁻¹ *ᵥ fT) ⟨(b, i), Or.inl (mem_univ _)⟩ -
        (Kp⁻¹ *ᵥ (fun b ↦ v b.1.1 b.1.2)) ⟨(b, i), Or.inl (mem_univ _)⟩
    rw [hvraw]
    exact congrFun hact ⟨(b, i), Or.inl (mem_univ _)⟩
  -- Hölder reads of periodic solutions with layer-0 sources: the squared scale is absorbed
  intro l hl hlm
  let res : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+
      (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) :=
    { toFun s' b := if layer k Ω b.1 = 0 then s' b else 0
      map_zero' := by
        funext b
        split_ifs <;> rfl
      map_add' s₁ s₂ := by
        funext b
        simp only [Pi.add_apply]
        split_ifs
        · rfl
        · exact (add_zero 0).symm }
  have hres : ∀ (s' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ),
      (∀ b, s' b ≠ 0 → layer k Ω b.1 = 0) → res s' = s' := by
    intro s' hs'
    funext b
    change (if layer k Ω b.1 = 0 then s' b else 0) = s' b
    split_ifs with hb
    · rfl
    · by_contra hne
      exact hb (hs' b (Ne.symm hne))
  have hH0 : 0 ≤ H := by
    have hl1 : ∀ v ∈ [(Pi.single μ (1 : ZMod n) : ι → ZMod n)],
        ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1 :=
      fun v hv ↦ ⟨μ, Or.inl (List.mem_singleton.1 hv)⟩
    have h := (norm_nonneg _).trans (hJH ν μ c _ hl1)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by
      simp [layerScale_pos (k := k) (Ω := Ω) (show 0 < L by omega) c]) β)
  have hℓx : 0 < layerScale L k Ω x := layerScale_pos (by omega) x
  have hℓx1 : 1 ≤ layerScale L k Ω x := one_le_layerScale hgeom.one_le x
  have hω0 : 0 ≤ ((l.length : ℝ) / layerScale L k Ω x) ^ α :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hℓx.le) _
  by_cases hl0 : l = []
  · subst hl0
    simp only [List.sum_nil, add_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0.le (add_nonneg hM0 hH0)) hω0)
      (Real.exp_pos _).le
  have hlen : (1 : ℝ) ≤ l.length := by
    have h : l.length ≠ 0 := fun h ↦ hl0 (List.eq_nil_of_length_eq_zero h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  set ω := ((l.length : ℝ) / layerScale L k Ω x) ^ α with hω
  have hinvω : (layerScale L k Ω x)⁻¹ ≤ ω := by
    have h1 : (layerScale L k Ω x)⁻¹ ≤ (l.length : ℝ) / layerScale L k Ω x := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hlen hℓx.le
    have h0 : 0 < (layerScale L k Ω x)⁻¹ := inv_pos.2 hℓx
    have hle1 : (layerScale L k Ω x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓx1
    have h2 : (layerScale L k Ω x)⁻¹ ≤ ((layerScale L k Ω x)⁻¹) ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge h0 hle1 (by linarith : α ≤ 1)
    exact h2.trans (Real.rpow_le_rpow h0.le h1 hα0)
  have hdlx : torusDist x (x + l.sum) ≤ layerScale L k Ω x :=
    (torusDist_add_sum_le x hl).trans hlm
  let R' : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ :=
    (Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x + l.sum + Pi.single μ 1, ν) -
      Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x + l.sum, ν)) -
    (Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x + Pi.single μ 1, ν) -
      Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x, ν))
  have hT' : ∀ z, layerCorner L k Ω z = z →
      ∀ (g' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (m : ℝ),
      (∀ b, g' b ≠ 0 → layerCorner L k Ω b.1 = z) → (∀ b, ‖g' b‖ ≤ m) →
      ‖(R'.comp (P.comp res)) g'‖ ≤ H₀ * L₃ * ω *
        Real.exp (-(σ / 4 * Dl (layerCorner L k Ω x) z)) * m := by
    intro z hz g' m hg' hm
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (x, ν))
    by_cases hz0 : layer k Ω z = 0
    · have hsupp : ∀ b, g' b ≠ 0 → layer k Ω b.1 = 0 := fun b hb ↦ by
        rw [← layer_layerCorner (by omega) hgeom.nested hgeom.block b.1, hg' b hb, hz0]
      have heq : (R'.comp (P.comp res)) g' = (P g' (x + l.sum + Pi.single μ 1, ν) -
          P g' (x + l.sum, ν)) - (P g' (x + Pi.single μ 1, ν) - P g' (x, ν)) := by
        simp only [AddMonoidHom.comp_apply, hres g' hsupp]
        rfl
      rw [heq]
      obtain ⟨hDz, hℓ⟩ := layerDist_layerCorner_le_add_and_layerScale_le hgeom hsep c7 hdlx z
      exact (norm_sub_le _ _).trans (add_le_mul_exp_of_layerScale_sq hℓx
        (layerScale_pos (by omega) _) hℓ (Nat.cast_nonneg L) hH₀.le hm0 hσ.le
        (layerScale_sq_mul_exp_le_of_layer_eq_zero hgeom (by linarith only [hϱ1]) hsep hσ.le c6
          (x + l.sum) z hz0)
        (layerScale_sq_mul_exp_le_of_layer_eq_zero hgeom (by linarith only [hϱ1]) hsep hσ.le c6
          x z hz0)
        hDz hinvω ((hPcell z hz g' m hg' hm (x + l.sum) ν).2 μ) ((hPcell z hz g' m hg' hm x ν).2 μ))
    · have hzero : res g' = 0 := by
        funext b
        change (if layer k Ω b.1 = 0 then g' b else 0) = 0
        split_ifs with hb
        · by_contra hne
          apply hz0
          rw [← hg' b hne, layer_layerCorner (by omega) hgeom.nested hgeom.block b.1, hb]
        · rfl
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hzero, map_zero, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hH₀.le hL₃) hω0)
        (Real.exp_pos _).le) hm0
  set Dx := Dl (layerCorner L k Ω x) c
  have hDx0 : 0 ≤ Dx := hDl0 _ _
  have hcorr : ∀ (s' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (B : ℝ), 0 ≤ B →
      (∀ b, s' b ≠ 0 → layer k Ω b.1 = 0) →
      (∀ b, ‖s' b‖ ≤ B * Real.exp (-(w * Dl b.1 c)) * M) →
      ‖R' (P s')‖ ≤ H₀ * L₃ * ω * B * κ₃ * Real.exp (-(w * Dx)) * M := by
    intro s' B hB hs' hbd
    have h := norm_apply_layerZero_source_le hgeom hϱ1 hsep (R'.comp (P.comp res))
      (layerCorner L k Ω x) c (H₀ := H₀ * L₃) (ω := ω) (σ := σ / 4)
      (mul_nonneg hH₀.le hL₃) hω0 hB hM0 hw.le (by linarith only [hwσ, hσ]) c5 hT'
      s' hs' hbd
    have heq : (R'.comp (P.comp res)) s' = R' (P s') := by
      simp only [AddMonoidHom.comp_apply, hres s' hs']
    rwa [heq] at h
  have h1 := hcorr wO BO hBO hwO_supp hwO_bd
  have h2 := hcorr v (BH * A) (mul_nonneg hBH hA) hvsupp hv
  have h0 : ‖R' (euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩))‖ ≤
      Cm * (M + H) * ω * Real.exp (-(tM * ρc x)) :=
    (HMβ n k Ω o hgeom ho ho' (hsep' ϱM hϱM) κ c hc J hJ M H hJM hJH x ν μ).2 l hl hlm
  have hρx : Real.exp (-(tM * ρc x)) ≤ Real.exp (2 * Fintype.card ι * tM) *
      Real.exp (-(min w tM * Dx)) := by
    have hl := layerDist_layerCorner_le_infLayerDist_add hgeom hc x
    change Dx ≤ ρc x + _ at hl
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [hl, min_le_right w tM, hDx0, htM]
  have hwx : Real.exp (-(w * Dx)) ≤ Real.exp (-(min w tM * Dx)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hDx0))
  have hE : 0 ≤ Real.exp (-(min w tM * Dx)) := (Real.exp_pos _).le
  change ‖R' u‖ ≤ _
  rw [hu, hgsplit, map_sub, map_sub]
  have hX : 0 ≤ H₀ * L₃ * ω * BO * κ₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hH₀.le hL₃) hω0) hBO) hκ₃
  have hY : 0 ≤ H₀ * L₃ * ω * (BH * A) * κ₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hH₀.le hL₃) hω0) (mul_nonneg hBH hA)) hκ₃
  calc _ ≤ ‖R' (euclideanField (fun z ↦ (Kp⁻¹ *ᵥ q) ⟨z, Or.inl (mem_univ _)⟩))‖ +
        ‖R' (P wO)‖ + ‖R' (P v)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Cm * (M + H) * ω * (Real.exp (2 * Fintype.card ι * tM) * Real.exp (-(min w tM * Dx))) +
        H₀ * L₃ * ω * BO * κ₃ * Real.exp (-(min w tM * Dx)) * M +
        H₀ * L₃ * ω * (BH * A) * κ₃ * Real.exp (-(min w tM * Dx)) * M :=
      add_le_add (add_le_add
        (h0.trans (mul_le_mul_of_nonneg_left hρx
          (mul_nonneg (mul_nonneg hCm.le (add_nonneg hM0 hH0)) hω0)))
        (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwx hX) hM0)))
        (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwx hY) hM0))
    _ ≤ C * (M + H) * ω * Real.exp (-(min w tM * Dx)) := by
      have hMH : M ≤ M + H := le_add_of_nonneg_right hH0
      have hX' : 0 ≤ H₀ * L₃ * BO * κ₃ :=
        mul_nonneg (mul_nonneg (mul_nonneg hH₀.le hL₃) hBO) hκ₃
      have hY' : 0 ≤ H₀ * L₃ * (BH * A) * κ₃ :=
        mul_nonneg (mul_nonneg (mul_nonneg hH₀.le hL₃) (mul_nonneg hBH hA)) hκ₃
      have hωE : 0 ≤ ω * Real.exp (-(min w tM * Dx)) := mul_nonneg hω0 hE
      have hME : M * (ω * Real.exp (-(min w tM * Dx))) ≤
          (M + H) * (ω * Real.exp (-(min w tM * Dx))) := mul_le_mul_of_nonneg_right hMH hωE
      have t2 := mul_le_mul_of_nonneg_left hME hX'
      have t3 := mul_le_mul_of_nonneg_left hME hY'
      have t4 : 0 ≤ (M + H) * (ω * Real.exp (-(min w tM * Dx))) :=
        mul_nonneg (add_nonneg hM0 hH0) hωE
      dsimp only [C]
      linarith only [t2, t3, t4]

open scoped Classical Matrix.Norms.L2Operator in
/-- **The Hölder line of the mixed endpoint of the flat Dirichlet one-form Green operator**
(rs17 (29.17) with O-7 at `U = 1`; YM3 eq:global-dirichlet-mixed-holder, YM3/YM3_main.tex
L13858–13866, at `U = 1`; reduction: the identification of YM3's `Δ_a(Ω₀)` with
`multiscaleOneFormOperator S …` is owed in REG-X): sources on one cell, the case `R = d` of
`exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_holder_near_le`. For every path `l`
with `|l| ≤ ℓ(x)` the zero extension `u` of `K_S⁻¹ (Dᴴ J)|_S` satisfies
`‖∇_μ u_ν(x + Σ l) - ∇_μ u_ν(x)‖ ≤ C (M + H) (|l| / ℓ(x))^α e^{-t D(r(x), c)}`, also across the
Dirichlet boundary. -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_holder_le
    {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ α : ℝ, 0 ≤ α → α < β →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M H : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
          (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          ‖euclideanField (fun q ↦ J (μ, q)) (y + l.sum, ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            H * ((l.length : ℝ) / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
        let u := euclideanField (fun z ↦
          Function.extend e (K⁻¹ *ᵥ fun b ↦ (Dᴴ *ᵥ J) (e b)) 0 ⟨z, Or.inl (mem_univ _)⟩)
        ∀ l : List (ι → ZMod n), (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          (l.length : ℝ) ≤ layerScale L k Ω x →
          ‖u (x + l.sum + Pi.single μ 1, ν) - u (x + l.sum, ν) -
              (u (x + Pi.single μ 1, ν) - u (x, ν))‖ ≤
            C * (M + H) * ((l.length : ℝ) / layerScale L k Ω x) ^ α * Real.exp (-(t * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
                (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  obtain ⟨t, ϱ, ht, hϱ, H⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_holder_near_le (ι := ι) (κ := κ)
      hL ha (R := Fintype.card ι) (Nat.cast_nonneg _)
  refine ⟨t, ϱ, ht, hϱ, fun β hβ0 hβ1 α hα0 hαβ ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := H β hβ0 hβ1 α hα0 hαβ
  refine ⟨C, hC, fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  intro K_S e D c hc J hJ M H' hJM hJH x ν μ u
  exact HC n k Ω o hgeom ho ho' hsep S hS houter c hc J
    (fun r hr ↦ torusDist_le_of_layerCorner_eq hgeom (hc.trans (hJ r hr).symm)) M H' hJM hJH
    x ν μ

open scoped Classical Matrix.Norms.L2Operator in
/-- **YM3 eq:global-dirichlet-mixed and eq:global-dirichlet-mixed-holder at `U = 1` with the
printed input norm, sources on a neighbourhood of a cell** (YM3/YM3_main.tex L13850–13866,
Proposition I-17-5; reduction: YM3's `Δ_a(Ω₀)` (I-16-64) is not identified with
`multiscaleOneFormOperator S …`, REG-X / I-64-13). For the flat Dirichlet one-form operator on
`S ⊇ Ω 1` (`Sᶜ` at graph distance `> 1` from `Ω 1`), a source `J` within `ℓ¹` distance `R ℓ_c` of
the corner `c` of a cell (YM3's `Δ̃(y′)` when `R ≥ 3 d / 2`) with `|J| ≤ M` and `‖J‖_{β, ℓ_c} ≤ F`
in YM3's seminorm (`‖J(y′) − J(y)‖ ≤ F (d(y, y′) / ℓ_c)^β` for `d(y, y′) ≤ ℓ_c`, L13806–13811), the
zero extension `u` of `K_S⁻¹ (Dᴴ J)|_S` satisfies `‖∇_μ u_ν(x)‖ ≤ C (M + F) e^{-t D(r(x), c)}` and,
for `0 ≤ α < β` and `|l| ≤ ℓ(x)`, `‖∇_μ u_ν(x + Σ l) − ∇_μ u_ν(x)‖ ≤ C (M + F) (|l|/ℓ(x))^α
e^{-t D(r(x), c)}` (YM3: `β = α + ε`; the first line with any `β = ε`, `α = 0`). The rate `t` and
the separation `ϱ` precede `β, α`; `C` depends on `d, L, a, R, α, β` only. Proof:
`norm_apply_add_sum_sub_le_of_holderNorm` (`H = F + 2 M`) in
`exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_le` and
`exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_holder_near_le`. -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_of_holderNorm
    {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ α : ℝ, 0 ≤ α → α < β →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → torusDist c r.2.1.1 ≤ R * layerScale L k Ω c) →
      ∀ M F : ℝ, 0 ≤ F → (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y y' : ι → ZMod n), torusDist y y' ≤ layerScale L k Ω c →
          ‖euclideanField (fun q ↦ J (μ, q)) (y', ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            F * (torusDist y y' / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
        let u := euclideanField (fun z ↦
          Function.extend e (K⁻¹ *ᵥ fun b ↦ (Dᴴ *ᵥ J) (e b)) 0 ⟨z, Or.inl (mem_univ _)⟩)
        ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤ C * (M + F) * Real.exp (-(t * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
        ∀ l : List (ι → ZMod n), (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          (l.length : ℝ) ≤ layerScale L k Ω x →
          ‖u (x + l.sum + Pi.single μ 1, ν) - u (x + l.sum, ν) -
              (u (x + Pi.single μ 1, ν) - u (x, ν))‖ ≤
            C * (M + F) * ((l.length : ℝ) / layerScale L k Ω x) ^ α * Real.exp (-(t * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
                (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  obtain ⟨t₁, ϱ₁, ht₁, hϱ₁, H₁⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_le (ι := ι) (κ := κ) hL ha
      hR
  obtain ⟨t₂, ϱ₂, ht₂, hϱ₂, H₂⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_holder_near_le (ι := ι)
      (κ := κ) hL ha hR
  refine ⟨min t₁ t₂, max ϱ₁ ϱ₂, lt_min ht₁ ht₂, hϱ₁.trans_le (le_max_left _ _),
    fun β hβ0 hβ1 α hα0 hαβ ↦ ?_⟩
  obtain ⟨C₁, hC₁, HC₁⟩ := H₁ β hβ0 hβ1
  obtain ⟨C₂, hC₂, HC₂⟩ := H₂ β hβ0 hβ1 α hα0 hαβ
  refine ⟨3 * (C₁ + C₂), by positivity, fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  intro K e D c hc J hJ M F hF hJM hJF x ν μ u
  have hsep' (r : ℝ) (hr : r ≤ max ϱ₁ ϱ₂) : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hJM μ (x, ν))
  have hℓc : 0 < layerScale L k Ω c := layerScale_pos (by omega) c
  have hJH : ∀ μ' ρ (y : ι → ZMod n) (l : List (ι → ZMod n)),
      (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
      ‖euclideanField (fun q ↦ J (μ', q)) (y + l.sum, ρ) -
        euclideanField (fun q ↦ J (μ', q)) (y, ρ)‖ ≤
        (F + 2 * M) * ((l.length : ℝ) / layerScale L k Ω c) ^ β :=
    fun μ' ρ y l hl ↦ norm_apply_add_sum_sub_le_of_holderNorm
      (f := fun z ↦ euclideanField (fun q ↦ J (μ', q)) (z, ρ)) (fun z ↦ hJM μ' (z, ρ)) hℓc
      hβ0.le hF (fun y y' h ↦ hJF μ' ρ y y' h) y hl
  set Dx := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c
  have hDx0 : 0 ≤ Dx := layerDist_nonneg (Nat.cast_nonneg L) _ _
  have hE₁ : Real.exp (-(t₁ * Dx)) ≤ Real.exp (-(min t₁ t₂ * Dx)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hDx0))
  have hE₂ : Real.exp (-(t₂ * Dx)) ≤ Real.exp (-(min t₁ t₂ * Dx)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hDx0))
  have hMF : M + (F + 2 * M) ≤ 3 * (M + F) := by linarith only [hM0, hF]
  have hMF0 : 0 ≤ M + (F + 2 * M) := by linarith only [hM0, hF]
  refine ⟨?_, fun l hl hlm ↦ ?_⟩
  · refine (HC₁ n k Ω o hgeom ho ho' (hsep' ϱ₁ (le_max_left _ _)) S hS houter c hc J hJ M
      (F + 2 * M) hJM hJH x ν μ).trans ?_
    calc C₁ * (M + (F + 2 * M)) * Real.exp (-(t₁ * Dx))
        ≤ (C₁ + C₂) * (3 * (M + F)) * Real.exp (-(min t₁ t₂ * Dx)) := by
          gcongr
          linarith only [hC₂]
      _ = _ := by ring
  · refine ((HC₂ n k Ω o hgeom ho ho' (hsep' ϱ₂ (le_max_right _ _)) S hS houter c hc J hJ M
      (F + 2 * M) hJM hJH x ν μ) l hl hlm).trans ?_
    have hp : 0 ≤ ((l.length : ℝ) / layerScale L k Ω x) ^ α :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (layerScale_pos (by omega) x).le) _
    calc C₂ * (M + (F + 2 * M)) * ((l.length : ℝ) / layerScale L k Ω x) ^ α *
          Real.exp (-(t₂ * Dx))
        ≤ (C₁ + C₂) * (3 * (M + F)) * ((l.length : ℝ) / layerScale L k Ω x) ^ α *
          Real.exp (-(min t₁ t₂ * Dx)) := by
          gcongr
          linarith only [hC₁]
      _ = _ := by ring

/-- **YM3 eq:global-dirichlet-mixed and eq:global-dirichlet-mixed-holder at `U = 1` with the
printed input norm, sources on one cell** (YM3/YM3_main.tex L13850–13866; reduction: YM3's
`Δ_a(Ω₀)` (I-16-64) is not identified with `multiscaleOneFormOperator S …`, REG-X / I-64-13): the
case `R = d` of `exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_of_holderNorm`.
For a source `J` on the cell of corner `c` with `|J| ≤ M` and `‖J‖_{β, ℓ_c} ≤ F`, the zero extension
`u` of `K_S⁻¹ (Dᴴ J)|_S` satisfies `‖∇_μ u_ν(x)‖ ≤ C (M + F) e^{-t D(r(x), c)}` and, for
`0 ≤ α < β` and `|l| ≤ ℓ(x)`, `‖∇_μ u_ν(x + Σ l) − ∇_μ u_ν(x)‖ ≤ C (M + F) (|l|/ℓ(x))^α
e^{-t D(r(x), c)}`. -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_of_holderNorm
    {κ : Type v} [Fintype κ] [DecidableEq κ] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ t ϱ : ℝ, 0 < t ∧ 1 < ϱ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ α : ℝ, 0 ≤ α → α < β →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M F : ℝ, 0 ≤ F → (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
        (∀ μ ρ (y y' : ι → ZMod n), torusDist y y' ≤ layerScale L k Ω c →
          ‖euclideanField (fun q ↦ J (μ, q)) (y', ρ) -
            euclideanField (fun q ↦ J (μ, q)) (y, ρ)‖ ≤
            F * (torusDist y y' / layerScale L k Ω c) ^ β) →
      ∀ (x : ι → ZMod n) (ν μ : ι),
        let u := euclideanField (fun z ↦
          Function.extend e (K⁻¹ *ᵥ fun b ↦ (Dᴴ *ᵥ J) (e b)) 0 ⟨z, Or.inl (mem_univ _)⟩)
        ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤ C * (M + F) * Real.exp (-(t * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
        ∀ l : List (ι → ZMod n), (∀ v ∈ l, ∃ ν, v = Pi.single ν 1 ∨ v = -Pi.single ν 1) →
          (l.length : ℝ) ≤ layerScale L k Ω x →
          ‖u (x + l.sum + Pi.single μ 1, ν) - u (x + l.sum, ν) -
              (u (x + Pi.single μ 1, ν) - u (x, ν))‖ ≤
            C * (M + F) * ((l.length : ℝ) / layerScale L k Ω x) ^ α * Real.exp (-(t * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
                (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  obtain ⟨t, ϱ, ht, hϱ, H⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_mixed_near_of_holderNorm (ι := ι)
      (κ := κ) hL ha (R := Fintype.card ι) (Nat.cast_nonneg _)
  refine ⟨t, ϱ, ht, hϱ, fun β hβ0 hβ1 α hα0 hαβ ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := H β hβ0 hβ1 α hα0 hαβ
  refine ⟨C, hC, fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  intro K e D c hc J hJ M F hF hJM hJF x ν μ u
  exact HC n k Ω o hgeom ho ho' hsep S hS houter c hc J
    (fun r hr ↦ torusDist_le_of_layerCorner_eq hgeom (hc.trans (hJ r hr).symm)) M F hF hJM hJF
    x ν μ

end Multiscale

end LatticeGauge

/-- info: 'LatticeGauge.Multiscale.exists_separation_of_decay_rates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_separation_of_decay_rates

/-- info: 'LatticeGauge.Multiscale.norm_and_support_euclideanField_conjTranspose_mulVec_near' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_and_support_euclideanField_conjTranspose_mulVec_near
