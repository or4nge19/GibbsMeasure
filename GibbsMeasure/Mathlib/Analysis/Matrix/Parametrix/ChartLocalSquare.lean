/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ChartLocalBound
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.DirichletBound
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.WalkDist

/-!
# The change of domain of the square of an inverse: bounds

T. Bałaban, Comm. Math. Phys. 99 (1985), 389, (3.97), p. 412: the difference
`Q'(G'²_□₀ - G'²_□)Q'*` of the squares of the propagators of two domains is small in the weighted
norms of the expansion. Here
the step on the propagators themselves: through one piece of the parametrix at a cutoff `χ`
(`Matrix.mul_mul_sub_mul_mul_eq_of_cutoff`), every term of `Z (G² - Gₑ²) Y` carries either the
defect `D` of `T = G D = G χ² - χ Gₑ χ` or a factor `1 - χ` between the rows of `Z` and the set
`χ ≠ 1`, which are separated.

* `Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_cutoff`: for weights with
  `w_G(u, y) ≤ w_G(u, v) w_D(v, y)` and `w_X(u, y) e^{τ d(u, v)} ≤ w_G(u, v) w_G(v, y)`, row bounds
  `‖G‖, ‖Gₑ‖ ≤ B` in `w_G` and `‖D‖ ≤ ε` in `w_D`, cutoffs `Z = diag r`, `Y = diag s` with
  `|r|, |s| ≤ 1` supported where `χ = 1`, `0 ≤ χ ≤ 1`, and `d(u, v) ≥ D₀` when `r(u) ≠ 0` and
  `χ(v) ≠ 1`: `‖Z (G² - Gₑ²) Y‖_{w_X} ≤ 2 B² (ε + e^{-τ D₀})`;
* `Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_scale`: the same at the scale weights
  `w_G = ℓ(v)⁻² e^{t₁ ρ}`, `w_D = (ℓ(u) / ℓ(v))² e^{t₁ ρ}`, `w_X = (q ℓ(u) ℓ(y))⁻² e^{t ρ}` under
  the comparison of scales `ℓ(v) ≤ q ℓ(u) e^{θ ρ(u, v)}` and `t + 2θ + τ ≤ t₁`;
* `Matrix.sum_mul_norm_mul_mul_conjTranspose_apply_le`: the corner sandwich `A M Aᴴ` of an
  averaging `A` (entries at most `1`, at most `N_c` nonzero entries per column): its weighted row
  sums from the site row sums of `M` and a comparison `W(x, z) ≤ c w(u, v)` of the weights;
* `Matrix.sum_ite_mul_norm_cutoffDiagonal_mul_mul_conjTranspose_apply_le`: the corner sandwich at
  cutoffs: the rows `diag e (A M Aᴴ)` against the columns with `p z`, from the site row sums of
  `diag r M diag s` when `r`, `s` are `1` on the sites read by those rows and columns;
* `Matrix.weightedRowNorm_sum_mul_cutoffDiagonal_mul_mul_le`: the sum `∑ᵢ Xᵢ Hᵢ Cᵢ Hᵢ` over the
  pieces of a parametrix in the weight `s(y) / s(x) · e^{t' ρ}`, from row sums of the pieces `Xᵢ`
  on the supports of the cutoffs and the decay of the local inverses `Cᵢ`; the same bound for the
  majorant `∑ᵢ |Xᵢ Hᵢ Cᵢ Hᵢ|` (`Matrix.weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le`,
  the form read by the walk expansion of (3.96));
* `Matrix.submatrix_chartInverse_eq_of_eq_some_iff`, `Matrix.chartInverse_refl`: a local inverse
  read along a map `f` is the local inverse along the pulled-back chart, and the local inverse
  along the identity chart is the inverse (the transport of row bounds of local inverses between
  index sets);
* `Matrix.weightedRowNorm_chartInverse_ofInjOn_val_eq`: the weighted row norm of a Dirichlet local
  inverse equals that of the inverse of the compression, the weight read on the domain;
* `Matrix.submatrix_lie_cutoffDiagonal_mul_mul`: the defect `⁅h, A⁆ C h` of a cutoff read along an
  equivalence of the index sets.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.95)–(3.97).
-/

@[expose] public section

noncomputable section

open Finset
open scoped NNReal

namespace Matrix

section ChangeOfDomain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The change of domain of the square of an inverse is small** (the estimate of (3.97) of
T. Bałaban, Comm. Math. Phys. 99 (1985), 389, p. 412, on the propagators, by row-composable
factors): let
`χ = diag f` with `0 ≤ f ≤ 1`, `T = G χ² - χ Gₑ χ = G D`, cutoffs `Z = diag r`, `Y = diag s` with
`|r|, |s| ≤ 1` and `f = 1` where `r ≠ 0` or `s ≠ 0`, and `d(u, v) ≥ D₀` whenever `r(u) ≠ 0` and
`f(v) ≠ 1`. For weights with `w_G(u, y) ≤ w_G(u, v) w_D(v, y)` and
`w_X(u, y) e^{τ d(u, v)} ≤ w_G(u, v) w_G(v, y)` (`τ ≥ 0`, `d ≥ 0`), if `G` and `Gₑ` have row norm
at most `B` in `w_G` and `D` at most `ε` in `w_D`, then
`‖Z (G² - Gₑ²) Y‖_{w_X} ≤ 2 B² (ε + e^{-τ D₀})`: the four terms of
`Matrix.mul_mul_sub_mul_mul_eq_of_cutoff` are `Z T Gₑ`, `Z G T` (each `≤ B² ε`) and
`Z G (χ - χ²) Gₑ`, `Z χ Gₑ (1 - χ) Gₑ` (each `≤ B² e^{-τ D₀}`, the separation paid by the
weight, `Matrix.weightedRowNorm_mul_le_of_apply_ne_zero`). -/
theorem weightedRowNorm_mul_mul_sub_mul_mul_le_of_cutoff {wG wD wX : n → n → ℝ≥0}
    {d : n → n → ℝ} {τ Dsep : ℝ} (hτ : 0 ≤ τ) (hd : ∀ u v, 0 ≤ d u v)
    (hGD : ∀ u v y, wG u y ≤ wG u v * wD v y)
    (hGG : ∀ u v y, (wX u y : ℝ) * Real.exp (τ * d u v) ≤ wG u v * wG v y)
    {G Ge D : Matrix n n ℂ} {f r s : n → ℝ} (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1)
    (hr : ∀ u, |r u| ≤ 1) (hs : ∀ u, |s u| ≤ 1)
    (hrf : ∀ u, r u ≠ 0 → f u = 1) (hsf : ∀ u, s u ≠ 0 → f u = 1)
    (hsep : ∀ u v, r u ≠ 0 → f v ≠ 1 → Dsep ≤ d u v)
    (hT : G * (cutoffDiagonal f * cutoffDiagonal f) -
      cutoffDiagonal f * Ge * cutoffDiagonal f = G * D)
    {B ε : ℝ≥0} (hG : weightedRowNorm wG G ≤ B) (hGe : weightedRowNorm wG Ge ≤ B)
    (hD : weightedRowNorm wD D ≤ ε) :
    (weightedRowNorm wX (cutoffDiagonal r * (G * G - Ge * Ge) * cutoffDiagonal s) : ℝ) ≤
      2 * B * B * (ε + Real.exp (-(τ * Dsep))) := by
  -- entries and norms of diagonal sandwiches
  have hent : ∀ (a b : n → ℝ) (M : Matrix n n ℂ) u v,
      (cutoffDiagonal a * M * cutoffDiagonal b) u v = (a u : ℂ) * M u v * (b v : ℂ) :=
    fun a b M u v ↦ by rw [mul_cutoffDiagonal_apply, cutoffDiagonal, diagonal_mul]
  have hone : ∀ (a : n → ℝ) u, |a u| ≤ 1 → ‖(a u : ℂ)‖₊ ≤ 1 := fun a u h ↦ by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one]
    exact h
  have hsand : ∀ (a b : n → ℝ) (M : Matrix n n ℂ) (w : n → n → ℝ≥0), (∀ u, |a u| ≤ 1) →
      (∀ u, |b u| ≤ 1) →
      weightedRowNorm w (cutoffDiagonal a * M * cutoffDiagonal b) ≤ weightedRowNorm w M :=
    fun a b M w ha hb ↦ weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun u v ↦ by
      rw [hent, nnnorm_mul, nnnorm_mul]
      calc ‖(a u : ℂ)‖₊ * ‖M u v‖₊ * ‖(b v : ℂ)‖₊ ≤ 1 * ‖M u v‖₊ * 1 := by
            gcongr
            · exact hone a u (ha u)
            · exact hone b v (hb v)
        _ = ‖M u v‖₊ := by ring
  have h1 : ∀ _ : n, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hcd1 : cutoffDiagonal (fun _ : n ↦ (1 : ℝ)) = 1 := by
    rw [cutoffDiagonal]
    simp only [Complex.ofReal_one]
    exact diagonal_one
  have hleft : ∀ (a : n → ℝ) (M : Matrix n n ℂ) (w : n → n → ℝ≥0), (∀ u, |a u| ≤ 1) →
      weightedRowNorm w (cutoffDiagonal a * M) ≤ weightedRowNorm w M := fun a M w ha ↦ by
    have := hsand a (fun _ ↦ 1) M w ha h1
    rwa [hcd1, Matrix.mul_one] at this
  -- the scaled weight
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-(τ * Dsep)) :=
    ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  have hscale : ∀ M : Matrix n n ℂ,
      weightedRowNorm (fun u v ↦ c * wG u v) M ≤ c * weightedRowNorm wG M := fun M ↦
    weightedRowNorm_le_iff.2 fun u ↦ by
      calc ∑ v, c * wG u v * ‖M u v‖₊ = c * ∑ v, wG u v * ‖M u v‖₊ := by
            rw [mul_sum]
            exact sum_congr rfl fun v _ ↦ by ring
        _ ≤ c * weightedRowNorm wG M := mul_le_mul' le_rfl (sum_le_weightedRowNorm u)
  have hGG' : ∀ u v y, wX u y ≤ wG u v * wG v y := fun u v y ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    refine le_trans ?_ (hGG u v y)
    exact le_mul_of_one_le_right (NNReal.coe_nonneg _)
      (Real.one_le_exp (mul_nonneg hτ (hd u v)))
  have hsepw : ∀ u v y, Dsep ≤ d u v → wX u y ≤ c * wG u v * wG v y := fun u v y huv ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, hc]
    have h2 := hGG u v y
    have h3 : Real.exp (τ * Dsep) ≤ Real.exp (τ * d u v) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huv hτ)
    have h4 : (wX u y : ℝ) * Real.exp (τ * Dsep) ≤ wG u v * wG v y :=
      le_trans (mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg _)) h2
    rw [Real.exp_neg, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    exact h4
  have hGD' : ∀ M : Matrix n n ℂ, weightedRowNorm wG (M * D) ≤ weightedRowNorm wG M * ε :=
    fun M ↦ (weightedRowNorm_mul_le hGD M D).trans (mul_le_mul' le_rfl hD)
  -- the identity
  have hY : cutoffDiagonal f * cutoffDiagonal s = cutoffDiagonal s := by
    rw [cutoffDiagonal, cutoffDiagonal, diagonal_mul_diagonal]
    congr 1
    funext u
    by_cases hs0 : s u = 0
    · simp [hs0]
    · simp [hsf u hs0]
  have e1 : (1 : Matrix n n ℂ) - cutoffDiagonal f = cutoffDiagonal (fun u ↦ 1 - f u) := by
    rw [cutoffDiagonal, cutoffDiagonal, ← diagonal_one, diagonal_sub]
    congr 1
    funext u
    push_cast
    ring
  have e2 : cutoffDiagonal f - cutoffDiagonal f * cutoffDiagonal f =
      cutoffDiagonal (fun u ↦ f u - f u * f u) := by
    rw [cutoffDiagonal, cutoffDiagonal, diagonal_mul_diagonal, diagonal_sub]
    congr 1
    funext u
    push_cast
    ring
  have hZ : cutoffDiagonal r * (1 - cutoffDiagonal f) = 0 := by
    rw [e1, cutoffDiagonal, cutoffDiagonal, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext u
    by_cases hr0 : r u = 0
    · simp [hr0]
    · simp [hrf u hr0]
  rw [mul_mul_sub_mul_mul_eq_of_cutoff hY hZ, hT, e1, e2]
  -- the right cutoff
  have hRY := hsand (fun _ ↦ 1) s (cutoffDiagonal r * (G * D * Ge +
    G * cutoffDiagonal (fun u ↦ f u - f u * f u) * Ge + G * (G * D) -
    cutoffDiagonal f * Ge * cutoffDiagonal (fun u ↦ 1 - f u) * Ge)) wX h1 hs
  rw [hcd1, Matrix.one_mul] at hRY
  refine le_trans (NNReal.coe_le_coe.2 hRY) ?_
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add]
  -- the four terms
  have hf1 : ∀ u, |f u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (hf u).1]
    exact (hf u).2
  have hf2 : ∀ u, |f u - f u * f u| ≤ 1 := fun u ↦ by
    have h0 : 0 ≤ f u - f u * f u := by nlinarith [hf u]
    rw [abs_of_nonneg h0]
    nlinarith [hf u]
  have hf3 : ∀ u, |1 - f u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (by linarith [hf u])]
    linarith [hf u]
  have hrf' : ∀ u, |r u * f u| ≤ 1 := fun u ↦ by
    rw [abs_mul]
    nlinarith [abs_nonneg (r u), abs_nonneg (f u), hr u, hf1 u]
  have t1 : weightedRowNorm wX (cutoffDiagonal r * (G * D * Ge)) ≤ B * ε * B := by
    rw [show cutoffDiagonal r * (G * D * Ge) = cutoffDiagonal r * G * D * Ge by
      simp only [Matrix.mul_assoc]]
    refine (weightedRowNorm_mul_le hGG' _ _).trans (mul_le_mul' ?_ hGe)
    refine (hGD' _).trans (mul_le_mul' ?_ le_rfl)
    exact (hleft r G wG hr).trans hG
  have t3 : weightedRowNorm wX (cutoffDiagonal r * (G * (G * D))) ≤ B * (B * ε) := by
    rw [← Matrix.mul_assoc]
    refine (weightedRowNorm_mul_le hGG' _ _).trans (mul_le_mul' ?_ ?_)
    · exact (hleft r G wG hr).trans hG
    · exact (hGD' G).trans (mul_le_mul' hG le_rfl)
  have t2 : weightedRowNorm wX (cutoffDiagonal r *
      (G * cutoffDiagonal (fun u ↦ f u - f u * f u) * Ge)) ≤ c * B * B := by
    rw [show cutoffDiagonal r * (G * cutoffDiagonal (fun u ↦ f u - f u * f u) * Ge) =
      cutoffDiagonal r * G * cutoffDiagonal (fun u ↦ f u - f u * f u) * Ge by
      simp only [Matrix.mul_assoc]]
    refine (weightedRowNorm_mul_le_of_apply_ne_zero (w₂ := fun u v ↦ c * wG u v)
      (w₃ := wG) fun u v y huv _ ↦ hsepw u v y ?_).trans (mul_le_mul' ?_ hGe)
    · rw [hent] at huv
      have hr0 : r u ≠ 0 := fun h ↦ huv (by rw [h]; simp)
      have hfv : f v ≠ 1 := fun h ↦ huv (by rw [h]; simp)
      exact hsep u v hr0 hfv
    · exact (hscale _).trans (mul_le_mul' le_rfl ((hsand r _ G wG hr hf2).trans hG))
  have t4 : weightedRowNorm wX (cutoffDiagonal r *
      (cutoffDiagonal f * Ge * cutoffDiagonal (fun u ↦ 1 - f u) * Ge)) ≤ c * B * B := by
    have hrf2 : cutoffDiagonal r * cutoffDiagonal f = cutoffDiagonal (fun u ↦ r u * f u) := by
      rw [cutoffDiagonal, cutoffDiagonal, cutoffDiagonal, diagonal_mul_diagonal]
      congr 1
      funext u
      push_cast
      ring
    rw [show cutoffDiagonal r * (cutoffDiagonal f * Ge * cutoffDiagonal (fun u ↦ 1 - f u) * Ge) =
      cutoffDiagonal r * cutoffDiagonal f * Ge * cutoffDiagonal (fun u ↦ 1 - f u) * Ge by
      simp only [Matrix.mul_assoc], hrf2]
    refine (weightedRowNorm_mul_le_of_apply_ne_zero (w₂ := fun u v ↦ c * wG u v)
      (w₃ := wG) fun u v y huv _ ↦ hsepw u v y ?_).trans (mul_le_mul' ?_ hGe)
    · rw [hent] at huv
      have hr0 : r u ≠ 0 := fun h ↦ huv (by rw [h]; simp)
      have hfv : f v ≠ 1 := fun h ↦ huv (by rw [h]; simp)
      exact hsep u v hr0 hfv
    · exact (hscale _).trans (mul_le_mul' le_rfl ((hsand _ _ Ge wG hrf' hf3).trans hGe))
  refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_sub_le.trans (add_le_add
    (weightedRowNorm_add_le.trans (add_le_add (weightedRowNorm_add_le.trans (add_le_add t1 t2))
      t3)) t4))) (le_of_eq ?_)
  push_cast
  rw [hc]
  ring

/-- **The change of domain at the scale weights**
(`weightedRowNorm_mul_mul_sub_mul_mul_le_of_cutoff` for the weights of the propagators of
T. Bałaban, Comm. Math. Phys. 99 (1985), 389, (3.42) and (3.89)): for scales `ℓ > 0`, a
function `ρ ≥ 0` with the triangle inequality and the comparison of scales
`ℓ(v) ≤ q ℓ(u) e^{θ ρ(u, v)}` (scales of sites at distance `ρ` differ by at most an exponential
of `ρ`), rates with `t + 2θ + τ ≤ t₁`, row bounds
`∑_v ℓ(v)⁻² e^{t₁ ρ(u, v)} ‖G(u, v)‖ ≤ B` (and for `Gₑ`) and
`∑_v (ℓ(u) / ℓ(v))² e^{t₁ ρ(u, v)} ‖D(u, v)‖ ≤ ε`, under the cutoff hypotheses of
`weightedRowNorm_mul_mul_sub_mul_mul_le_of_cutoff` with `d = ρ`:
`∑_y (q ℓ(u) ℓ(y))⁻² e^{t ρ(u, y)} ‖(Z (G² - Gₑ²) Y)(u, y)‖ ≤ 2 B² (ε + e^{-τ D₀})`. -/
theorem weightedRowNorm_mul_mul_sub_mul_mul_le_of_scale {ℓ : n → ℝ} (hℓ : ∀ u, 0 < ℓ u)
    {ρ : n → n → ℝ} (hρ0 : ∀ u v, 0 ≤ ρ u v) (hρ : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    {q θ t τ t₁ Dsep : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (htt : t + 2 * θ + τ ≤ t₁) (hscale : ∀ u v, ℓ v ≤ q * ℓ u * Real.exp (θ * ρ u v))
    {G Ge D : Matrix n n ℂ} {f r s : n → ℝ} (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1)
    (hr : ∀ u, |r u| ≤ 1) (hs : ∀ u, |s u| ≤ 1)
    (hrf : ∀ u, r u ≠ 0 → f u = 1) (hsf : ∀ u, s u ≠ 0 → f u = 1)
    (hsep : ∀ u v, r u ≠ 0 → f v ≠ 1 → Dsep ≤ ρ u v)
    (hT : G * (cutoffDiagonal f * cutoffDiagonal f) -
      cutoffDiagonal f * Ge * cutoffDiagonal f = G * D) {B ε : ℝ}
    (hG : (weightedRowNorm (fun u v ↦ (⟨(ℓ v ^ 2)⁻¹ * Real.exp (t₁ * ρ u v),
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) G : ℝ) ≤ B)
    (hGe : (weightedRowNorm (fun u v ↦ (⟨(ℓ v ^ 2)⁻¹ * Real.exp (t₁ * ρ u v),
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) Ge : ℝ) ≤ B)
    (hD : (weightedRowNorm (fun u v ↦ (⟨(ℓ u / ℓ v) ^ 2 * Real.exp (t₁ * ρ u v),
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0)) D : ℝ) ≤ ε) :
    (weightedRowNorm (fun u y ↦ (⟨(q ^ 2 * ℓ u ^ 2 * ℓ y ^ 2)⁻¹ * Real.exp (t * ρ u y),
      mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (cutoffDiagonal r * (G * G - Ge * Ge) * cutoffDiagonal s) : ℝ) ≤
      2 * B * B * (ε + Real.exp (-(τ * Dsep))) := by
  have hB0 : 0 ≤ B := (NNReal.coe_nonneg _).trans hG
  have hε0 : 0 ≤ ε := (NNReal.coe_nonneg _).trans hD
  have ht₁ : 0 ≤ t₁ := by linarith only [ht, hθ, hτ, htt]
  have hGD : ∀ u v y,
      (⟨(ℓ y ^ 2)⁻¹ * Real.exp (t₁ * ρ u y),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0) ≤
      ⟨(ℓ v ^ 2)⁻¹ * Real.exp (t₁ * ρ u v),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ *
      ⟨(ℓ v / ℓ y) ^ 2 * Real.exp (t₁ * ρ v y),
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ := fun u v y ↦ by
    refine NNReal.coe_le_coe.1 ?_
    change (ℓ y ^ 2)⁻¹ * Real.exp (t₁ * ρ u y) ≤
      (ℓ v ^ 2)⁻¹ * Real.exp (t₁ * ρ u v) * ((ℓ v / ℓ y) ^ 2 * Real.exp (t₁ * ρ v y))
    have hm : (ℓ y ^ 2)⁻¹ = (ℓ v ^ 2)⁻¹ * (ℓ v / ℓ y) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hℓ v).ne'), one_div]
    have he : Real.exp (t₁ * ρ u y) ≤ Real.exp (t₁ * ρ u v) * Real.exp (t₁ * ρ v y) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hρ _ _ _) ht₁)
    calc (ℓ y ^ 2)⁻¹ * Real.exp (t₁ * ρ u y)
        ≤ (ℓ y ^ 2)⁻¹ * (Real.exp (t₁ * ρ u v) * Real.exp (t₁ * ρ v y)) :=
          mul_le_mul_of_nonneg_left he (inv_nonneg.2 (sq_nonneg _))
      _ = _ := by rw [hm]; ring
  have hGG : ∀ u v y,
      ((⟨(q ^ 2 * ℓ u ^ 2 * ℓ y ^ 2)⁻¹ * Real.exp (t * ρ u y),
        mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le⟩ : ℝ≥0) : ℝ) *
        Real.exp (τ * ρ u v) ≤
      ((⟨(ℓ v ^ 2)⁻¹ * Real.exp (t₁ * ρ u v),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0) : ℝ) *
      ((⟨(ℓ y ^ 2)⁻¹ * Real.exp (t₁ * ρ v y),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0) : ℝ) :=
      fun u v y ↦ by
    change (q ^ 2 * ℓ u ^ 2 * ℓ y ^ 2)⁻¹ * Real.exp (t * ρ u y) * Real.exp (τ * ρ u v) ≤
      (ℓ v ^ 2)⁻¹ * Real.exp (t₁ * ρ u v) * ((ℓ y ^ 2)⁻¹ * Real.exp (t₁ * ρ v y))
    have hv2 : ℓ v ^ 2 ≤ q ^ 2 * ℓ u ^ 2 * Real.exp (2 * θ * ρ u v) := by
      have h := pow_le_pow_left₀ (hℓ v).le (hscale u v) 2
      have e : (q * ℓ u * Real.exp (θ * ρ u v)) ^ 2 =
          q ^ 2 * ℓ u ^ 2 * Real.exp (2 * θ * ρ u v) := by
        rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add]
        ring_nf
      rw [e] at h
      exact h
    have hq2 : 0 < q ^ 2 * ℓ u ^ 2 := by
      have hqu : 0 < q * ℓ u := by
        by_contra hneg
        have h1 := hscale u u
        have h2 : q * ℓ u * Real.exp (θ * ρ u u) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (Real.exp_pos _).le
        linarith only [h1, h2, hℓ u]
      have := pow_pos hqu 2
      rwa [mul_pow] at this
    have hinv : (q ^ 2 * ℓ u ^ 2)⁻¹ ≤ (ℓ v ^ 2)⁻¹ * Real.exp (2 * θ * ρ u v) := by
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos (hℓ v) 2), inv_mul_le_iff₀ hq2]
      exact hv2
    have hexp : 2 * θ * ρ u v + t * ρ u y + τ * ρ u v ≤ t₁ * ρ u v + t₁ * ρ v y := by
      have h1 := mul_le_mul_of_nonneg_left (hρ u v y) ht
      rw [mul_add] at h1
      have h2 := mul_le_mul_of_nonneg_right htt (hρ0 u v)
      rw [add_mul, add_mul] at h2
      have h3 : t * ρ v y ≤ t₁ * ρ v y :=
        mul_le_mul_of_nonneg_right (by linarith only [hθ, hτ, htt]) (hρ0 v y)
      linarith only [h1, h2, h3]
    have e1 : (q ^ 2 * ℓ u ^ 2 * ℓ y ^ 2)⁻¹ = (q ^ 2 * ℓ u ^ 2)⁻¹ * (ℓ y ^ 2)⁻¹ := mul_inv _ _
    have hy : 0 < (ℓ y ^ 2)⁻¹ := inv_pos.2 (pow_pos (hℓ y) 2)
    have hv : 0 < (ℓ v ^ 2)⁻¹ := inv_pos.2 (pow_pos (hℓ v) 2)
    calc (q ^ 2 * ℓ u ^ 2 * ℓ y ^ 2)⁻¹ * Real.exp (t * ρ u y) * Real.exp (τ * ρ u v)
        = (q ^ 2 * ℓ u ^ 2)⁻¹ *
            ((ℓ y ^ 2)⁻¹ * Real.exp (t * ρ u y) * Real.exp (τ * ρ u v)) := by
          rw [e1]
          ring
      _ ≤ (ℓ v ^ 2)⁻¹ * Real.exp (2 * θ * ρ u v) *
            ((ℓ y ^ 2)⁻¹ * Real.exp (t * ρ u y) * Real.exp (τ * ρ u v)) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (ℓ v ^ 2)⁻¹ * (ℓ y ^ 2)⁻¹ *
            Real.exp (2 * θ * ρ u v + t * ρ u y + τ * ρ u v) := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ (ℓ v ^ 2)⁻¹ * (ℓ y ^ 2)⁻¹ * Real.exp (t₁ * ρ u v + t₁ * ρ v y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (mul_pos hv hy).le
      _ = _ := by
          rw [Real.exp_add]
          ring
  have key := weightedRowNorm_mul_mul_sub_mul_mul_le_of_cutoff hτ hρ0 hGD hGG hf hr hs hrf hsf
    hsep hT (B := B.toNNReal) (ε := ε.toNNReal) ((Real.le_toNNReal_iff_coe_le hB0).2 hG)
    ((Real.le_toNNReal_iff_coe_le hB0).2 hGe) ((Real.le_toNNReal_iff_coe_le hε0).2 hD)
  rwa [Real.coe_toNNReal _ hB0, Real.coe_toNNReal _ hε0] at key

end ChangeOfDomain

section CornerSandwich

/-- **A corner sandwich of weighted row sums** (the step from the sites to the corners of the
change of domain (3.97) of T. Bałaban, Comm. Math. Phys. 99 (1985), 389, p. 412): for `A` with
entries at most `1` and at most `N_c` nonzero entries in each column, weights `W ≥ 0`, `w ≥ 0` with
`W(x, z) ≤ c w(u, v)` whenever `A(x, u) ≠ 0` and `A(z, v) ≠ 0`, and site row sums
`∑_v w(u, v) ‖M(u, v)‖ ≤ η` at every `u` read by the row `x` of `A`:
`∑_z W(x, z) ‖(A M Aᴴ)(x, z)‖ ≤ #{u | A(x, u) ≠ 0} · N_c · c · η`. -/
theorem sum_mul_norm_mul_mul_conjTranspose_apply_le {I m : Type*} [Fintype I] [Fintype m]
    (A : Matrix I m ℂ) (M : Matrix m m ℂ) (hA : ∀ x u, ‖A x u‖ ≤ 1) {W : I → I → ℝ}
    (hW0 : ∀ x z, 0 ≤ W x z) {w : m → m → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) {Nc : ℕ}
    (hcol : ∀ v, #(univ.filter fun z ↦ A z v ≠ 0) ≤ Nc) (x : I) {c η : ℝ} (hc : 0 ≤ c)
    (hWw : ∀ z u v, A x u ≠ 0 → A z v ≠ 0 → W x z ≤ c * w u v)
    (hM : ∀ u, A x u ≠ 0 → ∑ v, w u v * ‖M u v‖ ≤ η) :
    ∑ z, W x z * ‖(A * M * Aᴴ) x z‖ ≤
      #(univ.filter fun u ↦ A x u ≠ 0) * (Nc * (c * η)) := by
  classical
  -- the entries of the sandwich
  have h1 : ∀ z, ‖(A * M * Aᴴ) x z‖ ≤ ∑ u, ∑ v, ‖A x u‖ * ‖M u v‖ * ‖A z v‖ := fun z ↦ by
    rw [Matrix.mul_apply]
    calc ‖∑ v, (A * M) x v * Aᴴ v z‖ ≤ ∑ v, ‖(A * M) x v‖ * ‖A z v‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun v _ ↦ ?_)
          rw [conjTranspose_apply, norm_mul, norm_star]
      _ ≤ ∑ v, (∑ u, ‖A x u‖ * ‖M u v‖) * ‖A z v‖ := by
          refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (sum_le_sum fun u _ ↦ norm_mul_le _ _)
      _ = ∑ u, ∑ v, ‖A x u‖ * ‖M u v‖ * ‖A z v‖ := by
          simp only [sum_mul]
          exact sum_comm
  -- one site pair `(u, v)`
  have h2 : ∀ u v, ∑ z, W x z * (‖A x u‖ * ‖M u v‖ * ‖A z v‖) ≤
      if A x u ≠ 0 then Nc * (c * (w u v * ‖M u v‖)) else 0 := fun u v ↦ by
    by_cases hu : A x u = 0
    · simp [hu]
    rw [ite_eq_left hu]
    have hcwm : 0 ≤ c * (w u v * ‖M u v‖) := mul_nonneg hc (mul_nonneg (hw0 u v) (norm_nonneg _))
    calc ∑ z, W x z * (‖A x u‖ * ‖M u v‖ * ‖A z v‖)
        ≤ ∑ z, if A z v ≠ 0 then c * (w u v * ‖M u v‖) else 0 := by
          refine sum_le_sum fun z _ ↦ ?_
          by_cases hz : A z v = 0
          · simp [hz]
          rw [ite_eq_left hz]
          calc W x z * (‖A x u‖ * ‖M u v‖ * ‖A z v‖) ≤ (c * w u v) * (1 * ‖M u v‖ * 1) := by
                refine mul_le_mul (hWw z u v hu hz) ?_ (by positivity)
                  (mul_nonneg hc (hw0 u v))
                gcongr
                · exact hA x u
                · exact hA z v
            _ = c * (w u v * ‖M u v‖) := by ring
      _ = #(univ.filter fun z ↦ A z v ≠ 0) * (c * (w u v * ‖M u v‖)) := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      _ ≤ Nc * (c * (w u v * ‖M u v‖)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcol v) hcwm
  -- one site `u`
  have h3 : ∀ u, ∑ v, (if A x u ≠ 0 then Nc * (c * (w u v * ‖M u v‖)) else 0) ≤
      if A x u ≠ 0 then Nc * (c * η) else 0 := fun u ↦ by
    by_cases hu : A x u = 0
    · simp [hu]
    simp only [ite_eq_left hu]
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM u hu) hc)
      (Nat.cast_nonneg _)
  calc ∑ z, W x z * ‖(A * M * Aᴴ) x z‖
      ≤ ∑ z, W x z * ∑ u, ∑ v, ‖A x u‖ * ‖M u v‖ * ‖A z v‖ :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (h1 z) (hW0 x z)
    _ = ∑ u, ∑ v, ∑ z, W x z * (‖A x u‖ * ‖M u v‖ * ‖A z v‖) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun u _ ↦ sum_comm
    _ ≤ ∑ u, ∑ v, (if A x u ≠ 0 then Nc * (c * (w u v * ‖M u v‖)) else 0) :=
        sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ h2 u v
    _ ≤ ∑ u, (if A x u ≠ 0 then Nc * (c * η) else 0) := sum_le_sum fun u _ ↦ h3 u
    _ = #(univ.filter fun u ↦ A x u ≠ 0) * (Nc * (c * η)) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]

/-- **The corner sandwich at cutoffs** (the reading of the change of domain (3.97) of
T. Bałaban, Comm. Math. Phys. 99 (1985), 389, p. 412, on the corners): for `A` with entries at most
`1` and at most `N_c` nonzero entries in each column, a row cutoff `|e| ≤ 1`, site cutoffs `r`, `s`
with `r = 1` on the sites read by the row `x` of `A` (when `e(x) ≠ 0`) and `s = 1` on the sites
read by the rows `z` with `p z`, weights with `W(x, z) ≤ c w(u, v)` whenever `p z`, `A(x, u) ≠ 0`
and `A(z, v) ≠ 0`, and site row sums `∑_v w(u, v) ‖(diag r M diag s)(u, v)‖ ≤ η` at the sites
read by `x`:
`∑_{z, p z} W(x, z) ‖(diag e (A M Aᴴ))(x, z)‖ ≤ #{u | A(x, u) ≠ 0} · N_c · c · η`
(`Matrix.sum_mul_norm_mul_mul_conjTranspose_apply_le` for `diag r M diag s`, whose sandwich agrees
with that of `M` on those entries). -/
theorem sum_ite_mul_norm_cutoffDiagonal_mul_mul_conjTranspose_apply_le {I m : Type*} [Fintype I]
    [DecidableEq I] [Fintype m] [DecidableEq m] (A : Matrix I m ℂ) (M : Matrix m m ℂ)
    (hA : ∀ x u, ‖A x u‖ ≤ 1) {e : I → ℝ} (he : ∀ x, |e x| ≤ 1) {r s : m → ℝ} {p : I → Prop}
    [DecidablePred p] {W : I → I → ℝ} (hW0 : ∀ x z, 0 ≤ W x z) {w : m → m → ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) {Nc : ℕ} (hcol : ∀ v, #(univ.filter fun z ↦ A z v ≠ 0) ≤ Nc)
    (x : I) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (hr : e x ≠ 0 → ∀ u, A x u ≠ 0 → r u = 1)
    (hs : ∀ z v, p z → A z v ≠ 0 → s v = 1)
    (hWw : ∀ z u v, p z → A x u ≠ 0 → A z v ≠ 0 → W x z ≤ c * w u v)
    (hM : ∀ u, A x u ≠ 0 → ∑ v, w u v * ‖(cutoffDiagonal r * M * cutoffDiagonal s) u v‖ ≤ η) :
    ∑ z, (if p z then W x z else 0) * ‖(cutoffDiagonal e * (A * M * Aᴴ)) x z‖ ≤
      #(univ.filter fun u ↦ A x u ≠ 0) * (Nc * (c * η)) := by
  have hR : (0 : ℝ) ≤ #(univ.filter fun u ↦ A x u ≠ 0) * (Nc * (c * η)) := by positivity
  have hrow : ∀ (Y : Matrix I I ℂ) z, (cutoffDiagonal e * Y) x z = (e x : ℂ) * Y x z :=
    fun Y z ↦ by rw [cutoffDiagonal, diagonal_mul]
  by_cases hx : e x = 0
  · refine (sum_eq_zero fun z _ ↦ ?_).trans_le hR
    rw [hrow, hx]
    simp
  -- the sandwich of `M` and of `diag r M diag s` agree on the entries `(x, z)` with `p z`
  have hsand : ∀ (X : Matrix m m ℂ) z,
      (A * X * Aᴴ) x z = ∑ v, (∑ u, A x u * X u v) * star (A z v) := fun X z ↦ by
    simp only [Matrix.mul_apply, conjTranspose_apply]
  have hdiag : ∀ u v, (cutoffDiagonal r * M * cutoffDiagonal s) u v =
      (r u : ℂ) * M u v * (s v : ℂ) := fun u v ↦ by
    rw [mul_cutoffDiagonal_apply, cutoffDiagonal, diagonal_mul]
  have hent : ∀ z, p z →
      (A * M * Aᴴ) x z = (A * (cutoffDiagonal r * M * cutoffDiagonal s) * Aᴴ) x z := by
    intro z hz
    rw [hsand, hsand]
    simp only [hdiag]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : A z v = 0
    · simp [hv]
    rw [hs z v hz hv]
    congr 1
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hu : A x u = 0
    · simp [hu]
    rw [hr hx u hu]
    simp
  calc ∑ z, (if p z then W x z else 0) * ‖(cutoffDiagonal e * (A * M * Aᴴ)) x z‖
      ≤ ∑ z, (if p z then W x z else 0) *
          ‖(A * (cutoffDiagonal r * M * cutoffDiagonal s) * Aᴴ) x z‖ := by
        refine sum_le_sum fun z _ ↦ ?_
        split_ifs with hz
        · rw [hrow, norm_mul, Complex.norm_real, Real.norm_eq_abs, hent z hz]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (he x))
            (hW0 x z)
        · simp
    _ ≤ _ := sum_mul_norm_mul_mul_conjTranspose_apply_le A _ hA
        (W := fun x z ↦ if p z then W x z else 0)
        (fun x z ↦ by
          split_ifs
          exacts [hW0 x z, le_rfl])
        hw0 hcol x hc (fun z u v hu hv ↦ by
          split_ifs with hz
          exacts [hWw z u v hz hu hv, mul_nonneg hc (hw0 u v)]) hM

end CornerSandwich

section ChangeOfDomainSum

/-- **The sum over the cubes of (3.95) from row sums of the pieces, majorant form** (T. Bałaban,
Comm. Math. Phys. 99 (1985), 389, p. 411–412). Not the walk series (3.98) or its bound (3.99) of
Theorem 3.9 (p. 413): this majorant bound is one input of their weaker forms (all walks of cubes,
factors not localized, the bound summed over the walks of one length). Under the hypotheses of
`weightedRowNorm_sum_mul_cutoffDiagonal_mul_mul_le`, the majorant `∑ᵢ |Xᵢ Hᵢ Cᵢ Hᵢ|` (entrywise
norms) has `‖∑ᵢ |Xᵢ Hᵢ Cᵢ Hᵢ|‖_w ≤ N B η S` (the form read by the walk expansion of the series
(3.96), `weightedRowNorm_sum_map_norm_walkProd_le`). -/
theorem weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le {ι m : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] {ρ : m → m → ℝ} (hρ0 : ∀ x y, 0 ≤ ρ x y)
    (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {s : m → ℝ} (hs : ∀ x, 0 < s x) {t t' : ℝ}
    (ht' : 0 ≤ t') (htt : t' ≤ t) {w : m → m → ℝ≥0}
    (hw : ∀ x y, (w x y : ℝ) ≤ s y / s x * Real.exp (t' * ρ x y))
    (X C : ι → Matrix m m ℂ) (f : ι → m → ℝ) {η B b S : ℝ} {N : ℕ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hS0 : 0 ≤ S) (htb : t ≤ b)
    (hX : ∀ i x, ∑ z, (if f i z ≠ 0 then Real.exp (t * ρ x z) / (s x * s z) else 0) *
      ‖X i x z‖ ≤ η)
    (hC : ∀ i z y, f i z ≠ 0 → f i y ≠ 0 →
      ‖C i z y‖ ≤ B / (s z * s y) * Real.exp (-(b * ρ z y)))
    (hf : ∀ i z, |f i z| ≤ 1) (hN : ∀ y, #(univ.filter fun i ↦ f i y ≠ 0) ≤ N)
    (hS : ∀ x, ∑ y, Real.exp (-((t - t') * ρ x y)) ≤ S) :
    (weightedRowNorm w (∑ i, (X i * cutoffDiagonal (f i) * C i * cutoffDiagonal (f i)).map
      (‖·‖)) : ℝ) ≤ N * (B * η * S) := by
  classical
  have hBη : 0 ≤ B * η := mul_nonneg hB hη
  have ht0 : 0 ≤ t := ht'.trans htt
  refine weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite _ f (G := fun x y ↦
    B * η * (s x / s y) * Real.exp (-(t * ρ x y))) (mul_nonneg hBη hS0)
    (fun x y ↦ mul_nonneg (mul_nonneg hBη (div_pos (hs x) (hs y)).le) (Real.exp_pos _).le)
    (fun i x y ↦ ?_) hN (fun x ↦ ?_)
  · -- one entry of one piece
    rw [mul_cutoffDiagonal_apply, Matrix.mul_apply]
    by_cases hy : f i y = 0
    · simp [hy]
    rw [ite_eq_left hy]
    have hterm : ∀ z, ‖(X i * cutoffDiagonal (f i)) x z * C i z y‖ ≤
        (if f i z ≠ 0 then Real.exp (t * ρ x z) / (s x * s z) else 0) * ‖X i x z‖ *
          (B * s x / s y * Real.exp (-(t * ρ x y))) := fun z ↦ by
      rw [mul_cutoffDiagonal_apply]
      by_cases hz : f i z = 0
      · simp [hz]
      rw [ite_eq_left hz, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hCz := hC i z y hz hy
      have hexp : Real.exp (-(b * ρ z y)) ≤
          Real.exp (t * ρ x z) * Real.exp (-(t * ρ x y)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := hρ x z y
        have h2 : t * ρ z y ≤ b * ρ z y := mul_le_mul_of_nonneg_right htb (hρ0 z y)
        have h3 : t * ρ x y ≤ t * ρ x z + t * ρ z y := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left h1 ht0
        linarith only [h2, h3]
      have hsx := hs x
      have hsy := hs y
      have hsz := hs z
      calc ‖X i x z‖ * |f i z| * ‖C i z y‖
          ≤ ‖X i x z‖ * 1 * (B / (s z * s y) * Real.exp (-(b * ρ z y))) := by
            gcongr
            exact hf i z
        _ ≤ ‖X i x z‖ * 1 * (B / (s z * s y) *
              (Real.exp (t * ρ x z) * Real.exp (-(t * ρ x y)))) := by
            gcongr
        _ = Real.exp (t * ρ x z) / (s x * s z) * ‖X i x z‖ *
              (B * s x / s y * Real.exp (-(t * ρ x y))) := by
            field_simp
    calc ‖(∑ z, (X i * cutoffDiagonal (f i)) x z * C i z y) * (f i y : ℂ)‖
        ≤ ‖∑ z, (X i * cutoffDiagonal (f i)) x z * C i z y‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _) (hf i y)
      _ ≤ ∑ z, ‖(X i * cutoffDiagonal (f i)) x z * C i z y‖ := norm_sum_le _ _
      _ ≤ ∑ z, (if f i z ≠ 0 then Real.exp (t * ρ x z) / (s x * s z) else 0) * ‖X i x z‖ *
            (B * s x / s y * Real.exp (-(t * ρ x y))) := sum_le_sum fun z _ ↦ hterm z
      _ = (∑ z, (if f i z ≠ 0 then Real.exp (t * ρ x z) / (s x * s z) else 0) * ‖X i x z‖) *
            (B * s x / s y * Real.exp (-(t * ρ x y))) := (sum_mul _ _ _).symm
      _ ≤ η * (B * s x / s y * Real.exp (-(t * ρ x y))) :=
          mul_le_mul_of_nonneg_right (hX i x) (mul_nonneg (div_nonneg
            (mul_nonneg hB (hs x).le) (hs y).le) (Real.exp_pos _).le)
      _ = B * η * (s x / s y) * Real.exp (-(t * ρ x y)) := by ring
  · -- the row sum of the majorant
    calc ∑ y, (w x y : ℝ) * (B * η * (s x / s y) * Real.exp (-(t * ρ x y)))
        ≤ ∑ y, s y / s x * Real.exp (t' * ρ x y) *
            (B * η * (s x / s y) * Real.exp (-(t * ρ x y))) :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hw x y)
            (mul_nonneg (mul_nonneg hBη (div_pos (hs x) (hs y)).le) (Real.exp_pos _).le)
      _ = B * η * ∑ y, Real.exp (-((t - t') * ρ x y)) := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          have hsx := (hs x).ne'
          have hsy := (hs y).ne'
          rw [show -((t - t') * ρ x y) = t' * ρ x y + -(t * ρ x y) by ring, Real.exp_add]
          field_simp
      _ ≤ B * η * S := mul_le_mul_of_nonneg_left (hS x) hBη

/-- **The change-of-domain sum of the parametrix identity (3.95) from row sums of the pieces**
(T. Bałaban, Comm. Math. Phys. 99 (1985), 389, p. 412, the second sum
`∑ □̃ Q'(G'² - G'²_□)Q'* h_□ C_□ h_□`):
for a pseudo-distance `ρ ≥ 0`, positive scales `s`, rates `0 ≤ t' ≤ t ≤ b`, a weight
`w(x, y) ≤ s(y) / s(x) · e^{t' ρ(x, y)}`, pieces `Xᵢ` whose rows have
`∑_{z, fᵢ(z) ≠ 0} e^{t ρ(x, z)} / (s(x) s(z)) ‖Xᵢ(x, z)‖ ≤ η`, local inverses with
`‖Cᵢ(z, y)‖ ≤ B / (s(z) s(y)) e^{-b ρ(z, y)}` on the support of `fᵢ`, `|fᵢ| ≤ 1`, at most `N`
indices with `fᵢ(y) ≠ 0` at each `y`, and `∑_y e^{-(t - t') ρ(x, y)} ≤ S`:
`‖∑ᵢ Xᵢ Hᵢ Cᵢ Hᵢ‖_w ≤ N B η S` (each entry of a piece is at most
`B η s(x) / s(y) e^{-t ρ(x, y)}` on the support of `fᵢ`,
`Matrix.weightedRowNorm_sum_le_of_norm_apply_le_ite`; the majorant
form `weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le` with
`weightedRowNorm_sum_le_sum_map_norm`). -/
theorem weightedRowNorm_sum_mul_cutoffDiagonal_mul_mul_le {ι m : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] {ρ : m → m → ℝ} (hρ0 : ∀ x y, 0 ≤ ρ x y)
    (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {s : m → ℝ} (hs : ∀ x, 0 < s x) {t t' : ℝ}
    (ht' : 0 ≤ t') (htt : t' ≤ t) {w : m → m → ℝ≥0}
    (hw : ∀ x y, (w x y : ℝ) ≤ s y / s x * Real.exp (t' * ρ x y))
    (X C : ι → Matrix m m ℂ) (f : ι → m → ℝ) {η B b S : ℝ} {N : ℕ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hS0 : 0 ≤ S) (htb : t ≤ b)
    (hX : ∀ i x, ∑ z, (if f i z ≠ 0 then Real.exp (t * ρ x z) / (s x * s z) else 0) *
      ‖X i x z‖ ≤ η)
    (hC : ∀ i z y, f i z ≠ 0 → f i y ≠ 0 →
      ‖C i z y‖ ≤ B / (s z * s y) * Real.exp (-(b * ρ z y)))
    (hf : ∀ i z, |f i z| ≤ 1) (hN : ∀ y, #(univ.filter fun i ↦ f i y ≠ 0) ≤ N)
    (hS : ∀ x, ∑ y, Real.exp (-((t - t') * ρ x y)) ≤ S) :
    (weightedRowNorm w (∑ i, X i * cutoffDiagonal (f i) * C i * cutoffDiagonal (f i)) : ℝ) ≤
      N * (B * η * S) :=
  (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le hρ0 hρ hs ht' htt hw X C f hη hB
      hS0 htb hX hC hf hN hS)

end ChangeOfDomainSum

section Transport

open PEquiv

/-- **A local inverse read along a map is the local inverse along the pulled-back chart**: for
charts `π : m' ≃. m`, `π' : m' ≃. n` and `f : n → m` with `π x = some (f y) ↔ π' x = some y`,
`(chartInverse π A').submatrix f f = chartInverse π' A'` (the inverse of `A'` restricted to the
image of the chart and extended by zero, read on `n`). The equivalence case is
`submatrix_chartInverse_of_map`'s. -/
theorem submatrix_chartInverse_eq_of_eq_some_iff {m m' n : Type*} [DecidableEq m]
    [DecidableEq n] [Fintype m'] [DecidableEq m'] (π : m' ≃. m) (π' : m' ≃. n) (f : n → m)
    (h : ∀ x y, π x = some (f y) ↔ π' x = some y) (A' : Matrix m' m' ℂ) :
    (chartInverse π A').submatrix f f = chartInverse π' A' := by
  have hs : ∀ a, π.symm (f a) = π'.symm a := fun a ↦ by
    rcases hx : π'.symm a with _ | x
    · rcases hy : π.symm (f a) with _ | y
      · rfl
      · have h1 := (h y a).1 ((eq_some_iff π).1 hy)
        rw [(eq_some_iff π').2 h1] at hx
        exact absurd hx (Option.some_ne_none _)
    · exact (eq_some_iff π).2 ((h x a).2 ((eq_some_iff π').1 hx))
  ext a b
  rw [submatrix_apply]
  rcases ha : π'.symm a with _ | x
  · rw [chartInverse, chartInverse,
      toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left _ _ (by rw [hs a, ha]),
      toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left _ _ ha]
  rcases hb : π'.symm b with _ | y
  · rw [chartInverse, chartInverse,
      toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right _ _ _ (by rw [hs b, hb]),
      toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right _ _ _ hb]
  have hx' := (eq_some_iff π').1 ha
  have hy' := (eq_some_iff π').1 hb
  rw [chartInverse_apply_of_eq_some π A' ((h x a).2 hx') ((h y b).2 hy'),
    chartInverse_apply_of_eq_some π' A' hx' hy']

/-- **The local inverse along the identity chart is the inverse**:
`chartInverse (PEquiv.refl m) A = Ring.inverse A`. -/
theorem chartInverse_refl {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    chartInverse (PEquiv.refl m) A = Ring.inverse A := by
  rw [chartInverse, PEquiv.symm_refl, PEquiv.toMatrix_refl, Matrix.one_mul, Matrix.mul_one]

/-- **The weighted row norm of a Dirichlet local inverse is that of the inverse of the
compression**, the weight read on the domain: `weightedRowNorm_chartInverse_ofInjOn_val_le` and its
converse (`submatrix_chartInverse_eq_of_eq_some_iff` along `Subtype.val` with the identity chart,
`weightedRowNorm_submatrix_le`). -/
theorem weightedRowNorm_chartInverse_ofInjOn_val_eq {m : Type*} [Fintype m] [DecidableEq m]
    {p : m → Prop} [DecidablePred p] (w : m → m → ℝ≥0) (A' : Matrix {x // p x} {x // p x} ℂ) :
    weightedRowNorm w (chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
        Subtype.val_injective.injOn) A') =
      weightedRowNorm (fun x y : {x // p x} ↦ w x.1 y.1) (Ring.inverse A') := by
  refine le_antisymm (weightedRowNorm_chartInverse_ofInjOn_val_le w A') ?_
  have hiff : ∀ x y : {x // p x}, ofInjOn (Subtype.val : {x // p x} → m) univ
      Subtype.val_injective.injOn x = some y.1 ↔ PEquiv.refl {x // p x} x = some y :=
    fun x y ↦ by
      rw [ofInjOn_eq_some_iff, PEquiv.refl_apply, Option.some_inj, Subtype.val_inj]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have h := submatrix_chartInverse_eq_of_eq_some_iff _ (PEquiv.refl {x // p x}) Subtype.val
    hiff A'
  rw [chartInverse_refl] at h
  rw [← h]
  exact weightedRowNorm_submatrix_le _ _ Subtype.val_injective

/-- **The defect of a cutoff read along an equivalence**: for `e : m' ≃ m`,
`(⁅h, A⁆ C h).submatrix e e = ⁅h ∘ e, A.submatrix e e⁆ (C.submatrix e e) (h ∘ e)`, `h = diag f`
(`submatrix_mul_equiv`, the bracket as a commutator, `submatrix_diagonal_equiv`). -/
theorem submatrix_lie_cutoffDiagonal_mul_mul {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m] [DecidableEq m'] (e : m' ≃ m) (f : m → ℝ) (A C : Matrix m m ℂ) :
    (⁅cutoffDiagonal f, A⁆ * C * cutoffDiagonal f).submatrix e e =
      ⁅cutoffDiagonal (f ∘ e), A.submatrix e e⁆ * C.submatrix e e * cutoffDiagonal (f ∘ e) := by
  have hd : (cutoffDiagonal f).submatrix e e = cutoffDiagonal (f ∘ e) :=
    submatrix_diagonal_equiv _ e
  have hl : ⁅cutoffDiagonal f, A⁆.submatrix e e =
      ⁅(cutoffDiagonal f).submatrix e e, A.submatrix e e⁆ := by
    rw [Ring.lie_def, Ring.lie_def, submatrix_mul_equiv, submatrix_mul_equiv]
    rfl
  rw [← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ e _, hl, hd]

end Transport

end Matrix

/-- info: 'Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_cutoff

/-- info: 'Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_scale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_scale

/-- info: 'Matrix.sum_mul_norm_mul_mul_conjTranspose_apply_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_norm_mul_mul_conjTranspose_apply_le

/-- info: 'Matrix.weightedRowNorm_sum_mul_cutoffDiagonal_mul_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_mul_cutoffDiagonal_mul_mul_le

/-- info: 'Matrix.submatrix_chartInverse_eq_of_eq_some_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.submatrix_chartInverse_eq_of_eq_some_iff

/-- info: 'Matrix.chartInverse_refl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.chartInverse_refl

/-- info: 'Matrix.weightedRowNorm_chartInverse_ofInjOn_val_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_chartInverse_ofInjOn_val_eq

/-- info: 'Matrix.submatrix_lie_cutoffDiagonal_mul_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.submatrix_lie_cutoffDiagonal_mul_mul

/-- info: 'Matrix.sum_ite_mul_norm_cutoffDiagonal_mul_mul_conjTranspose_apply_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_ite_mul_norm_cutoffDiagonal_mul_mul_conjTranspose_apply_le

/-- info: 'Matrix.weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le
