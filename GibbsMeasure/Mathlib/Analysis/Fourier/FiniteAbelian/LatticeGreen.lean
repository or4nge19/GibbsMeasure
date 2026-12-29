/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.VanishingOrder
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.SingularDecay
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Torus
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.LatticeHeat
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.PSeries

/-!
# Uniform decay of lattice multiplier kernels on the discrete torus

On the discrete torus `(ℤ/N)^ι`, `d = |ι|`, the symbol of `-Δ` at the momentum `p` is
`λ(p) = ε(θ_p) = ∑_μ 4 sin² (θ_{p,μ}/2)`, `θ_p = 2π p / N` (`latticeLaplaceSymbol`). For a smooth
`2π`-periodic `P` vanishing to order `k` at `0` (for instance `∏_{μ ∈ D} (e^{iθ_μ} - 1)`, the symbol
of the forward differences `∇_D`), the Fourier multiplier with symbol `P/λ`, the zero mode dropped,
has the kernel

  `K_N(x) = N^{-d} ∑_{p ≠ 0} e_p(x) P(θ_p) / λ(p)`.

This file proves that it decays like the continuum kernel, **uniformly in `N`**:
`|K_N(x)| ≤ C |x|^{-(k + d - 2)}` for `x ≠ 0`, `|x| = torusSupDist x 0` the sup-norm torus distance
(`ZMod.exists_norm_sum_torusChar_mul_div_latticeLaplaceSymbol_le`), when `k + d ≥ 3`. For `d = 4`
and `P = ∏_{μ ∈ D} (e^{iθ_μ} - 1)` the bound is `C |x|^{-(|D| + 2)}`
(`ZMod.exists_norm_sum_torusChar_mul_list_prod_div_le_four`). The sum is the column
`x ↦ σ(D)(x, 0)` of the Bloch multiplier of the symbol `σ = P/λ` (lgt-staged
`Matrix.blochMultiplier`, by its definition).

## Main results

* `mul_norm_sq_le_latticeLaplaceSymbol`: `ε(θ) ≥ (4/(9π²)) ‖θ‖²` for `‖θ‖ ≤ 3π/2` (sup norm);
  `latticeLaplaceSymbol_add_two_pi_mul_intCast`: `ε` is `2πℤ^ι`-periodic.
* `exists_norm_iteratedFDeriv_div_latticeLaplaceSymbol_le`: **the symbol estimates**
  `‖Dʲ (P/ε)(θ)‖ ≤ C ‖θ‖^(k - 2 - j)`, `j ≤ m`, `0 < ‖θ‖ ≤ 3π/2`.
* `ZMod.sum_torusChar_mul_fwdDiff_iter` (**summation by parts on the torus**):
  `∑_p e_p(x) Δ_c^m f(p) = (\bar e_c(x) - 1)^m ∑_p e_p(x) f(p)`;
  `ZMod.one_le_norm_torusChar_single_sub_one`: the shift `c = ⌊N / (2R)⌋ e_ν`, `R = |x_ν|`, has
  `|e_c(x) - 1| ≥ 1`.
* `ZMod.card_filter_torusSupDist_eq_le`: at most `2d (2j+1)^(d-1)` points of the torus lie at
  sup-norm distance `j ≥ 1` from `0`; hence the shell sums
  `ZMod.sum_filter_torusSupDist_le_zpow_le` (`∑_{0 < |q| ≤ A} |q|^β ≤ 2d 3^(d-1) A^(β+d)`,
  `β + d ≥ 1`) and `ZMod.sum_filter_le_torusSupDist_zpow_le`
  (`∑_{|q| ≥ A} |q|^β ≤ 4d 3^(d-1) A^(β+d)`, `β + d ≤ -1`).
* `ZMod.exists_norm_sum_torusChar_mul_le_of_symbol`: the decay `B C |x|^{-e}` for every periodic
  symbol `σ` with `σ(0) = 0` and `‖Dʲ σ(θ)‖ ≤ C ‖θ‖^(e - d - j)`, `j ≤ e + 1`, on
  `0 < ‖θ‖ ≤ 3π/2`, `B` depending only on `d` and `e`;
  `ZMod.exists_norm_sum_torusChar_mul_le_of_symbol_of_eq_zero`: if moreover `σ = 0` on
  `‖θ‖ < ρ`, the decay improves to `B C / (ρ |x|^{e+1})` for `3π(e+1) ≤ ρ |x|`.
* **The spectral tail** (`ZMod.exists_norm_sum_torusChar_mul_div_mul_one_sub_cutoff_le`): for a
  smooth `χ` with `χ = 1` on `[0, 1/4]` and `χ = 0` on `[1, ∞)`
  (`exists_contDiff_eq_one_of_le_quarter_eq_zero_of_one_le`), the kernel of the multiplier
  `P/λ · (1 - χ(λ/s²))` is `≤ C / (s |x|^{k+d-1})` uniformly in `N` and `0 < s ≤ 1`; the
  cutoff `1 - χ(ε/s²)` has order `0` uniformly in `s`
  (`exists_norm_iteratedFDeriv_one_sub_cutoff_le`). The cutoff is a smooth function of `λ`, so
  that the cut-off symbol keeps the derivative bounds that the summation by parts uses.

The proof is a summation by parts in the momentum, not a smooth cutoff: for `|x| = |x_ν| = R` the
shift `c` of size `c₀ ≈ N/(2R)` along `ν` has `|e_c(x) - 1| ≥ 1`, so
`|∑_p e_p(x) f(p)| ≤ ∑_p |Δ_c^{e+1} f(p)|`. For `|p| ≥ 2(e+1)c₀` the difference is bounded by
the derivative estimate (`norm_fwdDiff_iter_le`), at momenta of size `≥ |θ_p|/2`; for smaller `|p|`
by the values of `f` at the `e + 2` shifts. Both shell sums are `O((c₀/N)^e) = O(R^{-e})`.

Searched (pin `d13f23b7`): no lattice Green function, no discrete Fourier decay estimate
(`Mathlib/Analysis/Fourier/FiniteAbelian` has Pontryagin duality and orthogonality only). The
carrier's `Model/LatticeGreenFunction` is the exponential decay of the massive propagator
`(L + m²)⁻¹`, not the massless kernels here; `Fourier/AddCircleMulti/SingularDecay` is the
continuum-torus analogue (Fourier
coefficients of a function with a power singularity), `Fourier/SampledDecay` the smooth sampled
case; `Fourier/FiniteAbelian/{Torus,Bloch}` give the characters and the Bloch calculus.
-/

@[expose] public section

noncomputable section

open Finset Real fwdDiff
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

/-! ### The lattice Laplace symbol -/

/-- **`ε` is `2πℤ^ι`-periodic.** -/
theorem latticeLaplaceSymbol_add_two_pi_mul_intCast (θ : ι → ℝ) (n : ι → ℤ) :
    latticeLaplaceSymbol (θ + fun μ ↦ 2 * π * n μ) = latticeLaplaceSymbol θ := by
  unfold latticeLaplaceSymbol
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Pi.add_apply]
  rw [show (θ μ + 2 * π * n μ) / 2 = θ μ / 2 + (n μ : ℤ) * π by ring, sin_add_int_mul_pi,
    ← sq_abs, abs_mul, abs_neg_one_zpow, one_mul, sq_abs]

@[simp]
theorem latticeLaplaceSymbol_zero : latticeLaplaceSymbol (0 : ι → ℝ) = 0 := by
  simp [latticeLaplaceSymbol]

/-- The scalar case of `mul_norm_sq_le_latticeLaplaceSymbol`. -/
theorem mul_sq_le_four_mul_sin_sq {t : ℝ} (ht : |t| ≤ 3 * π / 2) :
    4 / (9 * π ^ 2) * t ^ 2 ≤ 4 * sin (t / 2) ^ 2 := by
  have hπ := pi_pos
  set u := |t| / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 3 * π / 4 := by rw [hu]; linarith
  have habs : |sin (t / 2)| = sin u := by
    have hsu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)
    rcases abs_choice t with h | h
    · have : t / 2 = u := by rw [hu, h]
      rw [this, abs_of_nonneg hsu]
    · have : t / 2 = -u := by rw [hu, h]; ring
      rw [this, sin_neg, abs_neg, abs_of_nonneg hsu]
  have hsin : 2 * u / (3 * π) ≤ sin u := by
    rcases le_or_gt u (π / 2) with h | h
    · have hj := mul_le_sin hu0 h
      have h3 : 2 * u / (3 * π) ≤ 2 * u / π :=
        div_le_div_of_nonneg_left (by positivity) hπ (by linarith)
      have h4 : 2 / π * u = 2 * u / π := by ring
      linarith
    · have h1 : 0 ≤ π - u := by linarith
      have h2 : π - u ≤ π / 2 := by linarith
      have hj := mul_le_sin h1 h2
      rw [sin_pi_sub] at hj
      have h3 : 2 / π * (π / 4) ≤ 2 / π * (π - u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 2 / π * (π / 4) = 1 / 2 := by field_simp; ring
      have h5 : 2 * u / (3 * π) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
  have hsq : (2 * u / (3 * π)) ^ 2 ≤ sin (t / 2) ^ 2 := by
    rw [← sq_abs (sin (t / 2)), habs]
    exact pow_le_pow_left₀ (by positivity) hsin 2
  have ht2 : t ^ 2 = (2 * u) ^ 2 := by rw [hu, mul_div_cancel₀ _ two_ne_zero, sq_abs]
  rw [ht2]
  have : 4 / (9 * π ^ 2) * (2 * u) ^ 2 = 4 * (2 * u / (3 * π)) ^ 2 := by
    field_simp
    ring
  rw [this]
  linarith

/-- **`ε` is comparable to `‖θ‖²` on the ball `‖θ‖ ≤ 3π/2`** (sup norm), beyond the Brillouin
zone: `(4/(9π²)) ‖θ‖² ≤ ε(θ)`. -/
theorem mul_norm_sq_le_latticeLaplaceSymbol {θ : ι → ℝ} (hθ : ‖θ‖ ≤ 3 * π / 2) :
    4 / (9 * π ^ 2) * ‖θ‖ ^ 2 ≤ latticeLaplaceSymbol θ := by
  have hπ := pi_pos
  have hε := latticeLaplaceSymbol_nonneg θ
  have hcoord : ∀ μ, |θ μ| ≤ √(9 * π ^ 2 / 4 * latticeLaplaceSymbol θ) := fun μ ↦ by
    have h1 := mul_sq_le_four_mul_sin_sq ((Real.norm_eq_abs _ ▸ norm_le_pi_norm θ μ).trans hθ)
    have h2 : 4 * sin (θ μ / 2) ^ 2 ≤ latticeLaplaceSymbol θ :=
      Finset.single_le_sum (f := fun μ ↦ 4 * sin (θ μ / 2) ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ μ)
    refine Real.abs_le_sqrt ?_
    have h3 : θ μ ^ 2 = 9 * π ^ 2 / 4 * (4 / (9 * π ^ 2) * θ μ ^ 2) := by field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hn : ‖θ‖ ≤ √(9 * π ^ 2 / 4 * latticeLaplaceSymbol θ) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun μ ↦ by
      rw [Real.norm_eq_abs]; exact hcoord μ
  have hn2 := pow_le_pow_left₀ (norm_nonneg θ) hn 2
  rw [Real.sq_sqrt (by positivity)] at hn2
  have : 4 / (9 * π ^ 2) * (9 * π ^ 2 / 4 * latticeLaplaceSymbol θ) = latticeLaplaceSymbol θ := by
    field_simp
  calc 4 / (9 * π ^ 2) * ‖θ‖ ^ 2 ≤ 4 / (9 * π ^ 2) * (9 * π ^ 2 / 4 * latticeLaplaceSymbol θ) :=
        mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = latticeLaplaceSymbol θ := this

/-- `ε` vanishes to order `2` at `0`: `ε(0) = 0` and `Dε(0) = 0` (`0` is a minimum). -/
theorem iteratedFDeriv_latticeLaplaceSymbol_zero_eq_zero {i : ℕ} (hi : i < 2) :
    iteratedFDeriv ℝ i (latticeLaplaceSymbol (ι := ι)) 0 = 0 := by
  interval_cases i
  · ext m
    simp [iteratedFDeriv_zero_apply]
  · have hmin : IsLocalMin (latticeLaplaceSymbol (ι := ι)) 0 :=
      Filter.Eventually.of_forall fun θ ↦ by
        rw [latticeLaplaceSymbol_zero]; exact latticeLaplaceSymbol_nonneg θ
    ext m
    simp [iteratedFDeriv_one_apply, hmin.fderiv_eq_zero]

/-! ### Symbol estimates for `P / ε` -/

/-- **The symbol estimates for `P / ε`**: if `P` is smooth and vanishes to order `k` at `0`, then
for every `m` there is `C` with `‖Dʲ (P/ε)(θ)‖ ≤ C ‖θ‖^(k - 2 - j)` for `j ≤ m` and
`0 < ‖θ‖ ≤ 3π/2` (sup norm). -/
theorem exists_norm_iteratedFDeriv_div_latticeLaplaceSymbol_le {P : (ι → ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) {k : ℕ} (hk : ∀ i < k, iteratedFDeriv ℝ i P 0 = 0) (m : ℕ) :
    ∃ C, ∀ j ≤ m, ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 →
      ‖iteratedFDeriv ℝ j (fun θ ↦ P θ / latticeLaplaceSymbol θ) θ‖ ≤
        C * ‖θ‖ ^ ((k : ℤ) - 2 - j) := by
  have hπ := pi_pos
  have hεc : ContDiff ℝ ∞ (latticeLaplaceSymbol (ι := ι)) := by
    unfold latticeLaplaceSymbol
    fun_prop
  obtain ⟨KP, hKP⟩ := exists_norm_iteratedFDeriv_le_zpow_of_eq_zero hP hk m (3 * π / 2)
  obtain ⟨Kε, hKε⟩ := exists_norm_iteratedFDeriv_le_zpow_of_eq_zero (a := 2)
    hεc (fun i hi ↦
      iteratedFDeriv_latticeLaplaceSymbol_zero_eq_zero hi) m (3 * π / 2)
  set F : (ι → ℝ) → ℂ := fun θ ↦ (latticeLaplaceSymbol θ : ℂ) with hF
  set W : Set (ι → ℝ) := {θ | latticeLaplaceSymbol θ ≠ 0} with hW
  have hWo : IsOpen W := isOpen_ne_fun
    hεc.continuous continuous_const
  have hFc : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hεc
  have hFW : ∀ θ ∈ W, F θ ≠ 0 := fun θ hθ ↦ Complex.ofReal_ne_zero.2 hθ
  have hnormF : ∀ i θ, ‖iteratedFDeriv ℝ i F θ‖ =
      ‖iteratedFDeriv ℝ i (latticeLaplaceSymbol (ι := ι)) θ‖ := fun i θ ↦
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      hεc.contDiffAt (by exact_mod_cast le_top)
  set A : ℝ := max (max 1 Kε) (9 * π ^ 2 / 4) with hA
  have hA1 : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  set Cinv : ℝ := (m.factorial : ℝ) * m.factorial * A ^ (2 * m + 1) with hCinv
  -- the inverse of `ε` has order `-2`
  have hinv : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → θ ∈ W ∧ ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun θ ↦ (F θ)⁻¹) θ‖ ≤ Cinv * ‖θ‖ ^ ((-2 : ℤ) - i) := by
    intro θ hθ0 hθρ
    have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
    have hlow := mul_norm_sq_le_latticeLaplaceSymbol hθρ
    have hεpos : 0 < latticeLaplaceSymbol θ := lt_of_lt_of_le (by positivity) hlow
    have hθW : θ ∈ W := hεpos.ne'
    refine ⟨hθW, fun i hi ↦ ?_⟩
    have hD : ∀ i', 1 ≤ i' → i' ≤ i →
        ‖iteratedFDeriv ℝ i' F θ‖ ≤ A * ‖θ‖ ^ ((2 : ℤ) - i') := fun i' _ hi' ↦ by
      rw [hnormF]
      refine (hKε i' (hi'.trans hi) θ hθ0 hθρ).trans ?_
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
        (by positivity)
    have hI : ‖(F θ)⁻¹‖ ≤ A * ‖θ‖ ^ (-(2 : ℤ)) := by
      rw [hF, norm_inv, Complex.norm_real, Real.norm_of_nonneg hεpos.le, zpow_neg,
        zpow_ofNat]
      rw [inv_le_iff_one_le_mul₀ hεpos]
      have h9 : 9 * π ^ 2 / 4 ≤ A := le_max_right _ _
      calc (1 : ℝ) = 9 * π ^ 2 / 4 * (‖θ‖ ^ 2)⁻¹ * (4 / (9 * π ^ 2) * ‖θ‖ ^ 2) := by
            field_simp
        _ ≤ A * (‖θ‖ ^ 2)⁻¹ * latticeLaplaceSymbol θ := by gcongr
    have h := norm_iteratedFDeriv_inv_le_zpow hWo (hFc.of_le (by exact_mod_cast le_top)).contDiffOn
      hFW hθW ht hA1 hD hI
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hCinv]
    have hfi : (i.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hi
    gcongr
  refine ⟨2 ^ m * (KP * Cinv), fun j hj θ hθ0 hθρ ↦ ?_⟩
  obtain ⟨hθW, hI⟩ := hinv θ hθ0 hθρ
  have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
  have hfun : (fun θ ↦ P θ / latticeLaplaceSymbol θ) = fun θ ↦ P θ * (F θ)⁻¹ := by
    funext θ; rw [div_eq_mul_inv]
  have hinvW : ContDiffOn ℝ ∞ (fun θ ↦ (F θ)⁻¹) W := hFc.contDiffOn.inv hFW
  have h := norm_iteratedFDeriv_mul_le_of_le_zpow (𝕜 := ℝ) hWo hP.contDiffOn hinvW hθW
    (n := j) (by exact_mod_cast le_top) ht (α := k) (β := -2)
    (fun i hi ↦ hKP i (hi.trans hj) θ hθ0 hθρ) (fun i hi ↦ hI i (hi.trans hj))
  rw [hfun]
  have hKP0 : 0 ≤ KP := by
    have := hKP 0 (Nat.zero_le _) θ hθ0 hθρ
    have hz : 0 < ‖θ‖ ^ ((k : ℤ) - (0 : ℕ)) := zpow_pos ht _
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) hz
  have hCinv0 : 0 ≤ Cinv := by positivity
  calc _ ≤ 2 ^ j * (KP * Cinv) * ‖θ‖ ^ ((k : ℤ) + -2 - j) := h
    _ ≤ 2 ^ m * (KP * Cinv) * ‖θ‖ ^ ((k : ℤ) - 2 - j) := by
        rw [show (k : ℤ) + -2 - j = (k : ℤ) - 2 - j by ring]
        gcongr
        norm_num

/-- **The spectral cutoff `1 - χ(ε/s²)` has order `0`, uniformly in `s`**: for a smooth `χ` with
`χ = 1` on `[0, 1/4]` and `χ = 0` on `[1, ∞)`, and every `m`, there is `C` with
`‖Dʲ (1 - χ(ε/s²))(θ)‖ ≤ C ‖θ‖^(-j)` for `j ≤ m`, `0 < ‖θ‖ ≤ 3π/2` and every `s > 0`. -/
theorem exists_norm_iteratedFDeriv_one_sub_cutoff_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ t, 0 ≤ t → t ≤ 1 / 4 → χ t = 1) (hχ0 : ∀ t, 1 ≤ t → χ t = 0) (m : ℕ) :
    ∃ C, ∀ s : ℝ, 0 < s → ∀ j ≤ m, ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 →
      ‖iteratedFDeriv ℝ j (fun θ ↦ 1 - χ (latticeLaplaceSymbol θ / s ^ 2)) θ‖ ≤
        C * ‖θ‖ ^ (-(j : ℤ)) := by
  have hπ := pi_pos
  have hεc : ContDiff ℝ ∞ (latticeLaplaceSymbol (ι := ι)) := by
    unfold latticeLaplaceSymbol
    fun_prop
  obtain ⟨Kε, hKε⟩ := exists_norm_iteratedFDeriv_le_zpow_of_eq_zero (a := 2) hεc
    (fun i hi ↦ iteratedFDeriv_latticeLaplaceSymbol_zero_eq_zero hi) m (3 * π / 2)
  obtain ⟨Cχ, hCχ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_iteratedFDeriv
    (N := m) isOpen_univ (hχ.of_le (by exact_mod_cast le_top)).contDiffOn (Set.subset_univ _)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0 (Nat.zero_le _) 0 ⟨le_rfl, zero_le_one⟩)
  set A : ℝ := max 1 (Kε * (9 * π ^ 2 / 4)) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  refine ⟨max (1 + Cχ) (m.factorial * Cχ * A ^ m), fun s hs j hj θ hθ0 hθρ ↦ ?_⟩
  have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
  set F : (ι → ℝ) → ℝ := fun θ ↦ latticeLaplaceSymbol θ / s ^ 2 with hF
  have hFc : ContDiff ℝ ∞ F := hεc.div_const _
  have hF0 : ∀ θ, 0 ≤ F θ := fun θ ↦ div_nonneg (latticeLaplaceSymbol_nonneg θ) (by positivity)
  have hwc : ContDiff ℝ ∞ (fun θ ↦ 1 - χ (F θ)) := contDiff_const.sub (hχ.comp hFc)
  have hC0 : 0 ≤ max (1 + Cχ) (m.factorial * Cχ * A ^ m) := (by linarith : (0 : ℝ) ≤ 1 + Cχ).trans
    (le_max_left _ _)
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · -- order zero
    subst hj0
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    refine le_trans ?_ (le_max_left _ _)
    have hχb : ‖χ (F θ)‖ ≤ Cχ := by
      rcases le_or_gt (F θ) 1 with h | h
      · have := hCχ 0 (Nat.zero_le _) (F θ) ⟨hF0 θ, h⟩
        rwa [norm_iteratedFDeriv_zero] at this
      · rw [hχ0 _ h.le, norm_zero]; exact hCχ0
    calc ‖1 - χ (F θ)‖ ≤ ‖(1 : ℝ)‖ + ‖χ (F θ)‖ := norm_sub_le _ _
      _ ≤ 1 + Cχ := by rw [norm_one]; linarith
  have hjne : j ≠ 0 := hj0.ne'
  rcases lt_or_ge (F θ) (1 / 4) with hlt | hge
  · -- `χ ∘ F = 1` near `θ`
    have hev : (fun θ ↦ 1 - χ (F θ)) =ᶠ[nhds θ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hFc.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds hlt] with y hy
      rw [hχ1 _ (hF0 y) (le_of_lt hy), sub_self]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hjne, Pi.zero_apply,
      norm_zero]
    exact mul_nonneg hC0 (zpow_pos ht _).le
  rcases lt_or_ge 1 (F θ) with hgt | hle
  · -- `χ ∘ F = 0` near `θ`
    have hev : (fun θ ↦ 1 - χ (F θ)) =ᶠ[nhds θ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(hFc.continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds hgt] with y hy
      rw [hχ0 _ (le_of_lt hy), sub_zero]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hjne, Pi.zero_apply,
      norm_zero]
    exact mul_nonneg hC0 (zpow_pos ht _).le
  -- the transition region `1/4 ≤ ε/s² ≤ 1`: Faà di Bruno
  have hlow := mul_norm_sq_le_latticeLaplaceSymbol hθρ
  have hεs : latticeLaplaceSymbol θ ≤ s ^ 2 := by
    rw [hF] at hle; dsimp only at hle
    rwa [div_le_one (by positivity)] at hle
  have hDF : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i F θ‖ ≤ (A / ‖θ‖) ^ i := by
    intro i hi1 hij
    have hFfun : F = fun θ ↦ (s ^ 2)⁻¹ • latticeLaplaceSymbol θ := by
      funext y; simp only [hF, smul_eq_mul]; rw [div_eq_inv_mul]
    rw [hFfun, iteratedFDeriv_const_smul_apply' (hεc.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hK := hKε i (hij.trans hj) θ hθ0 hθρ
    have hs2 : (s ^ 2)⁻¹ ≤ 9 * π ^ 2 / 4 * (‖θ‖ ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc (1 : ℝ) = 9 * π ^ 2 / 4 * (‖θ‖ ^ 2)⁻¹ * (4 / (9 * π ^ 2) * ‖θ‖ ^ 2) := by field_simp
        _ ≤ 9 * π ^ 2 / 4 * (‖θ‖ ^ 2)⁻¹ * s ^ 2 := by gcongr; linarith
    have hKε0 : 0 ≤ Kε := by
      have := (norm_nonneg _).trans hK
      exact nonneg_of_mul_nonneg_left this (zpow_pos ht _)
    have hz : ‖θ‖ ^ ((2 : ℕ) - (i : ℤ)) = ‖θ‖ ^ 2 * (‖θ‖ ^ i)⁻¹ := by
      rw [zpow_sub₀ ht.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [hz] at hK
    calc (s ^ 2)⁻¹ * ‖iteratedFDeriv ℝ i latticeLaplaceSymbol θ‖
        ≤ (9 * π ^ 2 / 4 * (‖θ‖ ^ 2)⁻¹) * (Kε * (‖θ‖ ^ 2 * (‖θ‖ ^ i)⁻¹)) :=
          mul_le_mul hs2 hK (norm_nonneg _) (by positivity)
      _ = Kε * (9 * π ^ 2 / 4) * (‖θ‖ ^ i)⁻¹ := by field_simp
      _ ≤ A ^ i * (‖θ‖ ^ i)⁻¹ := by
          gcongr
          exact (le_max_right _ _).trans (le_self_pow₀ hA1 (by omega))
      _ = (A / ‖θ‖) ^ i := by rw [div_pow, div_eq_mul_inv]
  have hCF : ∀ i ≤ j, ‖iteratedFDeriv ℝ i χ (F θ)‖ ≤ Cχ := fun i hi ↦
    hCχ i (hi.trans hj) (F θ) ⟨hF0 θ, hle⟩
  have hfdb := norm_iteratedFDeriv_comp_le hχ hFc (n := j) (by exact_mod_cast le_top) θ hCF hDF
  have hsub := norm_iteratedFDeriv_sub_le (𝕜 := ℝ) (f := fun _ : ι → ℝ ↦ (1 : ℝ))
    (g := fun θ ↦ χ (F θ)) (x := θ) (n := j) contDiff_const.contDiffAt
    ((hχ.comp hFc).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [iteratedFDeriv_const_of_ne hjne, Pi.zero_apply, norm_zero, zero_add] at hsub
  refine hsub.trans ((hfdb.trans ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (zpow_pos ht _).le))
  rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hfi : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
  have hAj : A ^ j ≤ A ^ m := pow_le_pow_right₀ hA1 hj
  calc (j.factorial : ℝ) * Cχ * (A ^ j * (‖θ‖ ^ j)⁻¹)
      ≤ m.factorial * Cχ * (A ^ m * (‖θ‖ ^ j)⁻¹) := by gcongr
    _ = m.factorial * Cχ * A ^ m * (‖θ‖ ^ j)⁻¹ := by ring

/-! ### Forward differences by their shifts -/

/-- `‖Δ_c^m f(p)‖ ≤ ∑_{j ≤ m} (m choose j) ‖f(p + j c)‖`. -/
theorem norm_fwdDiff_iter_le_sum_choose_mul_norm {M G : Type*} [AddCommMonoid M]
    [SeminormedAddCommGroup G] (f : M → G) (c : M) (m : ℕ) (p : M) :
    ‖Δ_[c]^[m] f p‖ ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ‖f (p + j • c)‖ := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_zsmul_le _ _).trans ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Int.norm_natCast]

/-! ### Fourier analysis on the torus: summation by parts -/

namespace ZMod

variable [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **Translating the momentum** multiplies a trigonometric sum by `\bar e_c(x)`:
`∑_p e_p(x) f(p + c) = \bar e_c(x) ∑_p e_p(x) f(p)`. -/
theorem sum_torusChar_mul_comp_add (f : (ι → ZMod N) → ℂ) (x c : ι → ZMod N) :
    ∑ p, torusChar N p x * f (p + c) = star (torusChar N c x) * ∑ p, torusChar N p x * f p := by
  rw [← Equiv.sum_comp (Equiv.subRight c) (fun p ↦ torusChar N p x * f (p + c)), mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [sub_eq_add_neg, torusChar_add_left, ← star_torusChar]
  ring

/-- **Summation by parts on the torus**: `∑_p e_p(x) Δ_c^m f(p) = (\bar e_c(x) - 1)^m
∑_p e_p(x) f(p)`. -/
theorem sum_torusChar_mul_fwdDiff_iter (f : (ι → ZMod N) → ℂ) (x c : ι → ZMod N) (m : ℕ) :
    ∑ p, torusChar N p x * Δ_[c]^[m] f p =
      (star (torusChar N c x) - 1) ^ m * ∑ p, torusChar N p x * f p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm _ (star (torusChar N c x) - 1),
      mul_assoc, ← ih]
    simp only [fwdDiff, mul_sub, sum_sub_distrib, sum_torusChar_mul_comp_add, sub_mul, one_mul]

/-- **The summation-by-parts bound**: if `|e_c(x) - 1| ≥ 1`, then
`|∑_p e_p(x) f(p)| ≤ ∑_p |Δ_c^m f(p)|`. -/
theorem norm_sum_torusChar_mul_le_sum_norm_fwdDiff_iter (f : (ι → ZMod N) → ℂ)
    {x c : ι → ZMod N} (hc : 1 ≤ ‖torusChar N c x - 1‖) (m : ℕ) :
    ‖∑ p, torusChar N p x * f p‖ ≤ ∑ p, ‖Δ_[c]^[m] f p‖ := by
  have h := congrArg norm (sum_torusChar_mul_fwdDiff_iter f x c m)
  rw [norm_mul, norm_pow] at h
  have hs : ‖star (torusChar N c x) - 1‖ = ‖torusChar N c x - 1‖ := by
    rw [← norm_star, star_sub, star_star, star_one]
  rw [hs] at h
  calc ‖∑ p, torusChar N p x * f p‖ ≤
        ‖torusChar N c x - 1‖ ^ m * ‖∑ p, torusChar N p x * f p‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hc)
    _ = ‖∑ p, torusChar N p x * Δ_[c]^[m] f p‖ := h.symm
    _ ≤ ∑ p, ‖torusChar N p x * Δ_[c]^[m] f p‖ := norm_sum_le _ _
    _ = ∑ p, ‖Δ_[c]^[m] f p‖ := by simp [norm_torusChar]

/-- The character of a shift along one coordinate: `e_{c e_ν}(x) = e^{2πi c x_ν / N}`. -/
theorem torusChar_single (ν : ι) (c : ZMod N) (x : ι → ZMod N) :
    torusChar N (Pi.single ν c) x = ((AddChar.zmod N c (x ν) : Circle) : ℂ) := by
  rw [torusChar, Fintype.prod_eq_single ν fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ],
    Pi.single_eq_same]

/-- **The good shift**: for `R = |x_ν| ≥ 1` (centred representative) and `c₀ = ⌊N / (2R)⌋`, the
character of `c = c₀ e_ν` at `x` is at distance `≥ 1` from `1`. -/
theorem one_le_norm_torusChar_single_sub_one {x : ι → ZMod N} {ν : ι}
    (hR : 1 ≤ (x ν).valMinAbs.natAbs) :
    1 ≤ ‖torusChar N (Pi.single ν ((N / (2 * (x ν).valMinAbs.natAbs) : ℕ) : ZMod N)) x - 1‖ := by
  set R := (x ν).valMinAbs.natAbs with hRdef
  set c₀ := N / (2 * R) with hc₀
  have hπ := pi_pos
  have hR2 : 2 * R ≤ N := by
    have := natAbs_valMinAbs_le (x ν)
    omega
  have hc1 : 1 ≤ c₀ := (Nat.one_le_div_iff (by omega)).2 hR2
  have hle : 2 * R * c₀ ≤ N := Nat.mul_div_le N (2 * R)
  have hlt : N < 2 * R * (c₀ + 1) := by
    have h1 := Nat.div_add_mod N (2 * R)
    have h2 := Nat.mod_lt N (show 0 < 2 * R by omega)
    rw [← hc₀] at h1
    nlinarith
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hleR : (2 * R * c₀ : ℝ) ≤ N := by exact_mod_cast hle
  have hltR : (N : ℝ) < 4 * R * c₀ := by
    have : N < 4 * R * c₀ := by nlinarith
    exact_mod_cast this
  rw [torusChar_single, show ((c₀ : ℕ) : ZMod N) = (((c₀ : ℤ)) : ZMod N) by simp]
  conv_rhs => rw [← coe_valMinAbs (x ν)]
  rw [AddChar.zmod_intCast, Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one,
    norm_mul, Real.norm_two, Real.norm_eq_abs]
  set u : ℝ := π * c₀ * R / N with hu
  have hu1 : π / 4 < u := by
    rw [hu, lt_div_iff₀ hN]
    nlinarith
  have hu2 : u ≤ π / 2 := by
    rw [hu, div_le_iff₀ hN]
    nlinarith
  have hsin : 1 / 2 < sin u := by
    have hj := mul_le_sin (by linarith) hu2
    have : 2 / π * (π / 4) < 2 / π * u := mul_lt_mul_of_pos_left hu1 (by positivity)
    have h4 : 2 / π * (π / 4) = 1 / 2 := by field_simp; ring
    linarith
  have harg : |sin (2 * π * ((c₀ : ℤ) * (x ν).valMinAbs / N) / 2)| = sin u := by
    have hx : ((x ν).valMinAbs : ℝ) = R ∨ ((x ν).valMinAbs : ℝ) = -R := by
      rcases Int.natAbs_eq (x ν).valMinAbs with h | h
      · exact Or.inl ((congrArg (Int.cast : ℤ → ℝ) h).trans (Int.cast_natCast R))
      · exact Or.inr ((congrArg (Int.cast : ℤ → ℝ) h).trans
          (by rw [Int.cast_neg, Int.cast_natCast]))
    have hpos : 0 ≤ sin u := (by linarith : (0 : ℝ) ≤ sin u)
    rcases hx with h | h
    · rw [show 2 * π * ((c₀ : ℤ) * (x ν).valMinAbs / N : ℝ) / 2 = u by
        rw [hu]; push_cast [h]; ring, abs_of_nonneg hpos]
    · rw [show 2 * π * ((c₀ : ℤ) * (x ν).valMinAbs / N : ℝ) / 2 = -u by
        rw [hu]; push_cast [h]; ring, sin_neg, abs_neg, abs_of_nonneg hpos]
  push_cast at harg ⊢
  rw [harg]
  linarith

/-! ### Shell sums on the torus -/

/-- At most `2R + 1` residues have a centred representative of absolute value `≤ R`. -/
theorem card_filter_natAbs_valMinAbs_le (j : ℕ) :
    #{a : ZMod N | a.valMinAbs.natAbs ≤ j} ≤ 2 * j + 1 := by
  have hmaps : ∀ a ∈ ({a : ZMod N | a.valMinAbs.natAbs ≤ j} : Finset (ZMod N)),
      a.valMinAbs ∈ Finset.Icc (-(j : ℤ)) j := fun a ha ↦ by
    rw [mem_filter] at ha
    rw [Finset.mem_Icc]
    omega
  have h := Finset.card_le_card_of_injOn _ hmaps fun a _ b _ hab ↦ valMinAbs_inj.1 hab
  rw [Int.card_Icc] at h
  omega

/-- At most one residue has a given centred representative. -/
theorem card_filter_valMinAbs_eq_le (s : ℤ) : #{a : ZMod N | a.valMinAbs = s} ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb ↦ by
    rw [mem_filter] at ha hb
    exact valMinAbs_inj.1 (ha.2.trans hb.2.symm)

/-- **The sphere of the sup-norm torus distance**: at most `2d (2j+1)^(d-1)` points lie at
distance `j ≥ 1` from `0`. -/
theorem card_filter_torusSupDist_eq_le {j : ℕ} (hj : 1 ≤ j) :
    #{p : ι → ZMod N | torusSupDist p 0 = j} ≤
      2 * Fintype.card ι * (2 * j + 1) ^ (Fintype.card ι - 1) := by
  classical
  set B : ι → ℤ → Finset (ι → ZMod N) := fun μ s ↦
    Fintype.piFinset fun ν ↦ if ν = μ then ({a : ZMod N | a.valMinAbs = s} : Finset (ZMod N))
      else ({a : ZMod N | a.valMinAbs.natAbs ≤ j} : Finset (ZMod N)) with hB
  have hsub : ({p : ι → ZMod N | torusSupDist p 0 = j} : Finset (ι → ZMod N)) ⊆
      univ.biUnion fun μ ↦ ({(j : ℤ), -(j : ℤ)} : Finset ℤ).biUnion fun s ↦ B μ s := by
    intro p hp
    rw [mem_filter] at hp
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : torusSupDist p 0 = 0 := by simp [torusSupDist]
      omega
    obtain ⟨μ, hμ⟩ := exists_eq_torusSupDist p 0
    simp only [Pi.zero_apply, sub_zero] at hμ
    rw [hp.2] at hμ
    have hall : ∀ ν, (p ν).valMinAbs.natAbs ≤ j := fun ν ↦ by
      have := natAbs_valMinAbs_le_torusSupDist p 0 ν
      simpa [hp.2] using this
    refine mem_biUnion.2 ⟨μ, mem_univ _, mem_biUnion.2 ⟨(p μ).valMinAbs, ?_, ?_⟩⟩
    · rcases Int.natAbs_eq (p μ).valMinAbs with h | h <;> rw [h, hμ] <;> simp
    · refine Fintype.mem_piFinset.2 fun ν ↦ ?_
      split_ifs with hν
      · subst hν; simp
      · simp [hall ν]
  have hcardB : ∀ μ s, #(B μ s) ≤ (2 * j + 1) ^ (Fintype.card ι - 1) := by
    intro μ s
    rw [hB, Fintype.card_piFinset]
    calc ∏ ν, #(if ν = μ then ({a : ZMod N | a.valMinAbs = s} : Finset (ZMod N))
            else ({a : ZMod N | a.valMinAbs.natAbs ≤ j} : Finset (ZMod N)))
        ≤ ∏ ν, (if ν = μ then 1 else 2 * j + 1) := by
          refine prod_le_prod fun ν _ ↦ ?_
          split_ifs
          · exact card_filter_valMinAbs_eq_le s
          · exact card_filter_natAbs_valMinAbs_le j
      _ = (2 * j + 1) ^ (Fintype.card ι - 1) := by
          rw [prod_ite, prod_const_one, one_mul, prod_const, filter_ne' univ μ,
            card_erase_of_mem (mem_univ _), card_univ]
  calc #({p : ι → ZMod N | torusSupDist p 0 = j} : Finset (ι → ZMod N))
      ≤ #(univ.biUnion fun μ ↦ ({(j : ℤ), -(j : ℤ)} : Finset ℤ).biUnion fun s ↦ B μ s) :=
        card_le_card hsub
    _ ≤ ∑ μ, #(({(j : ℤ), -(j : ℤ)} : Finset ℤ).biUnion fun s ↦ B μ s) := card_biUnion_le
    _ ≤ ∑ _μ : ι, 2 * (2 * j + 1) ^ (Fintype.card ι - 1) := by
        refine sum_le_sum fun μ _ ↦ card_biUnion_le.trans ?_
        calc ∑ s ∈ ({(j : ℤ), -(j : ℤ)} : Finset ℤ), #(B μ s)
            ≤ ∑ _s ∈ ({(j : ℤ), -(j : ℤ)} : Finset ℤ), (2 * j + 1) ^ (Fintype.card ι - 1) :=
              sum_le_sum fun s _ ↦ hcardB μ s
          _ ≤ 2 * (2 * j + 1) ^ (Fintype.card ι - 1) := by
              rw [sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (card_le_two)
    _ = 2 * Fintype.card ι * (2 * j + 1) ^ (Fintype.card ι - 1) := by
        rw [sum_const, card_univ, smul_eq_mul]; ring

omit [DecidableEq ι] [NeZero N] in
theorem torusSupDist_eq_zero_of_isEmpty [IsEmpty ι] (p : ι → ZMod N) : torusSupDist p 0 = 0 := by
  simp [torusSupDist, Finset.univ_eq_empty]

/-- **Near shell sums**: for `β + d ≥ 1`, `∑_{0 < |q| ≤ A} |q|^β ≤ 2d 3^(d-1) A^(β+d)`, `|q|` the
sup-norm torus distance to `0`. -/
theorem sum_filter_torusSupDist_le_zpow_le {β : ℤ} (hβ : 1 ≤ β + Fintype.card ι) (A : ℕ) :
    ∑ q ∈ ({q : ι → ZMod N | 0 < torusSupDist q 0 ∧ torusSupDist q 0 ≤ A} : Finset _),
        (torusSupDist q 0 : ℝ) ^ β ≤
      2 * Fintype.card ι * 3 ^ (Fintype.card ι - 1) * (A : ℝ) ^ (β + Fintype.card ι) := by
  set d := Fintype.card ι with hd
  set S := ({q : ι → ZMod N | 0 < torusSupDist q 0 ∧ torusSupDist q 0 ≤ A} : Finset _) with hS
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hd0
    have hS0 : S = ∅ := by
      ext q; simp [hS, torusSupDist_eq_zero_of_isEmpty]
    rw [hS0, sum_empty, hd0]; simp
  have hmaps : ∀ q ∈ S, torusSupDist q 0 ∈ Icc 1 A := fun q hq ↦ by
    rw [hS, mem_filter] at hq; exact mem_Icc.2 ⟨hq.2.1, hq.2.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have he : 0 ≤ β + d - 1 := by omega
  have hfib : ∀ j ∈ Icc 1 A, ∑ q ∈ S with torusSupDist q 0 = j, (torusSupDist q 0 : ℝ) ^ β ≤
      2 * d * 3 ^ (d - 1) * (A : ℝ) ^ (β + d - 1) := by
    intro j hj
    obtain ⟨hj1, hjA⟩ := mem_Icc.1 hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjpos : (0 : ℝ) < j := by linarith
    rw [sum_congr rfl fun q hq ↦ by rw [(mem_filter.1 hq).2], sum_const, nsmul_eq_mul]
    have hcard : (#{q ∈ S | torusSupDist q 0 = j} : ℝ) ≤ 2 * d * (3 * j : ℝ) ^ (d - 1) := by
      have h1 : #{q ∈ S | torusSupDist q 0 = j} ≤ #{q : ι → ZMod N | torusSupDist q 0 = j} :=
        card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩
      have h2 := card_filter_torusSupDist_eq_le (N := N) (ι := ι) hj1
      have h3 : ((2 * d * (2 * j + 1) ^ (d - 1) : ℕ) : ℝ) ≤ 2 * d * (3 * j : ℝ) ^ (d - 1) := by
        push_cast
        gcongr
        linarith
      exact (Nat.cast_le.2 (h1.trans h2)).trans h3
    have hpow : (3 * j : ℝ) ^ (d - 1) * (j : ℝ) ^ β = 3 ^ (d - 1) * (j : ℝ) ^ (β + d - 1) := by
      rw [mul_pow, mul_assoc, ← zpow_natCast (j : ℝ), ← zpow_add₀ hjpos.ne', Nat.cast_sub hd0]
      congr 2
      push_cast
      ring
    calc (#{q ∈ S | torusSupDist q 0 = j} : ℝ) * (j : ℝ) ^ β
        ≤ 2 * d * (3 * j : ℝ) ^ (d - 1) * (j : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hcard (zpow_pos hjpos _).le
      _ = 2 * d * 3 ^ (d - 1) * (j : ℝ) ^ (β + d - 1) := by rw [mul_assoc, hpow]; ring
      _ ≤ 2 * d * 3 ^ (d - 1) * (A : ℝ) ^ (β + d - 1) := by
          gcongr
          · exact zpow_le_zpow_left₀ he hjpos.le (by exact_mod_cast hjA)
  refine (sum_le_sum hfib).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA; rw [Nat.cast_zero, zero_zpow (β + d) (by omega)]; simp
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hAA : (A : ℝ) * (A : ℝ) ^ (β + d - 1) = (A : ℝ) ^ (β + d) := by
    rw [← zpow_one_add₀ hApos.ne']; ring_nf
  refine le_of_eq ?_
  rw [← hAA]
  ring

/-- **Far shell sums**: for `β + d ≤ -1` and `A ≥ 1`, `∑_{|q| ≥ A} |q|^β ≤ 4d 3^(d-1) A^(β+d)`. -/
theorem sum_filter_le_torusSupDist_zpow_le {β : ℤ} (hβ : β + Fintype.card ι ≤ -1) {A : ℕ}
    (hA : 1 ≤ A) :
    ∑ q ∈ ({q : ι → ZMod N | A ≤ torusSupDist q 0} : Finset _), (torusSupDist q 0 : ℝ) ^ β ≤
      4 * Fintype.card ι * 3 ^ (Fintype.card ι - 1) * (A : ℝ) ^ (β + Fintype.card ι) := by
  set d := Fintype.card ι with hd
  set S := ({q : ι → ZMod N | A ≤ torusSupDist q 0} : Finset _) with hS
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hd0
    have hS0 : S = ∅ := by
      ext q; simp only [hS, mem_filter, mem_univ, true_and, torusSupDist_eq_zero_of_isEmpty]
      simp only [Finset.notMem_empty, iff_false, not_le]; omega
    rw [hS0, sum_empty, hd0]; simp
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hanti : ∀ {a b : ℝ} {n : ℤ}, 0 < a → a ≤ b → n ≤ 0 → b ^ n ≤ a ^ n := by
    intro a b n ha hab hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)
  set J := N / 2 with hJ
  have hmaps : ∀ q ∈ S, torusSupDist q 0 ∈ Icc A J := fun q hq ↦ by
    rw [hS, mem_filter] at hq
    exact mem_Icc.2 ⟨hq.2, torusSupDist_le_div_two q 0⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ j ∈ Icc A J, ∑ q ∈ S with torusSupDist q 0 = j, (torusSupDist q 0 : ℝ) ^ β ≤
      2 * d * 3 ^ (d - 1) * (A : ℝ) ^ (β + d + 1) * ((j : ℝ) ^ 2)⁻¹ := by
    intro j hj
    obtain ⟨hAj, hjJ⟩ := mem_Icc.1 hj
    have hj1 : 1 ≤ j := hA.trans hAj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjpos : (0 : ℝ) < j := by linarith
    rw [sum_congr rfl fun q hq ↦ by rw [(mem_filter.1 hq).2], sum_const, nsmul_eq_mul]
    have hcard : (#{q ∈ S | torusSupDist q 0 = j} : ℝ) ≤ 2 * d * (3 * j : ℝ) ^ (d - 1) := by
      have h1 : #{q ∈ S | torusSupDist q 0 = j} ≤ #{q : ι → ZMod N | torusSupDist q 0 = j} :=
        card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩
      have h2 := card_filter_torusSupDist_eq_le (N := N) (ι := ι) hj1
      have h3 : ((2 * d * (2 * j + 1) ^ (d - 1) : ℕ) : ℝ) ≤ 2 * d * (3 * j : ℝ) ^ (d - 1) := by
        push_cast
        gcongr
        linarith
      exact (Nat.cast_le.2 (h1.trans h2)).trans h3
    have hpow : (3 * j : ℝ) ^ (d - 1) * (j : ℝ) ^ β =
        3 ^ (d - 1) * ((j : ℝ) ^ (β + d + 1) * ((j : ℝ) ^ 2)⁻¹) := by
      rw [mul_pow, mul_assoc, ← zpow_natCast (j : ℝ) (d - 1), ← zpow_add₀ hjpos.ne',
        Nat.cast_sub hd0, ← zpow_natCast (j : ℝ) 2, ← zpow_neg, ← zpow_add₀ hjpos.ne']
      congr 2
      push_cast
      ring
    calc (#{q ∈ S | torusSupDist q 0 = j} : ℝ) * (j : ℝ) ^ β
        ≤ 2 * d * (3 * j : ℝ) ^ (d - 1) * (j : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hcard (zpow_pos hjpos _).le
      _ = 2 * d * 3 ^ (d - 1) * ((j : ℝ) ^ (β + d + 1) * ((j : ℝ) ^ 2)⁻¹) := by
          rw [mul_assoc, hpow]; ring
      _ ≤ 2 * d * 3 ^ (d - 1) * ((A : ℝ) ^ (β + d + 1) * ((j : ℝ) ^ 2)⁻¹) := by
          gcongr
          exact hanti hApos (by exact_mod_cast hAj) (by omega)
      _ = _ := by ring
  refine (sum_le_sum hfib).trans ?_
  rw [← mul_sum]
  have hsq : ∑ j ∈ Icc A J, ((j : ℝ) ^ 2)⁻¹ ≤ 2 / A := by
    rcases lt_or_ge J A with hJA | hAJ
    · rw [Icc_eq_empty (by omega), sum_empty]; positivity
    rw [← Ioc_insert_left hAJ, sum_insert left_notMem_Ioc]
    have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : A ≠ 0) hAJ
    have h2 : ((A : ℝ) ^ 2)⁻¹ ≤ (A : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hApos]
      nlinarith [(by exact_mod_cast hA : (1 : ℝ) ≤ A)]
    have h3 : (0 : ℝ) ≤ (J : ℝ)⁻¹ := by positivity
    have h4 : (2 : ℝ) / A = (A : ℝ)⁻¹ + (A : ℝ)⁻¹ := by ring
    linarith
  have hpos : 0 ≤ 2 * (d : ℝ) * 3 ^ (d - 1) * (A : ℝ) ^ (β + d + 1) := by positivity
  calc 2 * (d : ℝ) * 3 ^ (d - 1) * (A : ℝ) ^ (β + d + 1) * ∑ j ∈ Icc A J, ((j : ℝ) ^ 2)⁻¹
      ≤ 2 * (d : ℝ) * 3 ^ (d - 1) * (A : ℝ) ^ (β + d + 1) * (2 / A) :=
        mul_le_mul_of_nonneg_left hsq hpos
    _ = 4 * d * 3 ^ (d - 1) * (A : ℝ) ^ (β + d) := by
        rw [show β + d + 1 = (β + d) + 1 by ring, zpow_add_one₀ hApos.ne']
        field_simp
        ring

omit [DecidableEq ι] in
/-- **The centred momentum** `θ_p = 2π p̃ / N`, `p̃ = p.valMinAbs`, has sup norm `2π |p| / N`. -/
theorem norm_two_pi_mul_valMinAbs_div (p : ι → ZMod N) :
    ‖(fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N)‖ = 2 * π * torusSupDist p 0 / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hc : ∀ μ, ‖2 * π * ((p μ).valMinAbs : ℝ) / N‖ =
      2 * π * ((p μ).valMinAbs.natAbs : ℝ) / N := fun μ ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos hN, Nat.cast_natAbs, Int.cast_abs]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ ?_) ?_
  · rw [hc]
    gcongr
    have := natAbs_valMinAbs_le_torusSupDist p 0 μ
    rw [Pi.zero_apply, sub_zero] at this
    exact_mod_cast this
  · rcases isEmpty_or_nonempty ι with hι | hι
    · rw [torusSupDist_eq_zero_of_isEmpty]; simp
    obtain ⟨μ, hμ⟩ := exists_eq_torusSupDist p 0
    rw [Pi.zero_apply, sub_zero] at hμ
    rw [← hμ, ← hc μ]
    exact norm_le_pi_norm (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) μ

omit [Fintype ι] [DecidableEq ι] in
/-- **Periodic functions of the momentum** depend only on the residues: if `Φ` is
`2πℤ^ι`-periodic and `k ≡ k'` modulo `N`, then `Φ(2πk/N) = Φ(2πk'/N)`. -/
theorem apply_two_pi_mul_div_eq_of_intCast_eq {Φ : (ι → ℝ) → ℂ}
    (hΦ : ∀ θ (n : ι → ℤ), Φ (θ + fun μ ↦ 2 * π * n μ) = Φ θ) {k k' : ι → ℤ}
    (h : ∀ μ, (k μ : ZMod N) = k' μ) :
    Φ (fun μ ↦ 2 * π * k μ / N) = Φ (fun μ ↦ 2 * π * k' μ / N) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hd : ∀ μ, ∃ n : ℤ, k' μ - k μ = N * n := fun μ ↦
    (intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h μ)
  choose n hn using hd
  have hfun : (fun μ ↦ 2 * π * k' μ / N) = (fun μ ↦ 2 * π * k μ / N) + fun μ ↦ 2 * π * n μ := by
    funext μ
    have hk : (k' μ : ℝ) = k μ + N * n μ := by
      have := congrArg (Int.cast : ℤ → ℝ) (hn μ)
      push_cast at this
      linarith
    simp only [Pi.add_apply, hk]
    field_simp
  rw [hfun, hΦ]

omit [DecidableEq ι] [NeZero N] in
/-- `|j • c| ≤ j |c|` for the sup-norm torus distance to `0`. -/
theorem torusSupDist_nsmul_le (c : ι → ZMod N) (j : ℕ) :
    torusSupDist (j • c) 0 ≤ j * torusSupDist c 0 := by
  induction j with
  | zero => simp [torusSupDist]
  | succ j ih =>
    have h := torusSupDist_triangle ((j + 1) • c) c 0
    have h' : torusSupDist ((j + 1) • c) c = torusSupDist (j • c) 0 := by
      have := torusSupDist_add_right (j • c) 0 c
      rw [zero_add] at this
      rw [succ_nsmul]
      exact this
    rw [h'] at h
    calc torusSupDist ((j + 1) • c) 0 ≤ torusSupDist (j • c) 0 + torusSupDist c 0 := h
      _ ≤ j * torusSupDist c 0 + torusSupDist c 0 := by omega
      _ = (j + 1) * torusSupDist c 0 := by ring

omit [Fintype ι] in
/-- **The stencil of a momentum shift**: for a `2πℤ^ι`-periodic `σ`, the `m`-th difference along
`c = c₀ e_ν` of `p ↦ σ(θ_p)`, `θ_p = 2π p̃ / N`, is the `m`-th difference of `σ` along
`(2π c₀ / N) e_ν` at `θ_p`. -/
theorem fwdDiff_iter_comp_two_pi_mul_valMinAbs_div {σ : (ι → ℝ) → ℂ}
    (hσ : ∀ θ (n : ι → ℤ), σ (θ + fun μ ↦ 2 * π * n μ) = σ θ) (ν : ι) (c₀ m : ℕ)
    (p : ι → ZMod N) :
    Δ_[Pi.single ν (c₀ : ZMod N)]^[m]
        (fun q : ι → ZMod N ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N) p =
      Δ_[(2 * π * c₀ / N) • Pi.single ν (1 : ℝ)]^[m] σ
        (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hcast : ∀ μ, (((((p + j • Pi.single ν (c₀ : ZMod N) : ι → ZMod N)) μ).valMinAbs : ℤ) :
      ZMod N) = (((p μ).valMinAbs + (Pi.single ν ((j * c₀ : ℕ) : ℤ) : ι → ℤ) μ : ℤ) : ZMod N) :=
    fun μ ↦ by
    rw [coe_valMinAbs, Int.cast_add, coe_valMinAbs]
    by_cases hμ : μ = ν
    · subst hμ; simp
    · simp [Pi.single_eq_of_ne hμ]
  have h := apply_two_pi_mul_div_eq_of_intCast_eq (N := N) hσ hcast
  refine h.trans (congrArg σ (funext fun μ ↦ ?_))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ = ν
  · subst hμ; simp only [Pi.single_eq_same]; push_cast; ring
  · simp only [Pi.single_eq_of_ne hμ]; push_cast; ring

/-- **A difference along a segment away from the singularity**: if `σ` is `Cᵐ` on an open `W`
containing the punctured ball `0 < ‖θ‖ ≤ 3π/2`, on which `‖Dᵐ σ(θ)‖ ≤ C ‖θ‖^(α - m)` with
`α ≤ m`, and the segment `θ + [0, m] h e_ν` stays in `ρ ≤ ‖·‖ ≤ 3π/2`, `ρ > 0`, then
`|Δ_{h e_ν}^m σ(θ)| ≤ C ρ^(α - m) h^m`. -/
theorem norm_fwdDiff_iter_smul_single_le {σ : (ι → ℝ) → ℂ} {W : Set (ι → ℝ)} (hWo : IsOpen W)
    {m : ℕ} (hσW : ContDiffOn ℝ m σ W) {C : ℝ} {α : ℤ}
    (hbd : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → θ ∈ W ∧
      ‖iteratedFDeriv ℝ m σ θ‖ ≤ C * ‖θ‖ ^ (α - m)) (hα : α ≤ m) (ν : ι)
    {θ : ι → ℝ} {h ρ : ℝ} (hh : 0 ≤ h) (hρ : 0 < ρ) (hθ1 : ρ + m * h ≤ ‖θ‖)
    (hθ2 : ‖θ‖ + m * h ≤ 3 * π / 2) :
    ‖Δ_[h • Pi.single ν (1 : ℝ)]^[m] σ θ‖ ≤ C * ρ ^ (α - m) * h ^ m := by
  have hv : ‖h • Pi.single ν (1 : ℝ)‖ = h := by
    rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg hh]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) m, ρ ≤ ‖θ + t • (h • Pi.single ν (1 : ℝ))‖ ∧
      ‖θ + t • (h • Pi.single ν (1 : ℝ))‖ ≤ 3 * π / 2 := by
    intro t ht
    have htv : ‖t • (h • Pi.single ν (1 : ℝ))‖ ≤ m * h := by
      rw [norm_smul, hv, Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_right ht.2 hh
    constructor
    · have h1 := norm_sub_norm_le θ (-(t • (h • Pi.single ν (1 : ℝ))))
      rw [sub_neg_eq_add, norm_neg] at h1
      linarith
    · have h1 := norm_add_le θ (t • (h • Pi.single ν (1 : ℝ)))
      linarith
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) m, θ + t • (h • Pi.single ν (1 : ℝ)) ≠ 0 := fun t ht ↦
    norm_pos_iff.1 (hρ.trans_le (hseg t ht).1)
  have hC0 : 0 ≤ C := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, Nat.cast_nonneg _⟩
    have hb := (hbd _ (hne 0 h0) (hseg 0 h0).2).2
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb)
      (zpow_pos (hρ.trans_le (hseg 0 h0).1) _)
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) m,
      ‖iteratedFDeriv ℝ m σ (θ + t • (h • Pi.single ν (1 : ℝ)))‖ ≤ C * ρ ^ (α - m) := by
    intro t ht
    refine (hbd _ (hne t ht) (hseg t ht).2).2.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, α - m = -k := ⟨(α - m).natAbs, by omega⟩
    rw [hk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le (hseg t ht).1 _)
  have hmain := norm_fwdDiff_iter_le hWo hσW
    (fun t ht ↦ (hbd _ (hne t ht) (hseg t ht).2).1) hM
  rwa [hv] at hmain

/-- **The far stencils**: if `σ` is `Cᵐ` on an open `W` containing the punctured ball
`0 < ‖θ‖ ≤ 3π/2`, on which `‖Dᵐ σ(θ)‖ ≤ C ‖θ‖^(α - m)` with `α ≤ m`, then for `4 m c₀ ≤ N` and
`|p| ≥ 2 m c₀`, `|Δ_c^m (σ ∘ θ)(p)| ≤ C (π |p| / N)^(α - m) (2π c₀ / N)^m`. -/
theorem norm_fwdDiff_iter_comp_two_pi_mul_valMinAbs_div_le {σ : (ι → ℝ) → ℂ}
    {W : Set (ι → ℝ)} (hWo : IsOpen W) {m : ℕ} (hσW : ContDiffOn ℝ m σ W)
    (hσ : ∀ θ (n : ι → ℤ), σ (θ + fun μ ↦ 2 * π * n μ) = σ θ) {C : ℝ} {α : ℤ}
    (hbd : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → θ ∈ W ∧
      ‖iteratedFDeriv ℝ m σ θ‖ ≤ C * ‖θ‖ ^ (α - m)) (hα : α ≤ m) (hm : 1 ≤ m) (ν : ι)
    {c₀ : ℕ} (hc₀ : 1 ≤ c₀) (hc : 4 * m * c₀ ≤ N) {p : ι → ZMod N}
    (hp : 2 * m * c₀ ≤ torusSupDist p 0) :
    ‖Δ_[Pi.single ν (c₀ : ZMod N)]^[m]
        (fun q : ι → ZMod N ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N) p‖ ≤
      C * (π * torusSupDist p 0 / N) ^ (α - m) * (2 * π * c₀ / N) ^ m := by
  have hπ := pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hr1 : (2 * m * c₀ : ℝ) ≤ (torusSupDist p 0 : ℝ) := by exact_mod_cast hp
  have hrN : (torusSupDist p 0 : ℝ) ≤ N / 2 :=
    (Nat.cast_le.2 (torusSupDist_le_div_two p 0)).trans Nat.cast_div_le
  have hmc : (1 : ℝ) ≤ m * c₀ := by
    have : 1 ≤ m * c₀ := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hθn := norm_two_pi_mul_valMinAbs_div p
  rw [fwdDiff_iter_comp_two_pi_mul_valMinAbs_div hσ ν c₀ m p]
  have hr0 : (0 : ℝ) < torusSupDist p 0 := by linarith
  refine norm_fwdDiff_iter_smul_single_le hWo hσW hbd hα ν (by positivity) (by positivity) ?_ ?_
  · rw [hθn, show (m : ℝ) * (2 * π * c₀ / N) = π * (2 * m * c₀) / N by ring]
    have : π * (2 * m * c₀) / N ≤ π * torusSupDist p 0 / N := by gcongr
    have h2 : 2 * π * (torusSupDist p 0 : ℝ) / N =
        π * torusSupDist p 0 / N + π * torusSupDist p 0 / N := by ring
    linarith
  · have hc' : (4 * m * c₀ : ℝ) ≤ N := by exact_mod_cast hc
    rw [hθn, show (m : ℝ) * (2 * π * c₀ / N) = π / 2 * (4 * m * c₀ / N) by ring]
    have h1 : π / 2 * (4 * m * c₀ / N) ≤ π / 2 :=
      mul_le_of_le_one_right (by positivity) ((div_le_one hN).2 hc')
    have h2 : 2 * π * (torusSupDist p 0 : ℝ) / N ≤ π := by
      rw [div_le_iff₀ hN]; nlinarith
    linarith

/-- **The near stencils**: `∑_{|p| < A} |Δ_c^m f(p)| ≤ 2^m ∑_{|q| ≤ A + m a} |f(q)|` for
`|c| ≤ a`. -/
theorem sum_norm_fwdDiff_iter_le_of_torusSupDist_lt (f : (ι → ZMod N) → ℂ)
    {c : ι → ZMod N} {a : ℕ} (hc : torusSupDist c 0 ≤ a) (m A : ℕ) :
    ∑ p ∈ ({p : ι → ZMod N | torusSupDist p 0 < A} : Finset _), ‖Δ_[c]^[m] f p‖ ≤
      2 ^ m * ∑ q ∈ ({q : ι → ZMod N | torusSupDist q 0 ≤ A + m * a} : Finset _), ‖f q‖ := by
  set S := ({p : ι → ZMod N | torusSupDist p 0 < A} : Finset _)
  set T := ({q : ι → ZMod N | torusSupDist q 0 ≤ A + m * a} : Finset _)
  have hshift : ∀ j ∈ range (m + 1), ∑ p ∈ S, ‖f (p + j • c)‖ ≤ ∑ q ∈ T, ‖f q‖ := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hmap : ∑ p ∈ S, ‖f (p + j • c)‖ =
        ∑ q ∈ S.map (addRightEmbedding (j • c)), ‖f q‖ := by
      rw [sum_map]; rfl
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun _ _ _ ↦ norm_nonneg _
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, ?_⟩
    have h1 := torusSupDist_triangle (p + j • c) (j • c) 0
    have h0 := torusSupDist_add_right p 0 (j • c)
    rw [zero_add] at h0
    rw [h0] at h1
    have h2 := torusSupDist_nsmul_le c j
    have h3 : j * torusSupDist c 0 ≤ m * a := Nat.mul_le_mul hjm hc
    change torusSupDist (p + j • c) 0 ≤ A + m * a
    omega
  calc ∑ p ∈ S, ‖Δ_[c]^[m] f p‖
      ≤ ∑ p ∈ S, ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ‖f (p + j • c)‖ :=
        sum_le_sum fun p _ ↦ norm_fwdDiff_iter_le_sum_choose_mul_norm f c m p
    _ = ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ∑ p ∈ S, ‖f (p + j • c)‖ := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ∑ q ∈ T, ‖f q‖ :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hshift j hj) (Nat.cast_nonneg _)
    _ = 2 ^ m * ∑ q ∈ T, ‖f q‖ := by
        rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring

omit [DecidableEq ι] [NeZero N] in
theorem torusSupDist_eq_zero_iff (q : ι → ZMod N) : torusSupDist q 0 = 0 ↔ q = 0 := by
  rw [← Nat.le_zero, torusSupDist_le_iff]
  simp only [Pi.zero_apply, sub_zero, Nat.le_zero, Int.natAbs_eq_zero, valMinAbs_eq_zero]
  exact ⟨fun h ↦ funext h, fun h μ ↦ by rw [h]; rfl⟩

theorem torusSupDist_single_le (ν : ι) (c₀ : ℕ) :
    torusSupDist (Pi.single ν (c₀ : ZMod N) : ι → ZMod N) 0 ≤ c₀ := by
  rw [torusSupDist_le_iff]
  intro μ
  by_cases hμ : μ = ν
  · subst hμ
    simp only [Pi.single_eq_same, Pi.zero_apply, sub_zero]
    have := natAbs_valMinAbs_le_natAbs_of_intCast_eq (n := N) (a := (c₀ : ZMod N))
      (k := (c₀ : ℤ)) (by simp)
    simpa using this
  · simp [Pi.single_eq_of_ne hμ]

omit [DecidableEq ι] in
/-- **The sampled symbol at nonzero momenta**: under the order-`α` bound at `j = 0`,
`|σ(θ_q)| ≤ C (2π/N)^α |q|^α` for `q ≠ 0`, `θ_q = 2π q̃ / N`. -/
theorem norm_comp_two_pi_mul_valMinAbs_div_le {σ : (ι → ℝ) → ℂ} {C : ℝ} {α : ℤ}
    (hbd : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → ‖σ θ‖ ≤ C * ‖θ‖ ^ α) {q : ι → ZMod N}
    (hq : q ≠ 0) :
    ‖σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N‖ ≤
      C * (2 * π / N) ^ α * (torusSupDist q 0 : ℝ) ^ α := by
  have hπ := pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hr : 1 ≤ torusSupDist q 0 :=
    Nat.one_le_iff_ne_zero.2 fun h ↦ hq ((torusSupDist_eq_zero_iff q).1 h)
  have hr' : (1 : ℝ) ≤ torusSupDist q 0 := by exact_mod_cast hr
  have hθn := norm_two_pi_mul_valMinAbs_div q
  have hθ0 : (fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hθn
    have : 0 < 2 * π * (torusSupDist q 0 : ℝ) / N := by positivity
    linarith
  have hθle : ‖(fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N)‖ ≤ 3 * π / 2 := by
    rw [hθn, div_le_iff₀ hN]
    have : (torusSupDist q 0 : ℝ) ≤ N / 2 :=
      (Nat.cast_le.2 (torusSupDist_le_div_two q 0)).trans Nat.cast_div_le
    nlinarith
  refine (hbd _ hθ0 hθle).trans_eq ?_
  rw [hθn, show 2 * π * (torusSupDist q 0 : ℝ) / N = 2 * π / N * torusSupDist q 0 by ring,
    mul_zpow, mul_assoc]

/-- **The sampled symbol summed over a ball**: under the order-`α` bound at `j = 0`, `σ(0) = 0`
and `α + d ≥ 1`, `∑_{|q| ≤ A} |σ(θ_q)| ≤ C (2π/N)^α 2d 3^(d-1) A^(α+d)`. -/
theorem sum_norm_comp_two_pi_mul_valMinAbs_div_le {σ : (ι → ℝ) → ℂ} {C : ℝ} {α : ℤ}
    (hbd : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → ‖σ θ‖ ≤ C * ‖θ‖ ^ α) (hσ0 : σ 0 = 0)
    (hC : 0 ≤ C) (hα : 1 ≤ α + Fintype.card ι) (A : ℕ) :
    ∑ q ∈ ({q : ι → ZMod N | torusSupDist q 0 ≤ A} : Finset _),
        ‖σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N‖ ≤
      C * (2 * π / N) ^ α *
        (2 * Fintype.card ι * 3 ^ (Fintype.card ι - 1) * (A : ℝ) ^ (α + Fintype.card ι)) := by
  have hπ := pi_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  set S := ({q : ι → ZMod N | torusSupDist q 0 ≤ A} : Finset _)
  rw [← sum_filter_add_sum_filter_not S fun q ↦ 0 < torusSupDist q 0]
  have h0 : ∑ q ∈ S with ¬ 0 < torusSupDist q 0,
      ‖σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N‖ = 0 := by
    refine sum_eq_zero fun q hq ↦ ?_
    have hq0 : q = 0 := (torusSupDist_eq_zero_iff q).1 (by
      have := (mem_filter.1 hq).2; omega)
    subst hq0
    have : (fun μ ↦ 2 * π * (((0 : ι → ZMod N) μ).valMinAbs : ℝ) / N) = 0 := by
      funext μ; simp
    rw [this, hσ0, norm_zero]
  rw [h0, add_zero]
  have hset : (S.filter fun q ↦ 0 < torusSupDist q 0) =
      ({q : ι → ZMod N | 0 < torusSupDist q 0 ∧ torusSupDist q 0 ≤ A} : Finset _) := by
    ext q; simp only [S, mem_filter, mem_univ, true_and]; tauto
  rw [hset]
  calc ∑ q ∈ ({q : ι → ZMod N | 0 < torusSupDist q 0 ∧ torusSupDist q 0 ≤ A} : Finset _),
        ‖σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / N‖
      ≤ ∑ q ∈ ({q : ι → ZMod N | 0 < torusSupDist q 0 ∧ torusSupDist q 0 ≤ A} : Finset _),
          C * (2 * π / N) ^ α * (torusSupDist q 0 : ℝ) ^ α := by
        refine sum_le_sum fun q hq ↦ norm_comp_two_pi_mul_valMinAbs_div_le hbd fun h ↦ ?_
        rw [mem_filter, h] at hq
        simp at hq
    _ = C * (2 * π / N) ^ α * ∑ q ∈ ({q : ι → ZMod N | 0 < torusSupDist q 0 ∧
          torusSupDist q 0 ≤ A} : Finset _), (torusSupDist q 0 : ℝ) ^ α := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_filter_torusSupDist_le_zpow_le hα A)
        (mul_nonneg hC (zpow_pos (by positivity) _).le)

/-- **Uniform decay of the trigonometric sums of a symbol of order `e - d`**: there is `B`,
depending only on `d = |ι|` and `e ≥ 1`, such that for every `2πℤ^ι`-periodic `σ` with
`σ(0) = 0`, `C^{e+1}` on an open `W` containing the punctured ball `0 < ‖θ‖ ≤ 3π/2` on which
`‖Dʲ σ(θ)‖ ≤ C ‖θ‖^(e - d - j)` for `j ≤ e + 1`, every `M` and every `x ≠ 0`:
`|M^{-d} ∑_p e_p(x) σ(θ_p)| ≤ B C |x|^{-e}`, `θ_p = 2π p̃ / M`, `|x|` the sup-norm torus
distance to `0`. -/
theorem exists_norm_sum_torusChar_mul_le_of_symbol (e : ℕ) (he : 1 ≤ e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : (ι → ℝ) → ℂ) (W : Set (ι → ℝ)) (C : ℝ), IsOpen W →
      ContDiffOn ℝ (e + 1 : ℕ) σ W → (∀ θ (n : ι → ℤ), σ (θ + fun μ ↦ 2 * π * n μ) = σ θ) →
      σ 0 = 0 →
      (∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → θ ∈ W ∧
        ∀ j ≤ e + 1, ‖iteratedFDeriv ℝ j σ θ‖ ≤ C * ‖θ‖ ^ ((e : ℤ) - Fintype.card ι - j)) →
      ∀ (M : ℕ) [NeZero M] (x : ι → ZMod M), x ≠ 0 →
        ‖((M : ℂ) ^ Fintype.card ι)⁻¹ *
            ∑ p, torusChar M p x * σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖ ≤
          B * C / (torusSupDist x 0 : ℝ) ^ e := by
  set d := Fintype.card ι with hd
  set m := e + 1 with hm
  set α : ℤ := (e : ℤ) - d with hα
  have hπ := pi_pos
  set K₀ : ℝ := 2 * d * 3 ^ (d - 1) with hK₀
  set K₁ : ℝ := 4 * d * 3 ^ (d - 1) with hK₁
  set B₁ : ℝ := (2 * π) ^ α * K₀ * (2 * m) ^ e with hB₁
  set Bn : ℝ := 2 ^ m * (2 * π) ^ α * K₀ * (3 * m) ^ e with hBn
  set Bf : ℝ := (π ^ (d + 1))⁻¹ * (2 * π) ^ m * K₁ * (2 * (m : ℝ))⁻¹ with hBf
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hBn0 : 0 ≤ Bn := by positivity
  have hBf0 : 0 ≤ Bf := by positivity
  refine ⟨B₁ + Bn + Bf, by positivity, fun σ W C hWo hσW hσ hσ0 hbd M _ x hx ↦ ?_⟩
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have hM0 : (M : ℝ) ≠ 0 := hM.ne'
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (funext fun μ ↦ isEmptyElim μ)
  set R := torusSupDist x 0 with hR
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 fun h ↦ hx ((torusSupDist_eq_zero_iff x).1 h)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  -- the order bound at `j = 0`, and `C ≥ 0`
  have hbd0 : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → ‖σ θ‖ ≤ C * ‖θ‖ ^ α := by
    intro θ h1 h2
    have := (hbd θ h1 h2).2 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at this
  have hC0 : 0 ≤ C := by
    have h3 := Real.two_le_pi
    have h1 : ‖(fun _ : ι ↦ (1 : ℝ))‖ = 1 := by simp
    have hb := hbd0 (fun _ ↦ 1) (fun h ↦ by simpa using congrFun h (Classical.arbitrary ι))
      (by rw [h1]; linarith)
    rw [h1, one_zpow, mul_one] at hb
    exact (norm_nonneg _).trans hb
  -- natural-power forms of the exponents
  have hzα : ∀ y : ℝ, y ≠ 0 → y ^ α = y ^ e / y ^ d := fun y hy ↦ by
    rw [hα, zpow_sub₀ hy, zpow_natCast, zpow_natCast]
  have hαd : α + d = (e : ℤ) := by rw [hα]; ring
  have hαm : α - (m : ℤ) = -((d + 1 : ℕ) : ℤ) := by rw [hα, hm]; push_cast; ring
  have hαmd : α - (m : ℤ) + d = -1 := by rw [hαm]; push_cast; ring
  -- the prefactor
  have hpre : ‖((M : ℂ) ^ d)⁻¹ * ∑ p, torusChar M p x *
      σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖ =
        ((M : ℝ) ^ d)⁻¹ * ‖∑ p, torusChar M p x *
          σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖ := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [hpre]
  have hMd : (0 : ℝ) < (M : ℝ) ^ d := pow_pos hM _
  have h2π : (2 * π / M : ℝ) ^ α = (2 * π) ^ e / (2 * π) ^ d * ((M : ℝ) ^ d / (M : ℝ) ^ e) := by
    rw [hzα _ (by positivity), div_pow, div_pow]
    field_simp
  rcases lt_or_ge R (2 * m) with hsmall | hlarge
  · -- small distances: the trivial bound
    have hall : ({q : ι → ZMod M | torusSupDist q 0 ≤ M / 2} : Finset _) = univ := by
      ext q; simp [torusSupDist_le_div_two]
    have hsum := sum_norm_comp_two_pi_mul_valMinAbs_div_le (N := M) hbd0 hσ0 hC0
      (by rw [hαd]; exact_mod_cast he) (M / 2)
    rw [hall, hαd, zpow_natCast] at hsum
    have hA : (((M / 2 : ℕ) : ℝ)) ^ e ≤ (M : ℝ) ^ e :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self M 2) e
    have hnorm : ‖∑ p, torusChar M p x * σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖ ≤
        ∑ p : ι → ZMod M, ‖σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖ :=
      (norm_sum_le _ _).trans_eq (by simp [norm_torusChar])
    have hRm : (R : ℝ) ^ e ≤ (2 * m : ℝ) ^ e :=
      pow_le_pow_left₀ hRpos.le (by exact_mod_cast hsmall.le) e
    calc ((M : ℝ) ^ d)⁻¹ * ‖∑ p, torusChar M p x *
          σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖
        ≤ ((M : ℝ) ^ d)⁻¹ * (C * (2 * π / M) ^ α * (K₀ * (M : ℝ) ^ e)) := by
          refine mul_le_mul_of_nonneg_left (hnorm.trans (hsum.trans ?_)) (by positivity)
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity)) ?_
          exact mul_nonneg hC0 (zpow_pos (by positivity) _).le
      _ = C * ((2 * π) ^ α * K₀) := by
          rw [h2π, hzα _ (by positivity)]
          field_simp
      _ ≤ C * B₁ / (R : ℝ) ^ e := by
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC0
          rw [le_div_iff₀ (pow_pos hRpos _), hB₁]
          have : 0 ≤ (2 * π) ^ α * K₀ := by positivity
          calc (2 * π) ^ α * K₀ * (R : ℝ) ^ e ≤ (2 * π) ^ α * K₀ * (2 * m : ℝ) ^ e :=
                mul_le_mul_of_nonneg_left hRm this
            _ = _ := by ring
      _ ≤ (B₁ + Bn + Bf) * C / (R : ℝ) ^ e := by
          rw [mul_comm C B₁]
          gcongr
          linarith
  · -- large distances: summation by parts along the coordinate realizing `R`
    obtain ⟨ν, hν⟩ := exists_eq_torusSupDist x 0
    simp only [Pi.zero_apply, sub_zero] at hν
    set c₀ := M / (2 * R) with hc₀
    have hR2 : 2 * R ≤ M := by
      have := torusSupDist_le_div_two x 0
      omega
    have hc₀1 : 1 ≤ c₀ := (Nat.one_le_div_iff (by omega)).2 hR2
    have hc₀R : 2 * R * c₀ ≤ M := Nat.mul_div_le M (2 * R)
    have hc4 : 4 * m * c₀ ≤ M := by
      have : 2 * (2 * m) * c₀ ≤ 2 * R * c₀ := Nat.mul_le_mul_right _ (by omega)
      linarith
    have hgood : 1 ≤ ‖torusChar M (Pi.single ν (c₀ : ZMod M)) x - 1‖ := by
      have := one_le_norm_torusChar_single_sub_one (x := x) (ν := ν) (hν ▸ hR1)
      rwa [hν] at this
    have hsbp := norm_sum_torusChar_mul_le_sum_norm_fwdDiff_iter
      (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) hgood m
    have hsplit := (sum_filter_add_sum_filter_not univ (fun p : ι → ZMod M ↦
      torusSupDist p 0 < 2 * m * c₀) fun p ↦ ‖Δ_[Pi.single ν (c₀ : ZMod M)]^[m]
        (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) p‖).symm
    rw [hsplit] at hsbp
    -- the near stencils
    have hnear := sum_norm_fwdDiff_iter_le_of_torusSupDist_lt
      (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M)
      (torusSupDist_single_le ν c₀) m (2 * m * c₀)
    have hball := sum_norm_comp_two_pi_mul_valMinAbs_div_le (N := M) hbd0 hσ0 hC0
      (by rw [hαd]; exact_mod_cast he) (2 * m * c₀ + m * c₀)
    rw [hαd, zpow_natCast, show 2 * m * c₀ + m * c₀ = 3 * m * c₀ by ring] at hball
    rw [show 2 * m * c₀ + m * c₀ = 3 * m * c₀ by ring] at hnear
    -- the far stencils
    have hfar : ∑ p ∈ univ.filter (fun p : ι → ZMod M ↦ ¬ torusSupDist p 0 < 2 * m * c₀),
        ‖Δ_[Pi.single ν (c₀ : ZMod M)]^[m]
          (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) p‖ ≤
        C * (π / M) ^ (α - m) * (2 * π * c₀ / M) ^ m *
          (K₁ * ((2 * m * c₀ : ℕ) : ℝ) ^ (α - m + d)) := by
      have hset : univ.filter (fun p : ι → ZMod M ↦ ¬ torusSupDist p 0 < 2 * m * c₀) =
          ({p : ι → ZMod M | 2 * m * c₀ ≤ torusSupDist p 0} : Finset _) := by
        ext p; simp
      rw [hset]
      have hfar1 : ∀ p ∈ ({p : ι → ZMod M | 2 * m * c₀ ≤ torusSupDist p 0} : Finset _),
          ‖Δ_[Pi.single ν (c₀ : ZMod M)]^[m]
            (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) p‖ ≤
          C * (π / M) ^ (α - m) * (2 * π * c₀ / M) ^ m * (torusSupDist p 0 : ℝ) ^ (α - m) := by
        intro p hp
        have h := norm_fwdDiff_iter_comp_two_pi_mul_valMinAbs_div_le (N := M) hWo hσW hσ
          (C := C) (α := α) (fun θ h1 h2 ↦ ⟨(hbd θ h1 h2).1, (hbd θ h1 h2).2 m le_rfl⟩)
          (by rw [hα, hm]; push_cast; omega) (by omega) ν hc₀1 hc4 (mem_filter.1 hp).2
        refine h.trans_eq ?_
        rw [show π * (torusSupDist p 0 : ℝ) / M = π / M * torusSupDist p 0 by ring, mul_zpow]
        ring
      refine (sum_le_sum hfar1).trans ?_
      rw [← mul_sum]
      have hβ : α - m + d ≤ -1 := by rw [hαmd]
      have h3 := sum_filter_le_torusSupDist_zpow_le (N := M) (β := α - m) hβ
        (A := 2 * m * c₀) (by
          have : 1 ≤ m * c₀ := Nat.one_le_iff_ne_zero.2 (by positivity)
          rw [mul_assoc]; omega)
      refine mul_le_mul_of_nonneg_left h3 ?_
      have : 0 ≤ (π / M : ℝ) ^ (α - m) := (zpow_pos (by positivity) _).le
      positivity
    have hc₀pos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀1
    have hcM : (c₀ : ℝ) / M ≤ ((2 : ℝ) * R)⁻¹ := by
      rw [div_le_iff₀ hM, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have : (2 * R * c₀ : ℝ) ≤ M := by exact_mod_cast hc₀R
      linarith
    have hcR : ((c₀ : ℝ) / M) ^ e ≤ ((R : ℝ) ^ e)⁻¹ := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (by positivity) (hcM.trans ?_) e
      exact inv_anti₀ hRpos (by linarith)
    -- assemble
    have hnear' : ((M : ℝ) ^ d)⁻¹ * (2 ^ m * (C * (2 * π / M) ^ α * (K₀ *
        ((3 * m * c₀ : ℕ) : ℝ) ^ e))) = C * Bn * ((c₀ : ℝ) / M) ^ e := by
      rw [h2π, hBn, hzα (2 * π) (by positivity), div_pow (c₀ : ℝ) (M : ℝ) e]
      push_cast
      field_simp
      ring
    have hfar' : ((M : ℝ) ^ d)⁻¹ * (C * (π / M) ^ (α - m) * (2 * π * c₀ / M) ^ m *
        (K₁ * ((2 * m * c₀ : ℕ) : ℝ) ^ (α - m + d))) = C * Bf * ((c₀ : ℝ) / M) ^ e := by
      rw [hαmd, hαm, zpow_neg, zpow_neg, zpow_natCast, zpow_one, hBf, hm, div_pow π (M : ℝ),
        div_pow (2 * π * (c₀ : ℝ)) (M : ℝ), div_pow (c₀ : ℝ) (M : ℝ) e]
      push_cast
      field_simp
      ring
    calc ((M : ℝ) ^ d)⁻¹ * ‖∑ p, torusChar M p x *
          σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖
        ≤ ((M : ℝ) ^ d)⁻¹ * (2 ^ m * (C * (2 * π / M) ^ α * (K₀ *
            ((3 * m * c₀ : ℕ) : ℝ) ^ e)) + C * (π / M) ^ (α - m) * (2 * π * c₀ / M) ^ m *
              (K₁ * ((2 * m * c₀ : ℕ) : ℝ) ^ (α - m + d))) := by
          refine mul_le_mul_of_nonneg_left (hsbp.trans (add_le_add ?_ hfar)) (by positivity)
          refine hnear.trans (mul_le_mul_of_nonneg_left hball (by positivity))
      _ = C * (Bn + Bf) * ((c₀ : ℝ) / M) ^ e := by rw [mul_add, hnear', hfar']; ring
      _ ≤ C * (Bn + Bf) * ((R : ℝ) ^ e)⁻¹ :=
          mul_le_mul_of_nonneg_left hcR (by positivity)
      _ ≤ (B₁ + Bn + Bf) * C / (R : ℝ) ^ e := by
          rw [div_eq_mul_inv, mul_comm C]
          gcongr
          linarith

/-- **Decay of the trigonometric sums of a symbol vanishing near `0`**: there is `B`, depending only
on `d = |ι|` and `e`, such that for every `2πℤ^ι`-periodic `σ`, `C^{e+1}` on an open `W` containing
the punctured ball `0 < ‖θ‖ ≤ 3π/2`, with `‖D^{e+1} σ(θ)‖ ≤ C ‖θ‖^(e - d - (e+1))` there and
`σ = 0` on the ball `‖θ‖ < ρ`, `0 < ρ ≤ 1`: for every `M` and `x ≠ 0` with
`3π (e + 1) ≤ ρ |x|`, `|M^{-d} ∑_p e_p(x) σ(θ_p)| ≤ B C / (ρ |x|^{e+1})`. -/
theorem exists_norm_sum_torusChar_mul_le_of_symbol_of_eq_zero (e : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : (ι → ℝ) → ℂ) (W : Set (ι → ℝ)) (C ρ : ℝ), IsOpen W →
      ContDiffOn ℝ (e + 1 : ℕ) σ W → (∀ θ (n : ι → ℤ), σ (θ + fun μ ↦ 2 * π * n μ) = σ θ) →
      (∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → θ ∈ W ∧
        ‖iteratedFDeriv ℝ (e + 1) σ θ‖ ≤
          C * ‖θ‖ ^ ((e : ℤ) - Fintype.card ι - ((e + 1 : ℕ) : ℤ))) →
      0 < ρ → ρ ≤ 1 → (∀ θ : ι → ℝ, ‖θ‖ < ρ → σ θ = 0) →
      ∀ (M : ℕ) [NeZero M] (x : ι → ZMod M), x ≠ 0 →
        3 * π * (e + 1) ≤ ρ * torusSupDist x 0 →
        ‖((M : ℂ) ^ Fintype.card ι)⁻¹ *
            ∑ p, torusChar M p x * σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖ ≤
          B * C / (ρ * (torusSupDist x 0 : ℝ) ^ (e + 1)) := by
  set d := Fintype.card ι with hd
  set m := e + 1 with hm
  set α : ℤ := (e : ℤ) - d with hα
  have hπ := pi_pos
  have hπ3 := Real.two_le_pi
  set K₁ : ℝ := 4 * d * 3 ^ (d - 1) with hK₁
  set Bv : ℝ := π ^ m * (π ^ (d + 1))⁻¹ * K₁ * (3 * π) with hBv
  refine ⟨Bv, by positivity, fun σ W C ρ hWo hσW hσ hbd hρ hρ1 hvan M _ x hx hρR ↦ ?_⟩
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have hM0 : (M : ℝ) ≠ 0 := hM.ne'
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (funext fun μ ↦ isEmptyElim μ)
  set R := torusSupDist x 0 with hR
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 fun h ↦ hx ((torusSupDist_eq_zero_iff x).1 h)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hαm : α - (m : ℤ) = -((d + 1 : ℕ) : ℤ) := by rw [hα, hm]; push_cast; ring
  have hαmd : α - (m : ℤ) + d = -1 := by rw [hαm]; push_cast; ring
  have hC0 : 0 ≤ C := by
    have h1 : ‖(fun _ : ι ↦ (1 : ℝ))‖ = 1 := by simp
    have hb := (hbd (fun _ ↦ 1) (fun h ↦ by simpa using congrFun h (Classical.arbitrary ι))
      (by rw [h1]; linarith)).2
    rw [h1, one_zpow, mul_one] at hb
    exact (norm_nonneg _).trans hb
  -- the distance is large: `R ≥ 2m`, and the shift `c₀`
  have hRm : (2 * m : ℝ) ≤ R := by
    have : (3 * π * m : ℝ) ≤ R := by
      have h1 : ρ * (R : ℝ) ≤ R := mul_le_of_le_one_left hRpos.le hρ1
      have h2 : (3 * π * (e + 1) : ℝ) = 3 * π * m := by rw [hm]; push_cast; ring
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hRm' : 2 * m ≤ R := by exact_mod_cast hRm
  obtain ⟨ν, hν⟩ := exists_eq_torusSupDist x 0
  simp only [Pi.zero_apply, sub_zero] at hν
  set c₀ := M / (2 * R) with hc₀
  have hR2 : 2 * R ≤ M := by
    have := torusSupDist_le_div_two x 0
    omega
  have hc₀1 : 1 ≤ c₀ := (Nat.one_le_div_iff (by omega)).2 hR2
  have hc₀R : 2 * R * c₀ ≤ M := Nat.mul_div_le M (2 * R)
  have hc4 : 4 * m * c₀ ≤ M := by
    have : 2 * (2 * m) * c₀ ≤ 2 * R * c₀ := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hc₀pos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀1
  have hcM : (c₀ : ℝ) ≤ M / (2 * R) := by
    rw [le_div_iff₀ (by positivity)]
    have : (2 * R * c₀ : ℝ) ≤ M := by exact_mod_cast hc₀R
    linarith
  -- the vanishing radius in lattice units
  set S : ℝ := ρ * M / (2 * π) with hS
  have hS3 : 3 * m * (c₀ : ℝ) ≤ S := by
    have h1 : 3 * m * (c₀ : ℝ) ≤ 3 * m * (M / (2 * R)) :=
      mul_le_mul_of_nonneg_left hcM (by positivity)
    have h2 : 3 * m * ((M : ℝ) / (2 * R)) ≤ S := by
      rw [hS, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (3 * π * m : ℝ) ≤ ρ * R := by
        have : (3 * π * (e + 1) : ℝ) = 3 * π * m := by rw [hm]; push_cast; ring
        linarith
      nlinarith
    linarith
  set A := ⌈S - m * c₀⌉₊ with hA
  have hAS : S - m * c₀ ≤ A := Nat.le_ceil _
  have hA2 : 2 * m * c₀ ≤ A := by
    have : (2 * m * c₀ : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hA1 : 1 ≤ A := by
    have : 1 ≤ 2 * m * c₀ := by
      have : 1 ≤ m * c₀ := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [mul_assoc]; omega
    omega
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA1
  have hAinv : (A : ℝ)⁻¹ ≤ 3 * π / (ρ * M) := by
    rw [inv_le_iff_one_le_mul₀ hApos]
    have : 2 * S / 3 ≤ A := by linarith
    have hSv : 3 * π / (ρ * M) * (2 * S / 3) = 1 := by rw [hS]; field_simp
    calc (1 : ℝ) = 3 * π / (ρ * M) * (2 * S / 3) := hSv.symm
      _ ≤ 3 * π / (ρ * M) * A := mul_le_mul_of_nonneg_left this (by positivity)
  have hgood : 1 ≤ ‖torusChar M (Pi.single ν (c₀ : ZMod M)) x - 1‖ := by
    have := one_le_norm_torusChar_single_sub_one (x := x) (ν := ν) (hν ▸ hR1)
    rwa [hν] at this
  have hsbp := norm_sum_torusChar_mul_le_sum_norm_fwdDiff_iter
    (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) hgood m
  -- the stencils inside the vanishing ball contribute nothing
  have hzero : ∀ p : ι → ZMod M, torusSupDist p 0 < A →
      Δ_[Pi.single ν (c₀ : ZMod M)]^[m]
        (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) p = 0 := by
    intro p hp
    have hp' : (torusSupDist p 0 : ℝ) < S - m * c₀ := Nat.lt_ceil.1 hp
    rw [fwdDiff_iter_comp_two_pi_mul_valMinAbs_div hσ ν c₀ m p, fwdDiff_iter_eq_sum_shift]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [hvan, smul_zero]
    have hθn := norm_two_pi_mul_valMinAbs_div (N := M) p
    have hv : ‖j • ((2 * π * c₀ / M) • Pi.single ν (1 : ℝ))‖ ≤ m * (2 * π * c₀ / M) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul, Pi.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hjm (by positivity)
    calc ‖(fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M) +
          j • ((2 * π * c₀ / M) • Pi.single ν (1 : ℝ))‖
        ≤ 2 * π * torusSupDist p 0 / M + m * (2 * π * c₀ / M) :=
          (norm_add_le _ _).trans (by rw [hθn]; linarith)
      _ = 2 * π / M * (torusSupDist p 0 + m * c₀) := by ring
      _ < 2 * π / M * S := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ρ := by rw [hS]; field_simp
  have hsplit := (sum_filter_add_sum_filter_not univ (fun p : ι → ZMod M ↦
    torusSupDist p 0 < A) fun p ↦ ‖Δ_[Pi.single ν (c₀ : ZMod M)]^[m]
      (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) p‖).symm
  have hnear0 : ∑ p ∈ univ.filter (fun p : ι → ZMod M ↦ torusSupDist p 0 < A),
      ‖Δ_[Pi.single ν (c₀ : ZMod M)]^[m]
        (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) p‖ = 0 :=
    sum_eq_zero fun p hp ↦ by rw [hzero p (mem_filter.1 hp).2, norm_zero]
  rw [hsplit, hnear0, zero_add] at hsbp
  -- the far stencils
  have hset : univ.filter (fun p : ι → ZMod M ↦ ¬ torusSupDist p 0 < A) =
      ({p : ι → ZMod M | A ≤ torusSupDist p 0} : Finset _) := by
    ext p; simp
  rw [hset] at hsbp
  have hfar1 : ∀ p ∈ ({p : ι → ZMod M | A ≤ torusSupDist p 0} : Finset _),
      ‖Δ_[Pi.single ν (c₀ : ZMod M)]^[m]
        (fun q : ι → ZMod M ↦ σ fun μ ↦ 2 * π * ((q μ).valMinAbs : ℝ) / M) p‖ ≤
      C * (π / M) ^ (α - m) * (2 * π * c₀ / M) ^ m * (torusSupDist p 0 : ℝ) ^ (α - m) := by
    intro p hp
    have h := norm_fwdDiff_iter_comp_two_pi_mul_valMinAbs_div_le (N := M) hWo hσW hσ
      (C := C) (α := α) (fun θ h1 h2 ↦ hbd θ h1 h2)
      (by rw [hα, hm]; push_cast; omega) (by omega) ν hc₀1 hc4
      (hA2.trans (mem_filter.1 hp).2)
    refine h.trans_eq ?_
    rw [show π * (torusSupDist p 0 : ℝ) / M = π / M * torusSupDist p 0 by ring, mul_zpow]
    ring
  have hfar := (sum_le_sum hfar1).trans_eq (mul_sum _ _ _).symm
  have h3 := sum_filter_le_torusSupDist_zpow_le (N := M) (β := α - m) (by rw [hαmd])
    (A := A) hA1
  have hfac : 0 ≤ C * (π / M) ^ (α - m) * (2 * π * c₀ / M) ^ m :=
    mul_nonneg (mul_nonneg hC0 (zpow_pos (by positivity) _).le) (by positivity)
  have hmain := hsbp.trans (hfar.trans (mul_le_mul_of_nonneg_left h3 hfac))
  rw [hαmd, hαm, zpow_neg, zpow_neg, zpow_natCast, zpow_one] at hmain
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((M : ℝ) ^ d)⁻¹ * ‖∑ p, torusChar M p x *
          σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / M)‖
      ≤ ((M : ℝ) ^ d)⁻¹ * (C * (((π / M) ^ (d + 1))⁻¹) * (2 * π * c₀ / M) ^ m *
          (K₁ * (A : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = C * (π ^ m * (π ^ (d + 1))⁻¹ * K₁) * (2 ^ m * (c₀ : ℝ) ^ m * (A : ℝ)⁻¹ *
          (M : ℝ) * ((M : ℝ) ^ m)⁻¹) := by
        rw [div_pow, div_pow]
        field_simp
        ring
    _ ≤ C * (π ^ m * (π ^ (d + 1))⁻¹ * K₁) * (2 ^ m * ((M : ℝ) / (2 * R)) ^ m *
          (3 * π / (ρ * M)) * (M : ℝ) * ((M : ℝ) ^ m)⁻¹) := by
        gcongr
    _ = Bv * C / (ρ * (R : ℝ) ^ m) := by
        rw [hBv, div_pow]
        field_simp
        ring

end ZMod

/-! ### The symbol of the forward differences -/

/-- The symbol `θ ↦ ∏_{μ ∈ D} (e^{iθ_μ} - 1)` of the forward differences `∇_D` is smooth. -/
theorem contDiff_list_prod_cexp_sub_one (D : List ι) :
    ContDiff ℝ ∞ fun θ : ι → ℝ ↦ (D.map fun μ ↦ Complex.exp ((θ μ : ℂ) * Complex.I) - 1).prod := by
  induction D with
  | nil => simpa using contDiff_const
  | cons μ D ih =>
    have h1 : ContDiff ℝ ∞ (fun θ : ι → ℝ ↦ Complex.exp ((θ μ : ℂ) * Complex.I) - 1) :=
      (((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) μ)).mul
        contDiff_const).cexp).sub
        contDiff_const
    simpa using h1.mul ih

omit [Fintype ι] in
/-- The symbol `∏_{μ ∈ D} (e^{iθ_μ} - 1)` is `2πℤ^ι`-periodic. -/
theorem list_prod_cexp_sub_one_add_two_pi_mul_intCast (D : List ι) (θ : ι → ℝ) (n : ι → ℤ) :
    (D.map fun μ ↦ Complex.exp (((θ + fun μ ↦ 2 * π * n μ) μ : ℂ) * Complex.I) - 1).prod =
      (D.map fun μ ↦ Complex.exp ((θ μ : ℂ) * Complex.I) - 1).prod := by
  simp only [Pi.add_apply]
  congr 1
  refine List.map_congr_left fun μ _ ↦ ?_
  congr 1
  rw [show (((θ μ + 2 * π * n μ : ℝ)) : ℂ) * Complex.I =
    (θ μ : ℂ) * Complex.I + (n μ : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The symbol `∏_{μ ∈ D} (e^{iθ_μ} - 1)` vanishes to order `|D|` at `0`. -/
theorem iteratedFDeriv_list_prod_cexp_sub_one_zero_eq_zero (D : List ι) :
    ∀ i < D.length, iteratedFDeriv ℝ i
      (fun θ : ι → ℝ ↦ (D.map fun μ ↦ Complex.exp ((θ μ : ℂ) * Complex.I) - 1).prod) 0 = 0 := by
  induction D with
  | nil => intro i hi; simp at hi
  | cons μ D ih =>
    intro i hi
    have h1 : ContDiff ℝ ∞ (fun θ : ι → ℝ ↦ Complex.exp ((θ μ : ℂ) * Complex.I) - 1) :=
      (((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) μ)).mul
        contDiff_const).cexp).sub
        contDiff_const
    have h0 : ∀ i' < 1, iteratedFDeriv ℝ i' (fun θ : ι → ℝ ↦
        Complex.exp ((θ μ : ℂ) * Complex.I) - 1) 0 = 0 := by
      intro i' hi'
      interval_cases i'
      ext m
      simp [iteratedFDeriv_zero_apply]
    have := iteratedFDeriv_mul_eq_zero_of_lt_add h1 (contDiff_list_prod_cexp_sub_one D) h0 ih
      (n := i) (by simpa [add_comm] using hi) (by exact_mod_cast le_top)
    simpa using this

/-! ### The lattice multiplier kernels -/

namespace ZMod

variable [DecidableEq ι]

/-- **Uniform decay of the multiplier kernels of `P/λ`**: for a smooth `2πℤ^ι`-periodic `P`
vanishing to order `k` at `0`, with `k + d ≥ 3`, there is `C` such that for every `N` and every
`x ≠ 0` of `(ℤ/N)^ι`,
`|N^{-d} ∑_{p ≠ 0} e_p(x) P(θ_p) / ε(θ_p)| ≤ C |x|^{-(k + d - 2)}`, `θ_p = 2π p / N`,
`ε(θ_p) = λ(p)` the eigenvalue of `-Δ` and `|x|` the sup-norm torus distance to `0`. -/
theorem exists_norm_sum_torusChar_mul_div_latticeLaplaceSymbol_le {P : (ι → ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hper : ∀ θ (n : ι → ℤ), P (θ + fun μ ↦ 2 * π * n μ) = P θ) {k : ℕ}
    (hk : ∀ i < k, iteratedFDeriv ℝ i P 0 = 0) (hkd : 3 ≤ k + Fintype.card ι) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (x : ι → ZMod N), x ≠ 0 →
      ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p ∈ univ.erase 0, torusChar N p x *
          (P (fun μ ↦ 2 * π * (p μ).val / N) /
            latticeLaplaceSymbol fun μ ↦ 2 * π * (p μ).val / N)‖ ≤
        C / (torusSupDist x 0 : ℝ) ^ (k + Fintype.card ι - 2) := by
  set d := Fintype.card ι with hd
  set e := k + d - 2 with he
  have he1 : 1 ≤ e := by omega
  have hπ := pi_pos
  set σ : (ι → ℝ) → ℂ := fun θ ↦ P θ / latticeLaplaceSymbol θ with hσdef
  have hεc : ContDiff ℝ ∞ (latticeLaplaceSymbol (ι := ι)) := by
    unfold latticeLaplaceSymbol
    fun_prop
  set W : Set (ι → ℝ) := {θ | latticeLaplaceSymbol θ ≠ 0} with hW
  have hWo : IsOpen W := isOpen_ne_fun hεc.continuous continuous_const
  have hσW : ContDiffOn ℝ (e + 1 : ℕ) σ W := by
    have hfun : σ = fun θ ↦ P θ * ((latticeLaplaceSymbol θ : ℝ) : ℂ)⁻¹ := by
      funext θ; simp only [hσdef]; rw [div_eq_mul_inv]
    rw [hfun]
    exact (hP.contDiffOn.mul ((Complex.ofRealCLM.contDiff.comp hεc).contDiffOn.inv
      fun θ hθ ↦ Complex.ofReal_ne_zero.2 hθ)).of_le (by exact_mod_cast le_top)
  have hσper : ∀ θ (n : ι → ℤ), σ (θ + fun μ ↦ 2 * π * n μ) = σ θ := fun θ n ↦ by
    simp only [hσdef, hper, latticeLaplaceSymbol_add_two_pi_mul_intCast]
  have hσ0 : σ 0 = 0 := by
    rw [hσdef]
    change P 0 / ((latticeLaplaceSymbol (0 : ι → ℝ) : ℝ) : ℂ) = 0
    rw [latticeLaplaceSymbol_zero, Complex.ofReal_zero, div_zero]
  obtain ⟨C₀, hC₀⟩ := exists_norm_iteratedFDeriv_div_latticeLaplaceSymbol_le hP hk (e + 1)
  obtain ⟨B, -, hB⟩ := exists_norm_sum_torusChar_mul_le_of_symbol (ι := ι) e he1
  have hbd : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → θ ∈ W ∧
      ∀ j ≤ e + 1, ‖iteratedFDeriv ℝ j σ θ‖ ≤ C₀ * ‖θ‖ ^ ((e : ℤ) - d - j) := by
    intro θ hθ0 hθρ
    have hlow := mul_norm_sq_le_latticeLaplaceSymbol hθρ
    have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
    refine ⟨(lt_of_lt_of_le (by positivity) hlow).ne', fun j hj ↦ ?_⟩
    have hz : (e : ℤ) - d - j = (k : ℤ) - 2 - j := by
      rw [he]; push_cast [show 2 ≤ k + d by omega]; ring
    rw [hz]
    exact hC₀ j hj θ hθ0 hθρ
  refine ⟨B * C₀, fun N _ x hx ↦ ?_⟩
  have h := hB σ W C₀ hWo hσW hσper hσ0 hbd N x hx
  have hval : ∀ p : ι → ZMod N, σ (fun μ ↦ 2 * π * (p μ).val / N) =
      σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) := fun p ↦ by
    have := apply_two_pi_mul_div_eq_of_intCast_eq (N := N) hσper
      (k := fun μ ↦ ((p μ).val : ℤ)) (k' := fun μ ↦ (p μ).valMinAbs)
      (fun μ ↦ by rw [coe_valMinAbs]; simp)
    simpa using this
  have hsum : ∑ p ∈ univ.erase 0, torusChar N p x *
      (P (fun μ ↦ 2 * π * (p μ).val / N) / latticeLaplaceSymbol fun μ ↦ 2 * π * (p μ).val / N) =
        ∑ p, torusChar N p x * σ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) := by
    rw [sum_erase univ (by simp [latticeLaplaceSymbol])]
    exact sum_congr rfl fun p _ ↦ by rw [← hval]
  rw [hsum]
  exact h

/-- **The kernels of the symbols `∏_{μ ∈ D} (e^{iθ_μ} - 1) / λ` decay uniformly**:
for `D : List ι` with `|D| + d ≥ 3` there is `C` such that for every `N` and `x ≠ 0`,
`|N^{-d} ∑_{p ≠ 0} e_p(x) ∏_{μ ∈ D} (e^{2πi p_μ/N} - 1) / λ(p)| ≤ C |x|^{-(|D| + d - 2)}`,
`λ(p) = ∑_μ 4 sin²(π p_μ / N)`. -/
theorem exists_norm_sum_torusChar_mul_list_prod_div_le (D : List ι)
    (hD : 3 ≤ D.length + Fintype.card ι) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (x : ι → ZMod N), x ≠ 0 →
      ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p ∈ univ.erase 0, torusChar N p x *
          ((D.map fun μ ↦ Complex.exp ((2 * π * (p μ).val / N : ℝ) * Complex.I) - 1).prod /
            latticeLaplaceSymbol fun μ ↦ 2 * π * (p μ).val / N)‖ ≤
        C / (torusSupDist x 0 : ℝ) ^ (D.length + Fintype.card ι - 2) := by
  obtain ⟨C, hC⟩ := exists_norm_sum_torusChar_mul_div_latticeLaplaceSymbol_le
    (contDiff_list_prod_cexp_sub_one D) (list_prod_cexp_sub_one_add_two_pi_mul_intCast D)
    (iteratedFDeriv_list_prod_cexp_sub_one_zero_eq_zero D) hD
  exact ⟨C, fun N _ x hx ↦ hC N x hx⟩

/-- **`d = 4`**: `|N^{-4} ∑_{p ≠ 0} e_p(x) ∏_{μ ∈ D} (e_μ(p) - 1) / λ(p)| ≤ C |x|^{-(|D| + 2)}`,
uniformly in `N`, for every `D : List (Fin 4)`. -/
theorem exists_norm_sum_torusChar_mul_list_prod_div_le_four (D : List (Fin 4)) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (x : Fin 4 → ZMod N), x ≠ 0 →
      ‖((N : ℂ) ^ 4)⁻¹ * ∑ p ∈ univ.erase 0, torusChar N p x *
          ((D.map fun μ ↦ Complex.exp ((2 * π * (p μ).val / N : ℝ) * Complex.I) - 1).prod /
            latticeLaplaceSymbol fun μ ↦ 2 * π * (p μ).val / N)‖ ≤
        C / (torusSupDist x 0 : ℝ) ^ (D.length + 2) := by
  obtain ⟨C, hC⟩ := exists_norm_sum_torusChar_mul_list_prod_div_le D (by simp)
  refine ⟨C, fun N _ x hx ↦ ?_⟩
  have h := hC N x hx
  simp only [Fintype.card_fin, show D.length + 4 - 2 = D.length + 2 by omega] at h
  exact h

/-- **A spectral cutoff exists** (witness of the hypotheses on `χ` below): a smooth `χ : ℝ → ℝ`
with `χ = 1` on `[0, 1/4]` and `χ = 0` on `[1, ∞)`. -/
theorem _root_.exists_contDiff_eq_one_of_le_quarter_eq_zero_of_one_le :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ t → t ≤ 1 / 4 → χ t = 1) ∧
      ∀ t, 1 ≤ t → χ t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun t ht0 ht ↦ b.one_of_mem_closedBall ?_, fun t ht ↦
    b.zero_of_le_dist ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact ht
  · rw [Real.dist_eq, sub_zero]; exact ht.trans (le_abs_self t)

/-- **The spectral tail of the multiplier kernels decays one order faster, uniformly in `N`**:
for `P`
as in `exists_norm_sum_torusChar_mul_div_latticeLaplaceSymbol_le` and a smooth `χ` with `χ = 1` on
`[0, 1/4]`, `χ = 0` on `[1, ∞)`, there is `C` such that for every `N`, every `0 < s ≤ 1` and
every `x ≠ 0`, the kernel of the multiplier `P/λ · (1 - χ(λ/s²))` obeys
`|N^{-d} ∑_{p ≠ 0} e_p(x) P(θ_p) / λ(p) (1 - χ(λ(p)/s²))| ≤ C / (s |x|^{k + d - 1})`.
At physical spacing `a` (`θ = a k`, cutoff `s = a s_phys`, `|x| = |u|/a`) the scaled tail
`a^{-(k+d-2)} K` is `≤ C / (s_phys |u|^{k+d-1})`, uniformly in `a`: the dyadic momentum tail is
`O(1/s_phys)` at fixed separation. -/
theorem exists_norm_sum_torusChar_mul_div_mul_one_sub_cutoff_le {P : (ι → ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hper : ∀ θ (n : ι → ℤ), P (θ + fun μ ↦ 2 * π * n μ) = P θ) {k : ℕ}
    (hk : ∀ i < k, iteratedFDeriv ℝ i P 0 = 0) (hkd : 3 ≤ k + Fintype.card ι) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ t, 0 ≤ t → t ≤ 1 / 4 → χ t = 1)
    (hχ0 : ∀ t, 1 ≤ t → χ t = 0) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (s : ℝ), 0 < s → s ≤ 1 → ∀ x : ι → ZMod N, x ≠ 0 →
      ‖((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p ∈ univ.erase 0, torusChar N p x *
          (P (fun μ ↦ 2 * π * (p μ).val / N) /
              latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) *
            ((1 - χ (latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) / s ^ 2) : ℝ) : ℂ))‖ ≤
        C / (s * (torusSupDist x 0 : ℝ) ^ (k + Fintype.card ι - 1)) := by
  set d := Fintype.card ι with hd
  set e := k + d - 2 with he
  have he1 : 1 ≤ e := by omega
  have hme : k + d - 1 = e + 1 := by omega
  have hπ := pi_pos
  have hεc : ContDiff ℝ ∞ (latticeLaplaceSymbol (ι := ι)) := by
    unfold latticeLaplaceSymbol
    fun_prop
  set W : Set (ι → ℝ) := {θ | latticeLaplaceSymbol θ ≠ 0} with hW
  have hWo : IsOpen W := isOpen_ne_fun hεc.continuous continuous_const
  set σ : (ι → ℝ) → ℂ := fun θ ↦ P θ / latticeLaplaceSymbol θ with hσdef
  have hσW : ContDiffOn ℝ ∞ σ W := by
    have hfun : σ = fun θ ↦ P θ * ((latticeLaplaceSymbol θ : ℝ) : ℂ)⁻¹ := by
      funext θ; simp only [hσdef]; rw [div_eq_mul_inv]
    rw [hfun]
    exact hP.contDiffOn.mul ((Complex.ofRealCLM.contDiff.comp hεc).contDiffOn.inv
      fun θ hθ ↦ Complex.ofReal_ne_zero.2 hθ)
  obtain ⟨Cσ, hCσ⟩ := exists_norm_iteratedFDeriv_div_latticeLaplaceSymbol_le hP hk (e + 1)
  obtain ⟨Cw, hCw⟩ := exists_norm_iteratedFDeriv_one_sub_cutoff_le (ι := ι) hχ hχ1 hχ0 (e + 1)
  obtain ⟨B, hB0, hB⟩ := exists_norm_sum_torusChar_mul_le_of_symbol (ι := ι) e he1
  obtain ⟨Bv, hBv0, hBv⟩ := exists_norm_sum_torusChar_mul_le_of_symbol_of_eq_zero (ι := ι) e
  set Cτ : ℝ := 2 ^ (e + 1) * (Cσ * Cw) with hCτ
  set κ : ℝ := 2 * (√d + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨(Bv + B * (3 * π * (e + 1))) * Cτ * κ, fun N _ s hs hs1 x hx ↦ ?_⟩
  -- the tail symbol `τ = σ (1 - χ(ε/s²))`
  set w : (ι → ℝ) → ℂ := fun θ ↦ ((1 - χ (latticeLaplaceSymbol θ / s ^ 2) : ℝ) : ℂ) with hwdef
  have hwc : ContDiff ℝ ∞ w :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hχ.comp (hεc.div_const _)))
  set τ : (ι → ℝ) → ℂ := fun θ ↦ σ θ * w θ with hτdef
  have hτW : ContDiffOn ℝ (e + 1 : ℕ) τ W :=
    (hσW.mul hwc.contDiffOn).of_le (by exact_mod_cast le_top)
  have hτper : ∀ θ (n : ι → ℤ), τ (θ + fun μ ↦ 2 * π * n μ) = τ θ := fun θ n ↦ by
    simp only [hτdef, hσdef, hwdef, hper, latticeLaplaceSymbol_add_two_pi_mul_intCast]
  have hτ0 : τ 0 = 0 := by
    simp only [hτdef, hσdef]
    rw [latticeLaplaceSymbol_zero, Complex.ofReal_zero, div_zero, zero_mul]
  have hτbd : ∀ θ : ι → ℝ, θ ≠ 0 → ‖θ‖ ≤ 3 * π / 2 → θ ∈ W ∧
      ∀ j ≤ e + 1, ‖iteratedFDeriv ℝ j τ θ‖ ≤ Cτ * ‖θ‖ ^ ((e : ℤ) - d - j) := by
    intro θ hθ0 hθρ
    have hlow := mul_norm_sq_le_latticeLaplaceSymbol hθρ
    have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
    have hθW : θ ∈ W := (lt_of_lt_of_le (by positivity) hlow).ne'
    refine ⟨hθW, fun j hj ↦ ?_⟩
    have hwi : ∀ i ≤ j, ‖iteratedFDeriv ℝ i w θ‖ ≤ Cw * ‖θ‖ ^ ((0 : ℤ) - i) := fun i hi ↦ by
      have h1 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (i := i)
        (f := fun θ ↦ 1 - χ (latticeLaplaceSymbol θ / s ^ 2))
        (x := θ) (contDiff_const.sub (hχ.comp (hεc.div_const _))).contDiffAt
        (by exact_mod_cast le_top)
      have h2 : (⇑Complex.ofRealLI ∘ fun θ ↦ 1 - χ (latticeLaplaceSymbol θ / s ^ 2)) = w := rfl
      rw [h2] at h1
      rw [h1, zero_sub]
      exact hCw s hs i (hi.trans hj) θ hθ0 hθρ
    have h := norm_iteratedFDeriv_mul_le_of_le_zpow (𝕜 := ℝ) hWo hσW hwc.contDiffOn hθW
      (n := j) (by exact_mod_cast le_top) ht (α := (k : ℤ) - 2) (β := 0)
      (fun i hi ↦ hCσ i (hi.trans hj) θ hθ0 hθρ) hwi
    have hz : (k : ℤ) - 2 + 0 - j = (e : ℤ) - d - j := by
      rw [he]; push_cast [show 2 ≤ k + d by omega]; ring
    rw [hz] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (zpow_pos ht _).le)
    have hCσ0 : 0 ≤ Cσ * Cw := by
      have := (norm_nonneg _).trans h
      exact nonneg_of_mul_nonneg_left (by simpa [mul_assoc] using
        (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ j)).1 (by
          have hz2 : 0 < ‖θ‖ ^ ((e : ℤ) - d - j) := zpow_pos ht _
          exact nonneg_of_mul_nonneg_left this hz2)) zero_lt_one
    rw [hCτ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hCσ0
  have hCτ0 : 0 ≤ Cτ := by
    have h1 : ‖(fun _ : ι ↦ (1 : ℝ))‖ ≤ 3 * π / 2 := by
      by_cases hι : Nonempty ι
      · rw [show ‖(fun _ : ι ↦ (1 : ℝ))‖ = 1 by simp]; linarith [Real.two_le_pi]
      · rw [not_nonempty_iff] at hι
        rw [show (fun _ : ι ↦ (1 : ℝ)) = 0 from funext fun μ ↦ isEmptyElim μ, norm_zero]
        positivity
    by_cases hι : Nonempty ι
    · have hne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
        simpa using congrFun h (Classical.arbitrary ι)
      have hb := (hτbd _ hne h1).2 0 (Nat.zero_le _)
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb)
        (zpow_pos (norm_pos_iff.2 hne) _)
    · exact absurd ⟨Classical.choice (by
        by_contra h; exact hx (funext fun μ ↦ (hι ⟨μ⟩).elim))⟩ hι
  -- `τ` vanishes on the ball of radius `ρ = s / κ`
  set ρ : ℝ := s / κ with hρ
  have hρ0 : 0 < ρ := div_pos hs hκ0
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hκ0]
    have : (2 : ℝ) ≤ κ := by rw [hκ]; nlinarith [Real.sqrt_nonneg (d : ℝ)]
    linarith
  have hvan : ∀ θ : ι → ℝ, ‖θ‖ < ρ → τ θ = 0 := by
    intro θ hθ
    have hθ0 := norm_nonneg θ
    have hε : latticeLaplaceSymbol θ ≤ d * ‖θ‖ ^ 2 := by
      refine (latticeLaplaceSymbol_le θ).trans ?_
      calc ∑ μ, θ μ ^ 2 ≤ ∑ _μ : ι, ‖θ‖ ^ 2 := Finset.sum_le_sum fun μ _ ↦ by
            rw [← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm θ μ) 2
        _ = d * ‖θ‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsd : √d * ‖θ‖ < s / 2 := by
      have h1 : √d * ‖θ‖ ≤ (√d + 1) * ‖θ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hθ0
      have h2 : (√d + 1) * ‖θ‖ < (√d + 1) * ρ :=
        mul_lt_mul_of_pos_left hθ (by positivity)
      have h3 : (√d + 1) * ρ = s / 2 := by rw [hρ, hκ]; field_simp
      linarith
    have hq : latticeLaplaceSymbol θ / s ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : d * ‖θ‖ ^ 2 = (√d * ‖θ‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have h5 : (√d * ‖θ‖) ^ 2 ≤ (s / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsd.le 2
      nlinarith
    simp only [hτdef, hwdef]
    rw [hχ1 _ (div_nonneg (latticeLaplaceSymbol_nonneg θ) (by positivity)) hq, sub_self,
      Complex.ofReal_zero, mul_zero]
  -- the kernel in centred coordinates
  have hval : ∀ p : ι → ZMod N, τ (fun μ ↦ 2 * π * (p μ).val / N) =
      τ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) := fun p ↦ by
    have := apply_two_pi_mul_div_eq_of_intCast_eq (N := N) hτper
      (k := fun μ ↦ ((p μ).val : ℤ)) (k' := fun μ ↦ (p μ).valMinAbs)
      (fun μ ↦ by rw [coe_valMinAbs]; simp)
    simpa using this
  have hsum : ∑ p ∈ univ.erase 0, torusChar N p x *
      (P (fun μ ↦ 2 * π * (p μ).val / N) /
          latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) *
        ((1 - χ (latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) / s ^ 2) : ℝ) : ℂ)) =
        ∑ p, torusChar N p x * τ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) := by
    rw [sum_erase univ (by simp [latticeLaplaceSymbol])]
    exact sum_congr rfl fun p _ ↦ by rw [← hval]
  rw [hsum, hme]
  set R := torusSupDist x 0 with hR
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 fun h ↦ hx ((torusSupDist_eq_zero_iff x).1 h)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hfin : (Bv + B * (3 * π * (e + 1))) * Cτ * κ / (s * (R : ℝ) ^ (e + 1)) =
      (Bv + B * (3 * π * (e + 1))) * Cτ / (ρ * (R : ℝ) ^ (e + 1)) := by
    rw [hρ]; field_simp
  rw [hfin]
  rcases le_or_gt (3 * π * (e + 1)) (ρ * R) with hlarge | hsmall
  · refine (hBv τ W Cτ ρ hWo hτW hτper (fun θ h1 h2 ↦ ⟨(hτbd θ h1 h2).1,
      (hτbd θ h1 h2).2 (e + 1) le_rfl⟩) hρ0 hρ1 hvan N x hx hlarge).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg hB0 (by positivity))) hCτ0
  · have h := hB τ W Cτ hWo hτW hτper hτ0 hτbd N x hx
    refine h.trans ?_
    rw [div_le_div_iff₀ (pow_pos hRpos _) (by positivity)]
    have hRe : (R : ℝ) ^ (e + 1) = R * R ^ e := by ring
    rw [hRe]
    have hBC : 0 ≤ B * Cτ := mul_nonneg hB0 hCτ0
    have hkey : B * Cτ * (ρ * (R * R ^ e)) ≤ B * Cτ * (3 * π * (e + 1)) * R ^ e := by
      have : ρ * (R * R ^ e) = (ρ * R) * R ^ e := by ring
      rw [this, mul_assoc (B * Cτ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall.le
        (pow_nonneg hRpos.le _)) hBC
    have hBv' : 0 ≤ Bv * Cτ * R ^ e := by positivity
    nlinarith

end ZMod
