/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCubicTerm
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormDual

/-!
# The Hessian of the holomorphic Wilson remainder on complex fields

The marked-occurrence bounds of research note rs103 (5.1) and (5.3) for the **holomorphic
half-sum** of the Wilson plaquette terms on the complexified chart (T. Bałaban, CMP 102 (1985),
277, (24)–(25), (31), for `A` in the complexified Lie algebra): for a complex field `Z` and a
unitary background `W`, `½ (τ V(∂p) + τ V(∂p)⁻¹)`, `V = exp (i Z) W`, is expanded by degree in
`LatticeGauge.trace_plaquetteHolonomy_expField_smul_add_inv_eq` with `y = i g`,
`y′ = -i g^{rev}`, `g` the covariant generators of `Z` on `∂p` (`covPathGens`).

* `norm_fderiv_fderiv_sum_prod_exp_sub_expProdTaylor_clm_le`,
  `norm_fderiv_fderiv_sum_expProdTaylor_succ_sub_clm_le`: the second derivative of a sum of
  functionals `σ_q` (with `‖σ_q a‖ ≤ c_q ν a`) of the Taylor remainders `R_{n+2}`, resp. the
  homogeneous parts `T_{n+3} - T_{n+2}`, of products of exponentials of continuous linear maps of
  any real normed space (`List.seminorm_prod_exp_sub_expProdTaylor_sub_sub_le`,
  `List.seminorm_expProdTaylor_succ_sub_sub_sub_le` on the second differences);
* `exists_clm_covPathGens`, `sum_seminorm_covPathGens_le`: the covariant generators of a complex
  field are complex continuous linear in it, and their `ν`-mass is at most that of the field on
  the links of the path;
* `covPathGens_add_eq_of_forall_mem_pathLinks`, `fderiv_fderiv_apply_eq_zero_of_forall_add_smul`,
  `fderiv_fderiv_smul_sum_covPathGens_single_eq_zero`: **locality** (rs103 §5.3): the generators
  read the field only on the path, and for a `C²` plaquette sum
  `N(Z) = c' ∑_{p ∈ P} g_p(G_p(c Z))` of functions of the generators, `D²N(Y)[u][z δ_b] = 0`
  whenever `u` vanishes on the links of the plaquettes of `P` through `b`;
* `norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm`: the degree `≥ 4` part
  `∑_p ½ (τ (R₄(y) W_p) + τ (W_p⁻¹ R₄(y′)))` has
  `‖D²(Y)[k][h]‖ ≤ ∑_p (∑_{l ∈ ∂p} ν (h l)) |k|(∂p) |Y|(∂p)² e^{|Y|(∂p)}/2` at every complex
  field `Y`;
* `norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm`: the curvature part of the cubic
  coefficient `∑_p ½ (τ ((T₄ - T₃)(y) (W_p - 1)) + τ ((W_p⁻¹ - 1)(T₄ - T₃)(y′)))` has
  `‖D²(Y)[k][h]‖ ≤ ∑_p ‖W_p - 1‖ (∑_{l ∈ ∂p} ν (h l)) |k|(∂p) |Y|(∂p)`;
* `norm_fderiv_fderiv_quarticRemainder_halfSum_single_le_seminorm`,
  `norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_single_le_seminorm`: the single-link rows
  over any plaquette set, `‖Y(l)‖ ≤ u`, `‖k(l)‖ ≤ v`, `‖W_p - 1‖ ≤ δ`:
  `64 (d - 1) u² e^{4u} v ν z` and `32 (d - 1) δ u v ν z` (rs103 (5.2), (5.4) at unit scale);
* `mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_single_le`,
  `mul_norm_fderiv_fderiv_scaled_cubicTerm_mul_sub_one_halfSum_single_le`: the scaled rows at mesh
  `η`, `S(Z) = η^{d-4} V(η Z)`, with link scales (`η ≤ ℓ_l`, ratio `≤ χ` on a plaquette) in the
  trace-dual form, `ℓ_b³ ‖η^{-d} D²S(Y)[k][z δ_b]‖ ≤ 64 (d - 1) χ³ r² e^{4r} U ν z`, resp.
  `32 (d - 1) χ³ α r U ν z`, for `ℓ_l ‖Y_l‖ ≤ r`, `ℓ_l ‖k_l‖ ≤ U` on the plaquettes through `b`
  only: the quartic and curvature-cubic pieces of rs103 (5.8)–(5.9) at complex fields, with the
  localized input of rs103 §5.3 (the row vanishes when `k` vanishes on the plaquettes through
  `b`); helpers `sum_le_two_mul_of_le_count_mul`, `norm_le_mul_div_of_mem_pathLinks`;
* `norm_fderiv_fderiv_quarticRemainder_halfSum_single_single_le_sum_seminorm`,
  `norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_single_single_le_sum_seminorm`: the entries
  between two links, `‖D²(Y)[w δ_{b'}][z δ_b]‖ ≤ (∑_{p ∈ P} #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ν z`
  with `c_p = |Y|(∂p)² e^{|Y|(∂p)}/2`, resp. `‖W_p - 1‖ |Y|(∂p)` (`sum_norm_single_apply`).

These are the bounds of the Hermitian chart (`abs_fderiv_fderiv_quarticRemainder_le_seminorm`,
`abs_fderiv_fderiv_cubicTerm_mul_le_seminorm`) on the whole complexified chart, with the same
constants (the half-sum costs no factor two). On the Hermitian chart the half-sums are the real
pieces, plaquette by plaquette:

* `List.expProdTaylor_append_singleton`, `List.star_expProdTaylor`, `List.star_prod_map_exp`:
  `T_n(X ++ [x]) = ∑_j T_{n-j}(X) x^j/j!`, `T_n(X)⋆ = T_n((X⋆)^{rev})`, `(∏ exp X)⋆ =
  ∏ exp (X⋆)^{rev}`;
* `star_eq_of_mem_covPathGens`, `backgroundGenerators_eq_map_covPathGens`,
  `map_star_backgroundGenerators`: on a Hermitian field `Y` the covariant generators are
  Hermitian, `y = z_p(Y)` (`backgroundGenerators`) and `y′ = (z_p(Y)⋆)^{rev}`;
* `halfSum_quarticRemainder_eq_re`, `halfSum_cubicTerm_mul_sub_one_eq_re` (any `⋆`-functional
  `τ`), `halfSum_quarticRemainder_traceCLM_eq_reTrace`,
  `halfSum_cubicTerm_mul_sub_one_traceCLM_eq_reTrace` (the trace, `traceCLM_star`): the half-sums
  are `re tr (R₄(z_p) W_p)` and `re tr ((T₄ - T₃)(z_p)(W_p - 1))`, the pieces of the real raw
  Wilson Hessian (rs103 (5.9), `TruncatedResponseTower.mul_srcScale_pow_three_mul_norm_
  reTraceForce_scaled_cubicRemainder_le`).

The derivatives are the complex second derivatives of the holomorphic half-sums
(`List.contDiff_prod_exp_sub_expProdTaylor_clm`, `List.contDiff_expProdTaylor_clm` over `ℂ`
through `exists_clm_covPathGens_smul`); they equal the real second derivatives
(`ContDiffAt.restrictScalars_fderiv_fderiv_apply`), on which the bounds are proved.

**The flat-trace cubic at complex fields.** The holomorphic flat cubic
`F(Z) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y)) + τ ((T₄ - T₃)(y′)))`:

* `halfSum_flatCubicTerm_eq_re`, `sum_halfSum_flatCubicTerm_smul`,
  `contDiff_sum_halfSum_flatCubicTerm`: on the Hermitian chart it is `Re τ ((T₄ - T₃)(z_p))`; it
  is homogeneous of degree three over `ℂ` and `C^k` over `ℂ`;
* `fderiv_fderiv_apply_single_eq_traceCLM_of_reTraceForce`: a `C³` cubic form `F` on complex
  matrix fields extending a real `f` has `D²F(Z)[u][z δ_b] = tr (B(Z, u) z)` for every
  `ℂ`-bilinear `B` agreeing at Hermitian fields with the trace-dual force
  `(reTraceForce (D²f(Y)) k)(b)`;
* `fderiv_fderiv_halfSum_flatCubicTerm_single_eq`,
  `smul_fderiv_fderiv_scaled_halfSum_flatCubicTerm_single_eq`: the complex Hessian of the
  holomorphic flat cubic, unscaled and at mesh `η`, is the complexified force Hessian `H^ℂ`
  (`H^ℂ_η = η⁻¹ H^ℂ`) of `BackgroundQuarticHessian` in the trace pairing,
  `η^{-d} D²S(Y)[u][z δ_b] = tr (H^ℂ_η(Y, u) z)`.

`traceForce`, `traceCLM_traceForce_apply_mul`, `norm_traceForce_apply_le`: the complex trace-dual
force of a complex Hessian, `tr ((traceForce B k)(x) z) = B k (δ_x z)`, bounded in operator norm
by the trace-norm dual bound of its rows (`Matrix.norm_le_of_forall_norm_trace_mul_le`).

**The measured complex force kernels** (rs103 §6.1 on the complexified chart):

* `isKernelBounded_measuredKernelOfCLM_traceForce_of_norm_le`: a complex Hessian with
  plaquette-local entries `(∑_p #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ‖z‖₁` has a two-sided bounded
  operator-valued measured kernel (`Matrix.measuredKernelOfCLM` of
  `(traceForce B).restrictScalars ℝ`), `8 (d - 1) κ e^{ρ a₀}`
  (`isKernelBounded_of_norm_le_sum_count_mul`); at mesh `η` with link scales:
  `isKernelBounded_measuredKernelOfCLM_traceForce_scaled_of_norm_le`;
* `isKernelBounded_measuredKernelOfCLM_traceForce_scaled_quarticRemainder_halfSum`,
  `isKernelBounded_measuredKernelOfCLM_traceForce_scaled_cubicTerm_mul_sub_one_halfSum`: the
  quartic and curvature-cubic lines of rs103 (5.8) at complex fields `‖a_b‖ ≤ r / ℓ_b`,
  `64 (d - 1) χ³ r² e^{4r} e^{ρ a₀}` and `32 (d - 1) χ³ α r e^{ρ a₀}`, the constants of the
  Hermitian chart (normalizer arithmetic `div_mul_inv_sq_mul_sq_mul_exp_le`,
  `div_mul_inv_sq_mul_mul_le_of_mul_sq_le`).

The complex raw (5.9) row and force and the tower kernels are assembled from these in
`TruncatedResponseHessian`.

All are auxiliary toward the Hessian bound CMP 102b (189), NOT the source statement: the flat-cubic
piece is bounded as a row in the jet norm, not by an operator-valued measured kernel; the source
chart, its exterior constraints and the jet-kernel factorization (6.3), (6.5) are owed
(Divergences row CMP102b-P4-C4).
-/

@[expose] public section

open NormedSpace

namespace List

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **The Taylor polynomial of a product of exponentials with one more factor on the right**:
`T_n(X ++ [x]) = ∑_{j<n} T_{n-j}(X) x^j/j!` (the right-hand form of `expProdTaylor_cons`). -/
theorem expProdTaylor_append_singleton (n : ℕ) (X : List 𝔸) (x : 𝔸) :
    expProdTaylor n (X ++ [x]) =
      ∑ j ∈ Finset.range n, expProdTaylor (n - j) X * ((j.factorial : ℝ)⁻¹ • x ^ j) := by
  induction X generalizing n with
  | nil =>
    rw [List.nil_append, expProdTaylor_cons]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have : n - j ≠ 0 := by
      have := Finset.mem_range.1 hj
      omega
    simp [this]
  | cons y Y ih =>
    rw [List.cons_append, expProdTaylor_cons]
    simp only [ih, Finset.mul_sum, expProdTaylor_cons, Finset.sum_mul]
    refine (Finset.sum_comm' (s' := fun j ↦ Finset.range (n - j)) (t' := Finset.range n)
      fun i j ↦ by simp only [Finset.mem_range]; omega).trans
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Nat.sub_right_comm, mul_assoc]

/-- **The star of the Taylor polynomial of a product of exponentials** is the Taylor polynomial of
the reversed starred factors: `star (T_n(X)) = T_n((X.map star).reverse)`. -/
theorem star_expProdTaylor [StarRing 𝔸] [StarModule ℝ 𝔸] (n : ℕ) (X : List 𝔸) :
    star (expProdTaylor n X) = expProdTaylor n (X.map star).reverse := by
  induction X generalizing n with
  | nil =>
    simp only [expProdTaylor_nil, List.map_nil, List.reverse_nil]
    split_ifs <;> simp
  | cons x X ih =>
    rw [List.map_cons, List.reverse_cons, expProdTaylor_append_singleton,
      expProdTaylor_cons, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, ih, star_smul, star_pow, star_trivial]

omit [NormedAlgebra ℝ 𝔸] in
/-- **The star of a product of exponentials** is the product of the exponentials of the reversed
starred factors. -/
theorem star_prod_map_exp [CompleteSpace 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸] (X : List 𝔸) :
    star (X.map exp).prod = (((X.map star).reverse).map exp).prod := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.map_cons, List.prod_cons, star_mul, ih, star_exp, List.map_cons, List.reverse_cons,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

end List

namespace LatticeGauge

section Generic

variable {Q E F 𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Hessian of a sum of functionals of Taylor remainders of products of exponentials of
linear maps**: for continuous linear maps `ℓ : E →L[ℝ] 𝔸` in lists `M q`, functionals `σ q` with
`‖σ q a‖ ≤ c_q ν a` and a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`,
`F(w) = ∑_{q ∈ P} σ_q (R_{n+2}(M_q w))`, `R_{n+2} = ∏ exp - T_{n+2}`, satisfies
`‖D²F(v)[k][h]‖ ≤ ∑_{q ∈ P} c_q (∑ ν (ℓ h)) (∑ ‖ℓ k‖) (e^{a_q} - ∑_{j<n} a_q^j/j!)`,
`a_q = ∑_{ℓ ∈ M q} ‖ℓ v‖` (`List.seminorm_prod_exp_sub_expProdTaylor_sub_sub_le` on the second
differences). -/
theorem norm_fderiv_fderiv_sum_prod_exp_sub_expProdTaylor_clm_le [CompleteSpace 𝔸]
    (ν : Seminorm ℝ 𝔸) (hν : Continuous ν) (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ) (P : Finset Q) (σ : Q → 𝔸 →L[ℝ] F)
    {c : Q → ℝ} (hc : ∀ q, 0 ≤ c q) (hσ : ∀ q a, ‖σ q a‖ ≤ c q * ν a)
    (M : Q → List (E →L[ℝ] 𝔸)) (v h k : E) :
    ‖fderiv ℝ (fderiv ℝ fun w : E ↦ ∑ q ∈ P, σ q ((((M q).map (· w)).map exp).prod -
        List.expProdTaylor (n + 2) ((M q).map (· w)))) v k h‖ ≤
      ∑ q ∈ P, c q * (((M q).map fun ℓ ↦ ν (ℓ h)).sum * ((M q).map fun ℓ ↦ ‖ℓ k‖).sum *
        (Real.exp ((M q).map fun ℓ ↦ ‖ℓ v‖).sum -
          ∑ j ∈ Finset.range n, ((M q).map fun ℓ ↦ ‖ℓ v‖).sum ^ j / j.factorial)) := by
  have hC : ContDiff ℝ 2 fun w : E ↦ ∑ q ∈ P, σ q ((((M q).map (· w)).map exp).prod -
      List.expProdTaylor (n + 2) ((M q).map (· w))) :=
    ContDiff.sum fun q _ ↦ (σ q).contDiff.comp
      (List.contDiff_prod_exp_sub_expProdTaylor_clm (n + 2) (M q))
  have hD := hC.differentiable (by norm_num)
  have hD2 := (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v
  refine (hD.seminorm_fderiv_fderiv_apply_le_of_le hD2 h k (ν := normSeminorm ℝ F)
    continuous_norm (Φ := fun s t ↦ ∑ q ∈ P, c q * (((M q).map fun ℓ ↦ ν (ℓ h)).sum *
      ((M q).map fun ℓ ↦ ‖ℓ k‖).sum *
      (Real.exp (((M q).map fun ℓ ↦ ‖ℓ v‖).sum + s * ((M q).map fun ℓ ↦ ‖ℓ h‖).sum +
          t * ((M q).map fun ℓ ↦ ‖ℓ k‖).sum) -
        ∑ j ∈ Finset.range n, (((M q).map fun ℓ ↦ ‖ℓ v‖).sum +
          s * ((M q).map fun ℓ ↦ ‖ℓ h‖).sum + t * ((M q).map fun ℓ ↦ ‖ℓ k‖).sum) ^ j /
            j.factorial))) ?_ ?_ ?_).trans_eq ?_
  · exact fun t ↦ Continuous.continuousAt (continuous_finsetSum _ fun q _ ↦
      continuous_const.mul (continuous_const.mul
        ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop))))
  · exact Continuous.continuousAt (continuous_finsetSum _ fun q _ ↦
      continuous_const.mul (continuous_const.mul
        ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop))))
  · intro s hs t ht
    rw [coe_normSeminorm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [← map_sub, ← map_sub, ← map_sub]
    have hΔ := List.seminorm_prod_exp_sub_expProdTaylor_sub_sub_le ν hν hl hr n
      ((M q).map fun ℓ ↦ (ℓ v, s • ℓ h, t • ℓ k))
    simp only [List.map_map, Function.comp_def, norm_smul, map_smul_eq_mul,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, List.sum_map_add,
      List.sum_map_mul_left] at hΔ
    simp only [map_add, map_smul, List.map_map, Function.comp_def]
    refine (hσ q _).trans ((mul_le_mul_of_nonneg_left hΔ (hc q)).trans_eq ?_)
    ring
  · simp only [zero_mul, add_zero]

/-- **The Hessian of a sum of functionals of homogeneous parts of products of exponentials of
linear maps**: in the setting of `norm_fderiv_fderiv_sum_prod_exp_sub_expProdTaylor_clm_le`
(`ν` not necessarily continuous), the parts `P_{n+2} = T_{n+3} - T_{n+2}` of degree `n + 2`
satisfy `‖D²F(v)[k][h]‖ ≤ ∑_{q ∈ P} c_q (∑ ν (ℓ h)) (∑ ‖ℓ k‖) a_q^n/n!`
(`List.seminorm_expProdTaylor_succ_sub_sub_sub_le`). -/
theorem norm_fderiv_fderiv_sum_expProdTaylor_succ_sub_clm_le (ν : Seminorm ℝ 𝔸)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (P : Finset Q) (σ : Q → 𝔸 →L[ℝ] F) {c : Q → ℝ} (hc : ∀ q, 0 ≤ c q)
    (hσ : ∀ q a, ‖σ q a‖ ≤ c q * ν a) (M : Q → List (E →L[ℝ] 𝔸)) (v h k : E) :
    ‖fderiv ℝ (fderiv ℝ fun w : E ↦ ∑ q ∈ P, σ q (List.expProdTaylor (n + 3) ((M q).map (· w)) -
        List.expProdTaylor (n + 2) ((M q).map (· w)))) v k h‖ ≤
      ∑ q ∈ P, c q * (((M q).map fun ℓ ↦ ν (ℓ h)).sum * ((M q).map fun ℓ ↦ ‖ℓ k‖).sum *
        (((M q).map fun ℓ ↦ ‖ℓ v‖).sum ^ n / n.factorial)) := by
  have hC : ContDiff ℝ 2 fun w : E ↦ ∑ q ∈ P, σ q (List.expProdTaylor (n + 3)
      ((M q).map (· w)) - List.expProdTaylor (n + 2) ((M q).map (· w))) :=
    ContDiff.sum fun q _ ↦ (σ q).contDiff.comp
      ((List.contDiff_expProdTaylor_clm (n + 3) (M q)).sub
        (List.contDiff_expProdTaylor_clm (n + 2) (M q)))
  have hD := hC.differentiable (by norm_num)
  have hD2 := (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v
  refine (hD.seminorm_fderiv_fderiv_apply_le_of_le hD2 h k (ν := normSeminorm ℝ F)
    continuous_norm (Φ := fun s t ↦ ∑ q ∈ P, c q * (((M q).map fun ℓ ↦ ν (ℓ h)).sum *
      ((M q).map fun ℓ ↦ ‖ℓ k‖).sum *
      ((((M q).map fun ℓ ↦ ‖ℓ v‖).sum + s * ((M q).map fun ℓ ↦ ‖ℓ h‖).sum +
          t * ((M q).map fun ℓ ↦ ‖ℓ k‖).sum) ^ n / n.factorial))) ?_ ?_ ?_).trans_eq ?_
  · exact fun t ↦ Continuous.continuousAt (continuous_finsetSum _ fun q _ ↦ by fun_prop)
  · exact Continuous.continuousAt (continuous_finsetSum _ fun q _ ↦ by fun_prop)
  · intro s hs t ht
    rw [coe_normSeminorm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [← map_sub, ← map_sub, ← map_sub]
    have hΔ := List.seminorm_expProdTaylor_succ_sub_sub_sub_le ν hl hr n
      ((M q).map fun ℓ ↦ (ℓ v, s • ℓ h, t • ℓ k))
    simp only [List.map_map, Function.comp_def, norm_smul, map_smul_eq_mul,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, List.sum_map_add,
      List.sum_map_mul_left] at hΔ
    simp only [map_add, map_smul]
    refine (hσ q _).trans ((mul_le_mul_of_nonneg_left hΔ (hc q)).trans_eq ?_)
    ring
  · simp only [zero_mul, add_zero]

end Generic

/-- **A second derivative vanishes along directions that no summand reads together**: if
`f = ∑_{q ∈ P} G_q` is `C²` over `ℂ` and every `G_q` is invariant under complex translations along
`h` or along `k`, then `D²f(x)[k][h] = 0`: the mixed second differences of `f` vanish
(`Differentiable.seminorm_fderiv_fderiv_apply_le_of_le` with majorant `0`, on the real second
derivative, `ContDiffAt.restrictScalars_fderiv_fderiv_apply`). -/
theorem fderiv_fderiv_apply_eq_zero_of_forall_add_smul {Q E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}
    (hf : ContDiff ℂ 2 f) (P : Finset Q) (G : Q → E → F) (hG : ∀ y, f y = ∑ q ∈ P, G q y)
    {h k : E} (hloc : ∀ q ∈ P,
      (∀ y (s : ℂ), G q (y + s • h) = G q y) ∨ ∀ y (t : ℂ), G q (y + t • k) = G q y)
    (x : E) : fderiv ℂ (fderiv ℂ f) x k h = 0 := by
  rw [hf.contDiffAt.restrictScalars_fderiv_fderiv_apply ℝ k h]
  have hR : ContDiff ℝ 2 f := hf.restrict_scalars ℝ
  have hD := hR.differentiable (by norm_num)
  have hD2 := (hR.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have key := hD.seminorm_fderiv_fderiv_apply_le_of_le hD2 h k (ν := normSeminorm ℝ F)
    continuous_norm (Φ := fun _ _ ↦ 0) (fun _ ↦ continuousAt_const) continuousAt_const
    fun s _ t _ ↦ by
      simp only [coe_normSeminorm, mul_zero, norm_le_zero_iff]
      rw [hG, hG, hG, hG, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) s h, RCLike.real_smul_eq_coe_smul (K := ℂ) t k]
      rcases hloc q hq with H | H
      · rw [add_right_comm, H, H]
        exact sub_self _
      · rw [H, H, sub_self, sub_self, sub_zero]
  simpa only [coe_normSeminorm, norm_le_zero_iff] using key

section Complex

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The covariant generators are complex continuous linear in the field**: along a path, the
covariant generators of a complex field `Z` (`covPathGens`) are `M.map (· Z)` for a list `M` of
complex continuous linear maps `(LatticeLink X ι → A) →L[ℂ] A` (the complex form of
`exists_clm_backgroundGenerators`). -/
theorem exists_clm_covPathGens (x : X) (w : List (ι × Bool)) :
    ∃ M : List ((LatticeLink X ι → A) →L[ℂ] A), ∀ Z, covPathGens e W Z x w = M.map (· Z) := by
  have cj : ∀ u : unitary A, ∃ f : A →L[ℂ] A, ∀ a, f a = unitaryConj u a := fun u ↦
    ⟨{ toFun := unitaryConj u
       map_add' := map_add (unitaryConj u)
       map_smul' := unitaryConj_smul_complex u
       cont := (unitaryConj u).continuous }, fun _ ↦ rfl⟩
  choose f hf using cj
  induction w generalizing x with
  | nil => exact ⟨[], fun _ ↦ rfl⟩
  | cons s w ih =>
    obtain ⟨M, hM⟩ := ih (stepTarget e x s)
    obtain ⟨μ, _ | _⟩ := s
    · refine ⟨-((f (W ⟨x - e μ, μ⟩)⁻¹).comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink X ι ↦ A) ⟨x - e μ, μ⟩)) ::
          M.map fun g ↦ (f (stepTransport e W x (μ, false))).comp g, fun Z ↦ ?_⟩
      rw [covPathGens_cons e W Z x _ w, hM, covStepGen_unitary]
      simp only [List.map_cons, List.map_map, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · simp [hf]
      · exact List.map_congr_left fun g _ ↦ by simp [hf]
    · refine ⟨ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink X ι ↦ A) ⟨x, μ⟩ ::
          M.map fun g ↦ (f (stepTransport e W x (μ, true))).comp g, fun Z ↦ ?_⟩
      rw [covPathGens_cons e W Z x _ w, hM, covStepGen_unitary]
      simp only [List.map_cons, List.map_map, ↓reduceIte]
      congr 1
      exact List.map_congr_left fun g _ ↦ by simp [hf]

/-- The scaled covariant generators `c g` of a complex field along a path, and their reversal
`c g^{rev}`, are `M.map (· Z)` for lists `M` of complex continuous linear maps
(`exists_clm_covPathGens`). -/
theorem exists_clm_covPathGens_smul (x : X) (w : List (ι × Bool)) (c : ℂ) :
    (∃ M : List ((LatticeLink X ι → A) →L[ℂ] A), ∀ Z,
      (covPathGens e W Z x w).map (c • ·) = M.map (· Z)) ∧
    ∃ M : List ((LatticeLink X ι → A) →L[ℂ] A), ∀ Z,
      (covPathGens e W Z x w).reverse.map (c • ·) = M.map (· Z) := by
  obtain ⟨M, hM⟩ := exists_clm_covPathGens e W x w
  refine ⟨⟨M.map (c • ·), fun Z ↦ ?_⟩, ⟨M.reverse.map (c • ·), fun Z ↦ ?_⟩⟩
  · rw [hM, List.map_map, List.map_map]
    rfl
  · simp only [hM, List.map_reverse, List.map_map]
    rfl

/-- **The covariant generators read the field only on the links of the path**: adding a field
that vanishes on `pathLinks e x w` does not change them. -/
theorem covPathGens_add_eq_of_forall_mem_pathLinks (Z h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) (hh : ∀ l ∈ pathLinks e x w, h l = 0) :
    covPathGens e W (Z + h) x w = covPathGens e W Z x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathLinks_cons] at hh
    rw [covPathGens_cons, covPathGens_cons,
      ih _ fun l hl ↦ hh l (List.mem_cons_of_mem _ hl)]
    have h0 := hh _ List.mem_cons_self
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;>
      simp only [stepLink, Bool.false_eq_true, ↓reduceIte] at h0 <;>
      simp [covStepGen_unitary, h0]

/-- **The `ν`-mass of the covariant generators** is at most the `ν`-mass of the field on the links
of the path, for a seminorm with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖` (the complex form of
`sum_seminorm_backgroundGenerators_le`). -/
theorem sum_seminorm_covPathGens_le {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    ((covPathGens e W Z x w).map ν).sum ≤ ((pathLinks e x w).map fun l ↦ ν (Z l)).sum := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [covPathGens_cons, pathLinks_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.map_map]
    refine add_le_add ?_ ((List.sum_le_sum fun z _ ↦
      seminorm_unitaryConj_apply_le hl hr _ z).trans (ih _))
    obtain ⟨μ, _ | _⟩ := s
    · simp only [covStepGen_unitary, stepLink, Bool.false_eq_true, ↓reduceIte, map_neg_eq_map]
      exact seminorm_unitaryConj_apply_le hl hr _ _
    · simp [covStepGen_unitary, stepLink]

/-- **The covariant generators of a Hermitian field are Hermitian** (`unitaryConj` commutes with
the star). -/
theorem star_eq_of_mem_covPathGens {Z : LatticeLink X ι → A} (hZ : ∀ l, star (Z l) = Z l)
    (x : X) (w : List (ι × Bool)) : ∀ g ∈ covPathGens e W Z x w, star g = g := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    intro g hg
    rw [covPathGens_cons, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · obtain ⟨μ, _ | _⟩ := s
      · simp only [covStepGen_unitary, Bool.false_eq_true, ↓reduceIte, star_neg,
          hZ, unitaryConj_apply, star_mul, star_star, mul_assoc]
      · simp only [covStepGen_unitary, ↓reduceIte, hZ]
    · rw [unitaryConj_apply, star_mul, star_mul, star_star, ih _ g' hg', mul_assoc]

/-- **On a Hermitian field the background generators are `i` times the covariant generators**:
`z = i g` (`backgroundGenerators`, `covPathGens`), the Hermitian chart inside the complexified
one. -/
theorem backgroundGenerators_eq_map_covPathGens (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) : backgroundGenerators e W Y x w =
      (covPathGens e W (fun l ↦ (Y l : A)) x w).map (Complex.I • ·) := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [backgroundGenerators, covPathGens_cons, ih, List.map_cons, List.map_map, List.map_map]
    congr 1
    · rw [covStepGen_unitary]
      rfl
    · exact List.map_congr_left fun g _ ↦ by
        simp only [Function.comp_apply, unitaryConj_smul_complex]

/-- **The reversed starred background generators are the generators `y′ = -i g^{rev}` of the
inverse word** on a Hermitian field. -/
theorem map_star_backgroundGenerators (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    ((backgroundGenerators e W Y x w).map star).reverse =
      (covPathGens e W (fun l ↦ (Y l : A)) x w).reverse.map ((-Complex.I) • ·) := by
  rw [backgroundGenerators_eq_map_covPathGens, List.map_map, List.map_reverse]
  congr 1
  refine List.map_congr_left fun g hg ↦ ?_
  rw [Function.comp_apply, star_smul, star_eq_of_mem_covPathGens e W
    (fun l ↦ IsSelfAdjoint.star_eq (Y l).2) x w g hg, Complex.star_def, Complex.conj_I]

variable [LinearOrder ι]

/-- **The Hessian of the holomorphic quartic remainder on complex fields, in a trace-dual
seminorm** (two marked directions, research note rs103 (5.1) for the holomorphic half-sum;
auxiliary toward CMP 102b (189), NOT the source statement): on a finite lattice, for a continuous
seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, a complex functional `τ` with
`‖τ a‖ ≤ ν a`, a plaquette set `P` and a background `W` of any flux, the part of degree `≥ 4` of
the holomorphic plaquette terms `½ (τ (V(∂p)) + τ (V(∂p)⁻¹))`, `V = exp (i Z) W`
(`trace_plaquetteHolonomy_expField_smul_add_inv_eq`: `y = i g`, `y′ = -i g^{rev}`, `g` the
covariant generators of `Z` on `∂p`),
`V₄(Z) = ∑_{p ∈ P} ½ (τ (R₄(y) W_p) + τ (W_p⁻¹ R₄(y′)))`, `R₄ = ∏ exp - T₄`, has at every complex
field `Y` and complex directions `h`, `k` the complex Hessian bound
`‖D²V₄(Y)[k][h]‖ ≤ ∑_{p ∈ P} (∑_{l ∈ ∂p} ν (h l)) |k|(∂p) |Y|(∂p)² e^{|Y|(∂p)}/2`,
`|Z|(∂p) = ∑_{l ∈ ∂p} ‖Z l‖` (operator norms): the bound of the Hermitian chart
(`abs_fderiv_fderiv_quarticRemainder_le_seminorm`) on the whole complexified chart. -/
theorem norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm [Finite X] [Finite ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (Y h k : LatticeLink X ι → A) :
    ‖fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W Z p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) Y k h‖ ≤
      ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l)).sum *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum *
          (((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ^ 2 *
            Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum / 2) := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  refine (congrArg norm (ContDiffAt.restrictScalars_fderiv_fderiv_apply ℝ ?_ k h)).trans_le
    ?_
  · refine ContDiff.contDiffAt (ContDiff.sum fun p _ ↦ ?_)
    refine contDiff_const.mul (ContDiff.add ?_ ?_)
    · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) Complex.I).1
      simp only [hM]
      exact τ.contDiff.comp
        ((List.contDiff_prod_exp_sub_expProdTaylor_clm 4 M).mul contDiff_const)
    · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) (-Complex.I)).2
      simp only [hM]
      exact τ.contDiff.comp
        (contDiff_const.mul (List.contDiff_prod_exp_sub_expProdTaylor_clm 4 M))
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : ∀ a : A, τ a = 0 := fun a ↦ by rw [Subsingleton.elim a 0, map_zero]
    refine (le_of_eq ?_).trans (Finset.sum_nonneg fun p _ ↦ ?_)
    · simp [h0]
    have h1 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l)).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact apply_nonneg ν _
    have h2 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    positivity
  have hu1 (u : unitary A) : ‖(u : A)‖ ≤ 1 := (CStarRing.norm_coe_unitary u).le
  choose Mc hMc using fun p : LatticePlaquette X ι ↦
    exists_clm_covPathGens e W p.site (squareWord p)
  let M : LatticePlaquette X ι × Bool → List ((LatticeLink X ι → A) →L[ℝ] A) := fun q ↦
    cond q.2 ((Mc q.1).map fun f ↦ (Complex.I • f).restrictScalars ℝ)
      ((Mc q.1).reverse.map fun f ↦ ((-Complex.I) • f).restrictScalars ℝ)
  let σ : LatticePlaquette X ι × Bool → A →L[ℝ] ℂ := fun q ↦
    cond q.2 ((((2 : ℂ)⁻¹ • τ).restrictScalars ℝ).comp
        ((ContinuousLinearMap.mul ℝ A).flip ((plaquetteHolonomy e W q.1 : unitary A) : A)))
      ((((2 : ℂ)⁻¹ • τ).restrictScalars ℝ).comp
        (ContinuousLinearMap.mul ℝ A (((plaquetteHolonomy e W q.1)⁻¹ : unitary A) : A)))
  have hM₁ (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) :
      (covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·) = (M (p, true)).map (· Z) := by
    simp only [M, Bool.cond_true, hMc, List.map_map]
    rfl
  have hM₂ (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) :
      (covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·) =
        (M (p, false)).map (· Z) := by
    simp only [M, Bool.cond_false, hMc, List.map_map, List.map_reverse]
    rfl
  have hσ₁ (p : LatticePlaquette X ι) (a : A) : σ (p, true) a =
      (2 : ℂ)⁻¹ * τ (a * ((plaquetteHolonomy e W p : unitary A) : A)) := rfl
  have hσ₂ (p : LatticePlaquette X ι) (a : A) : σ (p, false) a =
      (2 : ℂ)⁻¹ * τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) * a) := rfl
  have hf : (fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W Z p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) =
      fun Z ↦ ∑ q ∈ P ×ˢ Finset.univ, σ q ((((M q).map (· Z)).map exp).prod -
        List.expProdTaylor (2 + 2) ((M q).map (· Z))) := by
    funext Z
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_bool, hσ₁, hσ₂, ← hM₁, ← hM₂, mul_add]
  rw [hf]
  have hσ (q : LatticePlaquette X ι × Bool) (a : A) :
      ‖σ q a‖ ≤ 2⁻¹ * (ν.restrictScalars ℝ) a := by
    obtain ⟨p, _ | _⟩ := q
    · rw [hσ₂, norm_mul, norm_inv, Complex.norm_two, Seminorm.coe_restrictScalars]
      exact mul_le_mul_of_nonneg_left ((hτ _).trans ((hl _ _).trans
        (mul_le_of_le_one_left (apply_nonneg ν _) (hu1 _)))) (by norm_num)
    · rw [hσ₁, norm_mul, norm_inv, Complex.norm_two, Seminorm.coe_restrictScalars]
      exact mul_le_mul_of_nonneg_left ((hτ _).trans ((hr _ _).trans
        (mul_le_of_le_one_right (apply_nonneg ν _) (hu1 _)))) (by norm_num)
  refine (norm_fderiv_fderiv_sum_prod_exp_sub_expProdTaylor_clm_le (ν.restrictScalars ℝ) hν hl hr
    2 _ σ (c := fun _ ↦ 2⁻¹) (fun _ ↦ by norm_num) hσ M Y h k).trans ?_
  have hn (q : LatticePlaquette X ι × Bool) (Z : LatticeLink X ι → A) :
      ((M q).map fun ℓ ↦ ‖ℓ Z‖).sum =
        ((pathLinks e q.1.site (squareWord q.1)).map fun l ↦ ‖Z l‖).sum := by
    rw [← sum_norm_covPathGens e W Z q.1.site (squareWord q.1)]
    obtain ⟨p, _ | _⟩ := q
    · have h' : (M (p, false)).map (fun ℓ ↦ ‖ℓ Z‖) = ((M (p, false)).map (· Z)).map (‖·‖) := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₂, List.map_map, List.map_reverse, List.sum_reverse]
      simp only [Function.comp_def, norm_smul, norm_neg, Complex.norm_I, one_mul]
    · have h' : (M (p, true)).map (fun ℓ ↦ ‖ℓ Z‖) = ((M (p, true)).map (· Z)).map (‖·‖) := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₁, List.map_map]
      simp only [Function.comp_def, norm_smul, Complex.norm_I, one_mul]
  have hnν (q : LatticePlaquette X ι × Bool) :
      ((M q).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum ≤
        ((pathLinks e q.1.site (squareWord q.1)).map fun l ↦ ν (h l)).sum := by
    refine le_of_eq_of_le ?_ (sum_seminorm_covPathGens_le e W hl hr h q.1.site (squareWord q.1))
    simp only [Seminorm.coe_restrictScalars]
    obtain ⟨p, _ | _⟩ := q
    · have h' : (M (p, false)).map (fun ℓ ↦ ν (ℓ h)) = ((M (p, false)).map (· h)).map ν := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₂, List.map_map, List.map_reverse, List.sum_reverse]
      simp only [Function.comp_def, map_smul_eq_mul, norm_neg, Complex.norm_I, one_mul]
    · have h' : (M (p, true)).map (fun ℓ ↦ ν (ℓ h)) = ((M (p, true)).map (· h)).map ν := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₁, List.map_map]
      simp only [Function.comp_def, map_smul_eq_mul, Complex.norm_I, one_mul]
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [hn]
  have hY0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _
  have hk0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _
  have hA₁ := hnν (p, true)
  have hA₂ := hnν (p, false)
  have hA0 (b : Bool) : 0 ≤ ((M (p, b)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact apply_nonneg _ _
  have hA0₁ := hA0 true
  have hA0₂ := hA0 false
  have hR0 : 0 ≤ Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum -
      ∑ j ∈ Finset.range 2, ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ^ j /
        j.factorial := sub_nonneg.2 (Real.sum_le_exp_of_nonneg hY0 2)
  have hR := (Real.exp_sub_sum_range_le_pow_mul_exp 2 hY0).trans_eq
    (show _ = ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ^ 2 *
      Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum / 2 by
        norm_num [Nat.factorial])
  generalize ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum = σY at hY0 hR0 hR ⊢
  generalize ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum = σk at hk0 ⊢
  generalize ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l)).sum = σh at hA₁ hA₂ ⊢
  generalize ((M (p, true)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum = a₁ at hA₁ hA0₁ ⊢
  generalize ((M (p, false)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum = a₂ at hA₂ hA0₂ ⊢
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hA₁ hk0) hR hR0
    (mul_nonneg (hA0₁.trans hA₁) hk0)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hA₂ hk0) hR hR0
    (mul_nonneg (hA0₂.trans hA₂) hk0)
  linarith only [h₁, h₂]

/-- **The Hessian of the holomorphic cubic term times the background defect on complex fields, in
a trace-dual seminorm** (two marked directions, research note rs103 (5.3) for the holomorphic
half-sum; auxiliary toward CMP 102b (189), NOT the source statement): in the setting of
`norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm` (`ν` not necessarily continuous), the
curvature part of the cubic coefficient of the holomorphic plaquette terms,
`C(Z) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y) (W_p - 1)) + τ ((W_p⁻¹ - 1) (T₄ - T₃)(y′)))`, has at every
complex field `Y` and complex directions `h`, `k` the complex Hessian bound
`‖D²C(Y)[k][h]‖ ≤ ∑_{p ∈ P} ‖W_p - 1‖ (∑_{l ∈ ∂p} ν (h l)) |k|(∂p) |Y|(∂p)`
(`‖W_p⁻¹ - 1‖ = ‖W_p - 1‖`, `norm_coe_unitary_inv_sub_one`): the bound of the Hermitian chart
(`abs_fderiv_fderiv_cubicTerm_mul_le_seminorm` with `B_p = W_p - 1`) on the whole complexified
chart. -/
theorem norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm [Finite X] [Finite ι]
    {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (Y h k : LatticeLink X ι → A) :
    ‖fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y k h‖ ≤
      ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l)).sum *
          ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum *
            ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  refine (congrArg norm (ContDiffAt.restrictScalars_fderiv_fderiv_apply ℝ ?_ k h)).trans_le
    ?_
  · refine ContDiff.contDiffAt (ContDiff.sum fun p _ ↦ ?_)
    refine contDiff_const.mul (ContDiff.add ?_ ?_)
    · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) Complex.I).1
      simp only [hM]
      exact τ.contDiff.comp (((List.contDiff_expProdTaylor_clm 4 M).sub
        (List.contDiff_expProdTaylor_clm 3 M)).mul contDiff_const)
    · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) (-Complex.I)).2
      simp only [hM]
      exact τ.contDiff.comp (contDiff_const.mul ((List.contDiff_expProdTaylor_clm 4 M).sub
        (List.contDiff_expProdTaylor_clm 3 M)))
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : ∀ a : A, τ a = 0 := fun a ↦ by rw [Subsingleton.elim a 0, map_zero]
    refine (le_of_eq ?_).trans (Finset.sum_nonneg fun p _ ↦ ?_)
    · simp [h0]
    have h1 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l)).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact apply_nonneg ν _
    have h2 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    have h3 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    positivity
  choose Mc hMc using fun p : LatticePlaquette X ι ↦
    exists_clm_covPathGens e W p.site (squareWord p)
  let M : LatticePlaquette X ι × Bool → List ((LatticeLink X ι → A) →L[ℝ] A) := fun q ↦
    cond q.2 ((Mc q.1).map fun f ↦ (Complex.I • f).restrictScalars ℝ)
      ((Mc q.1).reverse.map fun f ↦ ((-Complex.I) • f).restrictScalars ℝ)
  let σ : LatticePlaquette X ι × Bool → A →L[ℝ] ℂ := fun q ↦
    cond q.2 ((((2 : ℂ)⁻¹ • τ).restrictScalars ℝ).comp
        ((ContinuousLinearMap.mul ℝ A).flip
          (((plaquetteHolonomy e W q.1 : unitary A) : A) - 1)))
      ((((2 : ℂ)⁻¹ • τ).restrictScalars ℝ).comp
        (ContinuousLinearMap.mul ℝ A ((((plaquetteHolonomy e W q.1)⁻¹ : unitary A) : A) - 1)))
  have hM₁ (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) :
      (covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·) = (M (p, true)).map (· Z) := by
    simp only [M, Bool.cond_true, hMc, List.map_map]
    rfl
  have hM₂ (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) :
      (covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·) =
        (M (p, false)).map (· Z) := by
    simp only [M, Bool.cond_false, hMc, List.map_map, List.map_reverse]
    rfl
  have hσ₁ (p : LatticePlaquette X ι) (a : A) : σ (p, true) a =
      (2 : ℂ)⁻¹ * τ (a * (((plaquetteHolonomy e W p : unitary A) : A) - 1)) := rfl
  have hσ₂ (p : LatticePlaquette X ι) (a : A) : σ (p, false) a =
      (2 : ℂ)⁻¹ * τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) * a) := rfl
  have hf : (fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) =
      fun Z ↦ ∑ q ∈ P ×ˢ Finset.univ, σ q (List.expProdTaylor (1 + 3) ((M q).map (· Z)) -
        List.expProdTaylor (1 + 2) ((M q).map (· Z))) := by
    funext Z
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_bool, hσ₁, hσ₂, ← hM₁, ← hM₂, mul_add]
  rw [hf]
  have hσ (q : LatticePlaquette X ι × Bool) (a : A) : ‖σ q a‖ ≤
      2⁻¹ * ‖((plaquetteHolonomy e W q.1 : unitary A) : A) - 1‖ * (ν.restrictScalars ℝ) a := by
    obtain ⟨p, _ | _⟩ := q
    · rw [hσ₂, norm_mul, norm_inv, Complex.norm_two, Seminorm.coe_restrictScalars, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hτ _).trans ((hl _ _).trans_eq ?_)) (by norm_num)
      rw [CStarRing.norm_coe_unitary_inv_sub_one]
    · rw [hσ₁, norm_mul, norm_inv, Complex.norm_two, Seminorm.coe_restrictScalars, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hτ _).trans ((hr _ _).trans_eq (mul_comm _ _)))
        (by norm_num)
  refine (norm_fderiv_fderiv_sum_expProdTaylor_succ_sub_clm_le (ν.restrictScalars ℝ) hl hr
    1 _ σ (c := fun q ↦ 2⁻¹ * ‖((plaquetteHolonomy e W q.1 : unitary A) : A) - 1‖)
    (fun _ ↦ by positivity) hσ M Y h k).trans ?_
  have hn (q : LatticePlaquette X ι × Bool) (Z : LatticeLink X ι → A) :
      ((M q).map fun ℓ ↦ ‖ℓ Z‖).sum =
        ((pathLinks e q.1.site (squareWord q.1)).map fun l ↦ ‖Z l‖).sum := by
    rw [← sum_norm_covPathGens e W Z q.1.site (squareWord q.1)]
    obtain ⟨p, _ | _⟩ := q
    · have h' : (M (p, false)).map (fun ℓ ↦ ‖ℓ Z‖) = ((M (p, false)).map (· Z)).map (‖·‖) := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₂, List.map_map, List.map_reverse, List.sum_reverse]
      simp only [Function.comp_def, norm_smul, norm_neg, Complex.norm_I, one_mul]
    · have h' : (M (p, true)).map (fun ℓ ↦ ‖ℓ Z‖) = ((M (p, true)).map (· Z)).map (‖·‖) := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₁, List.map_map]
      simp only [Function.comp_def, norm_smul, Complex.norm_I, one_mul]
  have hnν (q : LatticePlaquette X ι × Bool) :
      ((M q).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum ≤
        ((pathLinks e q.1.site (squareWord q.1)).map fun l ↦ ν (h l)).sum := by
    refine le_of_eq_of_le ?_ (sum_seminorm_covPathGens_le e W hl hr h q.1.site (squareWord q.1))
    simp only [Seminorm.coe_restrictScalars]
    obtain ⟨p, _ | _⟩ := q
    · have h' : (M (p, false)).map (fun ℓ ↦ ν (ℓ h)) = ((M (p, false)).map (· h)).map ν := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₂, List.map_map, List.map_reverse, List.sum_reverse]
      simp only [Function.comp_def, map_smul_eq_mul, norm_neg, Complex.norm_I, one_mul]
    · have h' : (M (p, true)).map (fun ℓ ↦ ν (ℓ h)) = ((M (p, true)).map (· h)).map ν := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₁, List.map_map]
      simp only [Function.comp_def, map_smul_eq_mul, Complex.norm_I, one_mul]
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [hn]
  have hY0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _
  have hk0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _
  have hA₁ := hnν (p, true)
  have hA₂ := hnν (p, false)
  have hA0 (b : Bool) : 0 ≤ ((M (p, b)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact apply_nonneg _ _
  have hA0₁ := hA0 true
  have hA0₂ := hA0 false
  have hw0 : 0 ≤ ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ := norm_nonneg _
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  generalize ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum = σY at hY0 ⊢
  generalize ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum = σk at hk0 ⊢
  generalize ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l)).sum = σh at hA₁ hA₂ ⊢
  generalize ((M (p, true)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum = a₁ at hA₁ hA0₁ ⊢
  generalize ((M (p, false)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum = a₂ at hA₂ hA0₂ ⊢
  generalize ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ = δ at hw0 ⊢
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₁ hk0) hY0
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₂ hk0) hY0
  calc _ = 2⁻¹ * δ * (a₁ * σk * σY + a₂ * σk * σY) := by ring
    _ ≤ 2⁻¹ * δ * (σh * σk * σY + σh * σk * σY) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by ring

omit [AddCommGroup X] [LinearOrder ι] in
/-- The `ν`-mass of `Pi.single b z` (complex `z`) on a list of links is `ν z` times the number
of occurrences of `b`. -/
theorem sum_seminorm_single_apply [DecidableEq (LatticeLink X ι)] (ν : Seminorm ℂ A)
    (b : LatticeLink X ι) (z : A) (L : List (LatticeLink X ι)) :
    (L.map fun l ↦ ν ((Pi.single b z : LatticeLink X ι → A) l)).sum = L.count b * ν z := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases hb : l = b
    · subst hb
      simp
      ring
    · simp [hb]

/-- The norm mass of a field bounded by `u` on the boundary of a plaquette is at most `4 u`. -/
theorem sum_norm_pathLinks_squareWord_le {Y : LatticeLink X ι → A} {u : ℝ}
    {p : LatticePlaquette X ι} (hY : ∀ l ∈ pathLinks e p.site (squareWord p), ‖Y l‖ ≤ u) :
    ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ≤ 4 * u := by
  have h := List.sum_le_length_nsmul ((pathLinks e p.site (squareWord p)).map
    fun l ↦ ‖Y l‖) u fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact hY l hl
  simpa [squareWord, pathLinks] using h

/-- **The single-link Hessian row of the holomorphic quartic remainder on complex fields** (the
quartic piece of research note rs103 (5.2) at unit scale on the complexified chart; auxiliary
toward CMP 102b (189), NOT the source statement): on a finite lattice, in the setting of
`norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm` over a plaquette set `P` (the source
selection `P_in(Ω₀)`, or all plaquettes), for complex fields with `‖Y(l)‖ ≤ u`, `‖k(l)‖ ≤ v`,
`‖D²V₄(Y)[k][z δ_b]‖ ≤ 64 (d - 1) u² e^{4u} v ν z`: the constant of the Hermitian chart
(`abs_fderiv_fderiv_quarticRemainder_single_le_seminorm`). -/
theorem norm_fderiv_fderiv_quarticRemainder_halfSum_single_le_seminorm [Finite X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a) (P : Finset (LatticePlaquette X ι))
    {Y k : LatticeLink X ι → A} {u v : ℝ} (hY : ∀ l, ‖Y l‖ ≤ u) (hk : ∀ l, ‖k l‖ ≤ v)
    (b : LatticeLink X ι) (z : A) :
    ‖fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W Z p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) Y k
        (Pi.single b z : LatticeLink X ι → A)‖ ≤
      64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 2 * Real.exp (4 * u) * v * ν z := by
  cases nonempty_fintype X
  refine (norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm e W hν hl hr τ hτ P Y
    (Pi.single b z : LatticeLink X ι → A) k).trans ?_
  have hu : 0 ≤ u := (norm_nonneg _).trans (hY b)
  have hv : 0 ≤ v := (norm_nonneg _).trans (hk b)
  have hp (p : LatticePlaquette X ι) : ((pathLinks e p.site (squareWord p)).map fun l ↦
      ν ((Pi.single b z : LatticeLink X ι → A) l)).sum *
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum *
        (((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ^ 2 *
          Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum / 2) ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z *
          (4 * v * ((4 * u) ^ 2 * Real.exp (4 * u) / 2)) := by
    rw [sum_seminorm_single_apply]
    have h0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    have h4 := sum_norm_pathLinks_squareWord_le e (p := p) fun l _ ↦ hY l
    have hk0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    have hk4 := sum_norm_pathLinks_squareWord_le e (p := p) fun l _ ↦ hk l
    have h3 : ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ^ 2 *
        Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum / 2 ≤
          (4 * u) ^ 2 * Real.exp (4 * u) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ h0 h4 2)
        (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)) (by norm_num)
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z :=
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hk4 h3 (by positivity) (by positivity)) hc
  have hc (p : LatticePlaquette X ι) : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) *
      ν z * (4 * v * ((4 * u) ^ 2 * Real.exp (4 * u) / 2)) := by
    have hz : 0 ≤ ν z := apply_nonneg _ _
    positivity
  refine (Finset.sum_le_sum fun p _ ↦ hp p).trans
    ((Finset.sum_le_univ_sum_of_nonneg hc).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
  push_cast
  ring

/-- **The single-link Hessian row of the holomorphic curvature cubic on complex fields** (the
curvature-cubic piece of research note rs103 (5.4) at unit scale on the complexified chart;
auxiliary toward CMP 102b (189), NOT the source statement): in the setting of
`norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm` over a plaquette set `P`, for
complex fields with `‖Y(l)‖ ≤ u`, `‖k(l)‖ ≤ v` and `‖W_p - 1‖ ≤ δ`,
`‖D²C(Y)[k][z δ_b]‖ ≤ 32 (d - 1) δ u v ν z`: the constant of the Hermitian chart
(`abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_le_seminorm`). -/
theorem norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_single_le_seminorm [Finite X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) {Y k : LatticeLink X ι → A} {u v δ : ℝ}
    (hY : ∀ l, ‖Y l‖ ≤ u) (hk : ∀ l, ‖k l‖ ≤ v)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (b : LatticeLink X ι) (z : A) :
    ‖fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y k
        (Pi.single b z : LatticeLink X ι → A)‖ ≤
      32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u * v * ν z := by
  cases nonempty_fintype X
  refine (norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm e W hl hr τ hτ P Y
    (Pi.single b z : LatticeLink X ι → A) k).trans ?_
  have hu : 0 ≤ u := (norm_nonneg _).trans (hY b)
  have hv : 0 ≤ v := (norm_nonneg _).trans (hk b)
  have hp (p : LatticePlaquette X ι) : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦
        ν ((Pi.single b z : LatticeLink X ι → A) l)).sum *
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z * (16 * δ * u * v) := by
    rw [sum_seminorm_single_apply]
    have h0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    have h4 := sum_norm_pathLinks_squareWord_le e (p := p) fun l _ ↦ hY l
    have hk0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    have hk4 := sum_norm_pathLinks_squareWord_le e (p := p) fun l _ ↦ hk l
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z :=
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (hW p)
    calc _ = ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
          (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z *
            (((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum *
              ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum)) := by ring
      _ ≤ δ * (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z *
            ((4 * v) * (4 * u))) :=
          mul_le_mul (hW p) (mul_le_mul_of_nonneg_left (mul_le_mul hk4 h4 h0 (by positivity))
            hc) (mul_nonneg hc (mul_nonneg hk0 h0)) hδ
      _ = _ := by ring
  have hc (p : LatticePlaquette X ι) : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) *
      ν z * (16 * δ * u * v) := by
    have hz : 0 ≤ ν z := apply_nonneg _ _
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (hW p)
    positivity
  refine (Finset.sum_le_sum fun p _ ↦ hp p).trans
    ((Finset.sum_le_univ_sum_of_nonneg hc).trans (le_of_eq ?_))
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
  push_cast
  ring

/-- **A count-weighted plaquette sum**: if `f p ≤ #(b ∈ ∂p) K` for `p ∈ P`, and `K ≥ 0` as soon
as `b` lies on the boundary of some plaquette, then `∑_{p ∈ P} f p ≤ 2 (d - 1) K`
(`sum_count_pathLinks_squareWord`). -/
theorem sum_le_two_mul_of_le_count_mul [Finite X] [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι) {f : LatticePlaquette X ι → ℝ}
    {K : ℝ} (hf : ∀ p ∈ P, f p ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * K)
    (hK : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) → 0 ≤ K) :
    ∑ p ∈ P, f p ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * K := by
  cases nonempty_fintype X
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.sum_mul]
  have hu : ∑ p : LatticePlaquette X ι, ((pathLinks e p.site (squareWord p)).count b : ℝ) =
      2 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_count_pathLinks_squareWord, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hu]
  by_cases hK0 : 0 ≤ K
  · exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _) hK0
  · have h0 (p : LatticePlaquette X ι) :
        ((pathLinks e p.site (squareWord p)).count b : ℝ) = 0 := by
      rw [Nat.cast_eq_zero, List.count_eq_zero]
      exact fun hb ↦ hK0 (hK p hb)
    simp only [h0, Finset.sum_const_zero, zero_mul, le_refl]

/-- The field and direction bounds of a scaled row on one plaquette through `b`: with
`ℓ_l ≤ χ ℓ_{l'}` on `∂p` and `ℓ_l ‖k_l‖ ≤ U` there, `‖k_l‖ ≤ χ U / ℓ_b` on `∂p`. -/
theorem norm_le_mul_div_of_mem_pathLinks {ℓ : LatticeLink X ι → ℝ} (hℓ : ∀ l, 0 < ℓ l)
    {χ : ℝ} {p : LatticePlaquette X ι} {b : LatticeLink X ι}
    (hχ : ∀ l ∈ pathLinks e p.site (squareWord p), ℓ b ≤ χ * ℓ l)
    (hb : b ∈ pathLinks e p.site (squareWord p)) {k : LatticeLink X ι → A} {U : ℝ}
    (hk : ∀ l ∈ pathLinks e p.site (squareWord p), ℓ l * ‖k l‖ ≤ U) :
    ∀ l ∈ pathLinks e p.site (squareWord p), ‖k l‖ ≤ χ * U / ℓ b := fun l hl ↦ by
  have hχ0 : 0 ≤ χ := by
    have h := hχ b hb
    by_contra hneg
    nlinarith [hℓ b]
  rw [le_div_iff₀ (hℓ b)]
  calc ‖k l‖ * ℓ b ≤ ‖k l‖ * (χ * ℓ l) := mul_le_mul_of_nonneg_left (hχ l hl) (norm_nonneg _)
    _ = χ * (ℓ l * ‖k l‖) := by ring
    _ ≤ χ * U := mul_le_mul_of_nonneg_left (hk l hl) hχ0

/-- **The scaled Hessian row of the holomorphic quartic remainder on complex fields** (the quartic
line of research note rs103 (5.8) and piece of (5.9) at complex fields, trace-dual row form;
auxiliary toward CMP 102b (189), NOT the source statement): on a finite lattice, in the setting of
`norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm` over a plaquette set `P`, let
`S(Z) = η^{d-4} V₄(η Z)` be the holomorphic quartic remainder at mesh `η > 0` (`d = #ι`), let the
link scales satisfy `η ≤ ℓ_l` and `ℓ_l ≤ χ ℓ_{l'}` for links `l`, `l'` of one plaquette, and let
the complex fields `Y`, `k` satisfy `ℓ_l ‖Y_l‖ ≤ r`, `ℓ_l ‖k_l‖ ≤ U` on the links of the
plaquettes through `b`. Then `ℓ_b³ ‖η^{-d} D²S(Y)[k][z δ_b]‖ ≤ 64 (d - 1) χ³ r² e^{4r} U ν z`:
the forward line of the Hermitian chart
(`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quarticRemainder`) on the complexified
chart, for the complex second derivative. The row reads `k` only on the plaquettes through `b`
and vanishes when `k` vanishes there (`U = 0`: the localized input of rs103 §5.3). -/
theorem mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_single_le [Finite X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a) (P : Finset (LatticePlaquette X ι)) {η : ℝ}
    (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ} (hηℓ : ∀ l, η ≤ ℓ l) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (l l' : LatticeLink X ι),
      l ∈ pathLinks e p.site (squareWord p) → l' ∈ pathLinks e p.site (squareWord p) →
        ℓ l ≤ χ * ℓ l') (b : LatticeLink X ι) {Y k : LatticeLink X ι → A} {r U : ℝ}
    (hY : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ℓ l * ‖Y l‖ ≤ r)
    (hk : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ℓ l * ‖k l‖ ≤ U) (z : A) :
    ℓ b ^ 3 * ‖((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
                (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) Y k (Pi.single b z : LatticeLink X ι → A)‖ ≤
      64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * r ^ 2 * Real.exp (4 * r) * U * ν z := by
  cases nonempty_fintype X
  have hℓ0 : ∀ l, 0 < ℓ l := fun l ↦ hη.trans_le (hηℓ l)
  have key := fderiv_fderiv_const_smul_comp_smul (𝕜 := ℂ)
    (fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
        τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
          ((((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
              ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    ((η : ℂ) ^ ((Fintype.card ι : ℤ) - 4)) (η : ℂ) Y
  have hs : ‖((η : ℂ) ^ Fintype.card ι)⁻¹‖ *
      ‖(η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) * (η : ℂ) ^ 2‖ = (η ^ 2)⁻¹ := by
    rw [norm_inv, norm_mul, norm_pow, norm_zpow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hη.le, zpow_sub₀ hη.ne', zpow_natCast]
    field_simp
  rw [key]
  simp only [FunLike.coe_smul, Pi.smul_apply, norm_smul]
  rw [← mul_assoc ‖((η : ℂ) ^ Fintype.card ι)⁻¹‖, hs]
  have hM := norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm e W hν hl hr τ hτ P
    ((η : ℂ) • Y) (Pi.single b z : LatticeLink X ι → A) k
  have hηY (l : LatticeLink X ι) : ‖((η : ℂ) • Y) l‖ = η * ‖Y l‖ := by
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM.trans
    (sum_le_two_mul_of_le_count_mul e P b
      (K := ν z * (4 * (χ * U / ℓ b) * ((4 * (χ * (η * r) / ℓ b)) ^ 2 *
        Real.exp (4 * r) / 2))) (fun p _ ↦ ?_) (fun p hb ↦ ?_)))
    (inv_nonneg.2 (sq_nonneg η))) (pow_nonneg (hℓ0 b).le 3)).trans (le_of_eq ?_)
  · rw [sum_seminorm_single_apply]
    by_cases hb : b ∈ pathLinks e p.site (squareWord p)
    · have hk' := norm_le_mul_div_of_mem_pathLinks e hℓ0 (fun l hl ↦ hχ p b l hb hl) hb
        (hk p hb)
      have hY₁ := norm_le_mul_div_of_mem_pathLinks e hℓ0 (fun l hl ↦ hχ p b l hb hl) hb
        (k := (η : ℂ) • Y) (U := η * r) fun l hl ↦ by
          rw [hηY, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hY p hb l hl) hη.le
      have hY₂ (l) (hl : l ∈ pathLinks e p.site (squareWord p)) : ‖((η : ℂ) • Y) l‖ ≤ r := by
        rw [hηY]
        exact (mul_le_mul_of_nonneg_right (hηℓ l) (norm_nonneg _)).trans (hY p hb l hl)
      have hk4 := sum_norm_pathLinks_squareWord_le e hk'
      have hM₁ := sum_norm_pathLinks_squareWord_le e hY₁
      have hM₂ := sum_norm_pathLinks_squareWord_le e hY₂
      have h0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map
          fun l ↦ ‖((η : ℂ) • Y) l‖).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact norm_nonneg _
      have hk0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact norm_nonneg _
      have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z :=
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
      calc _ = ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z *
            (((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum *
              (((pathLinks e p.site (squareWord p)).map
                fun l ↦ ‖((η : ℂ) • Y) l‖).sum ^ 2 * Real.exp ((pathLinks e p.site
                  (squareWord p)).map fun l ↦ ‖((η : ℂ) • Y) l‖).sum / 2)) := by ring
        _ ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z *
            (4 * (χ * U / ℓ b) * ((4 * (χ * (η * r) / ℓ b)) ^ 2 * Real.exp (4 * r) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hk4 (div_le_div_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ h0 hM₁ 2) (Real.exp_le_exp.2 hM₂)
              (Real.exp_pos _).le (sq_nonneg _)) (by norm_num))
            (by positivity) (hk0.trans hk4)) hc
        _ = _ := by ring
    · rw [List.count_eq_zero_of_not_mem hb]
      simp
  · have hχ0 : 0 ≤ χ := by
      have h := hχ p b b hb hb
      nlinarith [hℓ0 b]
    have hr0 : 0 ≤ r := (mul_nonneg (hℓ0 b).le (norm_nonneg _)).trans (hY p hb b hb)
    have hU0 : 0 ≤ U := (mul_nonneg (hℓ0 b).le (norm_nonneg _)).trans (hk p hb b hb)
    have hz : 0 ≤ ν z := apply_nonneg _ _
    have hℓb := hℓ0 b
    positivity
  · have hℓb := (hℓ0 b).ne'
    have hη0 := hη.ne'
    field_simp
    ring

/-- **The scaled Hessian row of the holomorphic curvature cubic on complex fields** (the
curvature-cubic line of research note rs103 (5.8) and piece of (5.9) at complex fields, trace-dual
row form; auxiliary toward CMP 102b (189), NOT the source statement): in the setting of
`mul_norm_fderiv_fderiv_scaled_quarticRemainder_halfSum_single_le`, for the holomorphic cubic term
times the background defect at mesh `η`,
`S(Z) = η^{d-4} ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y) (W_p - 1)) + τ ((W_p⁻¹ - 1)(T₄ - T₃)(y′)))`,
`y`, `y′` the generators of `η Z`, and a background with `‖W_p - 1‖ ℓ_l² ≤ α η²` at some
`l ∈ ∂p`, `ℓ_b³ ‖η^{-d} D²S(Y)[k][z δ_b]‖ ≤ 32 (d - 1) χ³ α r U ν z`: the forward line of the
Hermitian chart (`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_cubicTerm_mul_sub_one`)
on the complexified chart. It vanishes when `k` vanishes on the plaquettes through `b`. -/
theorem mul_norm_fderiv_fderiv_scaled_cubicTerm_mul_sub_one_halfSum_single_le [Finite X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) {η : ℝ} (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ}
    (hηℓ : ∀ l, η ≤ ℓ l) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (l l' : LatticeLink X ι),
      l ∈ pathLinks e p.site (squareWord p) → l' ∈ pathLinks e p.site (squareWord p) →
        ℓ l ≤ χ * ℓ l') {α : ℝ}
    (hW : ∀ p, ∃ l ∈ pathLinks e p.site (squareWord p),
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ * ℓ l ^ 2 ≤ α * η ^ 2)
    (b : LatticeLink X ι) {Y k : LatticeLink X ι → A} {r U : ℝ}
    (hY : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ℓ l * ‖Y l‖ ≤ r)
    (hk : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ℓ l * ‖k l‖ ≤ U) (z : A) :
    ℓ b ^ 3 * ‖((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) Y k (Pi.single b z : LatticeLink X ι → A)‖ ≤
      32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * α * r * U * ν z := by
  cases nonempty_fintype X
  have hℓ0 : ∀ l, 0 < ℓ l := fun l ↦ hη.trans_le (hηℓ l)
  have key := fderiv_fderiv_const_smul_comp_smul (𝕜 := ℂ)
    (fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
        τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
          (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))))))
    ((η : ℂ) ^ ((Fintype.card ι : ℤ) - 4)) (η : ℂ) Y
  have hs : ‖((η : ℂ) ^ Fintype.card ι)⁻¹‖ *
      ‖(η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) * (η : ℂ) ^ 2‖ = (η ^ 2)⁻¹ := by
    rw [norm_inv, norm_mul, norm_pow, norm_zpow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hη.le, zpow_sub₀ hη.ne', zpow_natCast]
    field_simp
  rw [key]
  simp only [FunLike.coe_smul, Pi.smul_apply, norm_smul]
  rw [← mul_assoc ‖((η : ℂ) ^ Fintype.card ι)⁻¹‖, hs]
  have hM := norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm e W hl hr τ hτ P
    ((η : ℂ) • Y) (Pi.single b z : LatticeLink X ι → A) k
  have hηY (l : LatticeLink X ι) : ‖((η : ℂ) • Y) l‖ = η * ‖Y l‖ := by
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM.trans
    (sum_le_two_mul_of_le_count_mul e P b
      (K := ν z * (α * η ^ 2 * χ ^ 2 / ℓ b ^ 2 * (4 * (χ * U / ℓ b)) * (4 * r)))
      (fun p _ ↦ ?_) (fun p hb ↦ ?_)))
    (inv_nonneg.2 (sq_nonneg η))) (pow_nonneg (hℓ0 b).le 3)).trans (le_of_eq ?_)
  · rw [sum_seminorm_single_apply]
    by_cases hb : b ∈ pathLinks e p.site (squareWord p)
    · have hk' := norm_le_mul_div_of_mem_pathLinks e hℓ0 (fun l hl ↦ hχ p b l hb hl) hb
        (hk p hb)
      have hY₂ (l) (hl : l ∈ pathLinks e p.site (squareWord p)) : ‖((η : ℂ) • Y) l‖ ≤ r := by
        rw [hηY]
        exact (mul_le_mul_of_nonneg_right (hηℓ l) (norm_nonneg _)).trans (hY p hb l hl)
      have hk4 := sum_norm_pathLinks_squareWord_le e hk'
      have hM₂ := sum_norm_pathLinks_squareWord_le e hY₂
      have h0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map
          fun l ↦ ‖((η : ℂ) • Y) l‖).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact norm_nonneg _
      have hk0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact norm_nonneg _
      have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z :=
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
      have hδ : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤
          α * η ^ 2 * χ ^ 2 / ℓ b ^ 2 := by
        obtain ⟨l, hl, hWl⟩ := hW p
        rw [le_div_iff₀ (pow_pos (hℓ0 b) 2)]
        have h2 : ℓ b ^ 2 ≤ χ ^ 2 * ℓ l ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hℓ0 b).le (hχ p b l hb hl) 2
        calc _ ≤ ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ * (χ ^ 2 * ℓ l ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = χ ^ 2 * (‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ * ℓ l ^ 2) := by ring
          _ ≤ χ ^ 2 * (α * η ^ 2) := mul_le_mul_of_nonneg_left hWl (sq_nonneg χ)
          _ = _ := by ring
      calc _ = ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
            (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z *
              (((pathLinks e p.site (squareWord p)).map fun l ↦ ‖k l‖).sum *
                ((pathLinks e p.site (squareWord p)).map
                  fun l ↦ ‖((η : ℂ) • Y) l‖).sum)) := by ring
        _ ≤ α * η ^ 2 * χ ^ 2 / ℓ b ^ 2 * (((pathLinks e p.site (squareWord p)).count b : ℝ) *
            ν z * (4 * (χ * U / ℓ b) * (4 * r))) :=
          mul_le_mul hδ (mul_le_mul_of_nonneg_left (mul_le_mul hk4 hM₂ h0 (hk0.trans hk4)) hc)
            (mul_nonneg hc (mul_nonneg hk0 h0)) ((norm_nonneg _).trans hδ)
        _ = _ := by ring
    · rw [List.count_eq_zero_of_not_mem hb]
      simp
  · have hχ0 : 0 ≤ χ := by
      have h := hχ p b b hb hb
      nlinarith [hℓ0 b]
    have hr0 : 0 ≤ r := (mul_nonneg (hℓ0 b).le (norm_nonneg _)).trans (hY p hb b hb)
    have hU0 : 0 ≤ U := (mul_nonneg (hℓ0 b).le (norm_nonneg _)).trans (hk p hb b hb)
    have hα0 : 0 ≤ α := by
      obtain ⟨l, -, hWl⟩ := hW p
      have h := (mul_nonneg (norm_nonneg _) (sq_nonneg (ℓ l))).trans hWl
      exact nonneg_of_mul_nonneg_left h (pow_pos hη 2)
    have hz : 0 ≤ ν z := apply_nonneg _ _
    have hℓb := hℓ0 b
    positivity
  · have hℓb := (hℓ0 b).ne'
    have hη0 := hη.ne'
    field_simp
    ring

omit [AddCommGroup X] [LinearOrder ι] in
/-- The norm mass of `Pi.single b z` on a list of links is `‖z‖` times the number of occurrences
of `b` (`sum_seminorm_single_apply` at the norm). -/
theorem sum_norm_single_apply [DecidableEq (LatticeLink X ι)] (b : LatticeLink X ι) (z : A)
    (L : List (LatticeLink X ι)) :
    (L.map fun l ↦ ‖(Pi.single b z : LatticeLink X ι → A) l‖).sum = L.count b * ‖z‖ := by
  simpa only [coe_normSeminorm] using sum_seminorm_single_apply (normSeminorm ℂ A) b z L

/-- **The Hessian entry of the holomorphic quartic remainder between two links on complex
fields** (the complex form of `abs_fderiv_fderiv_quarticRemainder_single_single_le_sum_seminorm`,
the value-to-force entry of research note rs103 (5.2) on the complexified chart; auxiliary toward
CMP 102b (189), NOT the source statement): in the setting of
`norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm`, at every complex field `Y`,
`‖D²V₄(Y)[w δ_{b'}][z δ_b]‖ ≤ (∑_{p ∈ P} #(b ∈ ∂p) #(b' ∈ ∂p) |Y|(∂p)² e^{|Y|(∂p)}/2) ‖w‖ ν z`,
`|Y|(∂p) = ∑_{l ∈ ∂p} ‖Y l‖`. -/
theorem norm_fderiv_fderiv_quarticRemainder_halfSum_single_single_le_sum_seminorm [Finite X]
    [DecidableEq X] [Finite ι] {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → A) (b b' : LatticeLink X ι) (z w : A) :
    ‖fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W Z p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·)))))) Y
        (Pi.single b' w : LatticeLink X ι → A) (Pi.single b z : LatticeLink X ι → A)‖ ≤
      (∑ p ∈ P, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum ^ 2 *
          Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum / 2)) *
        ‖w‖ * ν z := by
  refine (norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm e W hν hl hr τ hτ P Y
    (Pi.single b z : LatticeLink X ι → A) (Pi.single b' w : LatticeLink X ι → A)).trans
      (le_of_eq ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_seminorm_single_apply, sum_norm_single_apply]
  push_cast
  ring

/-- **The Hessian entry of the holomorphic curvature cubic between two links on complex fields**
(the complex form of `abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_sum_seminorm`, the
value-to-force entry of research note rs103 (5.4) on the complexified chart; auxiliary toward
CMP 102b (189), NOT the source statement): in the setting of
`norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm`, at every complex field `Y`,
`‖D²C(Y)[w δ_{b'}][z δ_b]‖ ≤ (∑_{p ∈ P} #(b ∈ ∂p) #(b' ∈ ∂p) ‖W_p - 1‖ |Y|(∂p)) ‖w‖ ν z`. -/
theorem norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_single_single_le_sum_seminorm
    [Finite X] [DecidableEq X] [Finite ι] {ν : Seminorm ℂ A}
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → A) (b b' : LatticeLink X ι) (z w : A) :
    ‖fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y
        (Pi.single b' w : LatticeLink X ι → A) (Pi.single b z : LatticeLink X ι → A)‖ ≤
      (∑ p ∈ P, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
          ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Y l‖).sum)) * ‖w‖ * ν z := by
  refine (norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm e W hl hr τ hτ P Y
    (Pi.single b z : LatticeLink X ι → A) (Pi.single b' w : LatticeLink X ι → A)).trans
      (le_of_eq ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_seminorm_single_apply, sum_norm_single_apply]
  push_cast
  ring

/-- **The Hessian row of a plaquette sum of functions of the covariant generators is local**:
on a finite lattice, for `N(Z) = c' ∑_{p ∈ P} g_p(G_p(c Z))`, `G_p` the covariant generators on
`∂p` (`covPathGens`), `C²` over `ℂ`, `D²N(Y)[u][z δ_b] = 0` whenever `u` vanishes on the links of
the plaquettes of `P` through `b` (the localized input of research note rs103 §5.3: a plaquette
not through `b` does not read `z δ_b`, one through `b` does not read `u`;
`covPathGens_add_eq_of_forall_mem_pathLinks`, `fderiv_fderiv_apply_eq_zero_of_forall_add_smul`). -/
theorem fderiv_fderiv_smul_sum_covPathGens_single_eq_zero [Fintype X] [DecidableEq X]
    [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : Finset (LatticePlaquette X ι)) (g : LatticePlaquette X ι → List A → F) (c c' : ℂ)
    (hg : ContDiff ℂ 2 fun Z : LatticeLink X ι → A ↦
      c' • ∑ p ∈ P, g p (covPathGens e W (c • Z) p.site (squareWord p)))
    (Y u : LatticeLink X ι → A) (b : LatticeLink X ι) (z : A)
    (hu : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), u l = 0) :
    fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦
      c' • ∑ p ∈ P, g p (covPathGens e W (c • Z) p.site (squareWord p))) Y u
        (Pi.single b z : LatticeLink X ι → A) = 0 :=
  fderiv_fderiv_apply_eq_zero_of_forall_add_smul hg P
    (fun p Z ↦ c' • g p (covPathGens e W (c • Z) p.site (squareWord p)))
    (fun _ ↦ Finset.smul_sum) (h := (Pi.single b z : LatticeLink X ι → A)) (k := u)
    (fun p hp ↦ by
      by_cases hb : b ∈ pathLinks e p.site (squareWord p)
      · refine Or.inr fun Z t ↦ ?_
        rw [smul_add, covPathGens_add_eq_of_forall_mem_pathLinks e W _ _ _ _ fun l hl ↦ by
          simp [hu p hp hb l hl]]
      · refine Or.inl fun Z s ↦ ?_
        rw [smul_add, covPathGens_add_eq_of_forall_mem_pathLinks e W _ _ _ _ fun l hl ↦ by
          have hl' : l ≠ b := fun h ↦ hb (h ▸ hl)
          simp [hl']]) Y

/-- **On the Hermitian chart the holomorphic quartic remainder is the real one** (research note
rs77 (2.4) degree by degree): for a complex functional `τ` with `τ (star a) = star (τ a)` and a
Hermitian field `Y`, `½ (τ (R₄(y) W_p) + τ (W_p⁻¹ R₄(y′))) = Re τ (R₄(z_p(Y)) W_p)` with `z_p` the
background generators (`y = z_p`, `y′ = (z_p⋆)^{rev}`, `R₄(y′) = R₄(y)⋆`, `W_p⁻¹ = W_p⋆`). -/
theorem halfSum_quarticRemainder_eq_re (τ : A →L[ℂ] ℂ) (hτ : ∀ a, τ (star a) = star (τ a))
    (Y : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι) {y y' : List A}
    (hy : y = (covPathGens e W (fun l ↦ (Y l : A)) p.site (squareWord p)).map (Complex.I • ·))
    (hy' : y' = (covPathGens e W (fun l ↦ (Y l : A)) p.site (squareWord p)).reverse.map
      ((-Complex.I) • ·)) :
    (2 : ℂ)⁻¹ * (τ (((y.map exp).prod - List.expProdTaylor 4 y) *
        ((plaquetteHolonomy e W p : unitary A) : A)) +
      τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
        ((y'.map exp).prod - List.expProdTaylor 4 y'))) =
      ((τ ((((backgroundGenerators e W Y p.site (squareWord p)).map exp).prod -
        List.expProdTaylor 4 (backgroundGenerators e W Y p.site (squareWord p))) *
          ((plaquetteHolonomy e W p : unitary A) : A))).re : ℂ) := by
  subst hy hy'
  rw [← map_star_backgroundGenerators, ← backgroundGenerators_eq_map_covPathGens,
    ← List.star_prod_map_exp, ← List.star_expProdTaylor, ← star_sub, ← Unitary.star_eq_inv,
    Unitary.coe_star, ← star_mul, hτ, Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- **On the Hermitian chart the holomorphic curvature cubic is the real one**: in the setting of
`halfSum_quarticRemainder_eq_re`,
`½ (τ ((T₄ - T₃)(y) (W_p - 1)) + τ ((W_p⁻¹ - 1)(T₄ - T₃)(y′)))`
`= Re τ ((T₄ - T₃)(z_p(Y)) (W_p - 1))`. -/
theorem halfSum_cubicTerm_mul_sub_one_eq_re (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {y y' : List A}
    (hy : y = (covPathGens e W (fun l ↦ (Y l : A)) p.site (squareWord p)).map (Complex.I • ·))
    (hy' : y' = (covPathGens e W (fun l ↦ (Y l : A)) p.site (squareWord p)).reverse.map
      ((-Complex.I) • ·)) :
    (2 : ℂ)⁻¹ * (τ ((List.expProdTaylor 4 y - List.expProdTaylor 3 y) *
        (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
      τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
        (List.expProdTaylor 4 y' - List.expProdTaylor 3 y'))) =
      ((τ ((List.expProdTaylor 4 (backgroundGenerators e W Y p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators e W Y p.site (squareWord p))) *
          (((plaquetteHolonomy e W p : unitary A) : A) - 1))).re : ℂ) := by
  subst hy hy'
  have hs : (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1 =
      star (((plaquetteHolonomy e W p : unitary A) : A) - 1) := by
    rw [star_sub, star_one, ← Unitary.coe_star, Unitary.star_eq_inv]
  rw [hs, ← map_star_backgroundGenerators, ← backgroundGenerators_eq_map_covPathGens,
    ← List.star_expProdTaylor, ← List.star_expProdTaylor, ← star_sub, ← star_mul, hτ,
    Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- **On the Hermitian chart the holomorphic flat cubic is the real one**: in the setting of
`halfSum_quarticRemainder_eq_re`, `½ (τ ((T₄ - T₃)(y)) + τ ((T₄ - T₃)(y′))) =
Re τ ((T₄ - T₃)(z_p(Y)))`, the flat-trace cubic term of the real raw Wilson Hessian. -/
theorem halfSum_flatCubicTerm_eq_re (τ : A →L[ℂ] ℂ) (hτ : ∀ a, τ (star a) = star (τ a))
    (Y : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι) {y y' : List A}
    (hy : y = (covPathGens e W (fun l ↦ (Y l : A)) p.site (squareWord p)).map (Complex.I • ·))
    (hy' : y' = (covPathGens e W (fun l ↦ (Y l : A)) p.site (squareWord p)).reverse.map
      ((-Complex.I) • ·)) :
    (2 : ℂ)⁻¹ * (τ (List.expProdTaylor 4 y - List.expProdTaylor 3 y) +
      τ (List.expProdTaylor 4 y' - List.expProdTaylor 3 y')) =
      ((τ (List.expProdTaylor 4 (backgroundGenerators e W Y p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators e W Y p.site (squareWord p)))).re : ℂ) := by
  subst hy hy'
  rw [← map_star_backgroundGenerators, ← backgroundGenerators_eq_map_covPathGens,
    ← List.star_expProdTaylor, ← List.star_expProdTaylor, ← star_sub, hτ, Complex.star_def,
    Complex.add_conj]
  push_cast
  ring
/-- **The holomorphic flat cubic is homogeneous of degree three over `ℂ`**:
`F(c Z) = c³ F(Z)` for `F(Z) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y)) + τ ((T₄ - T₃)(y′)))` and complex `c`
(`covPathGens_smul`, `List.expProdTaylor_succ_sub_map_smul` over `ℂ`). -/
theorem sum_halfSum_flatCubicTerm_smul (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι))
    (c : ℂ) (Z : LatticeLink X ι → A) :
    ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((covPathGens e W (c • Z) p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W (c • Z) p.site
            (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W (c • Z) p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W (c • Z) p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)))) =
      c ^ 3 • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).map (Complex.I • ·))) +
          τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)))) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : (covPathGens e W (c • Z) p.site (squareWord p)).map (Complex.I • ·) =
      ((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·)).map (c • ·) := by
    rw [covPathGens_smul, List.map_map, List.map_map]
    exact List.map_congr_left fun g _ ↦ smul_comm _ _ _
  have h2 : (covPathGens e W (c • Z) p.site (squareWord p)).reverse.map ((-Complex.I) • ·) =
      ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·)).map
        (c • ·) := by
    rw [covPathGens_smul, List.map_reverse, List.map_reverse, List.map_reverse, List.map_map,
      List.map_map]
    exact congrArg List.reverse (List.map_congr_left fun g _ ↦ smul_comm _ _ _)
  have e1 := List.expProdTaylor_succ_sub_map_smul c 3
    ((covPathGens e W Z p.site (squareWord p)).map (Complex.I • ·))
  have e2 := List.expProdTaylor_succ_sub_map_smul c 3
    ((covPathGens e W Z p.site (squareWord p)).reverse.map ((-Complex.I) • ·))
  rw [h1, h2]
  rw [e1, e2, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring
/-- The holomorphic flat cubic `∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y)) + τ ((T₄ - T₃)(y′)))` is `C^k` over
`ℂ` on a finite lattice (`exists_clm_covPathGens_smul`, `List.contDiff_expProdTaylor_clm`). -/
theorem contDiff_sum_halfSum_flatCubicTerm [Fintype X] [Fintype ι] {k : WithTop ℕ∞}
    (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι)) :
    ContDiff ℂ k fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)))) := by
  refine ContDiff.sum fun p _ ↦ contDiff_const.mul (ContDiff.add ?_ ?_)
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) Complex.I).1
    simp only [hM]
    exact τ.contDiff.comp ((List.contDiff_expProdTaylor_clm 4 M).sub
      (List.contDiff_expProdTaylor_clm 3 M))
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W p.site (squareWord p) (-Complex.I)).2
    simp only [hM]
    exact τ.contDiff.comp ((List.contDiff_expProdTaylor_clm 4 M).sub
      (List.contDiff_expProdTaylor_clm 3 M))

end Complex

section Matrix

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [LinearOrder ι] [Fintype n] [DecidableEq n] {N : ℕ}

omit [DecidableEq n] in
/-- The trace is a `⋆`-functional: `tr (a⋆) = (tr a)⋆` (the hypothesis of
`halfSum_quarticRemainder_eq_re` at the trace). -/
theorem traceCLM_star (a : Matrix n n ℂ) : traceCLM n (star a) = star (traceCLM n a) := by
  rw [traceCLM_apply, traceCLM_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

/-- **The holomorphic quartic remainder of the `U(n)` Wilson action on the Hermitian chart, in
the trace normalization** (`halfSum_quarticRemainder_eq_re` at `τ = tr`): on the torus
`(ℤ/N)^ι`, for a Hermitian field `Y`, `½ (tr (R₄(y) W_p) + tr (W_p⁻¹ R₄(y′)))` is the real
plaquette term `re tr (R₄(z_p(Y)) W_p)` (`reTrace`) of the quartic pieces of the raw Wilson
Hessian (`abs_fderiv_fderiv_reTrace_quarticRemainder_single_single_le_sum`). -/
theorem halfSum_quarticRemainder_traceCLM_eq_reTrace
    (W : LatticeLink (ι → ZMod N) ι → unitary (Matrix n n ℂ))
    (Y : LatticeLink (ι → ZMod N) ι → selfAdjoint (Matrix n n ℂ))
    (p : LatticePlaquette (ι → ZMod N) ι) {y y' : List (Matrix n n ℂ)}
    (hy : y = (covPathGens (fun μ ↦ Pi.single μ 1) W (fun l ↦ (Y l : Matrix n n ℂ)) p.site
      (squareWord p)).map (Complex.I • ·))
    (hy' : y' = (covPathGens (fun μ ↦ Pi.single μ 1) W (fun l ↦ (Y l : Matrix n n ℂ)) p.site
      (squareWord p)).reverse.map ((-Complex.I) • ·)) :
    (2 : ℂ)⁻¹ * (traceCLM n (((y.map exp).prod - List.expProdTaylor 4 y) *
        ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ)) +
      traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
          ((y'.map exp).prod - List.expProdTaylor 4 y'))) =
      (reTrace n ((((backgroundGenerators (fun μ ↦ Pi.single μ 1) W Y p.site
        (squareWord p)).map exp).prod - List.expProdTaylor 4 (backgroundGenerators
          (fun μ ↦ Pi.single μ 1) W Y p.site (squareWord p))) *
        ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ)) : ℂ) := by
  rw [reTrace_apply, ← traceCLM_apply]
  exact halfSum_quarticRemainder_eq_re _ W (traceCLM n) traceCLM_star Y p hy hy'

/-- **The holomorphic curvature cubic of the `U(n)` Wilson action on the Hermitian chart, in the
trace normalization** (`halfSum_cubicTerm_mul_sub_one_eq_re` at `τ = tr`):
`½ (tr ((T₄ - T₃)(y) (W_p - 1)) + tr ((W_p⁻¹ - 1)(T₄ - T₃)(y′))) =
re tr ((T₄ - T₃)(z_p(Y)) (W_p - 1))`. -/
theorem halfSum_cubicTerm_mul_sub_one_traceCLM_eq_reTrace
    (W : LatticeLink (ι → ZMod N) ι → unitary (Matrix n n ℂ))
    (Y : LatticeLink (ι → ZMod N) ι → selfAdjoint (Matrix n n ℂ))
    (p : LatticePlaquette (ι → ZMod N) ι) {y y' : List (Matrix n n ℂ)}
    (hy : y = (covPathGens (fun μ ↦ Pi.single μ 1) W (fun l ↦ (Y l : Matrix n n ℂ)) p.site
      (squareWord p)).map (Complex.I • ·))
    (hy' : y' = (covPathGens (fun μ ↦ Pi.single μ 1) W (fun l ↦ (Y l : Matrix n n ℂ)) p.site
      (squareWord p)).reverse.map ((-Complex.I) • ·)) :
    (2 : ℂ)⁻¹ * (traceCLM n ((List.expProdTaylor 4 y - List.expProdTaylor 3 y) *
        (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1)) +
      traceCLM n (((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1) *
          (List.expProdTaylor 4 y' - List.expProdTaylor 3 y'))) =
      (reTrace n ((List.expProdTaylor 4 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Y
        p.site (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators
          (fun μ ↦ Pi.single μ 1) W Y p.site (squareWord p))) *
        (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1)) : ℂ) := by
  rw [reTrace_apply, ← traceCLM_apply]
  exact halfSum_cubicTerm_mul_sub_one_eq_re _ W (traceCLM n) traceCLM_star Y p hy hy'

end Matrix

section FlatCubic

open scoped Matrix.Norms.L2Operator

variable {I n : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]

/-- **The trace-dual force of a complex bilinear form on complex matrix fields**: for
`B : E →L[ℂ] (I → Matrix n n ℂ) →L[ℂ] ℂ` (a complex Hessian; `I` the tested links),
`(traceForce B k)(x)` is the density of `z ↦ B k (δ_x z)` in the complex trace pairing
(`traceRiesz` at `τ = tr`), `tr ((traceForce B k)(x) z) = B k (δ_x z)`
(`traceCLM_traceForce_apply_mul`): the complex form of `Matrix.reTraceForce`. -/
noncomputable def traceForce {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] (I → Matrix n n ℂ) →L[ℂ] ℂ) : E →L[ℂ] (I → Matrix n n ℂ) :=
  ContinuousLinearMap.pi fun x ↦ traceRiesz (traceCLM n) ∘L
    (ContinuousLinearMap.compL ℂ (Matrix n n ℂ) (I → Matrix n n ℂ) ℂ).flip
      (ContinuousLinearMap.single ℂ (fun _ : I ↦ Matrix n n ℂ) x) ∘L B

theorem traceForce_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] (I → Matrix n n ℂ) →L[ℂ] ℂ) (k : E) (x : I) :
    traceForce B k x = traceRiesz (traceCLM n)
      ((B k).comp (ContinuousLinearMap.single ℂ (fun _ : I ↦ Matrix n n ℂ) x)) :=
  rfl

/-- `tr ((traceForce B k)(x) z) = B k (δ_x z)` (`traceDual_traceRiesz`, the trace is faithful,
`eq_zero_of_traceCLM_mul_star`). -/
theorem traceCLM_traceForce_apply_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] (I → Matrix n n ℂ) →L[ℂ] ℂ) (k : E) (x : I) (z : Matrix n n ℂ) :
    traceCLM n (traceForce B k x * z) = B k (Pi.single x z) :=
  congrArg (fun φ : StrongDual ℂ (Matrix n n ℂ) ↦ φ z)
    (traceDual_traceRiesz (eq_zero_of_traceCLM_mul_star (n := n))
      ((B k).comp (ContinuousLinearMap.single ℂ (fun _ : I ↦ Matrix n n ℂ) x)))

/-- **The complex force is bounded by the trace-norm dual bound of the form**: if
`‖B k (δ_x z)‖ ≤ C ‖z‖₁` for every complex `z`, then `‖(traceForce B k)(x)‖ ≤ C` in operator norm
(`Matrix.norm_le_of_forall_norm_trace_mul_le`). -/
theorem norm_traceForce_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : E →L[ℂ] (I → Matrix n n ℂ) →L[ℂ] ℂ} {k : E} {x : I} {C : ℝ} (hC0 : 0 ≤ C)
    (hB : ∀ z : Matrix n n ℂ, ‖B k (Pi.single x z)‖ ≤ C * Matrix.traceNorm z) :
    ‖traceForce B k x‖ ≤ C :=
  Matrix.norm_le_of_forall_norm_trace_mul_le hC0 fun z ↦ by
    rw [Matrix.trace_mul_comm, ← traceCLM_apply, traceCLM_traceForce_apply_mul]
    exact hB z

/-- **A complex Hessian identified on the Hermitian real form with a complexified force**: let
`F` on complex matrix fields be `C³` over `ℂ` and homogeneous of degree three, `f` on Hermitian
fields `C²` over `ℝ` with `F = f` on Hermitian fields, and `B` a `ℂ`-bilinear map taking at
Hermitian `(Y, k)` the value `(reTraceForce (D²f(Y)) k)(b)`. Then at all complex fields
`D²F(Z)[u][z δ_b] = tr (B(Z, u) z)`. Proof: `D²F(Z) = D³F(0) Z`
(`fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous`) is `ℂ`-trilinear; on the real
form `D²F = D²f` (`ContDiff.fderiv_fderiv_apply_eq_of_comp_eq`) and
`re tr ((reTraceForce (D²f(Y)) k)(b) w) = D²f(Y)[k][w δ_b]`, a real trace of two Hermitian
matrices; `z = Re z + i Im z` and `MultilinearMap.ext_ofReal` extend it. -/
theorem fderiv_fderiv_apply_single_eq_traceCLM_of_reTraceForce {F : (I → Matrix n n ℂ) → ℂ}
    (hF : ContDiff ℂ 3 F) (hhom : ∀ (c : ℂ) (Z : I → Matrix n n ℂ), F (c • Z) = c ^ 3 • F Z)
    {f : (I → selfAdjoint (Matrix n n ℂ)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hFf : ∀ Y : I → selfAdjoint (Matrix n n ℂ), F (fun l ↦ (Y l : Matrix n n ℂ)) = f Y)
    (b : I) {B : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ I → Matrix n n ℂ) (Matrix n n ℂ)}
    (hB : ∀ Y k : I → selfAdjoint (Matrix n n ℂ),
      B ![fun l ↦ (Y l : Matrix n n ℂ), fun l ↦ (k l : Matrix n n ℂ)] =
        ((Matrix.reTraceForce (fderiv ℝ (fderiv ℝ f) Y) k b : selfAdjoint (Matrix n n ℂ)) :
          Matrix n n ℂ))
    (Z u : I → Matrix n n ℂ) (z : Matrix n n ℂ) :
    fderiv ℂ (fderiv ℂ F) Z u (Pi.single b z) = traceCLM n (B ![Z, u] * z) := by
  have hd : DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ F)) 0 :=
    ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero 0
  have hlin := fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous hd hhom
  let ι : (I → selfAdjoint (Matrix n n ℂ)) →L[ℝ] (I → Matrix n n ℂ) :=
    ContinuousLinearMap.pi fun l ↦
      (((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtypeL :
        selfAdjoint (Matrix n n ℂ) →L[ℝ] Matrix n n ℂ).comp (ContinuousLinearMap.proj l))
  have hreal (Y k : I → selfAdjoint (Matrix n n ℂ)) (w : selfAdjoint (Matrix n n ℂ)) :
      fderiv ℂ (fderiv ℂ F) (fun l ↦ (Y l : Matrix n n ℂ)) (fun l ↦ (k l : Matrix n n ℂ))
        (Pi.single b (w : Matrix n n ℂ)) =
      traceCLM n (B ![fun l ↦ (Y l : Matrix n n ℂ), fun l ↦ (k l : Matrix n n ℂ)] * w) := by
    have hsw : (Pi.single b (w : Matrix n n ℂ) : I → Matrix n n ℂ) = ι (Pi.single b w) := by
      funext l
      change _ = (((Pi.single b w : I → selfAdjoint (Matrix n n ℂ)) l :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)
      by_cases hl : l = b
      · subst hl
        simp
      · simp [hl]
    have key := ContDiff.fderiv_fderiv_apply_eq_of_comp_eq ℝ (hF.of_le (by norm_num)) hf ι
      Complex.ofRealCLM hFf Y k (Pi.single b w)
    rw [hsw]
    refine key.trans ?_
    rw [hB, traceCLM_apply, Complex.ofRealCLM_apply, ← Matrix.re_trace_reTraceForce_apply_mul]
    refine Complex.conj_eq_iff_re.1 ?_
    have hG := (Matrix.reTraceForce (fderiv ℝ (fderiv ℝ f) Y) k b).2
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, w.2.star_eq, hG.star_eq,
      Matrix.trace_mul_comm]
  have hcz (Y k : I → selfAdjoint (Matrix n n ℂ)) (z : Matrix n n ℂ) :
      fderiv ℂ (fderiv ℂ F) (fun l ↦ (Y l : Matrix n n ℂ)) (fun l ↦ (k l : Matrix n n ℂ))
        (Pi.single b z) =
      traceCLM n (B ![fun l ↦ (Y l : Matrix n n ℂ), fun l ↦ (k l : Matrix n n ℂ)] * z) := by
    have hz := realPart_add_I_smul_imaginaryPart z
    have hs : (Pi.single b z : I → Matrix n n ℂ) =
        (Pi.single b ((realPart z : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) :
          I → Matrix n n ℂ) + Complex.I • (Pi.single b
            ((imaginaryPart z : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) :
              I → Matrix n n ℂ) := by
      conv_lhs => rw [← hz]
      funext l
      by_cases hl : l = b
      · subst hl
        simp
      · simp [hl]
    rw [hs, map_add, map_smul, hreal, hreal]
    conv_rhs => rw [← hz]
    rw [mul_add, mul_smul_comm, map_add, map_smul]
  let L₁ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ I → Matrix n n ℂ) ℂ :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single b z : I → Matrix n n ℂ)).compContinuousMultilinearMap
      (iteratedFDeriv ℂ 2 (fderiv ℂ F) 0)).toMultilinearMap
  have hL₁ (m : Fin 2 → I → Matrix n n ℂ) :
      L₁ m = fderiv ℂ (fderiv ℂ F) (m 0) (m 1) (Pi.single b z) := by
    rw [hlin]
    change (iteratedFDeriv ℂ 2 (fderiv ℂ F) 0 m) (Pi.single b z) = _
    rw [iteratedFDeriv_two_apply]
  let L₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ I → Matrix n n ℂ) ℂ :=
    ((traceCLM n).toLinearMap ∘ₗ LinearMap.mulRight ℂ z).compMultilinearMap B
  have hL₂ (m : Fin 2 → I → Matrix n n ℂ) : L₂ m = traceCLM n (B m * z) := rfl
  have hext : L₁ = L₂ := MultilinearMap.ext_ofReal
    LinearMap.compLeft_subtype_realPart_add_I_smul fun w ↦ by
      rw [hL₁, hL₂]
      have hw : (fun j ↦ LinearMap.compLeft (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype I
          (w j)) = ![fun l ↦ (w 0 l : Matrix n n ℂ), fun l ↦ (w 1 l : Matrix n n ℂ)] := by
        funext j
        fin_cases j <;> rfl
      rw [hw]
      exact hcz (w 0) (w 1) z
  have h := congrArg (fun L ↦ L ![Z, u]) hext
  simp only [hL₁, hL₂, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

end FlatCubic

section FlatCubicLattice

open scoped Matrix.Norms.L2Operator

variable {X ι n : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (e : ι → X) (W : LatticeLink X ι → unitary (Matrix n n ℂ))

/-- **The complex Hessian of the holomorphic flat cubic is the complexified force Hessian**
(the identification behind research note rs103 (5.5) on the complexified chart): on a finite
lattice, for the holomorphic flat cubic
`F(Z) = ∑_{p ∈ P} ½ (tr ((T₄ - T₃)(y)) + tr ((T₄ - T₃)(y′)))` and the `ℂ`-bilinear extension
`H^ℂ` of the real flat-cubic force Hessian at `b`
(`complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_ofReal`),
`D²F(Z)[u][z δ_b] = tr (H^ℂ(Z, u) z)` at all complex fields `Z`, `u` and `z`
(`fderiv_fderiv_apply_single_eq_traceCLM_of_reTraceForce`, `halfSum_flatCubicTerm_eq_re`). -/
theorem fderiv_fderiv_halfSum_flatCubicTerm_single_eq [Fintype X] [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι)
    (Z u : LatticeLink X ι → Matrix n n ℂ) (z : Matrix n n ℂ) :
    fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → Matrix n n ℂ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (traceCLM n (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) +
        traceCLM n (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·))))) Z u
        (Pi.single b z : LatticeLink X ι → Matrix n n ℂ) =
      traceCLM n (MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
        (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
        LinearMap.compLeft_imaginaryPart_I_smul
        ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
          (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
              selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
                (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                  (backgroundGenerators e W Z p.site (squareWord p)))) Y) b) 0).toMultilinearMap)
        ![Z, u] * z) :=
  fderiv_fderiv_apply_single_eq_traceCLM_of_reTraceForce
    (contDiff_sum_halfSum_flatCubicTerm e W (traceCLM n) P)
    (sum_halfSum_flatCubicTerm_smul e W (traceCLM n) P)
    (contDiff_sum_flatCubicTerm e W (reTrace n) P) (fun Y ↦ by
      push_cast
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [reTrace_apply, ← traceCLM_apply]
      exact halfSum_flatCubicTerm_eq_re e W (traceCLM n) traceCLM_star Y p rfl rfl) b
    (complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_ofReal e W P b) Z u z

/-- **The complex Hessian of the holomorphic flat cubic at mesh `η`**: for
`S(Z) = η^{d-4} F(η Z)`, `η^{-d} D²S(Y)[u][z δ_b] = tr (H^ℂ_η(Y, u) z)`, `H^ℂ_η = η⁻¹ H^ℂ` the
complexified Hessian of the physical force
(`complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm`,
`fderiv_fderiv_halfSum_flatCubicTerm_single_eq`). -/
theorem smul_fderiv_fderiv_scaled_halfSum_flatCubicTerm_single_eq [Fintype X] [DecidableEq X]
    [Fintype ι] (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι) {η : ℝ} (hη : 0 < η)
    (Y u : LatticeLink X ι → Matrix n n ℂ) (z : Matrix n n ℂ) :
    ((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → Matrix n n ℂ ↦
      (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
          (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W
            ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·))) +
        traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
          (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
            ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·))))) Y u (Pi.single b z : LatticeLink X ι → Matrix n n ℂ) =
      traceCLM n (MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
        (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
        LinearMap.compLeft_imaginaryPart_I_smul
        ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
          (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            Matrix.reTraceGradient ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fun Z : LatticeLink X ι →
              selfAdjoint (Matrix n n ℂ) ↦ η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n
                (List.expProdTaylor 4 (backgroundGenerators e W (η • Z) p.site (squareWord p)) -
                  List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site
                    (squareWord p)))) Y) b) 0).toMultilinearMap) ![Y, u] * z) := by
  have key := fderiv_fderiv_const_smul_comp_smul (𝕜 := ℂ)
    (fun Z : LatticeLink X ι → Matrix n n ℂ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (traceCLM n (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) +
        traceCLM n (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)))))
    ((η : ℂ) ^ ((Fintype.card ι : ℤ) - 4)) (η : ℂ) Y
  rw [key]
  simp only [FunLike.coe_smul, Pi.smul_apply]
  rw [fderiv_fderiv_halfSum_flatCubicTerm_single_eq,
    complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm e W P b hη]
  have hm : (![(η : ℂ) • Y, u] : Fin 2 → LatticeLink X ι → Matrix n n ℂ) =
      Function.update ![Y, u] 0
        ((η : ℂ) • (![Y, u] : Fin 2 → LatticeLink X ι → Matrix n n ℂ) 0) := by
    funext j
    fin_cases j <;> rfl
  rw [hm, MultilinearMap.map_update_smul, Function.update_eq_self, smul_mul_assoc,
    smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  rw [zpow_sub₀ hη0, zpow_natCast]
  push_cast
  field_simp
  rfl

end FlatCubicLattice

section ComplexKernel

open scoped Matrix.Norms.L2Operator

/-- The normalizer factor of the scaled quartic kernel: for a plaquette mass `m ≤ 4 r` with
`m ≤ 4 η χ r / ℓ_b` and `ℓ_b ≤ χ ℓ_{b'}`, `ℓ_b³ ℓ_{b'}⁻¹ η⁻² m² e^m / 2 ≤ 8 χ³ r² e^{4r}`. -/
theorem div_mul_inv_sq_mul_sq_mul_exp_le {η ℓb ℓb' χ r m : ℝ} (hη : 0 < η) (hb : 0 < ℓb)
    (hb' : 0 < ℓb') (hbb' : ℓb ≤ χ * ℓb') (hm0 : 0 ≤ m) (hm4 : m ≤ 4 * r)
    (hmb : m ≤ 4 * (η * χ * r / ℓb)) :
    ℓb ^ 3 / ℓb' * ((η ^ 2)⁻¹ * (m ^ 2 * Real.exp m / 2)) ≤
      8 * χ ^ 3 * r ^ 2 * Real.exp (4 * r) := by
  have hχ0 : 0 ≤ χ := (div_pos hb hb').le.trans ((div_le_iff₀ hb').2 hbb')
  calc ℓb ^ 3 / ℓb' * ((η ^ 2)⁻¹ * (m ^ 2 * Real.exp m / 2))
      ≤ ℓb ^ 3 / ℓb' * ((η ^ 2)⁻¹ * ((4 * (η * χ * r / ℓb)) ^ 2 * Real.exp (4 * r) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hm0 hmb 2) (Real.exp_le_exp.2 hm4) (Real.exp_pos _).le
            (sq_nonneg _)) zero_le_two) (inv_nonneg.2 (sq_nonneg η)))
          (div_nonneg (pow_pos hb 3).le hb'.le)
    _ = 8 * χ ^ 2 * r ^ 2 * Real.exp (4 * r) * (ℓb / ℓb') := by
        field_simp
        ring
    _ ≤ 8 * χ ^ 2 * r ^ 2 * Real.exp (4 * r) * χ :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hb').2 hbb') (by positivity)
    _ = 8 * χ ^ 3 * r ^ 2 * Real.exp (4 * r) := by ring

/-- The normalizer factor of the scaled curvature-cubic kernel: for a defect `δ` with
`δ ℓ₀² ≤ α η²` at a scale `ℓ₀ ≥ η`, `ℓ_b ≤ χ ℓ₀`, `ℓ_b ≤ χ ℓ_{b'}` and a plaquette mass
`m ≤ 4 η χ r / ℓ_b`, `ℓ_b³ ℓ_{b'}⁻¹ η⁻² δ m ≤ 4 χ³ α r`. -/
theorem div_mul_inv_sq_mul_mul_le_of_mul_sq_le {η ℓb ℓb' ℓ₀ χ α r δ m : ℝ} (hη : 0 < η)
    (hb : 0 < ℓb) (hb' : 0 < ℓb') (hη₀ : η ≤ ℓ₀) (hbb' : ℓb ≤ χ * ℓb') (hb₀ : ℓb ≤ χ * ℓ₀)
    (hδ0 : 0 ≤ δ) (hδ : δ * ℓ₀ ^ 2 ≤ α * η ^ 2) (hr : 0 ≤ r) (hm : m ≤ 4 * (η * χ * r / ℓb)) :
    ℓb ^ 3 / ℓb' * ((η ^ 2)⁻¹ * (δ * m)) ≤ 4 * χ ^ 3 * α * r := by
  have hℓ₀ : 0 < ℓ₀ := hη.trans_le hη₀
  have hα0 : 0 ≤ α :=
    (mul_nonneg_iff_of_pos_right (pow_pos hη 2)).1 ((mul_nonneg hδ0 (sq_nonneg ℓ₀)).trans hδ)
  have hχ0 : 0 ≤ χ := (div_pos hb hb').le.trans ((div_le_iff₀ hb').2 hbb')
  have hδb : δ * ℓb ≤ χ * α * η := by
    have h₀ : δ * ℓ₀ ≤ α * η := by
      refine le_of_mul_le_mul_right ?_ hℓ₀
      calc δ * ℓ₀ * ℓ₀ = δ * ℓ₀ ^ 2 := by ring
        _ ≤ α * η ^ 2 := hδ
        _ ≤ α * η * ℓ₀ := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hη₀ (mul_nonneg hα0 hη.le)
    calc δ * ℓb ≤ δ * (χ * ℓ₀) := mul_le_mul_of_nonneg_left hb₀ hδ0
      _ = χ * (δ * ℓ₀) := by ring
      _ ≤ χ * (α * η) := mul_le_mul_of_nonneg_left h₀ hχ0
      _ = χ * α * η := by ring
  calc ℓb ^ 3 / ℓb' * ((η ^ 2)⁻¹ * (δ * m))
      ≤ ℓb ^ 3 / ℓb' * ((η ^ 2)⁻¹ * (δ * (4 * (η * χ * r / ℓb)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hδ0)
          (inv_nonneg.2 (sq_nonneg η))) (div_nonneg (pow_pos hb 3).le hb'.le)
    _ = 4 * χ * r * (ℓb / ℓb') * (δ * ℓb) / η := by
        field_simp
    _ ≤ 4 * χ * r * χ * (χ * α * η) / η :=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hb').2 hbb') (by positivity)) hδb
          (mul_nonneg hδ0 hb.le) (by positivity)) hη.le
    _ = 4 * χ ^ 3 * α * r := by
        field_simp

variable {X ι n : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (e : ι → X) (W : LatticeLink X ι → unitary (Matrix n n ℂ))

/-- **A complex Hessian with plaquette-local entries has a two-sided bounded measured force
kernel, at any measure and normalizers** (the complex form of
`isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le`, research note rs103 §5.1–§5.2 and
§6.1 on the complexified chart; auxiliary toward CMP 102b (189), NOT the source statement): on a
finite lattice, let the complex bilinear form `B` of complex matrix fields have entries
`‖B(w δ_{b'})(z δ_b)‖ ≤ (∑_p #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ‖z‖₁` with `c_p ≥ 0`, let links on a
common plaquette have positions within `a₀`, and let the forward and paired scale factors times
`c_p` be at most `κ` for `b, b' ∈ ∂p`. Then the operator-valued measured kernel
(`Matrix.measuredKernelOfCLM`, entries `Matrix n n ℂ →L[ℝ] Matrix n n ℂ`) of the complex
trace-dual force (`traceForce`) is two-sided bounded by `8 (d - 1) κ e^{ρ a₀}` at every rate
`ρ ≥ 0` (`isKernelBounded_of_norm_le_sum_count_mul`, entries by `norm_traceForce_apply_le`). -/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_of_norm_le [Fintype X] [DecidableEq X]
    [Fintype ι] {P : Type*} [PseudoMetricSpace P] (pos : LatticeLink X ι → P) {a₀ : ℝ}
    (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {μ WI WIs WJ WJs : LatticeLink X ι → ℝ}
    {B : (LatticeLink X ι → Matrix n n ℂ) →L[ℂ] (LatticeLink X ι → Matrix n n ℂ) →L[ℂ] ℂ}
    {c : LatticePlaquette X ι → ℝ} (hc : ∀ p, 0 ≤ c p) {κ : ℝ}
    (hB : ∀ (b b' : LatticeLink X ι) (z w : Matrix n n ℂ),
      ‖B (Pi.single b' w) (Pi.single b z)‖ ≤
        (∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p) * ‖w‖ * Matrix.traceNorm z)
    (hF : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        |WI b * μ b' / WJ b'| * |μ b'|⁻¹ * c p ≤ κ)
    (hP : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        |μ b / WIs b * WJs b'| * |μ b'|⁻¹ * c p ≤ κ) :
    Matrix.IsKernelBounded ρ pos pos μ μ WI WIs WJ WJs
      (Matrix.measuredKernelOfCLM (V := Matrix n n ℂ) μ ((traceForce B).restrictScalars ℝ))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * κ * Real.exp (ρ * a₀)).toNNReal := by
  have hS (b b' : LatticeLink X ι) :
      0 ≤ (∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc p)
  exact isKernelBounded_of_norm_le_sum_count_mul e pos hpos hρ (fun b b' ↦
    Matrix.norm_measuredKernelOfCLM_apply_le (V := Matrix n n ℂ) μ
      (T := (traceForce B).restrictScalars ℝ) (x := b) (z := b') (hS b b') fun v ↦
        norm_traceForce_apply_le (mul_nonneg (hS b b') (norm_nonneg _)) (hB b b' · v))
    hF hP

/-- **The measured complex force kernel of a rescaled action** (the complex form of
`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_of_abs_le`; auxiliary toward CMP 102b
(189), NOT the source statement): on a finite lattice, let `S(Z) = η^{d-4} V(η Z)` be a complex
action of complex matrix fields at mesh `η > 0` (`d = #ι`) with the density pairing `η^d`, let the
link scales `ℓ` be positive, and let the complex Hessian entries of `V` at `η a` be
plaquette-local, `‖D²V(η a)[w δ_{b'}][z δ_b]‖ ≤ (∑_p #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ‖z‖₁`,
`c_p ≥ 0`. If `ℓ_b³ ℓ_{b'}⁻¹ η⁻² c_p ≤ κ` for links `b, b'` of every plaquette and links on a common
plaquette have positions within `a₀`, then the operator-valued measured kernel (measure `η^d`) of
the complex force `η^{-d} D²S(a)` (`traceForce`) is two-sided bounded, from the value normalizer
`ℓ` to the force normalizer `ℓ³` (paired normalizers interchanged), by `8 (d - 1) κ e^{ρ a₀}` at
every rate `ρ ≥ 0` (`D²S(a) = η^{d-2} D²V(η a)`, `fderiv_fderiv_const_smul_comp_smul` over `ℂ`). -/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_scaled_of_norm_le [Fintype X]
    [DecidableEq X] [Fintype ι] {P : Type*} [PseudoMetricSpace P] (pos : LatticeLink X ι → P)
    {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {η : ℝ} (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ} (hℓ : ∀ b, 0 < ℓ b)
    (V : (LatticeLink X ι → Matrix n n ℂ) → ℂ) (a : LatticeLink X ι → Matrix n n ℂ)
    {c : LatticePlaquette X ι → ℝ} (hc : ∀ p, 0 ≤ c p) {κ : ℝ}
    (hV : ∀ (b b' : LatticeLink X ι) (z w : Matrix n n ℂ),
      ‖fderiv ℂ (fderiv ℂ V) ((η : ℂ) • a) (Pi.single b' w) (Pi.single b z)‖ ≤
        (∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p) * ‖w‖ * Matrix.traceNorm z)
    (hκ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ^ 3 / ℓ b' * ((η ^ 2)⁻¹ * c p) ≤ κ) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := Matrix n n ℂ) (fun _ ↦ η ^ Fintype.card ι)
        ((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
          fun Z : LatticeLink X ι → Matrix n n ℂ ↦
            (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • V ((η : ℂ) • Z)) a)).restrictScalars ℝ))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * κ * Real.exp (ρ * a₀)).toNNReal := by
  have hηd : 0 < η ^ Fintype.card ι := pow_pos hη _
  have hs : ‖((η : ℂ) ^ Fintype.card ι)⁻¹ *
      ((η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) * (η : ℂ) ^ 2)‖ = (η ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_zpow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hη.le, zpow_sub₀ hη.ne', zpow_natCast]
    field_simp
  rw [fderiv_fderiv_const_smul_comp_smul (𝕜 := ℂ) V ((η : ℂ) ^ ((Fintype.card ι : ℤ) - 4))
    (η : ℂ) a]
  refine isKernelBounded_measuredKernelOfCLM_traceForce_of_norm_le e pos hpos hρ
    (c := fun p ↦ (η ^ 2)⁻¹ * c p) (κ := κ)
    (fun p ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg η)) (hc p)) (fun b b' z w ↦ ?_)
    (fun p b b' hb hb' ↦ ?_) (fun p b b' hb hb' ↦ ?_)
  · simp only [smul_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, hs]
    refine (mul_le_mul_of_nonneg_left (hV b b' z w) (inv_nonneg.2 (sq_nonneg η))).trans
      (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun p _ ↦ mul_left_comm _ (η ^ 2)⁻¹ (c p), ← Finset.mul_sum]
    ring
  · rw [abs_of_pos (div_pos (mul_pos (pow_pos (hℓ b) 3) hηd) (hℓ b')), abs_of_pos hηd]
    refine le_of_eq_of_le ?_ (hκ p b b' hb hb')
    field_simp
  · rw [abs_of_pos (mul_pos (div_pos hηd (hℓ b)) (pow_pos (hℓ b') 3)), abs_of_pos hηd]
    refine le_of_eq_of_le ?_ (hκ p b' b hb' hb)
    field_simp

/-- **The measured complex quartic Hessian kernel at mesh `η` with link scales** (research note
rs103 (5.2) on the complexified chart, in the trace normalization: the complex form of
`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quarticRemainder`; auxiliary toward
CMP 102b (189), NOT the source statement): on a finite lattice, for the holomorphic quartic
remainder `S(Z) = η^{d-4} V₄(η Z)` of the `U(n)` Wilson action at mesh `η > 0` over a plaquette set
`P` (`τ = tr`), a background of any flux, link scales with `η ≤ ℓ_b` and `ℓ_b ≤ χ ℓ_{b'}` for
links `b, b'` of one plaquette, and a complex field with `‖a_b‖ ≤ r / ℓ_b`, the operator-valued
measured kernel (measure `η^d`) of the complex force `η^{-d} D²S(a)` (`traceForce`) is two-sided
bounded, from `ℓ` to `ℓ³` (paired normalizers interchanged), by `64 (d - 1) χ³ r² e^{4r} e^{ρ a₀}`
at every rate `ρ ≥ 0` when links on a common plaquette have positions within `a₀`; independently
of `n` and `η`. On a truncated response tower `χ = L`, `a₀ = 2`
(`TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_traceForce_quarticRemainder_halfSum`).
-/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_scaled_quarticRemainder_halfSum
    [Fintype X] [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) {Q : Type*}
    [PseudoMetricSpace Q] (pos : LatticeLink X ι → Q) {a₀ : ℝ}
    (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {η : ℝ} (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ} (hηℓ : ∀ b, η ≤ ℓ b) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ≤ χ * ℓ b')
    {a : LatticeLink X ι → Matrix n n ℂ} {r : ℝ} (ha : ∀ b, ‖a b‖ ≤ r / ℓ b) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := Matrix n n ℂ) (fun _ ↦ η ^ Fintype.card ι)
        ((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
          fun Z : LatticeLink X ι → Matrix n n ℂ ↦
            (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (traceCLM n (((((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
              (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
                  (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) :
                    Matrix n n ℂ)) +
              traceCLM n ((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) * ((((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                    List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                      (squareWord p)).reverse.map ((-Complex.I) • ·)))))) a)).restrictScalars ℝ))
      (64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * r ^ 2 * Real.exp (4 * r) *
        Real.exp (ρ * a₀)).toNNReal := by
  have hℓ0 : ∀ b, 0 < ℓ b := fun b ↦ hη.trans_le (hηℓ b)
  have hval (l : LatticeLink X ι) : ‖((η : ℂ) • a) l‖ = η * ‖a l‖ := by
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hr (l : LatticeLink X ι) : 0 ≤ r := by
    have h := mul_nonneg ((norm_nonneg _).trans (ha l)) (hℓ0 l).le
    rwa [div_mul_cancel₀ _ (hℓ0 l).ne'] at h
  refine (isKernelBounded_measuredKernelOfCLM_traceForce_scaled_of_norm_le e pos hpos hρ hη hℓ0
    (fun Z : LatticeLink X ι → Matrix n n ℂ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (traceCLM n (((((covPathGens e W Z p.site (squareWord p)).map
              (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W Z p.site (squareWord p)).map
                  (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) :
                    Matrix n n ℂ)) +
              traceCLM n ((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) * ((((covPathGens e W Z p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                    List.expProdTaylor 4 ((covPathGens e W Z p.site
                      (squareWord p)).reverse.map ((-Complex.I) • ·)))))) a
    (c := fun p ↦ if p ∈ P then
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖((η : ℂ) • a) l‖).sum ^ 2 *
      Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖((η : ℂ) • a) l‖).sum / 2 else 0)
    (κ := 8 * χ ^ 3 * r ^ 2 * Real.exp (4 * r))
    (fun p ↦ by
      split_ifs
      · exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) zero_le_two
      · exact le_rfl)
    (fun b b' z w ↦ (norm_fderiv_fderiv_quarticRemainder_halfSum_single_single_le_sum_seminorm e
      W Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
      Matrix.traceNorm_mul_le_mul_norm (traceCLM n)
      (fun x ↦ by rw [traceCLM_apply]; exact Matrix.norm_trace_le_traceNorm x) P
      ((η : ℂ) • a) b b' z w).trans_eq (by
        simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
          Matrix.coe_traceNormSeminorm]))
    (fun p b b' hb hb' ↦ ?_)).mono (le_of_eq (congrArg Real.toNNReal (by ring)))
  have hr0 := hr b
  split_ifs with hp
  swap
  · have hχ0 : 0 ≤ χ :=
      (div_pos (hℓ0 b) (hℓ0 b')).le.trans ((div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb'))
    rw [mul_zero, mul_zero]
    positivity
  refine div_mul_inv_sq_mul_sq_mul_exp_le hη (hℓ0 b) (hℓ0 b') (hχ p b b' hb hb')
    (List.sum_nonneg fun x hx ↦ ?_) (sum_norm_pathLinks_squareWord_le e fun l _ ↦ ?_)
    (sum_norm_pathLinks_squareWord_le e fun l hl ↦ ?_)
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _
  · rw [hval]
    calc η * ‖a l‖ ≤ η * (r / ℓ l) := mul_le_mul_of_nonneg_left (ha l) hη.le
      _ ≤ r := by
        rw [mul_div_assoc', div_le_iff₀ (hℓ0 l), mul_comm r]
        exact mul_le_mul_of_nonneg_right (hηℓ l) hr0
  · rw [hval]
    calc η * ‖a l‖ ≤ η * (r / ℓ l) := mul_le_mul_of_nonneg_left (ha l) hη.le
      _ ≤ η * χ * r / ℓ b := by
        rw [mul_div_assoc', div_le_div_iff₀ (hℓ0 l) (hℓ0 b)]
        have h := mul_le_mul_of_nonneg_left (hχ p b l hb hl) (mul_nonneg hη.le hr0)
        linarith only [h]

/-- **The measured complex curvature-cubic Hessian kernel at mesh `η` with link scales** (research
note rs103 (5.4) on the complexified chart, in the trace normalization: the complex form of
`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_cubicTerm_mul_sub_one`; auxiliary toward
CMP 102b (189), NOT the source statement): on a finite lattice, for the holomorphic cubic term
times the background defect,
`S(Z) = η^{d-4} ∑_{p ∈ P} ½ (tr ((T₄ - T₃)(y) (W_p - 1)) + tr ((W_p⁻¹ - 1)(T₄ - T₃)(y′)))`, `y`,
`y′` the generators of `η Z`, link scales with `η ≤ ℓ_b` and `ℓ_b ≤ χ ℓ_{b'}` on a plaquette, a
background with `‖W_p - 1‖ ℓ_b² ≤ α η²` at some `b ∈ ∂p` and a complex field with
`‖a_b‖ ≤ r / ℓ_b`, the operator-valued measured kernel (measure `η^d`) of the complex force
`η^{-d} D²S(a)` is two-sided bounded, from `ℓ` to `ℓ³`, by `32 (d - 1) χ³ α r e^{ρ a₀}` at every
rate `ρ ≥ 0` when links on a common plaquette have positions within `a₀`; independently of `n`
and `η`. On a truncated response tower `χ = L`, `a₀ = 2`
(`TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_traceForce_cubicTerm_mul_sub_one_
halfSum`). -/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_scaled_cubicTerm_mul_sub_one_halfSum
    [Fintype X] [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) {Q : Type*}
    [PseudoMetricSpace Q] (pos : LatticeLink X ι → Q) {a₀ : ℝ}
    (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {η : ℝ} (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ} (hηℓ : ∀ b, η ≤ ℓ b) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ≤ χ * ℓ b')
    {α : ℝ} (hW : ∀ p, ∃ b ∈ pathLinks e p.site (squareWord p),
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ * ℓ b ^ 2 ≤
        α * η ^ 2)
    {a : LatticeLink X ι → Matrix n n ℂ} {r : ℝ} (ha : ∀ b, ‖a b‖ ≤ r / ℓ b) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := Matrix n n ℂ) (fun _ ↦ η ^ Fintype.card ι)
        ((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
          fun Z : LatticeLink X ι → Matrix n n ℂ ↦
            (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (traceCLM n ((List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W
                ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·))) *
                  (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) +
              traceCLM n (((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) - 1) * (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                    ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                      ((-Complex.I) • ·)))))) a)).restrictScalars ℝ))
      (32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * α * r * Real.exp (ρ * a₀)).toNNReal := by
  have hℓ0 : ∀ b, 0 < ℓ b := fun b ↦ hη.trans_le (hηℓ b)
  have hval (l : LatticeLink X ι) : ‖((η : ℂ) • a) l‖ = η * ‖a l‖ := by
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hr (l : LatticeLink X ι) : 0 ≤ r := by
    have h := mul_nonneg ((norm_nonneg _).trans (ha l)) (hℓ0 l).le
    rwa [div_mul_cancel₀ _ (hℓ0 l).ne'] at h
  refine (isKernelBounded_measuredKernelOfCLM_traceForce_scaled_of_norm_le e pos hpos hρ hη hℓ0
    (fun Z : LatticeLink X ι → Matrix n n ℂ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (traceCLM n ((List.expProdTaylor 4 ((covPathGens e W Z p.site
              (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W
                Z p.site (squareWord p)).map (Complex.I • ·))) *
                  (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) +
              traceCLM n (((((plaquetteHolonomy e W p)⁻¹ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) - 1) * (List.expProdTaylor 4 ((covPathGens e W Z p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                    ((covPathGens e W Z p.site (squareWord p)).reverse.map
                      ((-Complex.I) • ·)))))) a
    (c := fun p ↦ if p ∈ P then
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖((η : ℂ) • a) l‖).sum else 0)
    (κ := 4 * χ ^ 3 * α * r)
    (fun p ↦ by
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (List.sum_nonneg fun x hx ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
          exact norm_nonneg _)
      · exact le_rfl)
    (fun b b' z w ↦ (norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_single_single_le_sum_seminorm
      e W (ν := Matrix.traceNormSeminorm) Matrix.traceNorm_mul_le_norm_mul
      Matrix.traceNorm_mul_le_mul_norm (traceCLM n)
      (fun x ↦ by rw [traceCLM_apply]; exact Matrix.norm_trace_le_traceNorm x) P
      ((η : ℂ) • a) b b' z w).trans_eq (by
        simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
          Matrix.coe_traceNormSeminorm]))
    (fun p b b' hb hb' ↦ ?_)).mono (le_of_eq (congrArg Real.toNNReal (by ring)))
  have hr0 := hr b
  have hδ0 := norm_nonneg (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) :
    Matrix n n ℂ) - 1)
  obtain ⟨b₀, hb₀, hδ⟩ := hW p
  have hα0 : 0 ≤ α :=
    (mul_nonneg_iff_of_pos_right (pow_pos hη 2)).1 ((mul_nonneg hδ0 (sq_nonneg (ℓ b₀))).trans hδ)
  have hχ0 : 0 ≤ χ :=
    (div_pos (hℓ0 b) (hℓ0 b')).le.trans ((div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb'))
  split_ifs with hp
  swap
  · rw [mul_zero, mul_zero]
    positivity
  refine div_mul_inv_sq_mul_mul_le_of_mul_sq_le hη (hℓ0 b) (hℓ0 b') (hηℓ b₀) (hχ p b b' hb hb')
    (hχ p b b₀ hb hb₀) hδ0 hδ hr0 (sum_norm_pathLinks_squareWord_le e fun l hl ↦ ?_)
  rw [hval]
  calc η * ‖a l‖ ≤ η * (r / ℓ l) := mul_le_mul_of_nonneg_left (ha l) hη.le
    _ ≤ η * χ * r / ℓ b := by
      rw [mul_div_assoc', div_le_div_iff₀ (hℓ0 l) (hℓ0 b)]
      have h := mul_le_mul_of_nonneg_left (hχ p b l hb hl) (mul_nonneg hη.le hr0)
      linarith only [h]

end ComplexKernel

end LatticeGauge
