/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Group.MixedFwdDiff
public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Cauchy estimates on polydiscs: mixed differences and mixed derivatives

Let `F` be holomorphic on the polydisc `P = ∏ᵢ {|zᵢ| < rᵢ}` of `ι → ℂ` and bounded by `K` there.

* `norm_mixedFwdDiff_le_of_unitDiff`: if `rᵢ > 1` for `i ∈ s` and every function holomorphic on
  `{|t| < rᵢ}` and bounded by `C` has `‖g 1 - g 0‖ ≤ C φᵢ`, the mixed difference of `F` over `s`
  with unit steps, at a point of `P` vanishing on `s`, is at most `K ∏_{i ∈ s} φᵢ`; each step
  applies this to the one-variable function `t ↦ Δ_{s'} F (z + t eᵢ)`. Two such `φ`:
  `norm_sub_le_mul_two_div_of_ball` (`2 / R`, the Schwarz lemma) and
  `norm_sub_le_mul_inv_sub_one_of_ball` (`(R - 1)⁻¹`, Cauchy's estimate on the unit disc and the
  mean value inequality on `[0, 1]`); hence `norm_mixedFwdDiff_le` (`K ∏ 2 / rᵢ`) and
  `norm_mixedFwdDiff_le_inv_sub_one` (`K ∏ (rᵢ - 1)⁻¹`, NLM1 Lemma 5.2).
* `norm_mixedFwdDiff_le_exp`: on the polydisc of radius `e^{κ₁}`, the bound
  `K e^{-(κ₁ - 1) #s}`, Bałaban's factor `e^{-(κ₁-1)}` per cube (CMP 116 (1.23)–(1.24)).
* `norm_deriv_mixedFwdDiff_le`: if `F` also depends holomorphically on `t ∈ {|t| < ρ}`, the
  derivative in `t` at `0` of the mixed difference is at most `K ∏_{i ∈ s} (2 / rᵢ) / ρ`: the
  Cauchy integral over `|t_□| = ρ` of CMP 116 (1.22)–(1.23).
* `norm_iteratedFDeriv_apply_pi_single_le`: **Cauchy's estimate for mixed derivatives** in
  distinct coordinate directions `v l`, `‖∂_{v 1} ⋯ ∂_{v n} F (0)‖ ≤ K / ∏ₗ r (v l)`, by iterating
  the one-variable estimate along coordinate lines (each derivative is taken last, and the next
  one is estimated on the slice where the coordinates already differentiated vanish).
* `sum_sq_sub_sq_div_mul_norm_fderiv_apply_pi_single_le`: **the Schwarz–Pick inequality in `ℓ¹`**
  for scalar `F`: `∑ᵢ (rᵢ² - |ξᵢ|²) / rᵢ · |∂ᵢ F (ξ)| ≤ K` at every point `ξ ∈ P`. The proof
  restricts `F` to the holomorphic disc `λ ↦ (rᵢ (uᵢ λ + aᵢ) / (1 + āᵢ uᵢ λ))ᵢ`, `aᵢ = ξᵢ / rᵢ`,
  through `ξ` (`Complex.norm_add_div_one_add_conj_mul_lt_one`), with unimodular `uᵢ` aligning the
  phases of the partial derivatives, and applies Cauchy's estimate at `0`.
* `sum_mul_norm_fderiv_apply_pi_single_le_of_halfPolydisc`: on the half polydisc
  `|ξᵢ| ≤ rᵢ / 2`, `∑ᵢ rᵢ |∂ᵢ F (ξ)| ≤ (4/3) K`; hence `|DF (ξ) v| ≤ (4/3) K δ` if `|vᵢ| ≤ δ rᵢ`
  (`norm_fderiv_apply_le_of_halfPolydisc`), and `|F ξ - F ξ'| ≤ (4/3) K δ` for `ξ, ξ'` in the
  half polydisc with `|ξᵢ - ξ'ᵢ| ≤ δ rᵢ` (`norm_sub_le_of_halfPolydisc`).

The mixed differences are those of Bałaban's decoupling expansion
(`sum_powerset_filter_mixedFwdDiff`): CMP 116 (1.23) writes `∏_{Δ ∈ σ} ∫₀¹ ds(Δ) ∂_{s(Δ)}` of the
interpolated function through Cauchy integrals over `|σ(Δ)| = e^{κ₁}`; by the fundamental theorem
of calculus on the cube (`mixedFwdDiff_eq_setIntegral_iteratedFDeriv`) that iterated integral is
the mixed difference, and the bound `K e^{-(κ₁ - 1) #σ}` of `norm_mixedFwdDiff_le_exp` is (1.24)
with `#σ = M⁻⁴ |Y₀ \ □̃⁴|` cubes.
-/

@[expose] public section

open Metric Set Finset Function

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Function

/-- At a point vanishing in the coordinate `i`, a step `t` along `i` is an update. -/
theorem update_eq_add_single {M : Type*} [AddZeroClass M] {y : ι → M} {i : ι} (hy : y i = 0)
    (t : M) : update y i t = y + Pi.single i t := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [hy]
  · simp [hj]

/-- Adding a vector vanishing in the coordinate `i` commutes with updating that coordinate. -/
theorem update_add_of_apply_eq_zero {M : Type*} [AddZeroClass M] (y : ι → M) {z : ι → M}
    {i : ι} (hz : z i = 0) (t : M) : update y i t + z = update (y + z) i t := by
  ext k
  rcases eq_or_ne k i with rfl | hk
  · simp [hz]
  · simp [hk]

end Function

/-- A function differentiable on a product set is differentiable in each coordinate. -/
theorem DifferentiableOn.comp_update [Finite ι] {s : ι → Set ℂ} {F : (ι → ℂ) → E}
    (hF : DifferentiableOn ℂ F (univ.pi s)) {z : ι → ℂ} (hz : z ∈ univ.pi s) (i : ι) :
    DifferentiableOn ℂ (fun t => F (update z i t)) (s i) :=
  have := Fintype.ofFinite ι
  hF.comp (fun t _ => (hasFDerivAt_update (𝕜 := ℂ) z t).differentiableAt.differentiableWithinAt)
    fun _ ht => (Set.update_mem_pi_iff_of_mem hz).2 fun _ => ht

variable [Finite ι]

/-- **The unit difference on a disc, by the Schwarz lemma**: if `g` is holomorphic on the disc of
radius `R > 1` and bounded by `C` there, `‖g 1 - g 0‖ ≤ C (2 / R)`. -/
theorem norm_sub_le_mul_two_div_of_ball {g : ℂ → E} {R C : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hC : ∀ t ∈ ball (0 : ℂ) R, ‖g t‖ ≤ C) :
    ‖g 1 - g 0‖ ≤ C * (2 / R) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (by linarith)
  have hmaps : MapsTo g (ball 0 R) (closedBall (g 0) (2 * C)) := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖g t - g 0‖ ≤ ‖g t‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC t ht) (hC 0 h0)
      _ = 2 * C := by ring
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmaps
    (show (1 : ℂ) ∈ ball 0 R by simpa using hR)
  rw [dist_eq_norm, dist_zero_right, norm_one, mul_one] at hS
  calc ‖g 1 - g 0‖ ≤ 2 * C / R := hS
    _ = C * (2 / R) := by ring

/-- **The unit difference on a disc, by Cauchy's estimate**: if `g` is holomorphic on the disc of
radius `R > 1` and bounded by `C` there, `‖g 1 - g 0‖ ≤ C (R - 1)⁻¹`. On the unit disc the
derivative is at most `C / (R - 1)` (Cauchy's estimate on the discs of radius `r < R - 1` about the
point, then `r → R - 1`), and the mean value inequality on `[0, 1]` gives the bound. -/
theorem norm_sub_le_mul_inv_sub_one_of_ball {g : ℂ → E} {R C : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hC : ∀ t ∈ ball (0 : ℂ) R, ‖g t‖ ≤ C) :
    ‖g 1 - g 0‖ ≤ C * (R - 1)⁻¹ := by
  have hR1 : 0 < R - 1 := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self (by linarith)))
  have hsub : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ r, r < R - 1 → closedBall z r ⊆ ball (0 : ℂ) R := by
    intro z hz r hrR w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < R := by linarith
  have hderiv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖deriv g z‖ ≤ C * (R - 1)⁻¹ := by
    intro z hz
    have hr : ∀ r, 0 < r → r < R - 1 → ‖deriv g z‖ * r ≤ C := by
      intro r hr0 hrR
      have hd : DiffContOnCl ℂ g (ball z r) :=
        (hg.mono (by rw [closure_ball z hr0.ne']; exact hsub z hz r hrR)).diffContOnCl
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd
        fun w hw => hC w (hsub z hz r hrR (sphere_subset_closedBall hw))
      rwa [le_div_iff₀ hr0] at h
    rw [← div_eq_mul_inv]
    by_contra hlt
    push Not at hlt
    have hx : 0 < ‖deriv g z‖ := lt_of_le_of_lt (by positivity) hlt
    have h1 : C < ‖deriv g z‖ * (R - 1) := (div_lt_iff₀ hR1).1 hlt
    have h2 : C / ‖deriv g z‖ < R - 1 := (div_lt_iff₀ hx).2 (by linarith)
    have h3 : 0 ≤ C / ‖deriv g z‖ := by positivity
    have h4 := hr ((C / ‖deriv g z‖ + (R - 1)) / 2) (by linarith) (by linarith)
    have h5 : ‖deriv g z‖ * (C / ‖deriv g z‖) = C := by field_simp
    nlinarith
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (hsub z hz 0 hR1 (mem_closedBall_self le_rfl)))
  have h := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (mem_closedBall_self zero_le_one) (show (1 : ℂ) ∈ closedBall 0 1 by simp)
  simpa using h

omit [Finite ι] in
/-- **Mixed differences from unit differences**: let `F` be separately holomorphic on
`P = ∏ᵢ {|zᵢ| < rᵢ}` (holomorphic in each coordinate through every point of `P`) and bounded by
`K` there, with `rᵢ > 1` for `i ∈ s`. If for `i ∈ s` every
function holomorphic on `{|t| < rᵢ}` and bounded by `C` there has `‖g 1 - g 0‖ ≤ C φᵢ`, then at
every point `y` of `P` vanishing on `s`, `‖Δ_s F (y)‖ ≤ K ∏_{i ∈ s} φᵢ` (unit steps). Each step
applies the hypothesis to `t ↦ Δ_{s'} F (y + t eᵢ)`. -/
theorem norm_mixedFwdDiff_le_of_unitDiff {F : (ι → ℂ) → E} {r φ : ι → ℝ}
    (hF : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ i,
      DifferentiableOn ℂ (fun t => F (update z i t)) (ball 0 (r i))) {K : ℝ}
    (hK : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖F z‖ ≤ K) (s : Finset ι)
    (hs : ∀ i ∈ s, 1 < r i)
    (hφ : ∀ i ∈ s, ∀ (g : ℂ → E) (C : ℝ), DifferentiableOn ℂ g (ball 0 (r i)) →
      (∀ t ∈ ball (0 : ℂ) (r i), ‖g t‖ ≤ C) → ‖g 1 - g 0‖ ≤ C * φ i)
    {y : ι → ℂ} (hy : y ∈ univ.pi fun i => ball 0 (r i)) (hys : ∀ i ∈ s, y i = 0) :
    ‖mixedFwdDiff (fun i => Pi.single i 1) s F y‖ ≤ K * ∏ i ∈ s, φ i := by
  induction s using Finset.induction_on generalizing y with
  | empty => simpa using hK y hy
  | insert i s hi ih =>
    have hyi : y i = 0 := hys i (mem_insert_self i s)
    set C := K * ∏ j ∈ s, φ j with hC
    set g : ℂ → E := fun t => mixedFwdDiff (fun i => Pi.single i 1) s F (update y i t) with hg
    -- the slices of `g` are slices of `F`
    have hgd : DifferentiableOn ℂ g (ball 0 (r i)) := by
      have : g = fun t => ∑ u ∈ s.powerset, (-1 : ℤ) ^ #(s \ u) •
          F (update (y + ∑ j ∈ u, Pi.single j (1 : ℂ)) i t) := by
        ext t
        simp only [hg, mixedFwdDiff]
        refine sum_congr rfl fun u hu => ?_
        have hiu : i ∉ u := fun h => hi (mem_powerset.1 hu h)
        rw [update_add_of_apply_eq_zero _ (by simp [Finset.sum_apply, Pi.single_apply, hiu])]
      rw [this]
      refine DifferentiableOn.fun_sum fun u hu => DifferentiableOn.fun_const_smul ?_ _
      refine hF _ (fun j _ => ?_) i
      by_cases hj : j ∈ u
      · have hjs : j ∈ s := mem_powerset.1 hu hj
        have : (y + ∑ k ∈ u, Pi.single k (1 : ℂ)) j = 1 := by
          simp [Finset.sum_apply, Pi.single_apply, hys j (mem_insert_of_mem hjs), hj]
        rw [this]
        simpa using hs j (mem_insert_of_mem hjs)
      · have : (y + ∑ k ∈ u, Pi.single k (1 : ℂ)) j = y j := by
          simp [Finset.sum_apply, Pi.single_apply, hj]
        rw [this]
        exact hy j (mem_univ j)
    have hgb : ∀ t ∈ ball (0 : ℂ) (r i), ‖g t‖ ≤ C := fun t ht =>
      ih (fun j hj => hs j (mem_insert_of_mem hj)) (fun j hj => hφ j (mem_insert_of_mem hj))
        ((Set.update_mem_pi_iff_of_mem hy).2 fun _ => ht)
        fun j hj => by
          rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
          exact hys j (mem_insert_of_mem hj)
    have e1 : g 1 = mixedFwdDiff (fun i => Pi.single i 1) s F (y + Pi.single i 1) := by
      change mixedFwdDiff _ s F (update y i 1) = _
      rw [update_eq_add_single hyi]
    have e0 : g 0 = mixedFwdDiff (fun i => Pi.single i 1) s F y := by
      change mixedFwdDiff _ s F (update y i 0) = _
      rw [update_eq_self_iff.2 hyi.symm]
    rw [mixedFwdDiff_insert _ _ hi, fwdDiff, ← e1, ← e0, prod_insert hi]
    calc ‖g 1 - g 0‖ ≤ C * φ i := hφ i (mem_insert_self i s) g C hgd hgb
      _ = K * (φ i * ∏ j ∈ s, φ j) := by rw [hC]; ring

/-- **Cauchy bound for mixed differences** on a polydisc (Schwarz form): if `F` is holomorphic
on `P = ∏ᵢ {|zᵢ| < rᵢ}` and bounded by `K` there, and `rᵢ > 1` for `i ∈ s`, then at every point
`y` of `P` vanishing on `s`, `‖Δ_s F (y)‖ ≤ K ∏_{i ∈ s} 2 / rᵢ` (unit steps). -/
theorem norm_mixedFwdDiff_le {F : (ι → ℂ) → E} {r : ι → ℝ}
    (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i))) {K : ℝ}
    (hK : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖F z‖ ≤ K) (s : Finset ι)
    (hs : ∀ i ∈ s, 1 < r i) {y : ι → ℂ} (hy : y ∈ univ.pi fun i => ball 0 (r i))
    (hys : ∀ i ∈ s, y i = 0) :
    ‖mixedFwdDiff (fun i => Pi.single i 1) s F y‖ ≤ K * ∏ i ∈ s, (2 / r i) :=
  norm_mixedFwdDiff_le_of_unitDiff (fun _ hz i => hF.comp_update hz i) hK s hs
    (fun i hi _ _ hg hC => norm_sub_le_mul_two_div_of_ball (hs i hi) hg hC) hy hys

omit [Finite ι] in
/-- **Cauchy bound for mixed differences** on a polydisc (NLM1 Lemma 5.2): if `F` is
separately holomorphic on `P = ∏ᵢ {|zᵢ| < rᵢ}` and bounded by `K` there, and `rᵢ > 1` for
`i ∈ s`, then at every point `y` of `P` vanishing on `s`, `‖Δ_s F (y)‖ ≤ K ∏_{i ∈ s} (rᵢ - 1)⁻¹`
(unit steps). -/
theorem norm_mixedFwdDiff_le_inv_sub_one {F : (ι → ℂ) → E} {r : ι → ℝ}
    (hF : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ i,
      DifferentiableOn ℂ (fun t => F (update z i t)) (ball 0 (r i))) {K : ℝ}
    (hK : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖F z‖ ≤ K) (s : Finset ι)
    (hs : ∀ i ∈ s, 1 < r i) {y : ι → ℂ} (hy : y ∈ univ.pi fun i => ball 0 (r i))
    (hys : ∀ i ∈ s, y i = 0) :
    ‖mixedFwdDiff (fun i => Pi.single i 1) s F y‖ ≤ K * ∏ i ∈ s, (r i - 1)⁻¹ :=
  norm_mixedFwdDiff_le_of_unitDiff hF hK s hs
    (fun i hi _ _ hg hC => norm_sub_le_mul_inv_sub_one_of_ball (hs i hi) hg hC) hy hys

/-- **Bałaban's Cauchy bound** (CMP 116 (1.23)–(1.24)): on the polydisc of radius `e^{κ₁}`,
`κ₁ > 0`, the mixed difference over `s` at `0` of a holomorphic `F` bounded by `K` is at most
`K e^{-(κ₁ - 1) #s}`. -/
theorem norm_mixedFwdDiff_le_exp [Fintype ι] {F : (ι → ℂ) → E} {κ₁ K : ℝ} (hκ₁ : 0 < κ₁)
    (hF : DifferentiableOn ℂ F (ball 0 (Real.exp κ₁)))
    (hK : ∀ z ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖F z‖ ≤ K) (s : Finset ι) :
    ‖mixedFwdDiff (fun i => Pi.single i 1) s F 0‖ ≤ K * Real.exp (-(κ₁ - 1) * #s) := by
  have hball : ball (0 : ι → ℂ) (Real.exp κ₁) = univ.pi fun _ => ball 0 (Real.exp κ₁) :=
    ball_pi _ (Real.exp_pos κ₁)
  rw [hball] at hF hK
  have h1 : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 hκ₁
  have h0 : (0 : ι → ℂ) ∈ univ.pi fun _ => ball (0 : ℂ) (Real.exp κ₁) :=
    fun _ _ => mem_ball_self (Real.exp_pos κ₁)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0)
  refine (norm_mixedFwdDiff_le hF hK s (fun _ _ => h1) h0 fun _ _ => rfl).trans ?_
  rw [prod_const, mul_comm (-(κ₁ - 1)), Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hK0
  rw [div_le_iff₀ (Real.exp_pos κ₁), ← Real.exp_add]
  have := Real.exp_one_gt_two
  simp only [neg_sub, sub_add_cancel]
  linarith

/-- **The Cauchy integral in an extra variable** (CMP 116 (1.22)–(1.23)): if `F t` is holomorphic
on the polydisc `∏ᵢ {|zᵢ| < rᵢ}` for `|t| < ρ`, holomorphic in `t` there, and bounded by `K`, then
the `t`-derivative at `0` of its mixed difference over `s` at `0` is at most
`K ∏_{i ∈ s} (2 / rᵢ) / ρ`. -/
theorem norm_deriv_mixedFwdDiff_le {F : ℂ → (ι → ℂ) → E} {r : ι → ℝ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hFz : ∀ t ∈ ball (0 : ℂ) ρ, DifferentiableOn ℂ (F t) (univ.pi fun i => ball 0 (r i)))
    (hFt : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)),
      DifferentiableOn ℂ (fun t => F t z) (ball 0 ρ))
    (hK : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖F t z‖ ≤ K)
    (s : Finset ι) (hs : ∀ i ∈ s, 1 < r i) (h0 : (0 : ι → ℂ) ∈ univ.pi fun i => ball 0 (r i)) :
    ‖deriv (fun t => mixedFwdDiff (fun i => Pi.single i 1) s (F t) 0) 0‖ ≤
      K * (∏ i ∈ s, (2 / r i)) / ρ := by
  set G : ℂ → E := fun t => mixedFwdDiff (fun i => Pi.single i 1) s (F t) 0
  have hvert : ∀ u ∈ s.powerset,
      (0 + ∑ j ∈ u, Pi.single j (1 : ℂ)) ∈ univ.pi fun i => ball (0 : ℂ) (r i) := by
    intro u hu j _
    by_cases hj : j ∈ u
    · simpa [Finset.sum_apply, Pi.single_apply, hj] using hs j (mem_powerset.1 hu hj)
    · simpa [Finset.sum_apply, Pi.single_apply, hj] using h0 j (mem_univ j)
  have hGd : ∀ t ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ G t := fun t ht =>
    ((DifferentiableOn.fun_sum fun u hu =>
      (hFt _ (hvert u hu)).fun_const_smul _).differentiableAt
      (isOpen_ball.mem_nhds ht))
  have hGb : ∀ t ∈ ball (0 : ℂ) ρ, ‖G t‖ ≤ K * ∏ i ∈ s, (2 / r i) := fun t ht =>
    norm_mixedFwdDiff_le (hFz t ht) (hK t ht) s hs h0 fun _ _ => rfl
  have := norm_fderiv_apply_le_of_line (f := G) (w := 0) (v := 1) hρ
    (fun l hl => hGd _ (by simpa using hl)) (fun l hl => hGb _ (by simpa using hl))
  simpa using this

/-- Cauchy's estimate for mixed derivatives, on a slice: if `F` is analytic on the polydisc
`P = ∏ᵢ {|zᵢ| < rᵢ}` and bounded by `K` on the points of `P` vanishing on `S`, then for distinct
directions `v l ∉ S`, `‖∂_{v 1} ⋯ ∂_{v n} F (0)‖ ≤ K / ∏ₗ r (v l)`. -/
theorem norm_iteratedFDeriv_apply_pi_single_le_of_slice [Fintype ι] [CompleteSpace E] {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {n : ℕ} :
    ∀ {F : (ι → ℂ) → E} (_ : AnalyticOnNhd ℂ F (univ.pi fun i => ball 0 (r i))) {K : ℝ}
      (S : Finset ι) (_ : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), (∀ j ∈ S, z j = 0) →
        ‖F z‖ ≤ K) {v : Fin n → ι} (_ : Injective v) (_ : ∀ l, v l ∉ S),
      ‖iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)‖ ≤ K / ∏ l, r (v l) := by
  have h0 : (0 : ι → ℂ) ∈ univ.pi fun i => ball (0 : ℂ) (r i) := fun i _ => mem_ball_self (hr i)
  induction n with
  | zero =>
    intro F _ K S hK v _ _
    simpa using hK 0 h0 fun _ _ => rfl
  | succ n ih =>
    intro F hF K S hK v hv hvS
    set w : ι → ℂ := Pi.single (v (Fin.last n)) 1 with hw
    set G : (ι → ℂ) → E := fun y => fderiv ℂ F y w with hG
    have hGa : AnalyticOnNhd ℂ G (univ.pi fun i => ball 0 (r i)) :=
      (ContinuousLinearMap.apply ℂ E w).comp_analyticOnNhd hF.fderiv
    -- the derivative in the last direction, on the slice where it vanishes
    have hGb : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)),
        (∀ j ∈ insert (v (Fin.last n)) S, z j = 0) → ‖G z‖ ≤ K / r (v (Fin.last n)) := by
      intro z hz hzS
      have hmem : ∀ l : ℂ, ‖l‖ < r (v (Fin.last n)) →
          z + l • w ∈ univ.pi fun i => ball (0 : ℂ) (r i) := by
        intro l hl j _
        rcases eq_or_ne j (v (Fin.last n)) with rfl | hj
        · simpa [hw, hzS _ (mem_insert_self _ _)] using hl
        · simpa [hw, hj] using hz j (mem_univ j)
      refine norm_fderiv_apply_le_of_line (hr _)
        (fun l hl => (hF _ (hmem l hl)).differentiableAt) fun l hl => hK _ (hmem l hl) ?_
      intro j hj
      have hjv : j ≠ v (Fin.last n) := fun h => hvS _ (h ▸ hj)
      simp [hw, hjv, hzS j (mem_insert_of_mem hj)]
    have hstep : iteratedFDeriv ℂ (n + 1) F 0 (fun l => Pi.single (v l) 1) =
        iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v (Fin.castSucc l)) 1) := by
      rw [iteratedFDeriv_succ_apply_right]
      have hc := (ContinuousLinearMap.apply ℂ E w).iteratedFDeriv_comp_left
        ((hF.fderiv 0 h0).contDiffAt (n := n)) (i := n) le_rfl
      have := congrArg (fun T => T (fun l => Pi.single (v (Fin.castSucc l)) (1 : ℂ))) hc
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply] at this
      rw [hG]
      exact this.symm
    rw [hstep, Fin.prod_univ_castSucc, mul_comm, ← div_div]
    refine ih hGa (insert (v (Fin.last n)) S) hGb (hv.comp (Fin.castSucc_injective n)) ?_
    intro l hl
    rcases mem_insert.1 hl with h | h
    · exact Fin.castSucc_lt_last l |>.ne (hv h)
    · exact hvS _ h

/-- **Cauchy's estimate for mixed derivatives on a polydisc**: if `F` is analytic on
`∏ᵢ {|zᵢ| < rᵢ}` and bounded by `K` there, then for distinct directions `v 1, …, v n`,
`‖∂_{v 1} ⋯ ∂_{v n} F (0)‖ ≤ K / ∏ₗ r (v l)`, the derivative being
`iteratedFDeriv ℂ n F 0` applied to the unit vectors `e_{v l}`. -/
theorem norm_iteratedFDeriv_apply_pi_single_le [Fintype ι] [CompleteSpace E] {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {F : (ι → ℂ) → E}
    (hF : AnalyticOnNhd ℂ F (univ.pi fun i => ball 0 (r i))) {K : ℝ}
    (hK : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖F z‖ ≤ K) {n : ℕ} {v : Fin n → ι}
    (hv : Injective v) :
    ‖iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)‖ ≤ K / ∏ l, r (v l) :=
  norm_iteratedFDeriv_apply_pi_single_le_of_slice hr hF ∅ (fun z hz _ => hK z hz) hv
    fun _ h => notMem_empty _ h

/-! ### The Schwarz–Pick inequality on a polydisc, in `ℓ¹` -/

namespace Complex

open scoped ComplexConjugate

/-- `|1 + ā z|² - |z + a|² = (1 - |a|²) (1 - |z|²)`: the identity behind the disc
automorphisms. -/
theorem normSq_one_add_conj_mul_sub_normSq_add (a z : ℂ) :
    normSq (1 + conj a * z) - normSq (z + a) = (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  ring

/-- `1 + w ≠ 0` for `‖w‖ < 1`. -/
theorem one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := fun h => by
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_one] at h1
  linarith

/-- For `‖a‖ < 1`, the disc automorphism `z ↦ (z + a) / (1 + ā z)` maps the unit disc into
itself. -/
theorem norm_add_div_one_add_conj_mul_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(z + a) / (1 + conj a * z)‖ < 1 := by
  have hpos : 0 < ‖1 + conj a * z‖ := by
    refine norm_pos_iff.2 (one_add_ne_zero_of_norm_lt_one ?_)
    rw [norm_mul, norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  rw [norm_div, div_lt_one hpos]
  refine lt_of_pow_lt_pow_left₀ 2 hpos.le ?_
  have hsq := normSq_one_add_conj_mul_sub_normSq_add a z
  rw [Complex.sq_norm, Complex.sq_norm]
  have ha' : normSq a < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg a]
  have hz' : normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  nlinarith

/-- The derivative at `0` of `λ ↦ (u λ + a) / (1 + ā u λ)` is `u (1 - |a|²)`. -/
theorem hasDerivAt_mul_add_div_one_add_conj_mul (a u : ℂ) :
    HasDerivAt (fun l : ℂ => (u * l + a) / (1 + conj a * (u * l))) (u * (1 - normSq a)) 0 := by
  have hN : HasDerivAt (fun l : ℂ => u * l + a) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul u).add_const a
  have hD : HasDerivAt (fun l : ℂ => 1 + conj a * (u * l)) (conj a * u) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul u).const_mul (conj a)).const_add 1
  have h := hN.div hD (by simp)
  convert h using 1
  have : (normSq a : ℂ) = a * conj a := (mul_conj a).symm
  simp only [mul_zero, zero_add, add_zero, one_pow, div_one, this]
  ring

end Complex

open scoped ComplexConjugate in
/-- **The Schwarz–Pick inequality on a polydisc, in `ℓ¹`.** If `f` is holomorphic on the polydisc
`P = ∏ⱼ {|zⱼ| < dⱼ}` and bounded by `ω` there, then at every `ξ ∈ P`,
`∑ⱼ (dⱼ² - |ξⱼ|²) / dⱼ · |∂ⱼ f (ξ)| ≤ ω`. The proof composes `f` with the holomorphic disc
`λ ↦ (dⱼ (uⱼ λ + aⱼ) / (1 + āⱼ uⱼ λ))ⱼ`, `aⱼ = ξⱼ / dⱼ`, through `ξ`, the unimodular `uⱼ`
aligning the phases of the partial derivatives, and applies Cauchy's estimate at `0`. -/
theorem sum_sq_sub_sq_div_mul_norm_fderiv_apply_pi_single_le [Fintype ι] {f : (ι → ℂ) → ℂ}
    {d : ι → ℝ} {ω : ℝ} (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (d j)))
    (hω : ∀ z ∈ univ.pi (fun j => ball (0 : ℂ) (d j)), ‖f z‖ ≤ ω) {ξ : ι → ℂ}
    (hξ : ξ ∈ univ.pi fun j => ball (0 : ℂ) (d j)) :
    ∑ j, (d j ^ 2 - ‖ξ j‖ ^ 2) / d j * ‖fderiv ℂ f ξ (Pi.single j 1)‖ ≤ ω := by
  have hd : ∀ j, 0 < d j := fun j => (norm_nonneg _).trans_lt (by simpa using hξ j (mem_univ j))
  have hξd : ∀ j, ‖ξ j‖ < d j := fun j => by simpa using hξ j (mem_univ j)
  set c : ι → ℂ := fun j => fderiv ℂ f ξ (Pi.single j 1) with hc
  set a : ι → ℂ := fun j => ξ j / d j with ha
  -- the phases
  set u : ι → ℂ := fun j => if c j = 0 then 1 else conj (c j) / ‖c j‖ with hu
  have hu1 : ∀ j, ‖u j‖ = 1 := fun j => by
    by_cases h : c j = 0
    · simp [hu, h]
    · simp [hu, h, norm_ne_zero_iff.2 h]
  have huc : ∀ j, u j * c j = ‖c j‖ := fun j => by
    by_cases h : c j = 0
    · simp [hu, h]
    · have hn : (‖c j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      simp only [hu, h, ite_false]
      rw [div_mul_eq_mul_div, mul_comm (conj (c j)), Complex.mul_conj, ← Complex.sq_norm,
        div_eq_iff hn]
      push_cast
      ring
  have ha1 : ∀ j, ‖a j‖ < 1 := fun j => by
    rw [ha, norm_div, Complex.norm_real, Real.norm_of_nonneg (hd j).le, div_lt_one (hd j)]
    exact hξd j
  -- the holomorphic disc through `ξ`
  set φ : ℂ → ι → ℂ := fun l j => d j * ((u j * l + a j) / (1 + conj (a j) * (u j * l)))
    with hφ
  have hφ0 : φ 0 = ξ := by
    ext j
    simp only [hφ, mul_zero, zero_add, add_zero, div_one, ha]
    rw [mul_div_cancel₀ _ (by exact_mod_cast (hd j).ne')]
  have hφP : ∀ l : ℂ, ‖l‖ < 1 → φ l ∈ univ.pi fun j => ball (0 : ℂ) (d j) := by
    intro l hl j _
    rw [mem_ball_zero_iff, hφ]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd j).le]
    have h := Complex.norm_add_div_one_add_conj_mul_lt_one (ha1 j)
      (z := u j * l) (by rw [norm_mul, hu1, one_mul]; exact hl)
    nlinarith [hd j]
  have hφd : HasDerivAt φ (fun j => d j * (u j * (1 - Complex.normSq (a j)))) 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    exact (Complex.hasDerivAt_mul_add_div_one_add_conj_mul (a j) (u j)).const_mul _
  have hopen : IsOpen (univ.pi fun j => ball (0 : ℂ) (d j)) :=
    isOpen_set_pi finite_univ fun j _ => isOpen_ball
  -- Cauchy's estimate for `f ∘ φ` at `0`
  have hgd : ∀ l : ℂ, ‖l‖ < 1 → DifferentiableAt ℂ (f ∘ φ) (0 + l • 1) := by
    intro l hl
    simp only [zero_add, smul_eq_mul, mul_one]
    refine ((hf _ (hφP l hl)).differentiableAt (hopen.mem_nhds (hφP l hl))).comp l ?_
    refine differentiableAt_pi.2 fun j => ?_
    have hden : 1 + conj (a j) * (u j * l) ≠ 0 := by
      refine Complex.one_add_ne_zero_of_norm_lt_one ?_
      rw [norm_mul, Complex.norm_conj, norm_mul, hu1 j, one_mul]
      nlinarith [norm_nonneg (a j), norm_nonneg l, ha1 j]
    fun_prop (disch := exact hden)
  have hgb : ∀ l : ℂ, ‖l‖ < 1 → ‖(f ∘ φ) (0 + l • 1)‖ ≤ ω := by
    intro l hl
    simpa using hω _ (hφP l hl)
  have hC := norm_fderiv_apply_le_of_line (f := f ∘ φ) (w := 0) (v := 1) one_pos hgd hgb
  have hfd : HasFDerivAt f (fderiv ℂ f ξ) (φ 0) := by
    rw [hφ0]
    exact (hf ξ hξ).differentiableAt (hopen.mem_nhds hξ) |>.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (0 : ℂ) hφd
  rw [hcomp.hasFDerivAt.fderiv] at hC
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, div_one] at hC
  -- the derivative of `f ∘ φ` at `0` is the weighted sum of the moduli
  have hsum : fderiv ℂ f ξ (fun j => d j * (u j * (1 - Complex.normSq (a j)))) =
      ((∑ j, (d j ^ 2 - ‖ξ j‖ ^ 2) / d j * ‖c j‖ : ℝ) : ℂ) := by
    conv_lhs => rw [pi_eq_sum_univ' (fun j => d j * (u j * (1 - Complex.normSq (a j))))]
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    change (d j : ℂ) * (u j * (1 - (Complex.normSq (a j) : ℂ))) * c j = _
    have hnorm : (Complex.normSq (a j) : ℂ) = ((‖ξ j‖ / d j) ^ 2 : ℝ) := by
      rw [← Complex.sq_norm, ha, norm_div, Complex.norm_real, Real.norm_of_nonneg (hd j).le]
    have hdj : (d j : ℂ) ≠ 0 := by exact_mod_cast (hd j).ne'
    calc (d j : ℂ) * (u j * (1 - Complex.normSq (a j))) * c j
        = d j * (1 - Complex.normSq (a j)) * (u j * c j) := by ring
      _ = _ := by
        rw [huc j, hnorm]
        push_cast
        field_simp
  rw [hsum, Complex.norm_real, Real.norm_eq_abs] at hC
  exact (le_abs_self _).trans hC

/-- **Schwarz–Pick in `ℓ¹` on the half polydisc**: if `f` is holomorphic on `∏ⱼ {|zⱼ| < dⱼ}` and
bounded by `ω` there, then `∑ⱼ dⱼ |∂ⱼ f (ξ)| ≤ (4/3) ω` whenever `|ξⱼ| ≤ dⱼ / 2` for all `j`. -/
theorem sum_mul_norm_fderiv_apply_pi_single_le_of_halfPolydisc [Fintype ι] {f : (ι → ℂ) → ℂ}
    {d : ι → ℝ} {ω : ℝ} (hd : ∀ j, 0 < d j)
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (d j)))
    (hω : ∀ z ∈ univ.pi (fun j => ball (0 : ℂ) (d j)), ‖f z‖ ≤ ω) {ξ : ι → ℂ}
    (hξ : ∀ j, ‖ξ j‖ ≤ d j / 2) :
    ∑ j, d j * ‖fderiv ℂ f ξ (Pi.single j 1)‖ ≤ 4 / 3 * ω := by
  have hmem : ξ ∈ univ.pi fun j => ball (0 : ℂ) (d j) := fun j _ => by
    rw [mem_ball_zero_iff]
    linarith [hξ j, hd j]
  have h := sum_sq_sub_sq_div_mul_norm_fderiv_apply_pi_single_le hf hω hmem
  have hle : ∀ j, 3 / 4 * (d j * ‖fderiv ℂ f ξ (Pi.single j 1)‖) ≤
      (d j ^ 2 - ‖ξ j‖ ^ 2) / d j * ‖fderiv ℂ f ξ (Pi.single j 1)‖ := fun j => by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [le_div_iff₀ (hd j)]
    nlinarith [hξ j, norm_nonneg (ξ j), hd j]
  have h34 := (Finset.sum_le_sum fun j _ => hle j).trans h
  rw [← Finset.mul_sum] at h34
  linarith

omit [DecidableEq ι] in
/-- **Directional derivatives on the half polydisc**: under the hypotheses of
`sum_mul_norm_fderiv_apply_pi_single_le_of_halfPolydisc`, `|Df (ξ) v| ≤ (4/3) ω δ` for every
direction `v` with `|vⱼ| ≤ δ dⱼ` for all `j`. -/
theorem norm_fderiv_apply_le_of_halfPolydisc {f : (ι → ℂ) → ℂ}
    {d : ι → ℝ} {ω : ℝ} (hd : ∀ j, 0 < d j)
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (d j)))
    (hω : ∀ z ∈ univ.pi (fun j => ball (0 : ℂ) (d j)), ‖f z‖ ≤ ω) {ξ : ι → ℂ}
    (hξ : ∀ j, ‖ξ j‖ ≤ d j / 2) {v : ι → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ j, ‖v j‖ ≤ δ * d j) :
    ‖fderiv ℂ f ξ v‖ ≤ 4 / 3 * ω * δ := by
  classical
  have := Fintype.ofFinite ι
  have h := sum_mul_norm_fderiv_apply_pi_single_le_of_halfPolydisc hd hf hω hξ
  rw [pi_eq_sum_univ' v, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖fderiv ℂ f ξ (v j • Pi.single j 1)‖
      ≤ ∑ j, δ * (d j * ‖fderiv ℂ f ξ (Pi.single j 1)‖) := Finset.sum_le_sum fun j _ => by
        rw [map_smul, norm_smul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)
    _ = δ * ∑ j, d j * ‖fderiv ℂ f ξ (Pi.single j 1)‖ := by rw [Finset.mul_sum]
    _ ≤ δ * (4 / 3 * ω) := mul_le_mul_of_nonneg_left h hδ
    _ = 4 / 3 * ω * δ := by ring

omit [DecidableEq ι] in
/-- **Lipschitz bound on the half polydisc**: under the hypotheses of
`sum_mul_norm_fderiv_apply_pi_single_le_of_halfPolydisc`, `|f ξ - f ξ'| ≤ (4/3) ω δ` for points
`ξ, ξ'` of the half polydisc with `|ξⱼ - ξ'ⱼ| ≤ δ dⱼ` for all `j`. -/
theorem norm_sub_le_of_halfPolydisc {f : (ι → ℂ) → ℂ}
    {d : ι → ℝ} {ω : ℝ} (hd : ∀ j, 0 < d j)
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (d j)))
    (hω : ∀ z ∈ univ.pi (fun j => ball (0 : ℂ) (d j)), ‖f z‖ ≤ ω) {ξ ξ' : ι → ℂ}
    (hξ : ∀ j, ‖ξ j‖ ≤ d j / 2) (hξ' : ∀ j, ‖ξ' j‖ ≤ d j / 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ j, ‖ξ j - ξ' j‖ ≤ δ * d j) :
    ‖f ξ - f ξ'‖ ≤ 4 / 3 * ω * δ := by
  have := Fintype.ofFinite ι
  set p : ℝ → ι → ℂ := fun t => ξ' + (t : ℂ) • (ξ - ξ') with hp
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ‖p t j‖ ≤ d j / 2 := by
    intro t ht j
    have : p t j = (1 - t : ℝ) • ξ' j + t • ξ j := by
      simp only [hp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
      Real.norm_of_nonneg ht.1]
    nlinarith [hξ j, hξ' j, ht.1, ht.2]
  have hopen : IsOpen (univ.pi fun j => ball (0 : ℂ) (d j)) :=
    isOpen_set_pi finite_univ fun j _ => isOpen_ball
  have hpP : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ univ.pi fun j => ball (0 : ℂ) (d j) :=
    fun t ht j _ => by
      rw [mem_ball_zero_iff]
      linarith [hpt t ht j, hd j]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ p) (fderiv ℂ f (p t) (ξ - ξ')) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hpd : HasDerivAt p (ξ - ξ') t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      simpa [hp] using (h1.smul_const (ξ - ξ')).const_add ξ'
    have hfd : HasFDerivAt f (fderiv ℂ f (p t)) (p t) :=
      ((hf _ (hpP t ht)).differentiableAt (hopen.mem_nhds (hpP t ht))).hasFDerivAt
    exact ((hfd.restrictScalars ℝ).comp_hasDerivAt t hpd).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℂ f (p t) (ξ - ξ')‖ ≤ 4 / 3 * ω * δ :=
    fun t ht => norm_fderiv_apply_le_of_halfPolydisc hd hf hω (hpt t (Ico_subset_Icc_self ht))
      hδ fun j => hv j
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  simpa [hp] using h
