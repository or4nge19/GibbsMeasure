/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Group.MixedFwdDiff
public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Cauchy estimates on polydiscs: mixed differences and mixed derivatives

Let `F` be holomorphic on the polydisc `P = ∏ᵢ {|zᵢ| < rᵢ}` of `ι → ℂ` and bounded by `K` there.

* `norm_mixedFwdDiff_le`: if `rᵢ > 1` for `i ∈ s`, the mixed difference of `F` over `s` with unit
  steps, at a point of `P` vanishing on `s`, is at most `K ∏_{i ∈ s} 2 / rᵢ`. Each step is the
  Schwarz lemma for the one-variable function `t ↦ Δ_{s'} F (z + t eᵢ)`, holomorphic on
  `|t| < rᵢ` with values within `2 K ∏_{s'} 2 / r` of its value at `0`.
* `norm_mixedFwdDiff_le_exp`: on the polydisc of radius `e^{κ₁}`, the bound
  `K e^{-(κ₁ - 1) #s}`, Bałaban's factor `e^{-(κ₁-1)}` per cube (CMP 116 (1.23)–(1.24)).
* `norm_deriv_mixedFwdDiff_le`: if `F` also depends holomorphically on `t ∈ {|t| < ρ}`, the
  derivative in `t` at `0` of the mixed difference is at most `K ∏_{i ∈ s} (2 / rᵢ) / ρ`: the
  Cauchy integral over `|t_□| = ρ` of CMP 116 (1.22)–(1.23).
* `norm_iteratedFDeriv_apply_pi_single_le`: **Cauchy's estimate for mixed derivatives** in
  distinct coordinate directions `v l`, `‖∂_{v 1} ⋯ ∂_{v n} F (0)‖ ≤ K / ∏ₗ r (v l)`, by iterating
  the one-variable estimate along coordinate lines (each derivative is taken last, and the next
  one is estimated on the slice where the coordinates already differentiated vanish).

The mixed differences are those of Bałaban's decoupling expansion
(`sum_powerset_filter_mixedFwdDiff`): CMP 116 (1.23) writes `∏_{Δ ∈ σ} ∫₀¹ ds(Δ) ∂_{s(Δ)}` of the
interpolated function through Cauchy integrals over `|σ(Δ)| = e^{κ₁}`; that iterated integral is
the mixed difference, and its bound `K e^{-(κ₁ - 1) #σ}` is (1.24) with
`#σ = M⁻⁴ |Y₀ \ □̃⁴|` cubes.
-/

@[expose] public section

open Metric Set Finset Function

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A unit step `t eᵢ` at a point vanishing in the coordinate `i` is an update. -/
theorem update_eq_add_pi_single {y : ι → ℂ} {i : ι} (hy : y i = 0) (t : ℂ) :
    update y i t = y + Pi.single i t := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [hy]
  · simp [hj]

/-- Steps in coordinates other than `i` commute with updating the coordinate `i`. -/
theorem update_add_sum_pi_single {y : ι → ℂ} {i : ι} {u : Finset ι} (hi : i ∉ u) (t : ℂ) :
    update y i t + ∑ j ∈ u, Pi.single j (1 : ℂ) = update (y + ∑ j ∈ u, Pi.single j 1) i t := by
  ext k
  rcases eq_or_ne k i with rfl | hk
  · simp [Finset.sum_apply, Pi.single_apply, hi]
  · simp [hk]

/-- An update of a point of a polydisc by a value in the disc of that coordinate stays in it. -/
theorem update_mem_univ_pi_ball {r : ι → ℝ} {z : ι → ℂ} (hz : z ∈ univ.pi fun i => ball 0 (r i))
    {i : ι} {t : ℂ} (ht : t ∈ ball (0 : ℂ) (r i)) :
    update z i t ∈ univ.pi fun i => ball 0 (r i) := by
  intro j _
  rcases eq_or_ne j i with rfl | hj
  · simpa using ht
  · simpa [hj] using hz j (mem_univ j)

variable [Finite ι]

theorem differentiableOn_comp_update {F : (ι → ℂ) → E} {r : ι → ℝ}
    (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i))) {z : ι → ℂ}
    (hz : z ∈ univ.pi fun i => ball 0 (r i)) (i : ι) :
    DifferentiableOn ℂ (fun t => F (update z i t)) (ball 0 (r i)) :=
  have := Fintype.ofFinite ι
  hF.comp (fun t _ => (hasFDerivAt_update (𝕜 := ℂ) z t).differentiableAt.differentiableWithinAt)
    fun _ ht => update_mem_univ_pi_ball hz ht

/-- **Cauchy bound for mixed differences** on a polydisc: if `F` is holomorphic on
`P = ∏ᵢ {|zᵢ| < rᵢ}` and bounded by `K` there, and `rᵢ > 1` for `i ∈ s`, then at every point `y`
of `P` vanishing on `s`, `‖Δ_s F (y)‖ ≤ K ∏_{i ∈ s} 2 / rᵢ` (unit steps). -/
theorem norm_mixedFwdDiff_le {F : (ι → ℂ) → E} {r : ι → ℝ}
    (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i))) {K : ℝ}
    (hK : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ‖F z‖ ≤ K) (s : Finset ι)
    (hs : ∀ i ∈ s, 1 < r i) {y : ι → ℂ} (hy : y ∈ univ.pi fun i => ball 0 (r i))
    (hys : ∀ i ∈ s, y i = 0) :
    ‖mixedFwdDiff (fun i => Pi.single i 1) s F y‖ ≤ K * ∏ i ∈ s, (2 / r i) := by
  induction s using Finset.induction_on generalizing y with
  | empty => simpa using hK y hy
  | insert i s hi ih =>
    have hri : 1 < r i := hs i (mem_insert_self i s)
    have hyi : y i = 0 := hys i (mem_insert_self i s)
    set C := K * ∏ j ∈ s, (2 / r j) with hC
    set g : ℂ → E := fun t => mixedFwdDiff (fun i => Pi.single i 1) s F (update y i t) with hg
    -- the slices of `g` are slices of `F`
    have hgd : DifferentiableOn ℂ g (ball 0 (r i)) := by
      have : g = fun t => ∑ u ∈ s.powerset, (-1 : ℤ) ^ #(s \ u) •
          F (update (y + ∑ j ∈ u, Pi.single j (1 : ℂ)) i t) := by
        ext t
        simp only [hg, mixedFwdDiff]
        refine sum_congr rfl fun u hu => ?_
        rw [update_add_sum_pi_single fun h => hi (mem_powerset.1 hu h)]
      rw [this]
      refine DifferentiableOn.fun_sum fun u hu => DifferentiableOn.fun_const_smul ?_ _
      refine differentiableOn_comp_update hF (fun j _ => ?_) i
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
      ih (fun j hj => hs j (mem_insert_of_mem hj)) (update_mem_univ_pi_ball hy ht)
        fun j hj => by
          rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
          exact hys j (mem_insert_of_mem hj)
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (r i) := mem_ball_self (by linarith)
    have hmaps : MapsTo g (ball 0 (r i)) (closedBall (g 0) (2 * C)) := fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖g t - g 0‖ ≤ ‖g t‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hgb t ht) (hgb 0 h0)
        _ = 2 * C := by ring
    have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hmaps
      (show (1 : ℂ) ∈ ball 0 (r i) by simpa using hri)
    have e1 : g 1 = mixedFwdDiff (fun i => Pi.single i 1) s F (y + Pi.single i 1) := by
      change mixedFwdDiff _ s F (update y i 1) = _
      rw [update_eq_add_pi_single hyi]
    have e0 : g 0 = mixedFwdDiff (fun i => Pi.single i 1) s F y := by
      change mixedFwdDiff _ s F (update y i 0) = _
      rw [update_eq_self_iff.2 hyi.symm]
    rw [mixedFwdDiff_insert _ _ hi, fwdDiff, ← e1, ← e0, ← dist_eq_norm, prod_insert hi]
    calc dist (g 1) (g 0) ≤ 2 * C / r i * dist (1 : ℂ) 0 := hS
      _ = K * (2 / r i * ∏ j ∈ s, (2 / r j)) := by rw [hC, dist_zero_right, norm_one]; ring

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
