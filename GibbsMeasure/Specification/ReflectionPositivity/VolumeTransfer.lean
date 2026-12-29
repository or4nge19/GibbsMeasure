/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Convex.SeparatelyConvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transfer of folded cell bounds from a reference torus to a large torus

Let `Z(r)` be the partition functions of the tori with `r` times the sides of a reference torus
of `N` cells, with `u = log Z` separately convex and with non-increasing side ratios
(`IsSeparatelyConvexOn`, `HasAntitoneRatioOn`; the pressure trace of a reflection-positive
model, [LP] Proposition 4.4). For cell observables `O_c`, let `Zf_c(r) ≥ 0` be the partition
function of the fold of `O_c` (copies in all `r³N` cells) on the `r`-fold torus. Then:

* the **fold bound** `Zf_c(r) ≤ Zf_c(1)^{r³}` (Schatten monotonicity of the fold trace) and the
  **normalized chessboard estimate** `|E| ≤ ∏_c (Zf_c(r)/Z(r))^{1/(r³N)}` for
  `E = Z(r)[∏_c O_c]/Z(r)`, together with
* the **partition lower bound** `log Z(r) ≥ r³(log Z(1) - D_j/(j-1)³)`, `D_j = j³ u(1) - u(j)`
  (`cubic_log_lower_of_isSeparatelyConvexOn`),

give **the general transfer** `|E| ≤ ∏_c e^{δ_j} ‖O_c‖_*`, `δ_j = D_j/((j-1)³N)`,
`‖O_c‖_* = (Zf_c(1)/Z(1))^{1/N}` (`abs_le_prod_exp_mul_rpow_of_fold`). The right side uses only
the two reference partition functions and the folds on the reference torus. The normalized
chessboard estimate follows from the unnormalized one with the folds of `1` off the observed
cells (`abs_div_le_prod_rpow_of_pow_le_prod`).

The partition hypotheses transport from the tori of every side `≥ a` to the tori of sides
`s · n`: `IsSeparatelyConvexOn.comp_mul`, `HasAntitoneRatioOn.comp_mul`.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §3.1, Proposition 3.1
  `prop:transfer-general`, `eq:transfer-general`, `eq:transfer-fold-upper`,
  `eq:transfer-partition-lower`, L586–719.
* [LP] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.
-/

@[expose] public section

open Finset

namespace MeasureTheory.GibbsMeasure

/-- **The general transfer from the reference torus** ([VT] Proposition 3.1,
`eq:transfer-general`): with `u = log Z` separately convex with non-increasing side ratios on the
sides `≥ 1`, `2 ≤ j ≤ r`, the folds `Zf_c(1), Zf_c(r) ≥ 0` (fold traces) with
`Zf_c(r) ≤ Zf_c(1)^{r³}` and the normalized chessboard estimate
`|E| ≤ ∏_c (Zf_c(r) / e^{u(r,r,r)})^{1/(r³N)}`,
`|E| ≤ ∏_c e^{δ_j} (Zf_c(1) / e^{u(1,1,1)})^{1/N}`, `δ_j = (j³u(1) - u(j))/((j - 1)³N)`. -/
theorem abs_le_prod_exp_mul_rpow_of_fold {u : (Fin 3 → ℕ) → ℝ}
    (hc : IsSeparatelyConvexOn u 1) (hr : HasAntitoneRatioOn u 1) {j r N : ℕ} (hj : 2 ≤ j)
    (hjr : j ≤ r) (hN : 0 < N) {ι : Type*} (s : Finset ι) {Zf₁ Zfᵣ : ι → ℝ}
    (hZf₁ : ∀ c ∈ s, 0 ≤ Zf₁ c) (hZf : ∀ c ∈ s, 0 ≤ Zfᵣ c)
    (hfold : ∀ c ∈ s, Zfᵣ c ≤ Zf₁ c ^ (r ^ 3)) {E : ℝ}
    (hchess : |E| ≤ ∏ c ∈ s,
      (Zfᵣ c / Real.exp (u ![r, r, r])) ^ (1 / ((r : ℝ) ^ 3 * N))) :
    |E| ≤ ∏ c ∈ s, Real.exp (cubicDefect u j / (((j : ℝ) - 1) ^ 3 * N)) *
      (Zf₁ c / Real.exp (u ![1, 1, 1])) ^ (1 / (N : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : (0 : ℝ) < r := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hlow := cubic_log_lower_of_isSeparatelyConvexOn hc hr hj hjr
  set D := cubicDefect u j
  set a : ℝ := 1 / ((r : ℝ) ^ 3 * N)
  have ha : 0 < a := by positivity
  refine hchess.trans (Finset.prod_le_prod₀ (fun c hc' ↦ Real.rpow_nonneg (div_nonneg (hZf c hc')
    (Real.exp_pos _).le) _) fun c hc' ↦ ?_)
  have hZf0 := hZf c hc'
  have hZ1 := hZf₁ c hc'
  -- `(Zfᵣ / e^{u(r)})^a ≤ (Zf₁^{r³} / e^{r³(u(1) - D/(j-1)³)})^a`
  have hden : Real.exp ((r : ℝ) ^ 3 * (u ![1, 1, 1] - D / ((j : ℝ) - 1) ^ 3)) ≤
      Real.exp (u ![r, r, r]) := Real.exp_le_exp.2 hlow
  have hstep1 : Zfᵣ c / Real.exp (u ![r, r, r]) ≤
      Zf₁ c ^ (r ^ 3) / Real.exp ((r : ℝ) ^ 3 * (u ![1, 1, 1] - D / ((j : ℝ) - 1) ^ 3)) :=
    div_le_div₀ (pow_nonneg hZ1 _) (hfold c hc') (Real.exp_pos _) hden
  refine (Real.rpow_le_rpow (div_nonneg hZf0 (Real.exp_pos _).le) hstep1 ha.le).trans
    (le_of_eq ?_)
  -- evaluate the power `a = 1/(r³N)`
  have hpow : (Zf₁ c ^ (r ^ 3) /
      Real.exp ((r : ℝ) ^ 3 * (u ![1, 1, 1] - D / ((j : ℝ) - 1) ^ 3))) =
        (Real.exp (D / ((j : ℝ) - 1) ^ 3) * (Zf₁ c / Real.exp (u ![1, 1, 1]))) ^ (r ^ 3) := by
    rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_pow, mul_sub,
      Real.exp_sub, div_div_eq_mul_div]
    ring
  have hb : 0 ≤ Real.exp (D / ((j : ℝ) - 1) ^ 3) * (Zf₁ c / Real.exp (u ![1, 1, 1])) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hZ1 (Real.exp_pos _).le)
  have hexp : (((r ^ 3 : ℕ) : ℝ) * a) = 1 / (N : ℝ) := by
    simp only [a]
    push_cast
    field_simp
  rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul hb, hexp,
    Real.mul_rpow (Real.exp_pos _).le (div_nonneg hZ1 (Real.exp_pos _).le), ← Real.exp_mul]
  congr 2
  rw [div_mul_div_comm, mul_one]

/-- **The normalized chessboard estimate from the unnormalized one** ([VT] L609–621): if
`|G|^{|ι|} ≤ ∏_κ F_κ` with `F_κ = Zf` on the cells `κ ∈ C` and `F_κ = Z > 0` off them (the fold of
the constant `1`), then `|G/Z| ≤ ∏_{κ ∈ C} (Zf/Z)^{1/|ι|}`. -/
theorem abs_div_le_prod_rpow_of_pow_le_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (C : Finset ι) {G Z Zf : ℝ} (hZ : 0 < Z) (hZf : 0 ≤ Zf) {F : ι → ℝ}
    (hF : ∀ κ, F κ = if κ ∈ C then Zf else Z) (hchess : |G| ^ Fintype.card ι ≤ ∏ κ, F κ) :
    |G / Z| ≤ ∏ _ ∈ C, (Zf / Z) ^ (1 / (Fintype.card ι : ℝ)) := by
  have hn : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have ha : 0 ≤ Zf / Z := div_nonneg hZf hZ.le
  have hpow : |G / Z| ^ Fintype.card ι ≤ (Zf / Z) ^ C.card := by
    rw [abs_div, abs_of_pos hZ, div_pow]
    calc |G| ^ Fintype.card ι / Z ^ Fintype.card ι ≤ (∏ κ, F κ) / Z ^ Fintype.card ι :=
          div_le_div_of_nonneg_right hchess (by positivity)
      _ = ∏ κ, (F κ / Z) := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
      _ = ∏ κ, (if κ ∈ C then Zf / Z else 1) := Finset.prod_congr rfl fun κ _ ↦ by
          rw [hF κ]
          split_ifs
          · rfl
          · exact div_self hZ.ne'
      _ = (Zf / Z) ^ C.card := by rw [Fintype.prod_ite_mem, Finset.prod_const]
  calc |G / Z| = (|G / Z| ^ Fintype.card ι) ^ (1 / (Fintype.card ι : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (abs_nonneg _) hn]
    _ ≤ ((Zf / Z) ^ C.card) ^ (1 / (Fintype.card ι : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = ∏ _ ∈ C, (Zf / Z) ^ (1 / (Fintype.card ι : ℝ)) := by
        rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha,
          ← Real.rpow_mul ha, mul_comm]

end MeasureTheory.GibbsMeasure

/-! ### Rescaling the sides -/

variable {d : ℕ}

theorem update_mul_eq (s : Fin d → ℕ) (i : Fin d) (m n : ℕ) :
    Function.update (fun j ↦ s j * n) i (m * n) = fun j ↦ Function.update s i m j * n := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- **Separate convexity on the multiples of `n`**: if `u` is separately convex on the sides
`≥ a`, so is `s ↦ u(s n)` on the sides `≥ b` whenever `a ≤ b n`. -/
theorem IsSeparatelyConvexOn.comp_mul {u : (Fin d → ℕ) → ℝ} {a : Fin d → ℕ}
    (hc : IsSeparatelyConvexOn u a) {n : ℕ} (hn : 0 < n) {b : Fin d → ℕ}
    (hab : ∀ i, a i ≤ b i * n) : IsSeparatelyConvexOn (fun s ↦ u fun i ↦ s i * n) b := by
  intro s hs i p m q hp hpm hmq
  have h := hc (fun j ↦ s j * n) (fun j ↦ (hab j).trans (Nat.mul_le_mul_right n (hs j))) i
    (p * n) (m * n) (q * n) ((hab i).trans (Nat.mul_le_mul_right n hp))
    (Nat.mul_le_mul_right n hpm) (Nat.mul_le_mul_right n hmq)
  simp only [update_mul_eq] at h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast at h
  have e1 : ((q : ℝ) * n - p * n) = n * ((q : ℝ) - p) := by ring
  have e2 : ((q : ℝ) * n - m * n) = n * ((q : ℝ) - m) := by ring
  have e3 : ((m : ℝ) * n - p * n) = n * ((m : ℝ) - p) := by ring
  rw [e1, e2, e3, mul_assoc, mul_assoc, mul_assoc, ← mul_add] at h
  exact le_of_mul_le_mul_left h hnR

/-- **Antitone ratios on the multiples of `n`**. -/
theorem HasAntitoneRatioOn.comp_mul {u : (Fin d → ℕ) → ℝ} {a : Fin d → ℕ}
    (hr : HasAntitoneRatioOn u a) {n : ℕ} (hn : 0 < n) {b : Fin d → ℕ}
    (hab : ∀ i, a i ≤ b i * n) : HasAntitoneRatioOn (fun s ↦ u fun i ↦ s i * n) b := by
  intro s hs i p q hp hpq
  have h := hr (fun j ↦ s j * n) (fun j ↦ (hab j).trans (Nat.mul_le_mul_right n (hs j))) i
    (p * n) (q * n) ((hab i).trans (Nat.mul_le_mul_right n hp)) (Nat.mul_le_mul_right n hpq)
  simp only [update_mul_eq] at h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast at h
  rw [mul_comm (p : ℝ) n, mul_comm (q : ℝ) n, mul_assoc, mul_assoc] at h
  exact le_of_mul_le_mul_left h hnR
