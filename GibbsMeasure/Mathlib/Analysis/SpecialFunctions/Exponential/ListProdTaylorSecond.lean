/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylor

/-!
# The second derivative of the Taylor remainder of a product of exponentials

The second-order sibling of `ListProdTaylor`. For `x₁, …, x_m` in a complete normed `ℝ`-algebra
`𝔸` with `‖1‖ = 1`, `R_n = ∏ exp - T_n` (`List.expProdTaylor`) and `ρ_n(t) = e^t - ∑_{k<n} t^k/k!`.

## Main statements

* `List.seminorm_prod_exp_sub_expProdTaylor_sub_sub_le`: the second difference of `R_{n+2}` along
  increments `hᵢ`, `kᵢ`, `R(x + h + k) - R(x + h) - R(x + k) + R(x)`, has seminorm
  `≤ (∑ ν hᵢ) (∑ ‖kᵢ‖) ρ_n(∑ (‖xᵢ‖ + ‖hᵢ‖ + ‖kᵢ‖))`.
* `List.seminorm_fderiv_fderiv_prod_exp_sub_expProdTaylor_clm_le`: for continuous linear maps
  `ℓᵢ : E →L[ℝ] 𝔸`, `F(w) = R_{n+2}(ℓ₁ w, …, ℓ_m w)` (`C^k`, over `ℝ` or `ℂ`:
  `List.contDiff_prod_exp_sub_expProdTaylor_clm`, `_family`) obeys
  `ν (D²F(v)[k][h]) ≤ (∑ ν (ℓᵢ h)) (∑ ‖ℓᵢ k‖) ρ_n(∑ ‖ℓᵢ v‖)`
  (`Differentiable.seminorm_fderiv_fderiv_apply_le_of_le` on the second differences).
* `List.seminorm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_le`: on `Fin m → 𝔸`, the second
  Fréchet derivative with two marked directions obeys
  `ν (D² R_{n+2}(X)[K][H]) ≤ (∑ ν Hᵢ) (∑ ‖Kᵢ‖) ρ_n(∑ ‖Xᵢ‖)`; for the quartic remainder
  (`List.seminorm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le`)
  `ν (D² R₄(X)[K][H]) ≤ (∑ ν Hᵢ) (∑ ‖Kᵢ‖) a² e^a / 2`, `a = ∑ ‖Xᵢ‖` (the two-marked-occurrence
  majorant of research note rs103 (5.1)).
* `List.seminorm_expProdTaylor_succ_sub_sub_sub_le`: the homogeneous part
  `P_{n+2} = T_{n+3} - T_{n+2}` of total degree `n + 2` has second difference of seminorm
  `≤ (∑ ν hᵢ) (∑ ‖kᵢ‖) S^n/n!`, `S = ∑ (‖xᵢ‖ + ‖hᵢ‖ + ‖kᵢ‖)` (no completeness, no continuity of
  `ν`), and `List.seminorm_fderiv_fderiv_expProdTaylor_succ_sub_clm_le`:
  `ν (D²P_{n+2}(ℓ v)[k][h]) ≤ (∑ ν (ℓᵢ h)) (∑ ‖ℓᵢ k‖) a^n/n!`, `a = ∑ ‖ℓᵢ v‖` (the marked-word
  cubic majorant of rs103 (5.3) at `n = 1`).

The seminorm `ν` is continuous with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`; it falls on the
first marked direction and the operator norm on the second. The norm statements are `ν = ‖·‖`.

The proof is the first-order one of `ListProdTaylor` one order up: the second difference of a
product `f g` is `Δ²f · g + Δ_h f Δ_k g + Δ_k f Δ_h g + f Δ²g`
(`AddGroupSeminorm.map_mul_sub_mul_sub_sub_le`), the second difference of `x ^ j` is at most
`j (j - 1) M^{j-2} ν h ‖k‖` (`AddGroupSeminorm.pow_sub_pow_sub_sub_le`), and the scalar majorants
recombine by `Real.sum_range_mul_mul_pow_sub_two_add_eq` (by
`Real.sum_range_mul_mul_pow_sub_two_div_factorial` for the homogeneous parts).

Searched: Mathlib at the pin (no second-order Taylor remainder bound of a noncommutative product
of exponentials), the carrier and the sibling worktrees (`ListProdTaylor`: first differences and
first derivatives only; `IteratedDeriv/SecondDifference`: real functions of one variable).
-/

@[expose] public section

open Finset Filter Topology

namespace Real

/-- `∑_{j<n+2} j (j-1) S^{j-2}/j! ρ_{n+2-j}(σ) + ρ_n(S) e^σ = ρ_n(S + σ)`,
`ρ_n(t) = e^t - ∑_{k<n} t^k/k!` (the second `S`-derivative of `exp_add_sub_sum_range_eq`). -/
theorem sum_range_mul_mul_pow_sub_two_add_eq (n : ℕ) (S σ : ℝ) :
    ∑ j ∈ range (n + 2), j * (j - 1) * S ^ (j - 2) / j.factorial *
        (exp σ - ∑ i ∈ range (n + 2 - j), σ ^ i / i.factorial) +
      (exp S - ∑ j ∈ range n, S ^ j / j.factorial) * exp σ =
      exp (S + σ) - ∑ k ∈ range n, (S + σ) ^ k / k.factorial := by
  rw [exp_add_sub_sum_range_eq, sum_range_succ', sum_range_succ']
  have e : ∀ i ∈ range n, ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
      S ^ (i + 1 + 1 - 2) / ((i + 1 + 1).factorial : ℝ) *
        (exp σ - ∑ l ∈ range (n + 2 - (i + 1 + 1)), σ ^ l / l.factorial) =
      S ^ i / i.factorial * (exp σ - ∑ l ∈ range (n - i), σ ^ l / l.factorial) := by
    intro i _
    rw [show i + 1 + 1 - 2 = i by omega, show n + 2 - (i + 1 + 1) = n - i by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl e]
  simp

/-- `∑_{j<n+2} j S^{j-1}/j! ρ_{n+1-j}(σ) + ρ_{n+1}(S) e^σ = ρ_n(S + σ)`
(`sum_range_succ_mul_pow_sub_one_add_eq` with one more term). -/
theorem sum_range_succ_succ_mul_pow_sub_one_add_eq (n : ℕ) (S σ : ℝ) :
    ∑ j ∈ range (n + 2), j * S ^ (j - 1) / j.factorial *
        (exp σ - ∑ i ∈ range (n + 1 - j), σ ^ i / i.factorial) +
      (exp S - ∑ j ∈ range (n + 1), S ^ j / j.factorial) * exp σ =
      exp (S + σ) - ∑ k ∈ range n, (S + σ) ^ k / k.factorial := by
  rw [← sum_range_succ_mul_pow_sub_one_add_eq, sum_range_succ (fun j ↦ (j : ℝ) * S ^ (j - 1) /
    j.factorial * (exp σ - ∑ i ∈ range (n + 1 - j), σ ^ i / i.factorial)) (n + 1),
    sum_range_succ (fun j ↦ S ^ j / (j.factorial : ℝ)) n, Nat.sub_self, Nat.add_sub_cancel,
    Nat.factorial_succ]
  simp only [range_zero, sum_empty, sub_zero]
  push_cast
  field_simp
  ring

/-- `∑_{j<n+2} S^j/j! ρ_{n-j}(σ) + ρ_{n+2}(S) e^σ = ρ_n(S + σ)`
(`sum_range_succ_mul_exp_sub_add_eq` with one more term). -/
theorem sum_range_succ_succ_mul_exp_sub_add_eq (n : ℕ) (S σ : ℝ) :
    ∑ j ∈ range (n + 2), S ^ j / j.factorial *
        (exp σ - ∑ i ∈ range (n - j), σ ^ i / i.factorial) +
      (exp S - ∑ j ∈ range (n + 2), S ^ j / j.factorial) * exp σ =
      exp (S + σ) - ∑ k ∈ range n, (S + σ) ^ k / k.factorial := by
  rw [← sum_range_succ_mul_exp_sub_add_eq, sum_range_succ (fun j ↦ S ^ j / (j.factorial : ℝ) *
    (exp σ - ∑ i ∈ range (n - j), σ ^ i / i.factorial)) (n + 1),
    sum_range_succ (fun j ↦ S ^ j / (j.factorial : ℝ)) (n + 1),
    show n - (n + 1) = 0 by omega]
  simp only [range_zero, sum_empty, sub_zero]
  ring

/-- `∑_{j ≤ n+2} j (j - 1) s^{j-2}/j! σ^{n+2-j}/(n+2-j)! = (s + σ)^n/n!` (the second
`s`-derivative of `add_pow_div_factorial`). -/
theorem sum_range_mul_mul_pow_sub_two_div_factorial (n : ℕ) (s σ : ℝ) :
    ∑ j ∈ range (n + 3), j * (j - 1) * s ^ (j - 2) / j.factorial *
        (σ ^ (n + 2 - j) / (n + 2 - j).factorial) = (s + σ) ^ n / n.factorial := by
  rw [sum_range_succ', sum_range_succ', add_pow_div_factorial]
  have e : ∀ i ∈ range (n + 1), ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
      s ^ (i + 1 + 1 - 2) / ((i + 1 + 1).factorial : ℝ) *
        (σ ^ (n + 2 - (i + 1 + 1)) / ((n + 2 - (i + 1 + 1)).factorial : ℝ)) =
      s ^ i / i.factorial * (σ ^ (n - i) / (n - i).factorial) := by
    intro i _
    rw [show i + 1 + 1 - 2 = i by omega, show n + 2 - (i + 1 + 1) = n - i by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl e]
  simp

end Real

namespace AddGroupSeminorm

variable {R : Type*} [SeminormedRing R] (ν : AddGroupSeminorm R)

/-- **The second difference of a product**: for an additive group seminorm `ν` with
`ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, values `a, b, c, d` of `f` and `p, q, r, s` of `g` at
`x, x + h, x + k, x + h + k`, `ν (Δ²(f g)) ≤ ν (Δ²f) ‖s‖ + ν (Δ_h f) ‖Δ_k g‖ + ‖Δ_k f‖ ν (Δ_h g) +
‖a‖ ν (Δ²g)`, from `Δ²(f g) = Δ²f · s + (b - a)(s - q) + (c - a)(s - r) + a Δ²g`. -/
theorem map_mul_sub_mul_sub_sub_le (hl : ∀ a h : R, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : R, ν (h * b) ≤ ν h * ‖b‖) (a b c d p q r s : R) :
    ν ((d * s - b * q) - (c * r - a * p)) ≤
      ν ((d - b) - (c - a)) * ‖s‖ + ν (b - a) * ‖s - q‖ + ‖c - a‖ * ν (s - r) +
        ‖a‖ * ν ((s - q) - (r - p)) := by
  have e : (d * s - b * q) - (c * r - a * p) = ((d - b) - (c - a)) * s + (b - a) * (s - q) +
      (c - a) * (s - r) + a * ((s - q) - (r - p)) := by
    noncomm_ring
  rw [e]
  exact (map_add_le_add ν _ _).trans (add_le_add ((map_add_le_add ν _ _).trans (add_le_add
    ((map_add_le_add ν _ _).trans (add_le_add (hr _ _) (hr _ _))) (hl _ _))) (hl _ _))

/-- **The second difference of a power**: for `ν` as in `map_mul_sub_mul_sub_sub_le` and
`‖x‖, ‖x + h‖, ‖x + k‖, ‖x + h + k‖ ≤ M`,
`ν ((x + h + k)^n - (x + h)^n - (x + k)^n + x^n) ≤ n (n - 1) M^{n-2} ν h ‖k‖`, without
commutativity. -/
theorem pow_sub_pow_sub_sub_le (hl : ∀ a h : R, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : R, ν (h * b) ≤ ν h * ‖b‖) {x h k : R} {M : ℝ} (hx : ‖x‖ ≤ M)
    (hh : ‖x + h‖ ≤ M) (hk : ‖x + k‖ ≤ M) (hhk : ‖x + h + k‖ ≤ M) (n : ℕ) :
    ν (((x + h + k) ^ n - (x + h) ^ n) - ((x + k) ^ n - x ^ n)) ≤
      n * (n - 1) * M ^ (n - 2) * (ν h * ‖k‖) := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := map_mul_sub_mul_sub_sub_le ν hl hr (x ^ n) ((x + h) ^ n) ((x + k) ^ n)
      ((x + h + k) ^ n) x (x + h) (x + k) (x + h + k)
    rw [show x + h + k - (x + h) = k by abel, show x + h + k - (x + k) = h by abel,
      show x + k - x = k by abel, sub_self, map_zero, mul_zero, add_zero] at h1
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    have hph := pow_sub_pow_le ν hl hr hh hx n
    have hpk := norm_pow_sub_pow_le hk hx n
    rw [add_sub_cancel_left] at hph hpk
    have hB : 0 ≤ (n : ℝ) * (n - 1) * M ^ (n - 2) * (ν h * ‖k‖) := by
      rcases n with _ | n
      · simp
      · have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) this) (pow_nonneg hM _))
          (mul_nonneg (apply_nonneg ν _) (norm_nonneg _))
    refine h1.trans ?_
    calc ν ((x + h + k) ^ n - (x + h) ^ n - ((x + k) ^ n - x ^ n)) * ‖x + h + k‖ +
          ν ((x + h) ^ n - x ^ n) * ‖k‖ + ‖(x + k) ^ n - x ^ n‖ * ν h
        ≤ n * (n - 1) * M ^ (n - 2) * (ν h * ‖k‖) * M + n * M ^ (n - 1) * ν h * ‖k‖ +
            n * M ^ (n - 1) * ‖k‖ * ν h := by
          refine add_le_add (add_le_add (mul_le_mul ih hhk (norm_nonneg _) hB)
            (mul_le_mul_of_nonneg_right hph (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hpk (apply_nonneg ν _))
      _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * M ^ (n + 1 - 2) * (ν h * ‖k‖) := by
          rcases n with _ | _ | n
          · simp
          · simp
            ring
          · simp only [Nat.add_sub_cancel, show n + 1 + 1 + 1 - 2 = n + 1 by omega,
              show n + 1 + 1 - 2 = n by omega, pow_succ]
            push_cast
            ring

end AddGroupSeminorm

/-- **A second derivative is bounded by a majorant of the mixed second differences**: if `f` and
`fderiv ℝ f` are differentiable (the latter at `x`), `ν` is a continuous seminorm and
`ν (f (x + s h + t k) - f (x + s h) - (f (x + t k) - f x)) ≤ s t Φ(s, t)` for `s, t > 0`, with
`Φ(·, t)` continuous at `0` for every `t` and `Φ(0, ·)` continuous at `0`, then
`ν (D²f(x)[k][h]) ≤ Φ(0, 0)` (`HasFDerivAt.seminorm_apply_le_of_le`, twice). -/
theorem Differentiable.seminorm_fderiv_fderiv_apply_le_of_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) {x : E} (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (h k : E) {ν : Seminorm ℝ F} (hν : Continuous ν) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ∀ t, ContinuousAt (Φ · t) 0) (hΦ₀ : ContinuousAt (Φ 0) 0)
    (hb : ∀ s > 0, ∀ t > 0,
      ν ((f (x + s • h + t • k) - f (x + s • h)) - (f (x + t • k) - f x)) ≤ s * (t * Φ s t)) :
    ν (fderiv ℝ (fderiv ℝ f) x k h) ≤ Φ 0 0 := by
  have inner : ∀ t > 0, ν (fderiv ℝ f (x + t • k) h - fderiv ℝ f x h) ≤ t * Φ 0 t := by
    intro t ht
    have hG := ((hf (x + t • k)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (t • k))).sub
      (hf x).hasFDerivAt
    have hg : Tendsto (fun s ↦ t * Φ s t) (𝓝[>] 0) (𝓝 (t * Φ 0 t)) :=
      ((hΦ t).tendsto.const_mul t).mono_left nhdsWithin_le_nhds
    have := hG.seminorm_apply_le_of_le h hν hg fun s hs ↦ hb s hs t ht
    simpa using this
  have hφ := (ContinuousLinearMap.apply ℝ F h).hasFDerivAt.comp x hf'.hasFDerivAt
  exact hφ.seminorm_apply_le_of_le k hν (hΦ₀.tendsto.mono_left nhdsWithin_le_nhds) inner

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The second difference of the exponential remainder in a seminorm**: for a continuous
seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖` and `‖x‖, ‖x + h‖, ‖x + k‖,
‖x + h + k‖ ≤ S`, `r_{n+2}(z) = exp z - ∑_{j<n+2} z^j/j!` satisfies
`ν (r(x + h + k) - r(x + h) - r(x + k) + r(x)) ≤ ν h ‖k‖ (e^S - ∑_{j<n} S^j/j!)`. -/
theorem seminorm_exp_sub_sum_range_sub_sub_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    {x h k : 𝔸} {S : ℝ} (hx : ‖x‖ ≤ S) (hh : ‖x + h‖ ≤ S) (hk : ‖x + k‖ ≤ S)
    (hhk : ‖x + h + k‖ ≤ S) :
    ν (((exp (x + h + k) - ∑ j ∈ range (n + 2), (j.factorial : ℝ)⁻¹ • (x + h + k) ^ j) -
        (exp (x + h) - ∑ j ∈ range (n + 2), (j.factorial : ℝ)⁻¹ • (x + h) ^ j)) -
      ((exp (x + k) - ∑ j ∈ range (n + 2), (j.factorial : ℝ)⁻¹ • (x + k) ^ j) -
        (exp x - ∑ j ∈ range (n + 2), (j.factorial : ℝ)⁻¹ • x ^ j))) ≤
      ν h * ‖k‖ * (Real.exp S - ∑ j ∈ range n, S ^ j / j.factorial) := by
  have t (y : 𝔸) := (hasSum_nat_add_iff' (n + 2)).2 (exp_series_hasSum_exp' (𝕂 := ℝ) y)
  have hs := ((t (x + h + k)).sub (t (x + h))).sub ((t (x + k)).sub (t x))
  refine hs.seminorm_le_of_bounded hν
    ((Real.hasSum_exp_sub_sum_range n S).mul_left (ν h * ‖k‖)) fun i ↦ ?_
  have hp := ν.toAddGroupSeminorm.pow_sub_pow_sub_sub_le hl hr hx hh hk hhk (i + n + 2)
  rw [← smul_sub, ← smul_sub, ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc ((i + (n + 2)).factorial : ℝ)⁻¹ * ν (((x + h + k) ^ (i + (n + 2)) -
        (x + h) ^ (i + (n + 2))) - ((x + k) ^ (i + (n + 2)) - x ^ (i + (n + 2))))
      ≤ ((i + n + 2).factorial : ℝ)⁻¹ * ((i + n + 2 : ℕ) * ((i + n + 2 : ℕ) - 1) *
          S ^ (i + n + 2 - 2) * (ν h * ‖k‖)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ν h * ‖k‖ * (S ^ (i + n) / (i + n).factorial) := by
        rw [show i + n + 2 - 2 = i + n by omega, show i + n + 2 = i + n + 1 + 1 from rfl,
          Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring

end NormedSpace

namespace List

open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- One step of `seminorm_prod_exp_sub_expProdTaylor_sub_sub_le`: prepend `x, x + h, x + k,
x + h + k` to lists `X, Xh, Xk, Xhk` whose remainders obey the value bound `hV`, the first
difference bounds `hK` (norm, mass `κ`) and `hH` (`ν`, mass `η`) and the second difference bounds
`hE`, `ih`, all at `σ`. -/
theorem seminorm_prod_exp_sub_expProdTaylor_sub_sub_cons_le (ν : Seminorm ℝ 𝔸)
    (hν : Continuous ν) (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ) (x h k : 𝔸) (X Xh Xk Xhk : List 𝔸)
    {σ η κ : ℝ}
    (hV : ∀ m, ‖(Xhk.map exp).prod - expProdTaylor m Xhk‖ ≤
      Real.exp σ - ∑ i ∈ Finset.range m, σ ^ i / i.factorial)
    (hK : ∀ m, ‖((Xhk.map exp).prod - expProdTaylor (m + 1) Xhk) -
      ((Xh.map exp).prod - expProdTaylor (m + 1) Xh)‖ ≤
        κ * (Real.exp σ - ∑ i ∈ Finset.range m, σ ^ i / i.factorial))
    (hH : ∀ m, ν (((Xhk.map exp).prod - expProdTaylor (m + 1) Xhk) -
      ((Xk.map exp).prod - expProdTaylor (m + 1) Xk)) ≤
        η * (Real.exp σ - ∑ i ∈ Finset.range m, σ ^ i / i.factorial))
    (hE : ν (((Xhk.map exp).prod - (Xh.map exp).prod) -
      ((Xk.map exp).prod - (X.map exp).prod)) ≤ η * κ * Real.exp σ)
    (ih : ∀ m, ν ((((Xhk.map exp).prod - expProdTaylor (m + 2) Xhk) -
        ((Xh.map exp).prod - expProdTaylor (m + 2) Xh)) -
      (((Xk.map exp).prod - expProdTaylor (m + 2) Xk) -
        ((X.map exp).prod - expProdTaylor (m + 2) X))) ≤
          η * κ * (Real.exp σ - ∑ i ∈ Finset.range m, σ ^ i / i.factorial)) :
    ν (((((x + h + k) :: Xhk).map exp).prod - expProdTaylor (n + 2) ((x + h + k) :: Xhk)) -
        ((((x + h) :: Xh).map exp).prod - expProdTaylor (n + 2) ((x + h) :: Xh)) -
      (((((x + k) :: Xk).map exp).prod - expProdTaylor (n + 2) ((x + k) :: Xk)) -
        (((x :: X).map exp).prod - expProdTaylor (n + 2) (x :: X)))) ≤
      (ν h + η) * (‖k‖ + κ) * (Real.exp (‖x‖ + ‖h‖ + ‖k‖ + σ) -
        ∑ i ∈ Finset.range n, (‖x‖ + ‖h‖ + ‖k‖ + σ) ^ i / i.factorial) := by
  have hS : ‖x‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := by linarith [norm_nonneg h, norm_nonneg k]
  have hSh : ‖x + h‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := by linarith [norm_add_le x h, norm_nonneg k]
  have hSk : ‖x + k‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := by linarith [norm_add_le x k, norm_nonneg h]
  have hShk : ‖x + h + k‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := norm_add₃_le
  have hD : ∀ j ∈ Finset.range (n + 2),
      ν ((((Xhk.map exp).prod - expProdTaylor (n + 2 - j) Xhk) -
        ((Xh.map exp).prod - expProdTaylor (n + 2 - j) Xh)) -
      (((Xk.map exp).prod - expProdTaylor (n + 2 - j) Xk) -
        ((X.map exp).prod - expProdTaylor (n + 2 - j) X))) ≤
          η * κ * (Real.exp σ - ∑ i ∈ Finset.range (n - j), σ ^ i / i.factorial) := by
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · rw [show n + 2 - j = n - j + 2 by omega]
      exact ih (n - j)
    · rw [show n + 2 - j = 1 by have := Finset.mem_range.1 hj; omega,
        show n - j = 0 by omega]
      simpa using hE
  have hE3 : ‖(Xhk.map exp).prod‖ ≤ Real.exp σ := by simpa using hV 0
  have hEK : ‖(Xhk.map exp).prod - (Xh.map exp).prod‖ ≤ κ * Real.exp σ := by simpa using hK 0
  have hEH : ν ((Xhk.map exp).prod - (Xk.map exp).prod) ≤ η * Real.exp σ := by
    simpa using hH 0
  rw [prod_exp_sub_expProdTaylor_cons, prod_exp_sub_expProdTaylor_cons,
    prod_exp_sub_expProdTaylor_cons, prod_exp_sub_expProdTaylor_cons]
  generalize ‖x‖ + ‖h‖ + ‖k‖ = S at hS hSh hSk hShk ⊢
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hS
  generalize (Xhk.map exp).prod = E₃ at hV hK hH hE ih hE3 hEK hEH hD ⊢
  generalize (Xh.map exp).prod = E₁ at hK hE ih hEK hD ⊢
  generalize (Xk.map exp).prod = E₂ at hH hE ih hEH hD ⊢
  generalize (X.map exp).prod = E₀ at hE ih hD ⊢
  have key : ∀ a₃ a₁ a₂ a₀ b₃ b₁ b₂ b₀ : 𝔸, (a₃ + b₃ - (a₁ + b₁)) - ((a₂ + b₂) - (a₀ + b₀)) =
      ((a₃ - a₁) - (a₂ - a₀)) + ((b₃ - b₁) - (b₂ - b₀)) := fun _ _ _ _ _ _ _ _ ↦ by abel
  rw [key, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (map_add_le_add ν _ _).trans ((add_le_add ((Finset.le_sum_of_subadditive ν
    (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun j _ ↦
      ν.toAddGroupSeminorm.map_mul_sub_mul_sub_sub_le hl hr _ _ _ _ _ _ _ _))
    (ν.toAddGroupSeminorm.map_mul_sub_mul_sub_sub_le hl hr _ _ _ _ _ _ _ _)).trans ?_)
  calc _ ≤ ∑ j ∈ Finset.range (n + 2),
          (ν h * ‖k‖ * (j * (j - 1) * S ^ (j - 2) / j.factorial *
              (Real.exp σ - ∑ i ∈ Finset.range (n + 2 - j), σ ^ i / i.factorial)) +
            (ν h * κ + ‖k‖ * η) * (j * S ^ (j - 1) / j.factorial *
              (Real.exp σ - ∑ i ∈ Finset.range (n + 1 - j), σ ^ i / i.factorial)) +
            η * κ * (S ^ j / j.factorial *
              (Real.exp σ - ∑ i ∈ Finset.range (n - j), σ ^ i / i.factorial))) +
        (ν h * ‖k‖ * ((Real.exp S - ∑ j ∈ Finset.range n, S ^ j / j.factorial) * Real.exp σ) +
          (ν h * κ + ‖k‖ * η) *
            ((Real.exp S - ∑ j ∈ Finset.range (n + 1), S ^ j / j.factorial) * Real.exp σ) +
          η * κ * ((Real.exp S - ∑ j ∈ Finset.range (n + 2), S ^ j / j.factorial) *
            Real.exp σ)) := by
        refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
        · have hjn : j < n + 2 := Finset.mem_range.1 hj
          have hc : (0 : ℝ) ≤ (j.factorial : ℝ)⁻¹ := by positivity
          have f1 : ν ((j.factorial : ℝ)⁻¹ • (x + h + k) ^ j - (j.factorial : ℝ)⁻¹ • (x + h) ^ j -
              ((j.factorial : ℝ)⁻¹ • (x + k) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j)) ≤
              ν h * ‖k‖ * (j * (j - 1) * S ^ (j - 2) / j.factorial) := by
            rw [← smul_sub, ← smul_sub, ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hc]
            have hp := ν.toAddGroupSeminorm.pow_sub_pow_sub_sub_le hl hr hS hSh hSk hShk j
            calc (j.factorial : ℝ)⁻¹ * ν (((x + h + k) ^ j - (x + h) ^ j) - ((x + k) ^ j - x ^ j))
                ≤ (j.factorial : ℝ)⁻¹ * (j * (j - 1) * S ^ (j - 2) * (ν h * ‖k‖)) :=
                  mul_le_mul_of_nonneg_left hp hc
              _ = _ := by ring
          have f2 : ν ((j.factorial : ℝ)⁻¹ • (x + h) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j) ≤
              ν h * (j * S ^ (j - 1) / j.factorial) := by
            rw [← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hc]
            have hp := ν.toAddGroupSeminorm.pow_sub_pow_le hl hr hSh hS j
            rw [add_sub_cancel_left] at hp
            calc (j.factorial : ℝ)⁻¹ * ν ((x + h) ^ j - x ^ j)
                ≤ (j.factorial : ℝ)⁻¹ * (j * S ^ (j - 1) * ν h) :=
                  mul_le_mul_of_nonneg_left hp hc
              _ = _ := by ring
          have f3 : ‖(j.factorial : ℝ)⁻¹ • (x + k) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j‖ ≤
              ‖k‖ * (j * S ^ (j - 1) / j.factorial) := by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
            have hp := norm_pow_sub_pow_le hSk hS j
            rw [add_sub_cancel_left] at hp
            calc (j.factorial : ℝ)⁻¹ * ‖(x + k) ^ j - x ^ j‖
                ≤ (j.factorial : ℝ)⁻¹ * (j * S ^ (j - 1) * ‖k‖) :=
                  mul_le_mul_of_nonneg_left hp hc
              _ = _ := by ring
          have f4 : ‖(j.factorial : ℝ)⁻¹ • x ^ j‖ ≤ S ^ j / j.factorial := by
            rw [norm_smul, Real.norm_of_nonneg hc, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
              (pow_le_pow_left₀ (norm_nonneg _) hS _)) hc
          have g2 := hK (n + 1 - j)
          have g3 := hH (n + 1 - j)
          rw [show n + 1 - j + 1 = n + 2 - j by omega] at g2 g3
          refine (add_le_add (add_le_add (add_le_add
            (mul_le_mul f1 (hV _) (norm_nonneg _) ((apply_nonneg ν _).trans f1))
            (mul_le_mul f2 g2 (norm_nonneg _) ((apply_nonneg ν _).trans f2)))
            (mul_le_mul f3 g3 (apply_nonneg ν _) ((norm_nonneg _).trans f3)))
            (mul_le_mul f4 (hD j hj) (apply_nonneg ν _) ((norm_nonneg _).trans f4))).trans_eq ?_
          ring
        · have f1 := seminorm_exp_sub_sum_range_sub_sub_le ν hν hl hr n hS hSh hSk hShk
          have f2 := seminorm_exp_sub_sum_range_sub_le ν hν hl hr (n + 1) hS hSh
          have f3 := norm_exp_sub_sum_range_sub_le (n + 1) hS hSk
          have f4 := norm_exp_sub_sum_range_le (n + 2) hS
          rw [add_sub_cancel_left] at f2 f3
          refine (add_le_add (add_le_add (add_le_add
            (mul_le_mul f1 hE3 (norm_nonneg _) ((apply_nonneg ν _).trans f1))
            (mul_le_mul f2 hEK (norm_nonneg _) ((apply_nonneg ν _).trans f2)))
            (mul_le_mul f3 hEH (apply_nonneg ν _) ((norm_nonneg _).trans f3)))
            (mul_le_mul f4 hE (apply_nonneg ν _) ((norm_nonneg _).trans f4))).trans_eq ?_
          ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        linear_combination (ν h * ‖k‖) * Real.sum_range_mul_mul_pow_sub_two_add_eq n S σ +
          (ν h * κ + ‖k‖ * η) * Real.sum_range_succ_succ_mul_pow_sub_one_add_eq n S σ +
          (η * κ) * Real.sum_range_succ_succ_mul_exp_sub_add_eq n S σ

/-- **The second difference of the Taylor remainder of a product of exponentials in a seminorm**:
for triples `(xᵢ, hᵢ, kᵢ)` and a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`,
`ν (h b) ≤ ν h ‖b‖`, `R_{n+2} = ∏ exp - T_{n+2}` satisfies
`ν (R(x + h + k) - R(x + h) - R(x + k) + R(x)) ≤ (∑ ν hᵢ) (∑ ‖kᵢ‖) ρ_n(∑ (‖xᵢ‖ + ‖hᵢ‖ + ‖kᵢ‖))`,
`ρ_n(t) = e^t - ∑_{j<n} t^j/j!` (the second-order sibling of
`seminorm_prod_exp_sub_expProdTaylor_sub_le`). -/
theorem seminorm_prod_exp_sub_expProdTaylor_sub_sub_le (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (L : List (𝔸 × 𝔸 × 𝔸)) :
    ν (((((L.map fun p ↦ p.1 + p.2.1 + p.2.2).map exp).prod -
            expProdTaylor (n + 2) (L.map fun p ↦ p.1 + p.2.1 + p.2.2)) -
          (((L.map fun p ↦ p.1 + p.2.1).map exp).prod -
            expProdTaylor (n + 2) (L.map fun p ↦ p.1 + p.2.1))) -
        ((((L.map fun p ↦ p.1 + p.2.2).map exp).prod -
            expProdTaylor (n + 2) (L.map fun p ↦ p.1 + p.2.2)) -
          (((L.map Prod.fst).map exp).prod - expProdTaylor (n + 2) (L.map Prod.fst)))) ≤
      (L.map fun p ↦ ν p.2.1).sum * (L.map fun p ↦ ‖p.2.2‖).sum *
        (Real.exp (L.map fun p ↦ ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖).sum -
          ∑ i ∈ Finset.range n, (L.map fun p ↦ ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖).sum ^ i /
            i.factorial) := by
  induction L generalizing n with
  | nil => simp
  | cons p L ih =>
    have hσ0 : ∀ f : 𝔸 × 𝔸 × 𝔸 → ℝ, (∀ q, 0 ≤ f q) → 0 ≤ (L.map f).sum := fun f hf ↦
      sum_nonneg fun _ hx ↦ by obtain ⟨q, _, rfl⟩ := mem_map.1 hx; exact hf q
    have hρ : ∀ (f : 𝔸 × 𝔸 × 𝔸 → ℝ), (∀ q, 0 ≤ f q) →
        (∀ q, f q ≤ ‖q.1‖ + ‖q.2.1‖ + ‖q.2.2‖) → ∀ m,
        Real.exp (L.map f).sum - ∑ i ∈ Finset.range m, (L.map f).sum ^ i / i.factorial ≤
          Real.exp (L.map fun q ↦ ‖q.1‖ + ‖q.2.1‖ + ‖q.2.2‖).sum -
            ∑ i ∈ Finset.range m, (L.map fun q ↦ ‖q.1‖ + ‖q.2.1‖ + ‖q.2.2‖).sum ^ i /
              i.factorial := fun f hf0 hf m ↦
      Real.exp_sub_sum_range_le_of_le m (hσ0 f hf0) (List.sum_le_sum fun q _ ↦ hf q)
    have hs₃ : (L.map fun q ↦ q.1 + q.2.1 + q.2.2).sum =
        (L.map fun q ↦ q.1 + q.2.1).sum + (L.map fun q ↦ q.2.2).sum := sum_map_add
    have hs₂ : (L.map fun q ↦ q.1 + q.2.2).sum =
        (L.map Prod.fst).sum + (L.map fun q ↦ q.2.2).sum := sum_map_add
    simp only [map_cons, sum_cons]
    refine seminorm_prod_exp_sub_expProdTaylor_sub_sub_cons_le ν hν hl hr n p.1 p.2.1 p.2.2 _ _ _
      _ (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ih
    · refine (norm_prod_exp_sub_expProdTaylor_le m _).trans ?_
      rw [map_map]
      exact hρ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add₃_le) m
    · have h := norm_prod_exp_sub_expProdTaylor_sub_le m (L.map fun q ↦ (q.1 + q.2.1, q.2.2))
      simp only [map_map, Function.comp_def] at h ⊢
      refine h.trans (mul_le_mul_of_nonneg_left (hρ _ (fun _ ↦ by positivity)
        (fun q ↦ by linarith [norm_add_le q.1 q.2.1]) m) (hσ0 _ fun _ ↦ norm_nonneg _))
    · have h := seminorm_prod_exp_sub_expProdTaylor_sub_le ν hν hl hr m
        (L.map fun q ↦ (q.1 + q.2.2, q.2.1))
      simp only [map_map, Function.comp_def] at h ⊢
      have e₁ : (L.map fun q : 𝔸 × 𝔸 × 𝔸 ↦ q.1 + q.2.2 + q.2.1) =
          L.map fun q ↦ q.1 + q.2.1 + q.2.2 := map_congr_left fun q _ ↦ add_right_comm _ _ _
      have e₂ : (L.map fun q : 𝔸 × 𝔸 × 𝔸 ↦ exp (q.1 + q.2.2 + q.2.1)) =
          L.map fun q ↦ exp (q.1 + q.2.1 + q.2.2) :=
        map_congr_left fun q _ ↦ by rw [add_right_comm]
      rw [e₁, e₂] at h
      refine h.trans (mul_le_mul_of_nonneg_left (hρ _ (fun _ ↦ by positivity)
        (fun q ↦ by linarith [norm_add_le q.1 q.2.2]) m) (hσ0 _ fun _ ↦ apply_nonneg ν _))
    · have h0 := ih 0
      simp only [zero_add, Finset.range_zero, Finset.sum_empty, sub_zero, expProdTaylor_two]
        at h0
      refine le_of_eq_of_le (congrArg ν ?_) h0
      rw [hs₃, hs₂]
      abel

omit [CompleteSpace 𝔸] in
/-- One step of `seminorm_expProdTaylor_succ_sub_sub_sub_le`: prepend `x, x + h, x + k,
x + h + k` to lists `X, Xh, Xk, Xhk` whose homogeneous parts obey the value bound `hV`, the first
difference bounds `hK` (norm, mass `κ`) and `hH` (`ν`, mass `η`) and the second difference bound
`ih`, all at `σ`, and whose sums have vanishing second difference (`hE`). -/
theorem seminorm_expProdTaylor_succ_sub_sub_sub_cons_le (ν : Seminorm ℝ 𝔸)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (x h k : 𝔸) (X Xh Xk Xhk : List 𝔸) {σ η κ : ℝ}
    (hV : ∀ m, ‖expProdTaylor (m + 1) Xhk - expProdTaylor m Xhk‖ ≤ σ ^ m / m.factorial)
    (hK : ∀ m, ‖(expProdTaylor (m + 2) Xhk - expProdTaylor (m + 1) Xhk) -
      (expProdTaylor (m + 2) Xh - expProdTaylor (m + 1) Xh)‖ ≤ κ * (σ ^ m / m.factorial))
    (hH : ∀ m, ν ((expProdTaylor (m + 2) Xhk - expProdTaylor (m + 1) Xhk) -
      (expProdTaylor (m + 2) Xk - expProdTaylor (m + 1) Xk)) ≤ η * (σ ^ m / m.factorial))
    (hE : (Xhk.sum - Xh.sum) - (Xk.sum - X.sum) = 0)
    (ih : ∀ m, ν (((expProdTaylor (m + 3) Xhk - expProdTaylor (m + 2) Xhk) -
        (expProdTaylor (m + 3) Xh - expProdTaylor (m + 2) Xh)) -
      ((expProdTaylor (m + 3) Xk - expProdTaylor (m + 2) Xk) -
        (expProdTaylor (m + 3) X - expProdTaylor (m + 2) X))) ≤
          η * κ * (σ ^ m / m.factorial)) :
    ν (((expProdTaylor (n + 3) ((x + h + k) :: Xhk) -
          expProdTaylor (n + 2) ((x + h + k) :: Xhk)) -
        (expProdTaylor (n + 3) ((x + h) :: Xh) - expProdTaylor (n + 2) ((x + h) :: Xh))) -
      ((expProdTaylor (n + 3) ((x + k) :: Xk) - expProdTaylor (n + 2) ((x + k) :: Xk)) -
        (expProdTaylor (n + 3) (x :: X) - expProdTaylor (n + 2) (x :: X)))) ≤
      (ν h + η) * (‖k‖ + κ) * ((‖x‖ + ‖h‖ + ‖k‖ + σ) ^ n / n.factorial) := by
  have hS : ‖x‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := by linarith [norm_nonneg h, norm_nonneg k]
  have hSh : ‖x + h‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := by linarith [norm_add_le x h, norm_nonneg k]
  have hSk : ‖x + k‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := by linarith [norm_add_le x k, norm_nonneg h]
  have hShk : ‖x + h + k‖ ≤ ‖x‖ + ‖h‖ + ‖k‖ := norm_add₃_le
  rw [show n + 3 = n + 2 + 1 from rfl, expProdTaylor_succ_sub_cons, expProdTaylor_succ_sub_cons,
    expProdTaylor_succ_sub_cons, expProdTaylor_succ_sub_cons]
  generalize ‖x‖ + ‖h‖ + ‖k‖ = S at hS hSh hSk hShk ⊢
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans
    ((Finset.sum_le_sum fun j _ ↦
      ν.toAddGroupSeminorm.map_mul_sub_mul_sub_sub_le hl hr _ _ _ _ _ _ _ _).trans ?_)
  calc _ ≤ ∑ j ∈ Finset.range (n + 2 + 1),
          (ν h * ‖k‖ * (j * (j - 1) * S ^ (j - 2) / j.factorial *
              (σ ^ (n + 2 - j) / (n + 2 - j).factorial)) +
            (ν h * κ + ‖k‖ * η) * (j * S ^ (j - 1) / j.factorial *
              (if j < n + 2 then σ ^ (n + 1 - j) / (n + 1 - j).factorial else 0)) +
            η * κ * (S ^ j / j.factorial *
              (if j < n + 1 then σ ^ (n - j) / (n - j).factorial else 0))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjn : j < n + 2 + 1 := Finset.mem_range.1 hj
        have hc : (0 : ℝ) ≤ (j.factorial : ℝ)⁻¹ := by positivity
        have f1 : ν ((j.factorial : ℝ)⁻¹ • (x + h + k) ^ j - (j.factorial : ℝ)⁻¹ • (x + h) ^ j -
            ((j.factorial : ℝ)⁻¹ • (x + k) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j)) ≤
            ν h * ‖k‖ * (j * (j - 1) * S ^ (j - 2) / j.factorial) := by
          rw [← smul_sub, ← smul_sub, ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hc]
          have hp := ν.toAddGroupSeminorm.pow_sub_pow_sub_sub_le hl hr hS hSh hSk hShk j
          calc (j.factorial : ℝ)⁻¹ * ν (((x + h + k) ^ j - (x + h) ^ j) - ((x + k) ^ j - x ^ j))
              ≤ (j.factorial : ℝ)⁻¹ * (j * (j - 1) * S ^ (j - 2) * (ν h * ‖k‖)) :=
                mul_le_mul_of_nonneg_left hp hc
            _ = _ := by ring
        have f2 : ν ((j.factorial : ℝ)⁻¹ • (x + h) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j) ≤
            ν h * (j * S ^ (j - 1) / j.factorial) := by
          rw [← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hc]
          have hp := ν.toAddGroupSeminorm.pow_sub_pow_le hl hr hSh hS j
          rw [add_sub_cancel_left] at hp
          calc (j.factorial : ℝ)⁻¹ * ν ((x + h) ^ j - x ^ j)
              ≤ (j.factorial : ℝ)⁻¹ * (j * S ^ (j - 1) * ν h) := mul_le_mul_of_nonneg_left hp hc
            _ = _ := by ring
        have f3 : ‖(j.factorial : ℝ)⁻¹ • (x + k) ^ j - (j.factorial : ℝ)⁻¹ • x ^ j‖ ≤
            ‖k‖ * (j * S ^ (j - 1) / j.factorial) := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
          have hp := norm_pow_sub_pow_le hSk hS j
          rw [add_sub_cancel_left] at hp
          calc (j.factorial : ℝ)⁻¹ * ‖(x + k) ^ j - x ^ j‖
              ≤ (j.factorial : ℝ)⁻¹ * (j * S ^ (j - 1) * ‖k‖) := mul_le_mul_of_nonneg_left hp hc
            _ = _ := by ring
        have f4 : ‖(j.factorial : ℝ)⁻¹ • x ^ j‖ ≤ S ^ j / j.factorial := by
          rw [norm_smul, Real.norm_of_nonneg hc, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
            (pow_le_pow_left₀ (norm_nonneg _) hS _)) hc
        have g1 : ‖expProdTaylor (n + 2 + 1 - j) Xhk - expProdTaylor (n + 2 - j) Xhk‖ ≤
            σ ^ (n + 2 - j) / (n + 2 - j).factorial := by
          have g := hV (n + 2 - j)
          rwa [show n + 2 - j + 1 = n + 2 + 1 - j by omega] at g
        have g2 : ‖(expProdTaylor (n + 2 + 1 - j) Xhk - expProdTaylor (n + 2 - j) Xhk) -
            (expProdTaylor (n + 2 + 1 - j) Xh - expProdTaylor (n + 2 - j) Xh)‖ ≤
            κ * (if j < n + 2 then σ ^ (n + 1 - j) / (n + 1 - j).factorial else 0) := by
          split_ifs with hj2
          · have g := hK (n + 1 - j)
            rwa [show n + 1 - j + 2 = n + 2 + 1 - j by omega,
              show n + 1 - j + 1 = n + 2 - j by omega] at g
          · rw [show j = n + 2 by omega, show n + 2 + 1 - (n + 2) = 1 by omega, Nat.sub_self]
            simp
        have g3 : ν ((expProdTaylor (n + 2 + 1 - j) Xhk - expProdTaylor (n + 2 - j) Xhk) -
            (expProdTaylor (n + 2 + 1 - j) Xk - expProdTaylor (n + 2 - j) Xk)) ≤
            η * (if j < n + 2 then σ ^ (n + 1 - j) / (n + 1 - j).factorial else 0) := by
          split_ifs with hj2
          · have g := hH (n + 1 - j)
            rwa [show n + 1 - j + 2 = n + 2 + 1 - j by omega,
              show n + 1 - j + 1 = n + 2 - j by omega] at g
          · rw [show j = n + 2 by omega, show n + 2 + 1 - (n + 2) = 1 by omega, Nat.sub_self]
            simp
        have g4 : ν (((expProdTaylor (n + 2 + 1 - j) Xhk - expProdTaylor (n + 2 - j) Xhk) -
            (expProdTaylor (n + 2 + 1 - j) Xh - expProdTaylor (n + 2 - j) Xh)) -
            ((expProdTaylor (n + 2 + 1 - j) Xk - expProdTaylor (n + 2 - j) Xk) -
              (expProdTaylor (n + 2 + 1 - j) X - expProdTaylor (n + 2 - j) X))) ≤
            η * κ * (if j < n + 1 then σ ^ (n - j) / (n - j).factorial else 0) := by
          split_ifs with hj1
          · have g := ih (n - j)
            rwa [show n - j + 3 = n + 2 + 1 - j by omega,
              show n - j + 2 = n + 2 - j by omega] at g
          · rcases (show j = n + 1 ∨ j = n + 2 by omega) with rfl | rfl
            · rw [show n + 2 + 1 - (n + 1) = 2 by omega, show n + 2 - (n + 1) = 1 by omega]
              simp only [expProdTaylor_two, expProdTaylor_one, add_sub_cancel_left, hE, map_zero,
                mul_zero, le_refl]
            · rw [show n + 2 + 1 - (n + 2) = 1 by omega, Nat.sub_self]
              simp
        refine (add_le_add (add_le_add (add_le_add
          (mul_le_mul f1 g1 (norm_nonneg _) ((apply_nonneg ν _).trans f1))
          (mul_le_mul f2 g2 (norm_nonneg _) ((apply_nonneg ν _).trans f2)))
          (mul_le_mul f3 g3 (apply_nonneg ν _) ((norm_nonneg _).trans f3)))
          (mul_le_mul f4 g4 (apply_nonneg ν _) ((norm_nonneg _).trans f4))).trans_eq ?_
        ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        have hB : ∑ j ∈ Finset.range (n + 2 + 1), (j : ℝ) * S ^ (j - 1) / j.factorial *
            (if j < n + 2 then σ ^ (n + 1 - j) / (n + 1 - j).factorial else 0) =
            (S + σ) ^ n / n.factorial := by
          rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _), mul_zero, add_zero,
            ← Real.sum_range_mul_pow_sub_one_div_factorial n S σ]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.1 hj)]
        have hC : ∑ j ∈ Finset.range (n + 2 + 1), S ^ j / j.factorial *
            (if j < n + 1 then σ ^ (n - j) / (n - j).factorial else 0) =
            (S + σ) ^ n / n.factorial := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            ite_eq_right (show ¬(n + 2 < n + 1) by omega), ite_eq_right (lt_irrefl _),
            mul_zero, mul_zero, add_zero, add_zero, Real.add_pow_div_factorial]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.1 hj)]
        rw [hB, hC, show n + 2 + 1 = n + 3 from rfl,
          Real.sum_range_mul_mul_pow_sub_two_div_factorial]
        ring

omit [CompleteSpace 𝔸] in
/-- **The second difference of a homogeneous part of a product of exponentials in a seminorm**:
for triples `(xᵢ, hᵢ, kᵢ)` and a seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, the
part `P_{n+2} = T_{n+3} - T_{n+2}` of total degree `n + 2` satisfies
`ν (P(x + h + k) - P(x + h) - P(x + k) + P(x)) ≤ (∑ ν hᵢ) (∑ ‖kᵢ‖) S^n/n!`,
`S = ∑ (‖xᵢ‖ + ‖hᵢ‖ + ‖kᵢ‖)` (the second-order sibling of
`seminorm_expProdTaylor_succ_sub_sub_le`, the polynomial sibling of
`seminorm_prod_exp_sub_expProdTaylor_sub_sub_le`). -/
theorem seminorm_expProdTaylor_succ_sub_sub_sub_le (ν : Seminorm ℝ 𝔸)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (L : List (𝔸 × 𝔸 × 𝔸)) :
    ν (((expProdTaylor (n + 3) (L.map fun p ↦ p.1 + p.2.1 + p.2.2) -
            expProdTaylor (n + 2) (L.map fun p ↦ p.1 + p.2.1 + p.2.2)) -
          (expProdTaylor (n + 3) (L.map fun p ↦ p.1 + p.2.1) -
            expProdTaylor (n + 2) (L.map fun p ↦ p.1 + p.2.1))) -
        ((expProdTaylor (n + 3) (L.map fun p ↦ p.1 + p.2.2) -
            expProdTaylor (n + 2) (L.map fun p ↦ p.1 + p.2.2)) -
          (expProdTaylor (n + 3) (L.map Prod.fst) - expProdTaylor (n + 2) (L.map Prod.fst)))) ≤
      (L.map fun p ↦ ν p.2.1).sum * (L.map fun p ↦ ‖p.2.2‖).sum *
        ((L.map fun p ↦ ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖).sum ^ n / n.factorial) := by
  induction L generalizing n with
  | nil => simp
  | cons p L ih =>
    have hσ0 : ∀ f : 𝔸 × 𝔸 × 𝔸 → ℝ, (∀ q, 0 ≤ f q) → 0 ≤ (L.map f).sum := fun f hf ↦
      sum_nonneg fun _ hx ↦ by obtain ⟨q, _, rfl⟩ := mem_map.1 hx; exact hf q
    have hρ : ∀ (f : 𝔸 × 𝔸 × 𝔸 → ℝ), (∀ q, 0 ≤ f q) →
        (∀ q, f q ≤ ‖q.1‖ + ‖q.2.1‖ + ‖q.2.2‖) → ∀ m,
        (L.map f).sum ^ m / m.factorial ≤
          (L.map fun q ↦ ‖q.1‖ + ‖q.2.1‖ + ‖q.2.2‖).sum ^ m / m.factorial := fun f hf0 hf m ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (hσ0 f hf0)
        (List.sum_le_sum fun q _ ↦ hf q) m) (Nat.cast_nonneg _)
    have hs₃ : (L.map fun q ↦ q.1 + q.2.1 + q.2.2).sum =
        (L.map fun q ↦ q.1 + q.2.1).sum + (L.map fun q ↦ q.2.2).sum := sum_map_add
    have hs₂ : (L.map fun q ↦ q.1 + q.2.2).sum =
        (L.map Prod.fst).sum + (L.map fun q ↦ q.2.2).sum := sum_map_add
    simp only [map_cons, sum_cons]
    refine seminorm_expProdTaylor_succ_sub_sub_sub_cons_le ν hl hr n p.1 p.2.1 p.2.2 _ _ _ _
      (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ih
    · refine (norm_expProdTaylor_succ_sub_le m _).trans ?_
      rw [map_map]
      exact hρ _ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add₃_le) m
    · have h := seminorm_expProdTaylor_succ_sub_sub_le (normSeminorm ℝ 𝔸) norm_mul_le
        norm_mul_le m (L.map fun q ↦ (q.1 + q.2.1, q.2.2))
      simp only [map_map, Function.comp_def, coe_normSeminorm] at h ⊢
      exact h.trans (mul_le_mul_of_nonneg_left (hρ _ (fun _ ↦ by positivity)
        (fun q ↦ by linarith [norm_add_le q.1 q.2.1]) m) (hσ0 _ fun _ ↦ norm_nonneg _))
    · have h := seminorm_expProdTaylor_succ_sub_sub_le ν hl hr m
        (L.map fun q ↦ (q.1 + q.2.2, q.2.1))
      simp only [map_map, Function.comp_def] at h ⊢
      have e₁ : (L.map fun q : 𝔸 × 𝔸 × 𝔸 ↦ q.1 + q.2.2 + q.2.1) =
          L.map fun q ↦ q.1 + q.2.1 + q.2.2 := map_congr_left fun q _ ↦ add_right_comm _ _ _
      rw [e₁] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hρ _ (fun _ ↦ by positivity)
        (fun q ↦ by linarith [norm_add_le q.1 q.2.2]) m) (hσ0 _ fun _ ↦ apply_nonneg ν _))
    · rw [hs₃, hs₂]
      abel

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The Taylor polynomial `T_n` of a product of exponentials of a list of `C^k` maps
`fᵢ : E → 𝔸` is `C^k` in `v`, over any field `𝕜` over which `𝔸` is a normed algebra (over `ℂ`:
holomorphic in `v` for holomorphic `fᵢ`). -/
theorem contDiff_expProdTaylor_family {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 𝔸] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {k : WithTop ℕ∞} (n : ℕ) {L : List (E → 𝔸)} (hL : ∀ f ∈ L, ContDiff 𝕜 k f) :
    ContDiff 𝕜 k fun v ↦ expProdTaylor n (L.map (· v)) := by
  induction L generalizing n with
  | nil => simpa using contDiff_const
  | cons f L ih =>
    simp only [map_cons, expProdTaylor_cons, Algebra.smul_def, mul_assoc]
    refine ContDiff.sum fun j _ ↦ ?_
    exact contDiff_const.mul (((hL f (by simp)).pow j).mul
      (ih (n - j) fun g hg ↦ hL g (by simp [hg])))

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The Taylor polynomial `T_n` of a product of exponentials of a list of continuous linear
maps `ℓᵢ : E →L[𝕜] 𝔸` is `C^k` in `w` (`contDiff_expProdTaylor_family`). -/
theorem contDiff_expProdTaylor_clm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 𝔸]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {k : WithTop ℕ∞} (n : ℕ)
    (L : List (E →L[𝕜] 𝔸)) :
    ContDiff 𝕜 k fun w : E ↦ expProdTaylor n (L.map (· w)) := by
  have h := contDiff_expProdTaylor_family (k := k) n
    (L := L.map fun ℓ : E →L[𝕜] 𝔸 ↦ (ℓ : E → 𝔸)) fun f hf ↦ by
      obtain ⟨ℓ, -, rfl⟩ := mem_map.1 hf
      exact ℓ.contDiff
  simpa only [map_map, Function.comp_def] using h

omit [NormOneClass 𝔸] in
/-- The Taylor remainder `∏ exp - T_n` of a list of `C^k` maps `fᵢ : E → 𝔸` is `C^k` in `v`
(the `C^k` form of `differentiable_prod_exp_sub_expProdTaylor_family`), over `𝕜 = ℝ` or `ℂ`
(`RCLike`; over `ℂ`: holomorphic in `v` for holomorphic `fᵢ`). -/
theorem contDiff_prod_exp_sub_expProdTaylor_family {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 𝔸]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {k : WithTop ℕ∞} (n : ℕ)
    {L : List (E → 𝔸)} (hL : ∀ f ∈ L, ContDiff 𝕜 k f) :
    ContDiff 𝕜 k fun v ↦ ((L.map (· v)).map exp).prod - expProdTaylor n (L.map (· v)) := by
  have hexp : ContDiff 𝕜 k (exp : 𝔸 → 𝔸) :=
    contDiff_iff_contDiffAt.2 fun x ↦ (exp_analytic (𝕂 := 𝕜) x).contDiffAt
  refine ContDiff.sub ?_ (contDiff_expProdTaylor_family n hL)
  induction L with
  | nil => simpa using contDiff_const
  | cons f L ih =>
    simp only [map_cons, prod_cons]
    exact (hexp.comp (hL f (by simp))).mul (ih fun g hg ↦ hL g (by simp [hg]))

omit [NormOneClass 𝔸] in
/-- The Taylor remainder `∏ exp - T_n` of a list of continuous linear maps `ℓᵢ : E →L[𝕜] 𝔸` is
`C^k` in `w` (`contDiff_prod_exp_sub_expProdTaylor_family`). -/
theorem contDiff_prod_exp_sub_expProdTaylor_clm {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 𝔸]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {k : WithTop ℕ∞} (n : ℕ)
    (L : List (E →L[𝕜] 𝔸)) :
    ContDiff 𝕜 k fun w : E ↦ ((L.map (· w)).map exp).prod - expProdTaylor n (L.map (· w)) := by
  have h := contDiff_prod_exp_sub_expProdTaylor_family (k := k) n
    (L := L.map fun ℓ : E →L[𝕜] 𝔸 ↦ (ℓ : E → 𝔸)) fun f hf ↦ by
      obtain ⟨ℓ, -, rfl⟩ := mem_map.1 hf
      exact ℓ.contDiff
  simpa only [map_map, Function.comp_def] using h

/-- **The second derivative of the Taylor remainder of a product of exponentials of linear maps,
in a seminorm**: for continuous linear maps `ℓᵢ : E →L[ℝ] 𝔸` and a continuous seminorm `ν` with
`ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, `F(w) = R_{n+2}(ℓ₁ w, …, ℓ_m w)` satisfies
`ν (D²F(v)[k][h]) ≤ (∑ ν (ℓᵢ h)) (∑ ‖ℓᵢ k‖) (e^a - ∑_{j<n} a^j/j!)`, `a = ∑ ‖ℓᵢ v‖`. -/
theorem seminorm_fderiv_fderiv_prod_exp_sub_expProdTaylor_clm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (L : List (E →L[ℝ] 𝔸)) (v h k : E) :
    ν (fderiv ℝ (fderiv ℝ fun w : E ↦ ((L.map (· w)).map exp).prod -
        expProdTaylor (n + 2) (L.map (· w))) v k h) ≤
      (L.map fun ℓ ↦ ν (ℓ h)).sum * (L.map fun ℓ ↦ ‖ℓ k‖).sum *
        (Real.exp (L.map fun ℓ ↦ ‖ℓ v‖).sum -
          ∑ j ∈ Finset.range n, (L.map fun ℓ ↦ ‖ℓ v‖).sum ^ j / j.factorial) := by
  have hC := contDiff_prod_exp_sub_expProdTaylor_clm (k := 2) (n + 2) L
  have hD := hC.differentiable (by norm_num)
  have hD2 := (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v
  refine (hD.seminorm_fderiv_fderiv_apply_le_of_le hD2 h k hν
    (Φ := fun s t ↦ (L.map fun ℓ ↦ ν (ℓ h)).sum * (L.map fun ℓ ↦ ‖ℓ k‖).sum *
      (Real.exp ((L.map fun ℓ ↦ ‖ℓ v‖).sum + s * (L.map fun ℓ ↦ ‖ℓ h‖).sum +
          t * (L.map fun ℓ ↦ ‖ℓ k‖).sum) -
        ∑ j ∈ Finset.range n, ((L.map fun ℓ ↦ ‖ℓ v‖).sum + s * (L.map fun ℓ ↦ ‖ℓ h‖).sum +
          t * (L.map fun ℓ ↦ ‖ℓ k‖).sum) ^ j / j.factorial)) ?_ ?_ ?_).trans_eq ?_
  · exact fun t ↦ Continuous.continuousAt (continuous_const.mul
      ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop)))
  · exact Continuous.continuousAt (continuous_const.mul
      ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop)))
  · intro s hs t ht
    have hΔ := seminorm_prod_exp_sub_expProdTaylor_sub_sub_le ν hν hl hr n
      (L.map fun ℓ ↦ (ℓ v, s • ℓ h, t • ℓ k))
    simp only [map_map, Function.comp_def, norm_smul, map_smul_eq_mul,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, sum_map_add, sum_map_mul_left] at hΔ
    simp only [map_add, map_smul, map_map, Function.comp_def]
    refine hΔ.trans_eq ?_
    ring
  · simp only [zero_mul, add_zero]

omit [CompleteSpace 𝔸] in
/-- **The second derivative of a homogeneous part of a product of exponentials of linear maps,
in a seminorm**: for continuous linear maps `ℓᵢ : E →L[ℝ] 𝔸` and a continuous seminorm `ν` with
`ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, the part `F(w) = P_{n+2}(ℓ₁ w, …, ℓ_m w)` of total
degree `n + 2`, `P_{n+2} = T_{n+3} - T_{n+2}`, satisfies
`ν (D²F(v)[k][h]) ≤ (∑ ν (ℓᵢ h)) (∑ ‖ℓᵢ k‖) a^n/n!`, `a = ∑ ‖ℓᵢ v‖`
(`seminorm_expProdTaylor_succ_sub_sub_sub_le` on the second differences). -/
theorem seminorm_fderiv_fderiv_expProdTaylor_succ_sub_clm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Seminorm ℝ 𝔸) (hν : Continuous ν)
    (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ)
    (L : List (E →L[ℝ] 𝔸)) (v h k : E) :
    ν (fderiv ℝ (fderiv ℝ fun w : E ↦ expProdTaylor (n + 3) (L.map (· w)) -
        expProdTaylor (n + 2) (L.map (· w))) v k h) ≤
      (L.map fun ℓ ↦ ν (ℓ h)).sum * (L.map fun ℓ ↦ ‖ℓ k‖).sum *
        ((L.map fun ℓ ↦ ‖ℓ v‖).sum ^ n / n.factorial) := by
  have hC : ContDiff ℝ 2 fun w : E ↦ expProdTaylor (n + 3) (L.map (· w)) -
      expProdTaylor (n + 2) (L.map (· w)) :=
    (contDiff_expProdTaylor_clm (n + 3) L).sub (contDiff_expProdTaylor_clm (n + 2) L)
  have hD := hC.differentiable (by norm_num)
  have hD2 := (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v
  refine (hD.seminorm_fderiv_fderiv_apply_le_of_le hD2 h k hν
    (Φ := fun s t ↦ (L.map fun ℓ ↦ ν (ℓ h)).sum * (L.map fun ℓ ↦ ‖ℓ k‖).sum *
      (((L.map fun ℓ ↦ ‖ℓ v‖).sum + s * (L.map fun ℓ ↦ ‖ℓ h‖).sum +
          t * (L.map fun ℓ ↦ ‖ℓ k‖).sum) ^ n / n.factorial)) ?_ ?_ ?_).trans_eq ?_
  · exact fun t ↦ Continuous.continuousAt (continuous_const.mul
      (((continuous_const.add (continuous_id.mul continuous_const)).add
        continuous_const).pow n |>.div_const _))
  · exact Continuous.continuousAt (continuous_const.mul
      (((continuous_const.add continuous_const).add
        (continuous_id.mul continuous_const)).pow n |>.div_const _))
  · intro s hs t ht
    have hΔ := seminorm_expProdTaylor_succ_sub_sub_sub_le ν hl hr n
      (L.map fun ℓ ↦ (ℓ v, s • ℓ h, t • ℓ k))
    simp only [map_map, Function.comp_def, norm_smul, map_smul_eq_mul,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, sum_map_add, sum_map_mul_left] at hΔ
    simp only [map_add, map_smul]
    refine hΔ.trans_eq ?_
    ring
  · simp only [zero_mul, add_zero]

/-- **The second derivative of the Taylor remainder of a product of exponentials in a
seminorm**: on `Fin m → 𝔸`, for a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`,
`ν (h b) ≤ ν h ‖b‖`, `R_{n+2} = ∏ exp - T_{n+2}` satisfies
`ν (D² R_{n+2}(X)[K][H]) ≤ (∑ ν Hᵢ) (∑ ‖Kᵢ‖) (e^a - ∑_{j<n} a^j/j!)`, `a = ∑ ‖Xᵢ‖`
(`seminorm_fderiv_fderiv_prod_exp_sub_expProdTaylor_clm_le` at the coordinate projections). -/
theorem seminorm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_le (ν : Seminorm ℝ 𝔸)
    (hν : Continuous ν) (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) (n : ℕ) {m : ℕ} (X H K : Fin m → 𝔸) :
    ν (fderiv ℝ (fderiv ℝ fun Y : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (Y i)).prod -
        expProdTaylor (n + 2) (ofFn Y)) X K H) ≤
      (∑ i, ν (H i)) * (∑ i, ‖K i‖) * (Real.exp (∑ i, ‖X i‖) -
        ∑ j ∈ Finset.range n, (∑ i, ‖X i‖) ^ j / j.factorial) := by
  have h := seminorm_fderiv_fderiv_prod_exp_sub_expProdTaylor_clm_le ν hν hl hr n
    (ofFn fun i : Fin m ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ 𝔸) i) X H K
  simp only [map_ofFn, Function.comp_def, ContinuousLinearMap.proj_apply, sum_ofFn] at h
  exact h

/-- **The quartic remainder of a product of exponentials, two marked directions, in a
seminorm** (research note rs103 (5.1)): on `Fin m → 𝔸`, `R₄ = ∏ exp - T₄` satisfies
`ν (D² R₄(X)[K][H]) ≤ (∑ ν Hᵢ) (∑ ‖Kᵢ‖) a² e^a / 2`, `a = ∑ ‖Xᵢ‖`. -/
theorem seminorm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le (ν : Seminorm ℝ 𝔸)
    (hν : Continuous ν) (hl : ∀ a h : 𝔸, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : 𝔸, ν (h * b) ≤ ν h * ‖b‖) {m : ℕ} (X H K : Fin m → 𝔸) :
    ν (fderiv ℝ (fderiv ℝ fun Y : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (Y i)).prod -
        expProdTaylor 4 (ofFn Y)) X K H) ≤
      (∑ i, ν (H i)) * (∑ i, ‖K i‖) * ((∑ i, ‖X i‖) ^ 2 * Real.exp (∑ i, ‖X i‖) / 2) := by
  refine (seminorm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_le ν hν hl hr 2 X H K).trans ?_
  have ha : 0 ≤ ∑ i, ‖X i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine mul_le_mul_of_nonneg_left ((Real.exp_sub_sum_range_le_pow_mul_exp 2 ha).trans_eq ?_)
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ apply_nonneg ν _)
      (Finset.sum_nonneg fun i _ ↦ norm_nonneg _))
  norm_num [Nat.factorial]

/-- **The quartic remainder of a product of exponentials, two marked directions**: on
`Fin m → 𝔸`, `‖D² R₄(X)[K][H]‖ ≤ (∑ ‖Hᵢ‖) (∑ ‖Kᵢ‖) a² e^a / 2`, `a = ∑ ‖Xᵢ‖`
(`seminorm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le` at `ν = ‖·‖`). -/
theorem norm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le {m : ℕ}
    (X H K : Fin m → 𝔸) :
    ‖fderiv ℝ (fderiv ℝ fun Y : Fin m → 𝔸 ↦ (ofFn fun i ↦ exp (Y i)).prod -
        expProdTaylor 4 (ofFn Y)) X K H‖ ≤
      (∑ i, ‖H i‖) * (∑ i, ‖K i‖) * ((∑ i, ‖X i‖) ^ 2 * Real.exp (∑ i, ‖X i‖) / 2) :=
  seminorm_fderiv_fderiv_prod_ofFn_exp_sub_expProdTaylor_four_le (normSeminorm ℝ 𝔸)
    continuous_norm norm_mul_le norm_mul_le X H K

end List
