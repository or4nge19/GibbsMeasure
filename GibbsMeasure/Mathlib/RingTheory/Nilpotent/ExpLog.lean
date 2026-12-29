/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# The exponential and the logarithm of a nilpotent element are inverse to each other

For a nilpotent element `n` of a `ℚ`-algebra, commutative or not, with `n ^ k = 0`, the finite
logarithmic sum `∑_{r < k} (-1)^{r+1} / r • n^r` of `1 + n` is nilpotent, its finite exponential
`IsNilpotent.exp` is `1 + n`, and the finite logarithmic sum of `IsNilpotent.exp n` is `n`. Both
identities are the formal identities `exp (log (1 + X)) = 1 + X` and `log (exp X) = X`
(`PowerSeries.subst_exp_log`, `PowerSeries.subst_log_exp_sub_one`) evaluated at `n` in the
commutative subalgebra `Algebra.adjoin ℚ {n}`: there the value of a power series at the nilpotent
`n` is the constant coefficient of the substitution of the constant series `C n`, a finite sum,
and the inclusion of the subalgebra carries `IsNilpotent.exp` (`IsNilpotent.map_exp`). No
logarithm is defined here: the statements carry the finite sums. This file owns:

* `PowerSeries.hasSubst_C_of_isNilpotent`, `PowerSeries.constantCoeff_subst_eq_sum_range`,
  `PowerSeries.constantCoeff_subst_C`: the constant series of a nilpotent element can be
  substituted, and the constant coefficient of a substitution is the finite sum
  `∑_{d < k} f_d b_0^d` when `b_0 ^ k = 0`;
* `PowerSeries.coeff_log_eq_algebraMap`: the coefficients of `log (1 + X)` without a case
  distinction (`(-1)^1 / 0 = 0` in `ℚ`);
* `PowerSeries.constantCoeff_subst_log`, `PowerSeries.constantCoeff_subst_exp`: at a series `b`
  whose constant coefficient `b₀` has `b₀ ^ k = 0`, the constant coefficients of `log (1 + X)` and
  of `exp X` evaluated at `b` are the finite logarithmic sum of `b₀` and `IsNilpotent.exp b₀`;
* `IsNilpotent.isNilpotent_sum_logCoeff_smul_pow`: the logarithmic sum is nilpotent;
* `IsNilpotent.exp_sum_logCoeff_smul_pow`: `exp (∑_{r < k} (-1)^{r+1} / r • n^r) = 1 + n`;
* `IsNilpotent.sum_logCoeff_smul_exp_sub_one_pow`:
  `∑_{r < K} (-1)^{r+1} / r • (exp n - 1)^r = n` when `(exp n - 1) ^ K = 0`.

The substitution of power series is defined over commutative rings: the `PowerSeries` statements
are over a commutative ring, the `IsNilpotent` statements over any ring.
-/

@[expose] public section

open Finset

namespace PowerSeries

variable {A : Type*} [CommRing A]

/-- **The constant series of a nilpotent element can be substituted** into a power series. -/
theorem hasSubst_C_of_isNilpotent {n : A} (hn : IsNilpotent n) : HasSubst (C n : A⟦X⟧) := by
  change IsNilpotent (constantCoeff (C n : A⟦X⟧))
  rw [constantCoeff_C]
  exact hn

/-- **The constant coefficient of a substitution is a finite sum**: if the constant coefficient
`b_0` of `b` satisfies `b_0 ^ k = 0`, the constant coefficient of `f (b)` is
`∑_{d < k} f_d b_0^d`. -/
theorem constantCoeff_subst_eq_sum_range (f : A⟦X⟧) {b : A⟦X⟧} {k : ℕ}
    (hk : constantCoeff b ^ k = 0) :
    constantCoeff (subst b f) = ∑ d ∈ range k, coeff d f * constantCoeff b ^ d := by
  have hb : HasSubst b := ⟨k, hk⟩
  refine (constantCoeff_subst hb f).trans
    ((finsum_eq_sum_of_support_subset _ (s := range k) ?_).trans
      (Finset.sum_congr rfl fun d _ ↦ ?_))
  · intro d hd
    rw [coe_range, Set.mem_Iio]
    by_contra hdk
    have h0 : MvPowerSeries.constantCoeff (b ^ d) = 0 := by
      rw [map_pow]
      exact pow_eq_zero_of_le (not_lt.1 hdk) hk
    exact Function.mem_support.1 hd
      ((congrArg (fun y ↦ coeff d f • y) h0).trans (smul_zero _))
  · change coeff d f * constantCoeff (b ^ d) = coeff d f * constantCoeff b ^ d
    rw [map_pow]

/-- **The value of a power series at a nilpotent element**, as the constant coefficient of the
substitution of the constant series: for `n ^ k = 0` it is `∑_{d < k} f_d n^d`. -/
theorem constantCoeff_subst_C (f : A⟦X⟧) {n : A} {k : ℕ} (hk : n ^ k = 0) :
    constantCoeff (subst (C n : A⟦X⟧) f) = ∑ d ∈ range k, coeff d f * n ^ d :=
  (constantCoeff_subst_eq_sum_range f (b := C n) (k := k)
    (by rw [constantCoeff_C]; exact hk)).trans
    (Finset.sum_congr rfl fun d _ ↦ by rw [constantCoeff_C])

variable [Algebra ℚ A]

/-- **The coefficients of `log (1 + X)`** without a case distinction: the coefficient of `X^r`
is the image of `(-1)^{r+1} / r`, which is `0` at `r = 0`. -/
theorem coeff_log_eq_algebraMap (r : ℕ) :
    coeff r (log A) = algebraMap ℚ A ((-1) ^ (r + 1) / r) := by
  rw [coeff_log]
  by_cases h : r = 0
  · subst h
    simp
  · simp only [h, ↓reduceIte]

/-- **The logarithm `log (1 + X)` at a series with nilpotent constant coefficient**: if
`b₀ ^ k = 0` for the constant coefficient `b₀` of `b`, the constant coefficient of `log (1 + X)`
evaluated at `b` is `∑_{r < k} (-1)^{r+1} / r • b₀^r`. -/
theorem constantCoeff_subst_log {b : A⟦X⟧} {k : ℕ} (hk : constantCoeff b ^ k = 0) :
    constantCoeff (subst b (log A)) =
      ∑ r ∈ range k, ((-1) ^ (r + 1) / r : ℚ) • constantCoeff b ^ r :=
  (constantCoeff_subst_eq_sum_range (log A) hk).trans
    (Finset.sum_congr rfl fun r _ ↦ by rw [coeff_log_eq_algebraMap, Algebra.smul_def])

/-- **The exponential at a series with nilpotent constant coefficient**: if `b₀ ^ k = 0` for the
constant coefficient `b₀` of `b`, the constant coefficient of `exp X` evaluated at `b` is the
finite exponential `IsNilpotent.exp b₀`. -/
theorem constantCoeff_subst_exp {b : A⟦X⟧} {k : ℕ} (hk : constantCoeff b ^ k = 0) :
    constantCoeff (subst b (exp A)) = IsNilpotent.exp (constantCoeff b) := by
  rw [IsNilpotent.exp_eq_sum hk]
  exact (constantCoeff_subst_eq_sum_range (exp A) hk).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [coeff_exp, Algebra.smul_def, one_div])

end PowerSeries

namespace IsNilpotent

open scoped IsMulCommutative

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- **The finite logarithmic sum of `1 + n` is nilpotent** for a nilpotent `n`. -/
theorem isNilpotent_sum_logCoeff_smul_pow {n : A} (hn : IsNilpotent n) (k : ℕ) :
    IsNilpotent (∑ r ∈ range k, ((-1) ^ (r + 1) / r : ℚ) • n ^ r) := by
  refine Commute.isNilpotent_sum (fun r _ ↦ ?_) fun i j _ _ ↦
    ((Commute.pow_pow_self n i j).smul_left _).smul_right _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact (hn.pow_of_pos hr.ne').smul _

/-- **The exponential of the logarithm of `1 + n`**: for `n ^ k = 0` in a `ℚ`-algebra,
commutative or not, the finite exponential of the finite logarithmic sum
`∑_{r < k} (-1)^{r+1} / r • n^r` is `1 + n`. -/
theorem exp_sum_logCoeff_smul_pow {n : A} {k : ℕ} (hk : n ^ k = 0) :
    IsNilpotent.exp (∑ r ∈ range k, ((-1) ^ (r + 1) / r : ℚ) • n ^ r) = 1 + n := by
  let S := Algebra.adjoin ℚ ({n} : Set A)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin_singleton ℚ n
  let m : S := ⟨n, Algebra.self_mem_adjoin_singleton ℚ n⟩
  have hm : m ^ k = 0 := Subtype.ext (by simpa [m] using hk)
  have hc : PowerSeries.HasSubst (PowerSeries.C m : PowerSeries S) :=
    PowerSeries.hasSubst_C_of_isNilpotent ⟨k, hm⟩
  have hone : PowerSeries.subst (R := S) (PowerSeries.C m : PowerSeries S)
      (1 : PowerSeries S) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hc (R := S), map_one]
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.subst (PowerSeries.C m : PowerSeries S) (PowerSeries.log S)) =
      ∑ r ∈ range k, ((-1) ^ (r + 1) / r : ℚ) • m ^ r := by
    have h := PowerSeries.constantCoeff_subst_log (b := (PowerSeries.C m : PowerSeries S))
      (k := k) (by rw [PowerSeries.constantCoeff_C]; exact hm)
    rwa [PowerSeries.constantCoeff_C] at h
  obtain ⟨K, hK⟩ := isNilpotent_sum_logCoeff_smul_pow (⟨k, hm⟩ : IsNilpotent m) k
  have h3 := congrArg (PowerSeries.subst (R := S) (PowerSeries.C m : PowerSeries S))
    (PowerSeries.subst_exp_log S)
  rw [PowerSeries.subst_comp_subst_apply (R := S) (PowerSeries.HasSubst.log (A := S)) hc
      (PowerSeries.exp S), PowerSeries.subst_add (R := S) hc, PowerSeries.subst_X (R := S) hc,
    hone] at h3
  have h2 := PowerSeries.constantCoeff_subst_exp
    (b := PowerSeries.subst (PowerSeries.C m : PowerSeries S) (PowerSeries.log S)) (k := K)
    (by rw [h1]; exact hK)
  have h4 := congrArg (PowerSeries.constantCoeff (R := S)) h3
  rw [map_add, map_one, PowerSeries.constantCoeff_C, h2, h1] at h4
  have h5 := congrArg S.val h4
  rw [map_exp (isNilpotent_sum_logCoeff_smul_pow (⟨k, hm⟩ : IsNilpotent m) k) S.val] at h5
  simpa [m] using h5

/-- **The logarithm of the exponential of a nilpotent element**: for `n ^ k = 0` in a
`ℚ`-algebra, commutative or not, and `(exp n - 1) ^ K = 0`, the finite logarithmic sum
`∑_{r < K} (-1)^{r+1} / r • (exp n - 1)^r` of the finite exponential of `n` is `n`. -/
theorem sum_logCoeff_smul_exp_sub_one_pow {n : A} {k K : ℕ} (hk : n ^ k = 0)
    (hK : (IsNilpotent.exp n - 1) ^ K = 0) :
    ∑ r ∈ range K, ((-1) ^ (r + 1) / r : ℚ) • (IsNilpotent.exp n - 1) ^ r = n := by
  let S := Algebra.adjoin ℚ ({n} : Set A)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin_singleton ℚ n
  let m : S := ⟨n, Algebra.self_mem_adjoin_singleton ℚ n⟩
  have hm : m ^ k = 0 := Subtype.ext (by simpa [m] using hk)
  have hexp : ((IsNilpotent.exp m : S) : A) = IsNilpotent.exp n := map_exp ⟨k, hm⟩ S.val
  have hKm : (IsNilpotent.exp m - 1) ^ K = 0 := Subtype.ext (by simpa [hexp] using hK)
  have hc : PowerSeries.HasSubst (PowerSeries.C m : PowerSeries S) :=
    PowerSeries.hasSubst_C_of_isNilpotent ⟨k, hm⟩
  have hone : PowerSeries.subst (R := S) (PowerSeries.C m : PowerSeries S)
      (1 : PowerSeries S) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hc (R := S), map_one]
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.subst (PowerSeries.C m : PowerSeries S) (PowerSeries.exp S - 1)) =
      IsNilpotent.exp m - 1 := by
    have h := PowerSeries.constantCoeff_subst_exp (b := (PowerSeries.C m : PowerSeries S))
      (k := k) (by rw [PowerSeries.constantCoeff_C]; exact hm)
    rw [PowerSeries.constantCoeff_C] at h
    rw [PowerSeries.subst_sub (R := S) hc, hone, map_sub, map_one, h]
  have h3 := congrArg (PowerSeries.subst (R := S) (PowerSeries.C m : PowerSeries S))
    (PowerSeries.subst_log_exp_sub_one S)
  rw [PowerSeries.subst_comp_subst_apply (R := S) (PowerSeries.HasSubst.exp_sub_one (A := S)) hc
      (PowerSeries.log S), PowerSeries.subst_X (R := S) hc] at h3
  have h2 := PowerSeries.constantCoeff_subst_log
    (b := PowerSeries.subst (PowerSeries.C m : PowerSeries S) (PowerSeries.exp S - 1)) (k := K)
    (by rw [h1]; exact hKm)
  have h4 := congrArg (PowerSeries.constantCoeff (R := S)) h3
  rw [PowerSeries.constantCoeff_C, h2, h1] at h4
  have h5 := congrArg S.val h4
  simpa [m, hexp] using h5

end IsNilpotent

/-! ### Axiom guards -/

/-- info:
'IsNilpotent.exp_sum_logCoeff_smul_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsNilpotent.exp_sum_logCoeff_smul_pow

/-- info:
'IsNilpotent.sum_logCoeff_smul_exp_sub_one_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsNilpotent.sum_logCoeff_smul_exp_sub_one_pow
