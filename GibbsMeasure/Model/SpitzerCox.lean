/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.BoundaryLawLimits
public import GibbsMeasure.Mathlib.Data.ENNReal.DivRatio
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.OneSubPow
public import GibbsMeasure.Mathlib.MeasureTheory.Function.CompleteConvergence
public import GibbsMeasure.Mathlib.Probability.Distributions.Poisson.Convergence
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Real.Cardinality

/-!
# Georgii §11.2: the Spitzer–Cox example of phase transition

State space `E = ℤ₊ = ℕ`, sites `ℤ`. Fix `0 < p < 1` and put `q = 1 - p`. Georgii's matrix
(11.26)–(11.27) is

`Q(x, ·) = ℓ(x, p, ·) ∗ 𝔭(q, ·)`,  `Q(x, y) = ∑_{k ≤ x ∧ y} ℓ(x, p, k) 𝔭(q, y - k)`,

the transition matrix of a population in which every individual survives with probability `p` and
an independent `Poisson(q)` number of immigrants is added. Here `ℓ(n, p, k)` (11.20) is the
binomial and `𝔭(a, k)` (11.21) the Poisson weight.

Georgii's two-parameter family of boundary laws (11.29) is `ℓ^u_i(x) = 𝔭(1 + u p^i, x)`,
`r^v_i(x) = 𝔭(1 + v p^{-i}, x)/α(x)` with `α = 𝔭(1, ·)`, normalised by `ℓ^u_i r^v_i = e^{uv}`.
Since `α = 𝔭(1, ·)` the right vectors have the closed form `r^v_i(x) = e^{-v p^{-i}}(1 + v
p^{-i})^x`, and the whole family is handled here by generating functions: the generating function
of `Q(x, ·)` is `(1 - p + p z)^x e^{(1-p)(z-1)}` (`tsum_matrixReal_mul_pow`, from the binomial and
Poisson generating functions), which evaluated at `z = 1 + v p^{-i}` gives `Q r^v_i = r^v_{i-1}`,
while `ℓ^u_i Q = ℓ^u_{i+1}` is Georgii (11.25) followed by (11.24). The one-site marginals are
`μ^{u,v}(σ_i = ·) = 𝔭((1 + u p^i)(1 + v p^{-i}), ·)`, Georgii (11.30); they depend on `i` unless
`u = v = 0`, and they determine `(u, v)`, so the `μ^{u,v}` are pairwise distinct and `𝒢(γ^Q)` is
uncountable.

The power formula **(11.32)** `Q^n(x, ·) = ℓ(x, p^n, ·) ∗ 𝔭(1 - p^n, ·)` is
`matrix_pow_apply_singleton`, proved by Georgii's induction: (11.22) splits the thinning of the
survivors and the immigrants of the previous step, (11.25) thins the Poisson part, (11.23)
composes the two binomial thinnings and (11.24) merges the two Poisson parts. Together with the
Poisson convergence theorem (`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul`,
`GibbsMeasure/Mathlib/Probability/Distributions/Poisson/Convergence.lean`) it gives the *limit*
half of Step 1 of the proof of Theorem (11.31): `Q^{m_n}(x_n, ·) → 𝔭(1 + a, ·)` whenever
`m_n → ∞` and `x_n p^{m_n} → a` (`tendsto_matrix_pow_apply_singleton`), hence
`Q^{n+i}(x_n, ·) → ℓ^u_i` whenever `x_n p^n → u`
(`tendsto_matrix_pow_apply_singleton_entrance`).

**Step 1 of the proof of Theorem (11.31) is proved in full**
(`exists_tendsto_matrix_pow_apply_singleton_of_tendsto_ratio`): if
`c = lim_n Q^{n-1}(x_n, 0)/Q^n(x_n, 0)` exists and is positive, then `u = lim_n x_n p^n` exists
and `Q^{n+i}(x_n, ·) → ℓ^u_i` for every `i`. Georgii's estimate
`Q^{n-1}(x_n,0)/Q^n(x_n,0) ≤ e · exp[-x_n p^{n-1}(1 - p)]`
(`toReal_matrix_pow_apply_zero_div_le`, using `matrix_pow_apply_zero`) bounds `(x_n p^n)`, and
`c = ℓ^u_{-1}(0)/ℓ^u_0(0) = exp(-u(1-p)/p)` pins down the unique cluster point.

**Theorem (11.31) is proved through Step 4**: `ex 𝒢(γ^Q) = {μ^{u,v} : u, v ≥ 0}`
(`extremePoints_G_eq_range_chain`), and the limits `U = lim_{i → -∞} σ_i p^{-i}`,
`V = lim_{i → ∞} σ_i p^i` exist `μ`-almost surely for *every* `μ ∈ 𝒢(γ^Q)`
(`measure_existsLimits_eq_one_of_mem_G`). The four steps:

* **Step 1** as above.
* **Step 2** (`exists_eq_chain_of_mem_extremePoints`): every `μ ∈ ex 𝒢(Q)` is some `μ^{u,v}`.
  Theorem (11.9)(c) in the quantitative form
  `MeasureTheory.GibbsMeasure.Markov.exists_isBoundaryLaw_and_tendsto_of_mem_extremePoints`
  (`GibbsMeasure/Model/BoundaryLawLimits.lean`) supplies the representing boundary law together
  with the two sequences; Step 1 converts the left sequence into `u`, and the reversibility
  (11.28) of `α = 𝔭(1, ·)` extended to all powers (`ofReal_poissonWeight_one_mul_matrix_pow_comm`)
  converts the right limits into left limits, giving `v`. The consistency equations propagate
  `ℓ_i = c₁ ℓ^u_i` (`i < 0`) and `r_i = c₂ r^v_i` (`i > 0`) to all `i`, and `ℓ_0 r_0 = 1`
  normalises `c₁c₂`.
* **Step 3** (`tendsto_atBot_ae_chain`, `tendsto_atTop_ae_chain`, `chain_limitEvent`):
  `μ^{u,v}(U = u, V = v) = 1`, by Chebyshev's inequality for the Poisson weights
  (`tsum_indicator_ofReal_poissonWeight_le`, from the Poisson mean and variance
  `hasSum_natCast_mul_poissonWeight`, `hasSum_sq_sub_mul_poissonWeight`) and Borel–Cantelli
  (`MeasureTheory.ae_eventually_notMem`).
* **Step 4** (`chain_mem_extremePoints_G`): each `μ^{u,v}` is extreme, because its extreme
  decomposition (7.26) is carried by the extreme points charging `{U = u, V = v}`, and by Steps 2
  and 3 the only candidate is `μ^{u,v}` itself.

The **parametrised representation** `μ = ∫_{[0,∞[²} μ^{u,v} m(du, dv)` completes the theorem
(`join_map_chainFamily_limitLaw`, `measure_eq_lintegral_chainFamily`). Georgii's index set
`[0, ∞[²` is `ℝ≥0 × ℝ≥0`; `chainFamily` is the family `(u, v) ↦ μ^{u,v}` on it and is measurable
(`measurable_chainFamily`), because by (11.10) its value on a centred interval cylinder is
`ℓ^u_a(σ_a) Q(σ_a, σ_{a+1}) ⋯ e^{-uv} r^v_b(σ_b)`, jointly continuous in `(u, v)`. The measure `m`
is `limitLaw p μ = μ.map (U, V)` — by definition the law of `(U, V)` — and Georgii's Step 4 says
it is the image `φ(w_μ)` of the weight of the extreme decomposition (7.26)
(`limitLaw_eq_map_paramOf`) under `φ(ν) = (ν(U), ν(V))` (`paramOf`, the measurable form of
Georgii's `φ(ν) = (lim_i ν(σ_i) p^{-i}, lim_i ν(σ_i) p^i)`; the two agree on `ex 𝒢(Q)` by (11.30)).
`m` is moreover the *unique* measure on `[0, ∞[²` representing `μ` in this way
(`eq_limitLaw_of_join_map_chainFamily_eq`), which Georgii does not note.

Georgii's remark in the same paragraph, that `μ^{0,0}` is the **only tempered** element of
`𝒢(Q)` — `sup_{i ≠ 0} μ(σ_i)|i|^{-r} < ∞` for some `r ≥ 1` (`IsTempered`) — is
`isTempered_iff_eq_chainFamily_zero`. It follows from the representation and the one-site means
(11.30): `μ(σ_i) = ∫ (1 + u p^i)(1 + v p^{-i}) m(du, dv)` is at least `p^i ∫ u m(du)` and at
least `p^{-i} ∫ v m(dv)`, and `p^{-n}` outgrows every polynomial, so a tempered `μ` has
`∫ u m(du) = ∫ v m(dv) = 0`, i.e. `m = δ_{(0,0)}`.

**Corollary (11.33)** — the characterisation of the Markov chains in `𝒢(Q)` — is
`GibbsMeasure/Model/SpitzerCoxMarkovChains.lean`.

## Main declarations

* `binomialWeight`, `poissonWeight` — **Georgii (11.20), (11.21)**, tied to Mathlib's
  `ProbabilityTheory.binomial` and `ProbabilityTheory.poissonMeasure` by
  `binomialWeight_eq_binomial_real`, `poissonWeight_eq_poissonMeasure_real` and
  `poissonWeight_eq_poissonMeasure_real_toNNReal`.
* `sum_binomialWeight_mul_binomialWeight` — **Georgii (11.22)**, `ℓ(m,p,·) ∗ ℓ(n,p,·)
  = ℓ(m+n,p,·)` (Vandermonde).
* `hasSum_binomialWeight_mul_binomialWeight`, `sum_binomialWeight_mul_binomialWeight_left` —
  **Georgii (11.23)**, `∑_k ℓ(n,p₁,k) ℓ(k,p₂,·) = ℓ(n,p₁p₂,·)`.
* `sum_poissonWeight_mul_poissonWeight` — **Georgii (11.24)**, `𝔭(a,·) ∗ 𝔭(b,·) = 𝔭(a+b,·)`.
* `hasSum_poissonWeight_mul_binomialWeight` — **Georgii (11.25)**,
  `∑_x 𝔭(a, x) ℓ(x, p, ·) = 𝔭(a p, ·)`.
* `hasSum_binomialWeight_mul_pow`, `hasSum_poissonWeight_mul_pow`, `tsum_matrixReal_mul_pow` —
  the generating functions `(1 - p + pz)^n`, `e^{a(z-1)}` and `(1 - p + pz)^x e^{(1-p)(z-1)}`.
* `matrixReal`, `matrix` — **Georgii (11.26)–(11.27)**; `matrixReal_pos`, `tsum_matrixReal`
  (positive and stochastic), `isTransferMatrix` (Georgii (11.1)).
* `binomialPoissonWeight`, `matrix_pow_apply_singleton` — **Georgii (11.32)**,
  `Q^n(x, ·) = ℓ(x, p^n, ·) ∗ 𝔭(1 - p^n, ·)`; `matrix_pow_apply_zero` is its value at `y = 0`.
* `tendsto_matrix_pow_apply_singleton`, `tendsto_matrix_pow_apply_singleton_entrance`,
  `exists_tendsto_mul_pow_of_tendsto_ratio`,
  `exists_tendsto_matrix_pow_apply_singleton_of_tendsto_ratio` — **Georgii Theorem (11.31),
  Step 1**: `x_n p^n → u` implies `Q^{n+i}(x_n, ·) → ℓ^u_i`, and a positive limit of the ratios
  `Q^{n-1}(x_n, 0)/Q^n(x_n, 0)` forces `x_n p^n` to converge.
* `hasSum_natCast_mul_poissonWeight`, `hasSum_natCast_mul_sub_one_mul_poissonWeight`,
  `hasSum_sq_sub_mul_poissonWeight`, `tsum_indicator_ofReal_poissonWeight_le` — the mean, the
  second factorial moment and the variance of `𝔭(a, ·)`, and Chebyshev's inequality for it.
* `poissonWeight_one_mul_matrixReal_comm` — **Georgii (11.28)**, reversibility of `α = 𝔭(1, ·)`:
  `α(x) Q(x, y) = α(y) Q(y, x)`, both sides being the symmetric sum
  `∑_{k ≤ x ∧ y} c_k q^{x-k} q^{y-k}/((x-k)!(y-k)!)` (`reversibleSummand`).
* `tsum_poissonWeight_mul_matrixReal` — `𝔭(a, ·) Q = 𝔭(a p + q, ·)`, the computation of `ℓ^u_i Q`.
* `entrance`, `isEntranceLaw`, `rightReal`, `right`, `tsum_matrixReal_mul_rightReal`,
  `tsum_poissonWeight_mul_rightReal`, `isBoundaryLaw`, `chain` — **Georgii (11.29)**: the full
  two-parameter boundary law `{ℓ^u_i, e^{-uv} r^v_i}` and its Markov chain `μ^{u,v}`.
* `chain_intervalCylinder_self` — **Georgii (11.30)**,
  `μ^{u,v}(σ_i = x) = 𝔭((1 + u p^i)(1 + v p^{-i}), x)`.
* `eq_of_chain_eq` — **Georgii, before (11.31)**: the `μ^{u,v}` are pairwise distinct.
* `ofReal_poissonWeight_one_mul_matrix_comm`, `ofReal_poissonWeight_one_mul_matrix_pow_comm` —
  **Georgii (11.28)** in `ℝ≥0∞`, for `Q` and for every power `Q^n`.
* `exists_eq_chain_of_mem_extremePoints` — **Georgii Theorem (11.31), Step 2**,
  `ex 𝒢(γ^Q) ⊆ {μ^{u,v}}`.
* `chain_preimage_singleton`, `tendsto_ae_of_forall_measure_preimage_singleton_eq`,
  `map_neg_natCast_atTop`, `tendsto_atBot_ae_chain`,
  `tendsto_atTop_ae_chain` — **Georgii Theorem (11.31), Step 3**: `μ^{u,v}`-almost surely
  `σ_i p^{-i} → u` as `i → -∞` and `σ_i p^i → v` as `i → ∞`.
* `limitEvent`, `measurableSet_limitEvent`, `chain_limitEvent`,
  `eq_of_chain_limitEvent_ne_zero`, `chain_mem_extremePoints_G` — **Georgii Theorem (11.31),
  Step 4**: `μ^{u,v}(U = u, V = v) = 1`, different parameters give disjoint limit events, and
  each `μ^{u,v}` is extreme.
* `extremePoints_G_eq_range_chain` — **Georgii Theorem (11.31)**,
  `ex 𝒢(γ^Q) = {μ^{u,v} : u, v ≥ 0}`.
* `existsLimits`, `measurableSet_existsLimits`, `measure_existsLimits_eq_one_of_mem_G` —
  **Georgii Theorem (11.31)**, the existence of `U` and `V` under every `μ ∈ 𝒢(γ^Q)`.
* `chain_congr`, `chainFamily`, `chainFamily_toNNReal`, `isGibbsMeasure_chainFamily`,
  `mem_G_chainFamily`, `chainFamily_mem_extremePoints_G`, `chainFamily_injective`,
  `continuous_rightReal`, `measurable_chainFamily` —
  **Georgii (11.29) as a measurable family on `[0, ∞[² = ℝ≥0 × ℝ≥0`**.
* `nonempty_G` — `𝒢(γ^Q) ≠ ∅`, the member `μ^{0,0}`.
* `limAtBot`, `limAtTop`, `limPair`, `measurable_limAtBot`, `measurable_limAtTop`,
  `measurable_limPair`, `limAtBot_eq_toNNReal`, `limAtTop_eq_toNNReal`, `coe_limAtBot`,
  `coe_limAtTop`, `limPair_ae_chain`,
  `map_limPair_chainFamily` — **Georgii Theorem (11.31)**, the random variables `U`, `V` and the
  law `δ_{(u,v)}` they have under `μ^{u,v}`.
* `lintegral_apply_chainFamily`, `tendsto_toReal_lintegral_apply_chainFamily_atBot`,
  `tendsto_toReal_lintegral_apply_chainFamily_atTop` — the mean `μ^{u,v}(σ_i)` and Georgii's own
  form of `φ`: `lim_{i → -∞} μ^{u,v}(σ_i) p^{-i} = u`, `lim_{i → ∞} μ^{u,v}(σ_i) p^i = v`.
* `paramOf`, `measurable_paramOf`, `paramOf_chainFamily`,
  `tendsto_toReal_lintegral_apply_of_mem_extremePoints`,
  `chainFamily_comp_paramOf_ae_weightOf` — **Georgii's `φ`** from Step 4: on `ex 𝒢(γ^Q)` it is
  Georgii's `(lim_{i → -∞} ν(σ_i) p^{-i}, lim_{i → ∞} ν(σ_i) p^i)`, and the two identities
  `φ ∘ μ^{·,·} = id`, `μ^{φ(·)} = id` (`w_μ`-a.s.).
* `limitLaw`, `limitLaw_chainFamily`, `limitLaw_add_smul`, `limitLaw_eq_map_paramOf`,
  `map_chainFamily_limitLaw`,
  `join_map_chainFamily_limitLaw`, `bind_chainFamily_limitLaw`,
  `measure_eq_lintegral_chainFamily`,
  `eq_limitLaw_of_join_map_chainFamily_eq` — **Georgii Theorem (11.31), the representation**
  `μ = ∫_{[0,∞[²} μ^{u,v} m(du, dv)` with `m` the law of `(U, V)` under `μ`, and its uniqueness.
* `not_mem_invariantG_chain`, `injective_map_shift_chain`, `infinite_extremePoints_G`,
  `not_countable_G` — **the phase transition**: `μ^{u,0}` is not shift invariant for `u > 0`, its
  translates are pairwise distinct, `ex 𝒢(γ^Q)` is infinite and `𝒢(γ^Q)` is uncountable.
* `MeasureTheory.GibbsMeasure.Markov.IsTempered`, `isTempered_of_forall_lintegral_le`,
  `ofReal_zpow_mul_lintegral_fst_limitLaw_le`, `ofReal_zpow_neg_mul_lintegral_snd_limitLaw_le`,
  `eq_zero_of_forall_ofReal_zpow_mul_le`, `eq_chainFamily_zero_of_isTempered`,
  `isTempered_chainFamily_zero`, `isTempered_iff_eq_chainFamily_zero` — **Georgii, before
  Theorem (11.31)**: `μ^{0,0}` is the only tempered element of `𝒢(γ^Q)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat unitInterval

noncomputable section

namespace MeasureTheory.GibbsMeasure.Markov.SpitzerCox

/-! ## Georgii (11.20)–(11.25): binomial and Poisson weights -/

/-- **Georgii (11.20).** The binomial weight `ℓ(n, p, k) = C(n,k) p^k (1-p)^{n-k}`; it is the
mass that Mathlib's `ProbabilityTheory.binomial` puts on `{k}`
(`binomialWeight_eq_binomial_real`). -/
def binomialWeight (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := n.choose k * p ^ k * (1 - p) ^ (n - k)

/-- **Georgii (11.21).** The Poisson weight `𝔭(a, k) = e^{-a} a^k / k!`.

For `0 ≤ a` this is the mass that Mathlib's `ProbabilityTheory.poissonMeasure` puts on `{k}`
(`poissonWeight_eq_poissonMeasure_real`, `poissonWeight_eq_poissonMeasure_real_toNNReal`), and
every fact about it below that needs a sign is taken from there. It is *not* an abbreviation for
that mass, because Mathlib's rate is an `ℝ≥0` while several of Georgii's identities are
identities of real polynomials in the rate that hold with no sign hypothesis at all:
`sum_poissonWeight_mul_poissonWeight` (11.24) for arbitrary real rates, and
`hasSum_poissonWeight_mul_binomialWeight` (11.25),
`poissonWeight_one_mul_binomialWeight_mul_poissonWeight` and
`poissonWeight_one_mul_matrixReal_comm` (11.28) for arbitrary real survival probability `p`, hence
for the possibly negative rates `a * p` and `1 - p`. -/
def poissonWeight (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * a ^ k / k !

lemma binomialWeight_eq_binomial_real (n k : ℕ) (p : I) :
    binomialWeight n p k = Bin(n, p).real {k} := (binomial_real_singleton n k p).symm

lemma poissonWeight_eq_poissonMeasure_real (a : ℝ≥0) (k : ℕ) :
    poissonWeight a k = Po(a).real {k} := (poissonMeasure_real_singleton a k).symm

section Weights

/-- **Georgii (11.21) against Mathlib, at a nonnegative real rate.** `𝔭(a, ·)` is the one-point
mass of `ProbabilityTheory.poissonMeasure` at rate `a.toNNReal`. -/
lemma poissonWeight_eq_poissonMeasure_real_toNNReal {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    poissonWeight a k = Po(a.toNNReal).real {k} := by
  rw [← poissonWeight_eq_poissonMeasure_real, Real.coe_toNNReal a ha]

lemma poissonWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ poissonWeight a k := by
  rw [poissonWeight_eq_poissonMeasure_real_toNNReal ha]; exact measureReal_nonneg

lemma poissonWeight_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < poissonWeight a k := by
  rw [poissonWeight_eq_poissonMeasure_real_toNNReal ha.le]
  exact poissonMeasure_real_singleton_pos k (Real.toNNReal_pos.2 ha)

lemma poissonWeight_zero (a : ℝ) : poissonWeight a 0 = Real.exp (-a) := by
  simp [poissonWeight]

lemma hasSum_poissonWeight {a : ℝ} (ha : 0 ≤ a) : HasSum (poissonWeight a) 1 := by
  have h := hasSum_one_poissonMeasure a.toNNReal
  rwa [Real.coe_toNNReal a ha] at h

lemma summable_poissonWeight {a : ℝ} (ha : 0 ≤ a) : Summable (poissonWeight a) :=
  (hasSum_poissonWeight ha).summable

lemma tsum_poissonWeight {a : ℝ} (ha : 0 ≤ a) : ∑' k : ℕ, poissonWeight a k = 1 :=
  (hasSum_poissonWeight ha).tsum_eq

/-- `∑_j x^j / j! = e^x`, the Poisson weights with the exponential factor removed. -/
lemma hasSum_pow_div_factorial {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun j : ℕ ↦ a ^ j / j !) (Real.exp a) := by
  have h := (hasSum_poissonWeight ha).mul_left (Real.exp a)
  rw [mul_one] at h
  refine h.congr_fun fun j ↦ ?_
  simp only [poissonWeight]
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ### Moments of the Poisson weights

Georgii's Step 3 in the proof of Theorem (11.31) uses `𝔭(a, ·)` has mean `a` and variance `a`.
Both are the standard shift-of-index computation on `∑_k a^k/k! = e^a`. -/

/-- The mean of the Poisson weights: `∑_k k 𝔭(a, k) = a`. -/
lemma hasSum_natCast_mul_poissonWeight {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * poissonWeight a k) a := by
  have h : HasSum (fun j : ℕ ↦ a * poissonWeight a j) a := by
    simpa using (hasSum_poissonWeight ha).mul_left a
  have hshift : ∀ j : ℕ, a * poissonWeight a j
      = ((j + 1 : ℕ) : ℝ) * poissonWeight a (j + 1) := by
    intro j
    have hfac : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    simp only [poissonWeight, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have h1 : HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * poissonWeight a (j + 1)) a :=
    h.congr_fun fun j ↦ (hshift j).symm
  refine (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (k : ℝ) * poissonWeight a k) 1).1 ?_
  simpa using h1

/-- The second factorial moment of the Poisson weights: `∑_k k(k-1) 𝔭(a, k) = a²`. -/
lemma hasSum_natCast_mul_sub_one_mul_poissonWeight {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * poissonWeight a k) (a ^ 2) := by
  have h : HasSum (fun j : ℕ ↦ a ^ 2 * poissonWeight a j) (a ^ 2) := by
    simpa using (hasSum_poissonWeight ha).mul_left (a ^ 2)
  have hshift : ∀ j : ℕ, a ^ 2 * poissonWeight a j
      = ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * poissonWeight a (j + 2) := by
    intro j
    have hfac : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    simp only [poissonWeight, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have h1 : HasSum
      (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * poissonWeight a (j + 2))
      (a ^ 2) := h.congr_fun fun j ↦ (hshift j).symm
  refine (hasSum_nat_add_iff'
    (f := fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * poissonWeight a k) 2).1 ?_
  simpa [Finset.sum_range_succ] using h1

/-- The variance of the Poisson weights: `∑_k (k - a)² 𝔭(a, k) = a`. -/
lemma hasSum_sq_sub_mul_poissonWeight {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - a) ^ 2 * poissonWeight a k) a := by
  have h := ((hasSum_natCast_mul_sub_one_mul_poissonWeight ha).add
    ((hasSum_natCast_mul_poissonWeight ha).mul_left (1 - 2 * a))).add
    ((hasSum_poissonWeight ha).mul_left (a ^ 2))
  have hval : a ^ 2 + (1 - 2 * a) * a + a ^ 2 * 1 = a := by ring
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  ring

/-- **Chebyshev's inequality for the Poisson weights.** If every `k ∈ S` is at distance at least
`t > 0` from the mean `a`, then `𝔭(a, S) ≤ a/t²`. -/
lemma tsum_indicator_ofReal_poissonWeight_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (S : Set ℕ)
    (hS : ∀ k ∈ S, t ≤ |(k : ℝ) - a|) :
    ∑' k : ℕ, S.indicator (fun k ↦ ENNReal.ofReal (poissonWeight a k)) k
      ≤ ENNReal.ofReal (a / t ^ 2) := by
  classical
  have hmom := (hasSum_sq_sub_mul_poissonWeight ha).div_const (t ^ 2)
  have hnn : ∀ k : ℕ, 0 ≤ ((k : ℝ) - a) ^ 2 * poissonWeight a k / t ^ 2 := fun k ↦
    div_nonneg (mul_nonneg (sq_nonneg _) (poissonWeight_nonneg ha k)) (sq_nonneg t)
  calc ∑' k : ℕ, S.indicator (fun k ↦ ENNReal.ofReal (poissonWeight a k)) k
      ≤ ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - a) ^ 2 * poissonWeight a k / t ^ 2) := by
        refine ENNReal.tsum_le_tsum fun k ↦ ?_
        by_cases hk : k ∈ S
        · rw [Set.indicator_of_mem hk]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : t ^ 2 ≤ ((k : ℝ) - a) ^ 2 := by
            have hk' := hS k hk
            nlinarith [abs_nonneg ((k : ℝ) - a), sq_abs ((k : ℝ) - a)]
          have h2 : 0 ≤ poissonWeight a k := poissonWeight_nonneg ha k
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        · rw [Set.indicator_of_notMem hk]
          exact zero_le
    _ = ENNReal.ofReal (∑' k : ℕ, ((k : ℝ) - a) ^ 2 * poissonWeight a k / t ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn hmom.summable).symm
    _ = ENNReal.ofReal (a / t ^ 2) := by rw [hmom.tsum_eq]

lemma binomialWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ binomialWeight n p k := by
  have : (0 : ℝ) ≤ 1 - p := by linarith
  simp only [binomialWeight]; positivity

lemma binomialWeight_eq_zero {p : ℝ} {n k : ℕ} (h : n < k) : binomialWeight n p k = 0 := by
  simp [binomialWeight, Nat.choose_eq_zero_of_lt h]

lemma sum_binomialWeight (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomialWeight n p k = 1 := by
  have h : (p + (1 - p)) ^ n = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k)
      * (n.choose k) := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [binomialWeight]; ring

lemma hasSum_binomialWeight (p : ℝ) (n : ℕ) :
    HasSum (binomialWeight n p) 1 := by
  have h : HasSum (binomialWeight n p)
      (∑ k ∈ Finset.range (n + 1), binomialWeight n p k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦
      binomialWeight_eq_zero (by simpa [Nat.lt_succ_iff] using hk)
  rwa [sum_binomialWeight p n] at h

lemma summable_binomialWeight (p : ℝ) (n : ℕ) :
    Summable (binomialWeight n p) := (hasSum_binomialWeight p n).summable

/-- **Georgii (11.24).** `𝔭(a, ·) ∗ 𝔭(b, ·) = 𝔭(a + b, ·)`. -/
lemma sum_poissonWeight_mul_poissonWeight (a b : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), poissonWeight a k * poissonWeight b (n - k)
      = poissonWeight (a + b) n := by
  have key : ∀ k ∈ Finset.range (n + 1), poissonWeight a k * poissonWeight b (n - k)
      = Real.exp (-(a + b)) / n ! * (a ^ k * b ^ (n - k) * (n.choose k)) := by
    intro k hk
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hfac : ((n.choose k : ℝ)) * (k ! : ℝ) * (((n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
      exact_mod_cast congrArg (fun m : ℕ ↦ (m : ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
    have hk0 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hnk0 : (((n - k)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hn0 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hchoose : ((n.choose k : ℝ)) = (n ! : ℝ) / ((k ! : ℝ) * (((n - k)! : ℕ) : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      linarith [hfac]
    simp only [poissonWeight, neg_add, Real.exp_add, hchoose]
    field_simp
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← add_pow]
  simp only [poissonWeight]
  ring

/-- **Georgii (11.25).** `∑_x 𝔭(a, x) ℓ(x, p, k) = 𝔭(a p, k)`: thinning a Poisson number of
individuals by independent survival with probability `p` gives a Poisson distribution. -/
lemma hasSum_poissonWeight_mul_binomialWeight {a p : ℝ} (ha : 0 ≤ a) (hp1 : p ≤ 1) (k : ℕ) :
    HasSum (fun x : ℕ ↦ poissonWeight a x * binomialWeight x p k) (poissonWeight (a * p) k) := by
  have hc : (0 : ℝ) ≤ a * (1 - p) := mul_nonneg ha (by linarith)
  have hshift : ∀ j : ℕ, poissonWeight a (j + k) * binomialWeight (j + k) p k
      = (Real.exp (-a) * (a * p) ^ k / k !) * ((a * (1 - p)) ^ j / j !) := by
    intro j
    have hfac : (((j + k).choose k : ℝ)) * (k ! : ℝ) * ((j ! : ℕ) : ℝ) = (((j + k)! : ℕ) : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k j)
      simp only [Nat.add_sub_cancel] at h
      exact_mod_cast congrArg (fun m : ℕ ↦ (m : ℝ)) h
    have hk0 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hj0 : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hjk0 : ((((j + k))! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hchoose : (((j + k).choose k : ℝ))
        = ((((j + k))! : ℕ) : ℝ) / ((k ! : ℝ) * ((j ! : ℕ) : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      linarith [hfac]
    simp only [poissonWeight, binomialWeight, Nat.add_sub_cancel, hchoose, mul_pow]
    field_simp
    ring
  have hbase : HasSum (fun j : ℕ ↦ (Real.exp (-a) * (a * p) ^ k / k !)
      * ((a * (1 - p)) ^ j / j !))
      ((Real.exp (-a) * (a * p) ^ k / k !) * Real.exp (a * (1 - p))) :=
    (hasSum_pow_div_factorial hc).mul_left _
  have hadd : HasSum (fun j : ℕ ↦ poissonWeight a (j + k) * binomialWeight (j + k) p k)
      ((Real.exp (-a) * (a * p) ^ k / k !) * Real.exp (a * (1 - p))) :=
    hbase.congr_fun fun j ↦ hshift j
  have hzero : ∀ i ∈ Finset.range k, poissonWeight a i * binomialWeight i p k = 0 := by
    intro i hi
    rw [binomialWeight_eq_zero (by simpa using hi), mul_zero]
  have hsum :=
    (hasSum_nat_add_iff (f := fun x : ℕ ↦ poissonWeight a x * binomialWeight x p k) k).1 hadd
  rw [Finset.sum_eq_zero hzero, add_zero] at hsum
  have he : Real.exp (-a) * Real.exp (a * (1 - p)) = Real.exp (-(a * p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hX : Real.exp (-a) * (a * p) ^ k / (k ! : ℝ) * Real.exp (a * (1 - p))
      = poissonWeight (a * p) k := by
    rw [poissonWeight, div_mul_eq_mul_div, mul_right_comm, he]
  rwa [hX] at hsum

/-- **Georgii (11.22).** `ℓ(m, p, ·) ∗ ℓ(n, p, ·) = ℓ(m + n, p, ·)`: pooling two independent
groups of `m` and `n` individuals, each surviving with probability `p`. -/
lemma sum_binomialWeight_mul_binomialWeight (p : ℝ) (m n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), binomialWeight m p j * binomialWeight n p (k - j)
      = binomialWeight (m + n) p k := by
  have key : ∀ j ∈ Finset.range (k + 1), binomialWeight m p j * binomialWeight n p (k - j)
      = ((m.choose j : ℝ) * (n.choose (k - j) : ℝ)) * (p ^ k * (1 - p) ^ (m + n - k)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rcases lt_or_ge m j with hjm | hjm
    · simp [binomialWeight, Nat.choose_eq_zero_of_lt hjm]
    rcases lt_or_ge n (k - j) with hn | hn
    · simp [binomialWeight, Nat.choose_eq_zero_of_lt hn]
    have h1 : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add]; congr 1; omega
    have h2 : (1 - p) ^ (m + n - k) = (1 - p) ^ (m - j) * (1 - p) ^ (n - (k - j)) := by
      rw [← pow_add]; congr 1; omega
    simp only [binomialWeight]
    rw [h1, h2]; ring
  have hvan : ∑ j ∈ Finset.range (k + 1), m.choose j * n.choose (k - j) = (m + n).choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hvanR : ∑ j ∈ Finset.range (k + 1), ((m.choose j : ℝ) * (n.choose (k - j) : ℝ))
      = ((m + n).choose k : ℝ) := by exact_mod_cast hvan
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, hvanR]
  simp only [binomialWeight]; ring

/-- **Georgii (11.23), in the form of a finite sum.** `∑_{k ≤ n} ℓ(n, p₁, k) ℓ(k, p₂, j)
= ℓ(n, p₁ p₂, j)`. -/
lemma sum_binomialWeight_mul_binomialWeight_left (p₁ p₂ : ℝ) (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomialWeight n p₁ k * binomialWeight k p₂ j
      = binomialWeight n (p₁ * p₂) j := by
  rcases lt_or_ge n j with hjn | hjn
  · rw [binomialWeight_eq_zero hjn]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [binomialWeight_eq_zero
      (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hjn), mul_zero]
  have hsub : Finset.Ico j (n + 1) ⊆ Finset.range (n + 1) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_subset_Ico (Nat.zero_le j) le_rfl
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.Ico j (n + 1) →
      binomialWeight n p₁ k * binomialWeight k p₂ j = 0 := by
    intro k hk hk'
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Ico, not_and, not_lt] at hk'
    rcases lt_or_ge k j with h | h
    · rw [binomialWeight_eq_zero h, mul_zero]
    · exact absurd (hk' h) (by omega)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_Ico_eq_sum_range,
    show n + 1 - j = n - j + 1 by omega]
  have key : ∀ i ∈ Finset.range (n - j + 1),
      binomialWeight n p₁ (j + i) * binomialWeight (j + i) p₂ j
      = ((n.choose j : ℝ) * (p₁ * p₂) ^ j)
        * ((((n - j).choose i : ℝ)) * (p₁ * (1 - p₂)) ^ i * (1 - p₁) ^ (n - j - i)) := by
    intro i hi
    have hi' : i ≤ n - j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hchoose : (n.choose (j + i) : ℝ) * (((j + i).choose j : ℝ))
        = (n.choose j : ℝ) * (((n - j).choose i : ℝ)) := by
      have h := Nat.choose_mul (n := n) (k := j + i) (s := j) (Nat.le_add_right j i)
      simp only [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hq1 : (1 - p₁) ^ (n - (j + i)) = (1 - p₁) ^ (n - j - i) := by congr 1; omega
    simp only [binomialWeight, Nat.add_sub_cancel_left, pow_add, mul_pow, hq1]
    linear_combination (p₁ ^ j * p₁ ^ i * (1 - p₁) ^ (n - j - i) * p₂ ^ j * (1 - p₂) ^ i)
      * hchoose
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
  have hadd : ∑ i ∈ Finset.range (n - j + 1),
      ((((n - j).choose i : ℝ)) * (p₁ * (1 - p₂)) ^ i * (1 - p₁) ^ (n - j - i))
      = (1 - p₁ * p₂) ^ (n - j) := by
    rw [show (1 : ℝ) - p₁ * p₂ = p₁ * (1 - p₂) + (1 - p₁) by ring, add_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hadd]
  simp only [binomialWeight]

/-- **Georgii (11.23).** `∑_k ℓ(n, p₁, k) ℓ(k, p₂, ·) = ℓ(n, p₁ p₂, ·)`: thinning with survival
probability `p₁` and then with `p₂` is thinning with `p₁ p₂`. -/
lemma hasSum_binomialWeight_mul_binomialWeight (p₁ p₂ : ℝ) (n j : ℕ) :
    HasSum (fun k : ℕ ↦ binomialWeight n p₁ k * binomialWeight k p₂ j)
      (binomialWeight n (p₁ * p₂) j) := by
  have hfin : HasSum (fun k : ℕ ↦ binomialWeight n p₁ k * binomialWeight k p₂ j)
      (∑ k ∈ Finset.range (n + 1), binomialWeight n p₁ k * binomialWeight k p₂ j) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [binomialWeight_eq_zero (by simpa [Nat.lt_succ_iff] using hk), zero_mul]
  rwa [sum_binomialWeight_mul_binomialWeight_left p₁ p₂ n j] at hfin

/-- The probability generating function of the binomial weights **(11.20)**:
`∑_k ℓ(n, p, k) z^k = (1 - p + p z)^n`. -/
lemma hasSum_binomialWeight_mul_pow (p z : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ binomialWeight n p k * z ^ k) ((1 - p + p * z) ^ n) := by
  have hfin : HasSum (fun k : ℕ ↦ binomialWeight n p k * z ^ k)
      (∑ k ∈ Finset.range (n + 1), binomialWeight n p k * z ^ k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [binomialWeight_eq_zero (by simpa [Nat.lt_succ_iff] using hk), zero_mul]
  have h : (1 - p + p * z) ^ n = ∑ k ∈ Finset.range (n + 1), binomialWeight n p k * z ^ k := by
    rw [show (1 : ℝ) - p + p * z = p * z + (1 - p) by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [binomialWeight, mul_pow]; ring
  rwa [h]

lemma summable_binomialWeight_mul_pow (p z : ℝ) (n : ℕ) :
    Summable fun k : ℕ ↦ binomialWeight n p k * z ^ k :=
  (hasSum_binomialWeight_mul_pow p z n).summable

/-- The probability generating function of the Poisson weights **(11.21)**:
`∑_k 𝔭(a, k) z^k = e^{a (z - 1)}`. -/
lemma hasSum_poissonWeight_mul_pow {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    HasSum (fun k : ℕ ↦ poissonWeight a k * z ^ k) (Real.exp (a * (z - 1))) := by
  have h : HasSum (fun k : ℕ ↦ Real.exp (-a) * ((a * z) ^ k / k !))
      (Real.exp (-a) * Real.exp (a * z)) :=
    (hasSum_pow_div_factorial (mul_nonneg ha hz)).mul_left _
  rw [← Real.exp_add, show -a + a * z = a * (z - 1) by ring] at h
  exact h.congr_fun fun k ↦ by simp only [poissonWeight, mul_pow]; ring

lemma summable_poissonWeight_mul_pow {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    Summable fun k : ℕ ↦ poissonWeight a k * z ^ k :=
  (hasSum_poissonWeight_mul_pow ha hz).summable

end Weights

/-! ## Georgii (11.26)–(11.27): the matrix `Q` -/

section Matrix

/-- **Georgii (11.26)–(11.27).** `Q(x, y) = ∑_{k ≤ x ∧ y} ℓ(x, p, k) 𝔭(1 - p, y - k)`, the
transition matrix of a population whose members survive independently with probability `p` and
which receives an independent `Poisson(1-p)` number of immigrants. (The binomial weight vanishes
for `k > x`, so summing `k` over `range (y+1)` is Georgii's `k ≤ x ∧ y`.) -/
def matrixReal (p : ℝ) (x y : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (y + 1), binomialWeight x p k * poissonWeight (1 - p) (y - k)

variable {p : ℝ}

lemma binomialWeight_zero_pos (hp1 : p < 1) (x : ℕ) : 0 < binomialWeight x p 0 := by
  have : (0 : ℝ) < 1 - p := by linarith
  simp only [binomialWeight, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero]
  positivity

lemma matrixReal_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℕ) : 0 ≤ matrixReal p x y :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (binomialWeight_nonneg hp0 hp1 x k) (poissonWeight_nonneg (by linarith) _)

/-- `Q` is a positive matrix: the `k = 0` term `(1-p)^x 𝔭(1-p, y)` is already positive. -/
lemma matrixReal_pos (hp0 : 0 < p) (hp1 : p < 1) (x y : ℕ) : 0 < matrixReal p x y := by
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (binomialWeight_nonneg hp0.le hp1.le x k)
    (poissonWeight_nonneg (by linarith) _)) ⟨0, Finset.mem_range.2 (Nat.succ_pos y), ?_⟩
  exact mul_pos (binomialWeight_zero_pos hp1 x) (poissonWeight_pos (by linarith) _)

lemma summable_prod_binomialWeight_poissonWeight (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℕ) :
    Summable fun z : ℕ × ℕ ↦ binomialWeight x p z.1 * poissonWeight (1 - p) z.2 :=
  (summable_binomialWeight p x).mul_of_nonneg (summable_poissonWeight (by linarith))
    (fun k ↦ binomialWeight_nonneg hp0 hp1 x k) (fun j ↦ poissonWeight_nonneg (by linarith) j)

lemma summable_matrixReal (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℕ) :
    Summable fun y ↦ matrixReal p x y :=
  summable_sum_mul_range_of_summable_mul (summable_prod_binomialWeight_poissonWeight hp0 hp1 x)

/-- **`Q` is stochastic**: the Cauchy product of two probability weights. -/
lemma tsum_matrixReal (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℕ) :
    ∑' y : ℕ, matrixReal p x y = 1 := by
  have h := (summable_binomialWeight p x).tsum_mul_tsum_eq_tsum_sum_range
    (summable_poissonWeight (a := 1 - p) (by linarith))
    (summable_prod_binomialWeight_poissonWeight hp0 hp1 x)
  rw [(hasSum_binomialWeight p x).tsum_eq,
    tsum_poissonWeight (show (0 : ℝ) ≤ 1 - p by linarith), one_mul] at h
  exact h.symm

/-- **Georgii's computation of `ℓ^u_i Q` at (11.29).** `𝔭(a, ·) Q = 𝔭(a p + (1-p), ·)`: (11.25)
thins the binomial part to `𝔭(a p, ·)`, and (11.24) convolves it with `𝔭(1-p, ·)`. -/
lemma tsum_poissonWeight_mul_matrixReal {a : ℝ} (ha : 0 ≤ a) (hp1 : p ≤ 1) (y : ℕ) :
    ∑' x : ℕ, poissonWeight a x * matrixReal p x y = poissonWeight (a * p + (1 - p)) y := by
  have hstep : ∀ x : ℕ, poissonWeight a x * matrixReal p x y
      = ∑ k ∈ Finset.range (y + 1),
          poissonWeight a x * binomialWeight x p k * poissonWeight (1 - p) (y - k) := by
    intro x
    simp only [matrixReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsummand : ∀ k ∈ Finset.range (y + 1), Summable fun x : ℕ ↦
      poissonWeight a x * binomialWeight x p k * poissonWeight (1 - p) (y - k) := fun k _ ↦
    ((hasSum_poissonWeight_mul_binomialWeight ha hp1 k).summable).mul_right _
  rw [tsum_congr hstep, Summable.tsum_finsetSum hsummand]
  have hk : ∀ k ∈ Finset.range (y + 1),
      (∑' x : ℕ, poissonWeight a x * binomialWeight x p k * poissonWeight (1 - p) (y - k))
        = poissonWeight (a * p) k * poissonWeight (1 - p) (y - k) := by
    intro k _
    rw [Summable.tsum_mul_right _ (hasSum_poissonWeight_mul_binomialWeight ha hp1 k).summable,
      (hasSum_poissonWeight_mul_binomialWeight ha hp1 k).tsum_eq]
  rw [Finset.sum_congr rfl hk, sum_poissonWeight_mul_poissonWeight]

lemma summable_poissonWeight_mul_matrixReal {a : ℝ} (ha : 0 ≤ a) (hp1 : p ≤ 1) (y : ℕ) :
    Summable fun x : ℕ ↦ poissonWeight a x * matrixReal p x y := by
  have hstep : (fun x : ℕ ↦ poissonWeight a x * matrixReal p x y)
      = fun x : ℕ ↦ ∑ k ∈ Finset.range (y + 1),
          poissonWeight a x * binomialWeight x p k * poissonWeight (1 - p) (y - k) := by
    funext x
    simp only [matrixReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hstep]
  exact summable_sum fun k _ ↦
    ((hasSum_poissonWeight_mul_binomialWeight ha hp1 k).summable).mul_right _

/-- The summand of Georgii's reversibility computation (11.28):
`c_k q^{x-k} q^{y-k} / ((x-k)! (y-k)!)` with `c_k = e^{-1-q} p^k / k!` and `q = 1 - p`. It is
visibly symmetric in `x` and `y` (`reversibleSummand_comm`). -/
def reversibleSummand (p : ℝ) (k x y : ℕ) : ℝ :=
  Real.exp (-1 - (1 - p)) * p ^ k * ((1 - p) ^ (x - k) * (1 - p) ^ (y - k))
    / ((k ! : ℝ) * (((x - k)! : ℕ) : ℝ) * (((y - k)! : ℕ) : ℝ))

lemma reversibleSummand_comm (p : ℝ) (k x y : ℕ) :
    reversibleSummand p k x y = reversibleSummand p k y x := by
  simp only [reversibleSummand]; ring

/-- `α(x) ℓ(x, p, k) 𝔭(1-p, y-k) = c_k q^{x-k} q^{y-k}/((x-k)!(y-k)!)` for `k ≤ x`, where
`α = 𝔭(1, ·)`: the display in Georgii's verification of (11.28). -/
lemma poissonWeight_one_mul_binomialWeight_mul_poissonWeight {k x : ℕ} (hkx : k ≤ x) (y : ℕ) :
    poissonWeight 1 x * (binomialWeight x p k * poissonWeight (1 - p) (y - k))
      = reversibleSummand p k x y := by
  have hfac : (x.choose k : ℝ) * ((k ! : ℕ) : ℝ) * (((x - k)! : ℕ) : ℝ) = ((x ! : ℕ) : ℝ) := by
    exact_mod_cast congrArg (fun m : ℕ ↦ (m : ℝ)) (Nat.choose_mul_factorial_mul_factorial hkx)
  have hk0 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hxk0 : (((x - k)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hyk0 : (((y - k)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hx0 : ((x ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero x)
  simp only [poissonWeight, binomialWeight, reversibleSummand, one_pow, mul_one,
    show (-1 : ℝ) - (1 - p) = -1 + -(1 - p) by ring, Real.exp_add]
  field_simp
  linear_combination (p ^ k * (1 - p) ^ (x - k) * (1 - p) ^ (y - k)) * hfac

/-- `α(x) Q(x, y)` as a sum of terms symmetric in `x` and `y`, `α = 𝔭(1, ·)`. -/
lemma poissonWeight_one_mul_matrixReal (x y : ℕ) :
    poissonWeight 1 x * matrixReal p x y
      = ∑ k ∈ Finset.range (min x y + 1), reversibleSummand p k x y := by
  have hsub : Finset.range (min x y + 1) ⊆ Finset.range (y + 1) :=
    fun k hk ↦ Finset.mem_range.2
      ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ (min_le_right x y)))
  have hzero : ∀ k ∈ Finset.range (y + 1), k ∉ Finset.range (min x y + 1) →
      poissonWeight 1 x * (binomialWeight x p k * poissonWeight (1 - p) (y - k)) = 0 := by
    intro k hk hk'
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hk'
    rcases min_lt_iff.1 hk' with h | h
    · rw [binomialWeight_eq_zero h, zero_mul, mul_zero]
    · exact absurd h (not_lt.2 hk)
  rw [matrixReal, Finset.mul_sum, ← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkx : k ≤ x :=
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans (min_le_left x y)
  exact poissonWeight_one_mul_binomialWeight_mul_poissonWeight hkx y

/-- **Georgii (11.28): `α` is a reversible measure for `Q`,** `α(x) Q(x, y) = α(y) Q(y, x)` with
`α = 𝔭(1, ·)`. Both sides equal `∑_{k ≤ x ∧ y} c_k q^{x-k} q^{y-k}/((x-k)!(y-k)!)`. -/
theorem poissonWeight_one_mul_matrixReal_comm (x y : ℕ) :
    poissonWeight 1 x * matrixReal p x y = poissonWeight 1 y * matrixReal p y x := by
  rw [poissonWeight_one_mul_matrixReal, poissonWeight_one_mul_matrixReal, min_comm]
  exact Finset.sum_congr rfl fun k _ ↦ reversibleSummand_comm p k x y

/-- The `y`-th term of the generating function of `Q(x, ·)` as a Cauchy-product term of the
binomial and the Poisson generating functions. -/
lemma matrixReal_mul_pow (z : ℝ) (x y : ℕ) :
    matrixReal p x y * z ^ y = ∑ k ∈ Finset.range (y + 1),
      binomialWeight x p k * z ^ k * (poissonWeight (1 - p) (y - k) * z ^ (y - k)) := by
  rw [matrixReal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hky : k ≤ y := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hzy : z ^ y = z ^ k * z ^ (y - k) := by rw [← pow_add, Nat.add_sub_cancel' hky]
  rw [hzy]; ring

/-- The Cauchy-product summability behind `tsum_matrixReal_mul_pow`. -/
lemma summable_prod_binomialWeight_poissonWeight_mul_pow (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) (x : ℕ) : Summable fun w : ℕ × ℕ ↦
      (binomialWeight x p w.1 * z ^ w.1) * (poissonWeight (1 - p) w.2 * z ^ w.2) :=
  (summable_binomialWeight_mul_pow p z x).mul_of_nonneg
    (summable_poissonWeight_mul_pow (show (0 : ℝ) ≤ 1 - p by linarith) hz)
    (fun k ↦ mul_nonneg (binomialWeight_nonneg hp0 hp1 x k) (pow_nonneg hz k))
    (fun j ↦ mul_nonneg (poissonWeight_nonneg (by linarith) j) (pow_nonneg hz j))

lemma summable_matrixReal_mul_pow (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {z : ℝ} (hz : 0 ≤ z) (x : ℕ) :
    Summable fun y : ℕ ↦ matrixReal p x y * z ^ y := by
  simp_rw [matrixReal_mul_pow]
  exact summable_sum_mul_range_of_summable_mul
    (f := fun k : ℕ ↦ binomialWeight x p k * z ^ k)
    (g := fun j : ℕ ↦ poissonWeight (1 - p) j * z ^ j)
    (summable_prod_binomialWeight_poissonWeight_mul_pow hp0 hp1 hz x)

/-- **The generating function of Georgii's `Q(x, ·)` at (11.26).** `Q(x, ·)` is the convolution
of `ℓ(x, p, ·)` with `𝔭(1 - p, ·)`, so
`∑_y Q(x, y) z^y = (1 - p + p z)^x e^{(1-p)(z-1)}` for `z ≥ 0`. -/
lemma tsum_matrixReal_mul_pow (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {z : ℝ} (hz : 0 ≤ z) (x : ℕ) :
    ∑' y : ℕ, matrixReal p x y * z ^ y
      = (1 - p + p * z) ^ x * Real.exp ((1 - p) * (z - 1)) := by
  have hb := summable_binomialWeight_mul_pow p z x
  have hpo := summable_poissonWeight_mul_pow (show (0 : ℝ) ≤ 1 - p by linarith) hz
  have h := hb.tsum_mul_tsum_eq_tsum_sum_range hpo
    (summable_prod_binomialWeight_poissonWeight_mul_pow hp0 hp1 hz x)
  rw [(hasSum_binomialWeight_mul_pow p z x).tsum_eq,
    (hasSum_poissonWeight_mul_pow (show (0 : ℝ) ≤ 1 - p by linarith) hz).tsum_eq] at h
  rw [h]
  exact tsum_congr fun y ↦ matrixReal_mul_pow z x y

end Matrix

/-! ## Georgii (11.32): the powers of `Q` -/

section Powers

/-- The weight `ℓ(x, a, ·) ∗ 𝔭(b, ·)`: the law of the sum of a `Binomial(x, a)` variable and an
independent `Poisson(b)` variable. Georgii's matrix (11.26) is `Q = ℓ(·, p, ·) ∗ 𝔭(1 - p, ·)`
(`matrixReal_eq_binomialPoissonWeight`), and **(11.32)** says that its `n`-th power is
`ℓ(·, p^n, ·) ∗ 𝔭(1 - p^n, ·)`: after `n` time units each of the original `x` individuals is
still alive with probability `p^n`, and the immigrants of the intermediate steps have
accumulated to an independent `Poisson(1 - p^n)` number. -/
def binomialPoissonWeight (a b : ℝ) (x y : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (y + 1), binomialWeight x a k * poissonWeight b (y - k)

/-- **Georgii (11.26)** is the case `a = p`, `b = 1 - p` of `binomialPoissonWeight`. -/
lemma matrixReal_eq_binomialPoissonWeight (p : ℝ) (x y : ℕ) :
    matrixReal p x y = binomialPoissonWeight p (1 - p) x y := rfl

variable {a b p q : ℝ}

lemma binomialPoissonWeight_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (x y : ℕ) :
    0 ≤ binomialPoissonWeight a b x y :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (binomialWeight_nonneg ha0 ha1 x k) (poissonWeight_nonneg hb _)

/-- `ℓ(x, a, ·) ∗ 𝔭(b, ·)` summed over the *binomial* index: `ℓ(x, a, k)` vanishes for `k > x`,
so the convolution may be summed over `range (x + 1)`, at the price of truncating the Poisson
factor. Both forms are the sum over `k ≤ x ∧ y`. -/
lemma binomialPoissonWeight_eq_sum_range (a b : ℝ) (x y : ℕ) :
    binomialPoissonWeight a b x y
      = ∑ k ∈ Finset.range (x + 1),
          binomialWeight x a k * (if k ≤ y then poissonWeight b (y - k) else 0) := by
  have hsub₁ : Finset.range (min x y + 1) ⊆ Finset.range (y + 1) := fun k hk ↦
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ (min_le_right x y)))
  have hsub₂ : Finset.range (min x y + 1) ⊆ Finset.range (x + 1) := fun k hk ↦
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ (min_le_left x y)))
  have h₁ : binomialPoissonWeight a b x y
      = ∑ k ∈ Finset.range (min x y + 1), binomialWeight x a k * poissonWeight b (y - k) := by
    refine (Finset.sum_subset hsub₁ fun k hk hk' ↦ ?_).symm
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk hk'
    rw [binomialWeight_eq_zero (by omega), zero_mul]
  have h₂ : (∑ k ∈ Finset.range (x + 1),
        binomialWeight x a k * (if k ≤ y then poissonWeight b (y - k) else 0))
      = ∑ k ∈ Finset.range (min x y + 1),
          binomialWeight x a k * (if k ≤ y then poissonWeight b (y - k) else 0) := by
    refine (Finset.sum_subset hsub₂ fun k hk hk' ↦ ?_).symm
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk hk'
    rw [ite_eq_right (by omega), mul_zero]
  rw [h₁, h₂]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [ite_eq_left (by omega)]

/-- The `k`-th slice of Georgii's double Cauchy product: an independent `Poisson(b)` immigration
of `l` individuals joins `k` survivors, and the resulting `l + k` individuals are thinned by `p`.
By (11.22) the thinning splits, and by (11.25) the Poisson part becomes `𝔭(b p, ·)`. -/
private lemma hasSum_poissonWeight_mul_binomialWeight_add (hb : 0 ≤ b) (hp1 : p ≤ 1) (k m : ℕ) :
    HasSum (fun l : ℕ ↦ poissonWeight b l * binomialWeight (l + k) p m)
      (∑ i ∈ Finset.range (m + 1), binomialWeight k p i * poissonWeight (b * p) (m - i)) := by
  have hterm : ∀ l : ℕ, poissonWeight b l * binomialWeight (l + k) p m
      = ∑ i ∈ Finset.range (m + 1),
          binomialWeight k p i * (poissonWeight b l * binomialWeight l p (m - i)) := by
    intro l
    rw [add_comm l k, ← sum_binomialWeight_mul_binomialWeight p k l m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact (hasSum_sum fun i _ ↦
    (hasSum_poissonWeight_mul_binomialWeight hb hp1 (m - i)).mul_left
      (binomialWeight k p i)).congr_fun hterm

/-- The same slice, indexed by the total population `w = l + k` rather than by the number `l` of
immigrants. -/
private lemma hasSum_ite_poissonWeight_mul_binomialWeight (hb : 0 ≤ b) (hp1 : p ≤ 1) (k m : ℕ) :
    HasSum (fun w : ℕ ↦ (if k ≤ w then poissonWeight b (w - k) else 0) * binomialWeight w p m)
      (∑ i ∈ Finset.range (m + 1), binomialWeight k p i * poissonWeight (b * p) (m - i)) := by
  set F : ℕ → ℝ :=
    fun w ↦ (if k ≤ w then poissonWeight b (w - k) else 0) * binomialWeight w p m with hF
  have hshift : ∀ l : ℕ, F (l + k) = poissonWeight b l * binomialWeight (l + k) p m := fun l ↦ by
    simp [hF, Nat.le_add_left k l]
  have hzero : ∀ i ∈ Finset.range k, F i = 0 := fun i hi ↦ by
    simp only [Finset.mem_range] at hi
    simp [hF, Nat.not_le.2 hi]
  have h := (hasSum_nat_add_iff (f := F) k).1
    ((hasSum_poissonWeight_mul_binomialWeight_add hb hp1 k m).congr_fun hshift)
  rwa [Finset.sum_eq_zero hzero, add_zero] at h

/-- **Thinning `ℓ(x, a, ·) ∗ 𝔭(b, ·)` by `p`.** Each of the two independent summands is thinned
separately: (11.23) turns `ℓ(x, a, ·)` into `ℓ(x, a p, ·)` and (11.25) turns `𝔭(b, ·)` into
`𝔭(b p, ·)`. -/
lemma hasSum_binomialPoissonWeight_mul_binomialWeight (hb : 0 ≤ b) (hp1 : p ≤ 1) (x m : ℕ) :
    HasSum (fun w : ℕ ↦ binomialPoissonWeight a b x w * binomialWeight w p m)
      (binomialPoissonWeight (a * p) (b * p) x m) := by
  have hterm : ∀ w : ℕ, binomialPoissonWeight a b x w * binomialWeight w p m
      = ∑ k ∈ Finset.range (x + 1), binomialWeight x a k *
          ((if k ≤ w then poissonWeight b (w - k) else 0) * binomialWeight w p m) := fun w ↦ by
    rw [binomialPoissonWeight_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum := (hasSum_sum fun k (_ : k ∈ Finset.range (x + 1)) ↦
    (hasSum_ite_poissonWeight_mul_binomialWeight hb hp1 k m).mul_left
      (binomialWeight x a k)).congr_fun hterm
  have hval : (∑ k ∈ Finset.range (x + 1), binomialWeight x a k *
      ∑ i ∈ Finset.range (m + 1), binomialWeight k p i * poissonWeight (b * p) (m - i))
      = binomialPoissonWeight (a * p) (b * p) x m := by
    have h1 : ∀ k ∈ Finset.range (x + 1), binomialWeight x a k *
        ∑ i ∈ Finset.range (m + 1), binomialWeight k p i * poissonWeight (b * p) (m - i)
        = ∑ i ∈ Finset.range (m + 1),
            binomialWeight x a k * binomialWeight k p i * poissonWeight (b * p) (m - i) :=
      fun k _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∀ i ∈ Finset.range (m + 1),
        (∑ k ∈ Finset.range (x + 1),
          binomialWeight x a k * binomialWeight k p i * poissonWeight (b * p) (m - i))
        = binomialWeight x (a * p) i * poissonWeight (b * p) (m - i) := fun i _ ↦ by
      rw [← Finset.sum_mul, sum_binomialWeight_mul_binomialWeight_left a p x i]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2,
      binomialPoissonWeight]
  rwa [hval] at hsum

/-- **Convolving the Poisson part**, Georgii's last step in the induction for (11.32):
`(ℓ(x, a, ·) ∗ 𝔭(b, ·)) ∗ 𝔭(q, ·) = ℓ(x, a, ·) ∗ 𝔭(b + q, ·)`, by (11.24). -/
lemma sum_binomialPoissonWeight_mul_poissonWeight (a b q : ℝ) (x y : ℕ) :
    ∑ m ∈ Finset.range (y + 1), binomialPoissonWeight a b x m * poissonWeight q (y - m)
      = binomialPoissonWeight a (b + q) x y := by
  have hterm : ∀ m ∈ Finset.range (y + 1),
      binomialPoissonWeight a b x m * poissonWeight q (y - m)
      = ∑ k ∈ Finset.range (x + 1), binomialWeight x a k *
          ((if k ≤ m then poissonWeight b (m - k) else 0) * poissonWeight q (y - m)) :=
    fun m _ ↦ by
      rw [binomialPoissonWeight_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm,
    binomialPoissonWeight_eq_sum_range a (b + q) x y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hky : k ≤ y
  · rw [ite_eq_left hky]
    have hsub : Finset.Ico k (y + 1) ⊆ Finset.range (y + 1) := by
      rw [Finset.range_eq_Ico]; exact Finset.Ico_subset_Ico (Nat.zero_le k) le_rfl
    have hz : ∀ m ∈ Finset.range (y + 1), m ∉ Finset.Ico k (y + 1) →
        (if k ≤ m then poissonWeight b (m - k) else 0) * poissonWeight q (y - m) = 0 := by
      intro m hm hm'
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hm
      simp only [Finset.mem_Ico, not_and, not_lt] at hm'
      rw [ite_eq_right (fun h ↦ absurd (hm' h) (by omega)), zero_mul]
    have hre : ∀ t ∈ Finset.range (y - k + 1),
        (if k ≤ k + t then poissonWeight b (k + t - k) else 0) * poissonWeight q (y - (k + t))
        = poissonWeight b t * poissonWeight q (y - k - t) := by
      intro t ht
      simp only [Finset.mem_range, Nat.lt_succ_iff] at ht
      rw [ite_eq_left (Nat.le_add_right k t)]
      congr 2 <;> omega
    rw [← Finset.sum_subset hsub hz, Finset.sum_Ico_eq_sum_range,
      show y + 1 - k = y - k + 1 from by omega, Finset.sum_congr rfl hre,
      sum_poissonWeight_mul_poissonWeight]
  · rw [ite_eq_right hky]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hm
    rw [ite_eq_right (fun h ↦ hky (h.trans hm)), zero_mul]

/-- **The Chapman–Kolmogorov step of Georgii's induction for (11.32).** Applying the matrix
`ℓ(·, p, ·) ∗ 𝔭(q, ·)` to `ℓ(x, a, ·) ∗ 𝔭(b, ·)` gives `ℓ(x, a p, ·) ∗ 𝔭(b p + q, ·)`:
`hasSum_binomialPoissonWeight_mul_binomialWeight` thins the pair by `p`, and
`sum_binomialPoissonWeight_mul_poissonWeight` adds the new immigrants. -/
lemma hasSum_binomialPoissonWeight_mul_binomialPoissonWeight (hb : 0 ≤ b) (hp1 : p ≤ 1)
    (x y : ℕ) :
    HasSum (fun w : ℕ ↦ binomialPoissonWeight a b x w * binomialPoissonWeight p q w y)
      (binomialPoissonWeight (a * p) (b * p + q) x y) := by
  have hterm : ∀ w : ℕ, binomialPoissonWeight a b x w * binomialPoissonWeight p q w y
      = ∑ m ∈ Finset.range (y + 1),
          binomialPoissonWeight a b x w * binomialWeight w p m * poissonWeight q (y - m) :=
    fun w ↦ by
      have hbp : binomialPoissonWeight p q w y
          = ∑ m ∈ Finset.range (y + 1), binomialWeight w p m * poissonWeight q (y - m) := rfl
      rw [hbp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hsum := (hasSum_sum fun m (_ : m ∈ Finset.range (y + 1)) ↦
    (hasSum_binomialPoissonWeight_mul_binomialWeight (a := a) hb hp1 x m).mul_right
      (poissonWeight q (y - m))).congr_fun hterm
  rwa [sum_binomialPoissonWeight_mul_poissonWeight] at hsum

/-- `ℓ(x, 1, ·) ∗ 𝔭(0, ·) = δ_x`: the case `n = 0` of (11.32), where nobody dies and nobody
immigrates. -/
lemma binomialWeight_one (x k : ℕ) : binomialWeight x 1 k = if k = x then 1 else 0 := by
  simp only [binomialWeight, one_pow, mul_one, sub_self]
  rcases lt_trichotomy k x with h | rfl | h
  · rw [zero_pow (by omega), mul_zero, ite_eq_right (by omega)]
  · simp
  · rw [Nat.choose_eq_zero_of_lt h, ite_eq_right (by omega)]
    simp

lemma poissonWeight_zero_rate (k : ℕ) : poissonWeight 0 k = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [poissonWeight]
  · rw [ite_eq_right hk.ne', poissonWeight, zero_pow hk.ne', mul_zero, zero_div]

lemma binomialPoissonWeight_one_zero (x y : ℕ) :
    binomialPoissonWeight 1 0 x y = if x = y then 1 else 0 := by
  simp only [binomialPoissonWeight, binomialWeight_one, poissonWeight_zero_rate]
  rcases le_or_gt x y with hxy | hxy
  · rw [Finset.sum_eq_single x (fun k _ hk ↦ by rw [ite_eq_right hk, zero_mul])
      (fun hx ↦ absurd (Finset.mem_range.2 (by omega)) hx), ite_eq_left rfl, one_mul]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [ite_eq_right (by omega), zero_mul]

end Powers

/-! ## Georgii (11.29): the right vectors `r^v_i` -/

section RightVector

variable {p u v : ℝ}

/-- **Georgii (11.29).** `r^v_i(x) = 𝔭(1 + v p^{-i}, x) / α(x)` with `α = 𝔭(1, ·)`
(`rightReal_eq_poissonWeight_div`); dividing out the factorials this is
`r^v_i(x) = e^{-v p^{-i}} (1 + v p^{-i})^x`, which is the form used in the computations. -/
def rightReal (p v : ℝ) (i : ℤ) (x : ℕ) : ℝ :=
  Real.exp (-(v * p ^ (-i))) * (1 + v * p ^ (-i)) ^ x

lemma mul_zpow_neg_nonneg (hp0 : 0 < p) (hv : 0 ≤ v) (i : ℤ) : 0 ≤ v * p ^ (-i) :=
  mul_nonneg hv (zpow_pos hp0 _).le

lemma rightReal_pos (hp0 : 0 < p) (hv : 0 ≤ v) (i : ℤ) (x : ℕ) : 0 < rightReal p v i x :=
  mul_pos (Real.exp_pos _) (pow_pos (by linarith [mul_zpow_neg_nonneg hp0 hv i]) x)

/-- **Georgii (11.29), as stated.** `r^v_i = 𝔭(1 + v p^{-i}, ·) / α` with `α = 𝔭(1, ·)`. -/
lemma rightReal_eq_poissonWeight_div (i : ℤ) (x : ℕ) :
    rightReal p v i x = poissonWeight (1 + v * p ^ (-i)) x / poissonWeight 1 x := by
  have hx : ((x ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero x)
  have h1ne : poissonWeight (1 : ℝ) x ≠ 0 := (poissonWeight_pos one_pos x).ne'
  rw [eq_div_iff h1ne, rightReal, poissonWeight, poissonWeight,
    show -(1 + v * p ^ (-i)) = -1 + -(v * p ^ (-i)) by ring, Real.exp_add]
  field_simp
  ring

/-- `v p^{-(i-1)} = p (v p^{-i})`, the shift of the rate of `r^v` by one site. -/
lemma mul_zpow_neg_sub_one (hp0 : 0 < p) (i : ℤ) :
    v * p ^ (-(i - 1)) = p * (v * p ^ (-i)) := by
  rw [show -(i - 1) = 1 + -i by ring, zpow_add₀ hp0.ne', zpow_one]
  ring

/-- **Georgii (11.29).** `Q r^v_i = r^v_{i-1}`: apply the generating function of `Q(x, ·)` at
`z = 1 + v p^{-i}`, where it equals `(1 + p v p^{-i})^x e^{(1-p) v p^{-i}}`. -/
lemma tsum_matrixReal_mul_rightReal (hp0 : 0 < p) (hp1 : p ≤ 1) (hv : 0 ≤ v) (i : ℤ) (x : ℕ) :
    ∑' y : ℕ, matrixReal p x y * rightReal p v i y = rightReal p v (i - 1) x := by
  set t : ℝ := v * p ^ (-i) with ht
  have ht0 : 0 ≤ t := mul_zpow_neg_nonneg hp0 hv i
  have hz : (0 : ℝ) ≤ 1 + t := by linarith
  have hcongr : ∀ y : ℕ, matrixReal p x y * rightReal p v i y
      = Real.exp (-t) * (matrixReal p x y * (1 + t) ^ y) := fun y ↦ by
    simp only [rightReal, ← ht]; ring
  have hr : rightReal p v (i - 1) x = Real.exp (-(p * t)) * (1 + p * t) ^ x := by
    simp only [rightReal, mul_zpow_neg_sub_one hp0, ← ht]
  rw [tsum_congr hcongr, tsum_mul_left, tsum_matrixReal_mul_pow hp0.le hp1 hz x, hr,
    show (1 : ℝ) - p + p * (1 + t) = 1 + p * t by ring,
    show ((1 : ℝ) - p) * (1 + t - 1) = (1 - p) * t by ring,
    show Real.exp (-t) * ((1 + p * t) ^ x * Real.exp ((1 - p) * t))
      = Real.exp (-t) * Real.exp ((1 - p) * t) * (1 + p * t) ^ x by ring,
    ← Real.exp_add, show -t + (1 - p) * t = -(p * t) by ring]

/-- **Georgii (11.29).** `ℓ^u_i r^v_i = e^{uv}` for every `i`: the generating function of
`𝔭(1 + u p^i, ·)` at `z = 1 + v p^{-i}`. -/
lemma tsum_poissonWeight_mul_rightReal (hp0 : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ℤ) :
    ∑' x : ℕ, poissonWeight (1 + u * p ^ i) x * rightReal p v i x = Real.exp (u * v) := by
  set t : ℝ := v * p ^ (-i) with ht
  have ht0 : 0 ≤ t := mul_zpow_neg_nonneg hp0 hv i
  have hz : (0 : ℝ) ≤ 1 + t := by linarith
  have ha : (0 : ℝ) ≤ 1 + u * p ^ i := by
    have := mul_nonneg hu (zpow_pos hp0 i).le; linarith
  have hpi : p ^ i * p ^ (-i) = 1 := by rw [← zpow_add₀ hp0.ne']; simp
  have hcongr : ∀ x : ℕ, poissonWeight (1 + u * p ^ i) x * rightReal p v i x
      = Real.exp (-t) * (poissonWeight (1 + u * p ^ i) x * (1 + t) ^ x) := fun x ↦ by
    simp only [rightReal, ← ht]; ring
  rw [tsum_congr hcongr, tsum_mul_left, (hasSum_poissonWeight_mul_pow ha hz).tsum_eq,
    ← Real.exp_add]
  congr 1
  rw [ht]
  linear_combination (u * v) * hpi

/-- **Georgii (11.30).** `ℓ^u_i(x) e^{-uv} r^v_i(x) = 𝔭((1 + u p^i)(1 + v p^{-i}), x)`. -/
lemma poissonWeight_mul_exp_mul_rightReal (hp0 : 0 < p) (i : ℤ) (x : ℕ) :
    poissonWeight (1 + u * p ^ i) x * (Real.exp (-(u * v)) * rightReal p v i x)
      = poissonWeight ((1 + u * p ^ i) * (1 + v * p ^ (-i))) x := by
  have hpi : p ^ i * p ^ (-i) = 1 := by rw [← zpow_add₀ hp0.ne']; simp
  have hexp : -(1 + u * p ^ i) + (-(u * v) + -(v * p ^ (-i)))
      = -((1 + u * p ^ i) * (1 + v * p ^ (-i))) := by linear_combination (u * v) * hpi
  simp only [poissonWeight, rightReal, mul_pow]
  rw [show Real.exp (-(1 + u * p ^ i)) * (1 + u * p ^ i) ^ x / (x ! : ℝ)
      * (Real.exp (-(u * v)) * (Real.exp (-(v * p ^ (-i))) * (1 + v * p ^ (-i)) ^ x))
      = Real.exp (-(1 + u * p ^ i)) * (Real.exp (-(u * v)) * Real.exp (-(v * p ^ (-i))))
        * ((1 + u * p ^ i) ^ x * (1 + v * p ^ (-i)) ^ x) / (x ! : ℝ) by ring,
    ← Real.exp_add, ← Real.exp_add, hexp]

lemma summable_matrixReal_mul_rightReal (hp0 : 0 < p) (hp1 : p ≤ 1) (hv : 0 ≤ v) (i : ℤ)
    (x : ℕ) : Summable fun y : ℕ ↦ matrixReal p x y * rightReal p v i y := by
  have ht0 : 0 ≤ v * p ^ (-i) := mul_zpow_neg_nonneg hp0 hv i
  have h := (summable_matrixReal_mul_pow hp0.le hp1
    (show (0 : ℝ) ≤ 1 + v * p ^ (-i) by linarith) x).mul_left (Real.exp (-(v * p ^ (-i))))
  exact h.congr fun y ↦ by simp only [rightReal]; ring

lemma summable_poissonWeight_mul_rightReal (hp0 : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ℤ) :
    Summable fun x : ℕ ↦ poissonWeight (1 + u * p ^ i) x * rightReal p v i x := by
  have ht0 : 0 ≤ v * p ^ (-i) := mul_zpow_neg_nonneg hp0 hv i
  have ha : (0 : ℝ) ≤ 1 + u * p ^ i := by
    have := mul_nonneg hu (zpow_pos hp0 i).le; linarith
  have h := (summable_poissonWeight_mul_pow ha
    (show (0 : ℝ) ≤ 1 + v * p ^ (-i) by linarith)).mul_left (Real.exp (-(v * p ^ (-i))))
  exact h.congr fun x ↦ by simp only [rightReal]; ring

end RightVector

/-! ## The transfer matrix, Georgii's boundary laws (11.29), and the phase transition -/

section Transfer

/-- **Georgii (11.26)** as an `ℝ≥0∞`-valued matrix on the state space `E = ℤ₊ = ℕ`. -/
def matrix (p : ℝ) (x y : ℕ) : ℝ≥0∞ := ENNReal.ofReal (matrixReal p x y)

/-- **Georgii (11.29) at `v = 0`.** `ℓ^u_i(x) = 𝔭(1 + u p^i, x)`. -/
def entrance (p u : ℝ) (i : ℤ) (x : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (poissonWeight (1 + u * p ^ i) x)

variable {p u : ℝ}

lemma rate_pos (hp0 : 0 < p) (hu : 0 ≤ u) (i : ℤ) : 0 < 1 + u * p ^ i := by
  have : (0 : ℝ) ≤ u * p ^ i := mul_nonneg hu (zpow_pos hp0 i).le
  linarith

lemma matrix_pos (hp0 : 0 < p) (hp1 : p < 1) (x y : ℕ) : 0 < matrix p x y :=
  ENNReal.ofReal_pos.2 (matrixReal_pos hp0 hp1 x y)

lemma tsum_matrix (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℕ) : ∑' y : ℕ, matrix p x y = 1 := by
  simp only [matrix]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ matrixReal_nonneg hp0 hp1 x y)
    (summable_matrixReal hp0 hp1 x), tsum_matrixReal hp0 hp1 x, ENNReal.ofReal_one]

/-- Georgii's `Q` is a transfer matrix in the sense of (11.1): positive, with finite powers
because it is stochastic. -/
lemma isTransferMatrix (hp0 : 0 < p) (hp1 : p < 1) : IsTransferMatrix (matrix p) :=
  isTransferMatrix_of_stochastic (matrix_pos hp0 hp1) (tsum_matrix hp0.le hp1.le)

/-- **Georgii (11.32).** `Q^n(x, ·) = ℓ(x, p^n, ·) ∗ 𝔭(1 - p^n, ·)`: after `n` time units each of
the `x` initial individuals is still alive with probability `p^n`, independently of the others,
and the immigrants that arrived in the meantime form an independent `Poisson(1 - p^n)`
population. This is Georgii's induction: (11.22) splits the thinning of the `k` survivors and the
`l` immigrants of the previous step, (11.25) thins the Poisson part, (11.23) composes the two
binomial thinnings, and (11.24) merges the two Poisson parts — all of it packaged in
`hasSum_binomialPoissonWeight_mul_binomialPoissonWeight`. The identity also holds for `n = 0`,
where `ℓ(x, 1, ·) ∗ 𝔭(0, ·) = δ_x`. -/
theorem matrix_pow_apply_singleton (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n x y : ℕ) :
    (Kernel.ofMatrix (matrix p) ^ n) x {y}
      = ENNReal.ofReal (binomialPoissonWeight (p ^ n) (1 - p ^ n) x y) := by
  induction n generalizing y with
  | zero =>
      rw [Kernel.pow_zero_apply_singleton, pow_zero, sub_self, binomialPoissonWeight_one_zero]
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · rw [Set.indicator_of_notMem (by simpa using hxy), ite_eq_right hxy,
          ENNReal.ofReal_zero]
  | succ n ih =>
      have hpn0 : (0 : ℝ) ≤ p ^ n := pow_nonneg hp0 n
      have hpn1 : p ^ n ≤ 1 := pow_le_one₀ hp0 hp1
      have hb : (0 : ℝ) ≤ 1 - p ^ n := by linarith
      have hq : (0 : ℝ) ≤ 1 - p := by linarith
      have hmul : ∀ w : ℕ, (Kernel.ofMatrix (matrix p) ^ n) x {w} * matrix p w y
          = ENNReal.ofReal (binomialPoissonWeight (p ^ n) (1 - p ^ n) x w
              * binomialPoissonWeight p (1 - p) w y) := fun w ↦ by
        rw [ih w,
          show matrix p w y = ENNReal.ofReal (binomialPoissonWeight p (1 - p) w y) from rfl,
          ← ENNReal.ofReal_mul (binomialPoissonWeight_nonneg hpn0 hpn1 hb x w)]
      have hkey := hasSum_binomialPoissonWeight_mul_binomialPoissonWeight
        (a := p ^ n) (q := 1 - p) hb hp1 x y
      have hrate : (1 - p ^ n) * p + (1 - p) = 1 - p ^ (n + 1) := by rw [pow_succ]; ring
      rw [Kernel.ofMatrix_pow_succ'_apply_singleton]
      simp only [hmul]
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun w ↦ mul_nonneg (binomialPoissonWeight_nonneg hpn0 hpn1 hb x w)
            (binomialPoissonWeight_nonneg hp0 hp1 hq w y)) hkey.summable,
        hkey.tsum_eq, ← pow_succ, hrate]

/-- **Georgii (11.29) at `v = 0`:** `ℓ^u_i Q = ℓ^u_{i+1}`, because
`(1 + u p^i) p + (1 - p) = 1 + u p^{i+1}`. -/
theorem isEntranceLaw (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) :
    IsEntranceLaw (matrix p) (entrance p u) where
  pos i x := ENNReal.ofReal_pos.2 (poissonWeight_pos (rate_pos hp0 hu i) x)
  tsum_eq_one i := by
    simp only [entrance]
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun x ↦ poissonWeight_nonneg (rate_pos hp0 hu i).le x)
        (summable_poissonWeight (rate_pos hp0 hu i).le),
      tsum_poissonWeight (rate_pos hp0 hu i).le, ENNReal.ofReal_one]
  step i y := by
    have hmul : ∀ x : ℕ, entrance p u i x * matrix p x y
        = ENNReal.ofReal (poissonWeight (1 + u * p ^ i) x * matrixReal p x y) := fun x ↦
      (ENNReal.ofReal_mul (poissonWeight_nonneg (rate_pos hp0 hu i).le x)).symm
    have hrate : (1 + u * p ^ i) * p + (1 - p) = 1 + u * p ^ (i + 1) := by
      rw [zpow_add_one₀ hp0.ne' i]; ring
    simp only [hmul]
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun x ↦ mul_nonneg (poissonWeight_nonneg (rate_pos hp0 hu i).le x)
          (matrixReal_nonneg hp0.le hp1.le x y))
        (summable_poissonWeight_mul_matrixReal (rate_pos hp0 hu i).le hp1.le y),
      tsum_poissonWeight_mul_matrixReal (rate_pos hp0 hu i).le hp1.le y, hrate]
    rfl

/-! ### Georgii Theorem (11.31), Step 1: the limits of the rows `Q^n(x_n, ·)` -/

section RowLimits

open Filter
open scoped Topology

/-- `Q^n(x, 0) = (1 - p^n)^x e^{-(1 - p^n)}`: after `n` steps the whole initial population is
extinct and no immigrant is alive. This is the quantity whose ratios Georgii uses in Step 1 of
the proof of Theorem (11.31). -/
theorem matrix_pow_apply_zero (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n x : ℕ) :
    (Kernel.ofMatrix (matrix p) ^ n) x {0}
      = ENNReal.ofReal ((1 - p ^ n) ^ x * Real.exp (-(1 - p ^ n))) := by
  rw [matrix_pow_apply_singleton hp0 hp1 n x 0]
  congr 1
  simp [binomialPoissonWeight, binomialWeight, poissonWeight_zero]

lemma continuous_poissonWeight (k : ℕ) : Continuous fun a : ℝ ↦ poissonWeight a k := by
  unfold poissonWeight
  fun_prop

/-- **Georgii Theorem (11.31), Step 1 (the limit).** If `m_n → ∞` and `x_n p^{m_n} → a`, then
`Q^{m_n}(x_n, ·) → 𝔭(1 + a, ·)`.

By (11.32) the row `Q^m(x, ·)` is the convolution `ℓ(x, p^m, ·) ∗ 𝔭(1 - p^m, ·)`, a *finite* sum
at each `y`; the binomial factor converges to `𝔭(a, ·)` by the Poisson limit theorem
(`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul`) and the Poisson factor to `𝔭(1, ·)`,
and `𝔭(a, ·) ∗ 𝔭(1, ·) = 𝔭(1 + a, ·)` by (11.24). -/
theorem tendsto_matrix_pow_apply_singleton (hp0 : 0 < p) (hp1 : p < 1)
    {x m : ℕ → ℕ} {a : ℝ} (hm : Tendsto m atTop atTop)
    (hlim : Tendsto (fun n ↦ (x n : ℝ) * p ^ m n) atTop (𝓝 a)) (y : ℕ) :
    Tendsto (fun n ↦ (Kernel.ofMatrix (matrix p) ^ m n) (x n) {y}) atTop
      (𝓝 (ENNReal.ofReal (poissonWeight (1 + a) y))) := by
  have hpm : Tendsto (fun n ↦ p ^ m n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).comp hm
  have hbin : ∀ k : ℕ, Tendsto (fun n ↦ binomialWeight (x n) (p ^ m n) k) atTop
      (𝓝 (poissonWeight a k)) := fun k ↦
    ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul hlim hpm k
  have hpois : ∀ k : ℕ, Tendsto (fun n ↦ poissonWeight (1 - p ^ m n) k) atTop
      (𝓝 (poissonWeight 1 k)) := fun k ↦ by
    refine ((continuous_poissonWeight k).tendsto 1).comp ?_
    simpa using tendsto_const_nhds.sub hpm
  have hconv : Tendsto (fun n ↦ binomialPoissonWeight (p ^ m n) (1 - p ^ m n) (x n) y) atTop
      (𝓝 (∑ k ∈ Finset.range (y + 1), poissonWeight a k * poissonWeight 1 (y - k))) :=
    tendsto_finsetSum _ fun k _ ↦ (hbin k).mul (hpois (y - k))
  have hval : (∑ k ∈ Finset.range (y + 1), poissonWeight a k * poissonWeight 1 (y - k))
      = poissonWeight (1 + a) y := by
    rw [sum_poissonWeight_mul_poissonWeight a 1 y, add_comm]
  rw [← hval]
  exact (ENNReal.tendsto_ofReal hconv).congr fun n ↦
    (matrix_pow_apply_singleton hp0.le hp1.le (m n) (x n) y).symm

/-- **Georgii Theorem (11.31), Step 1.** If `x_n p^n → u` then `Q^{n+i}(x_n, ·) → ℓ^u_i` for
every `i ∈ ℤ`, where `ℓ^u_i = 𝔭(1 + u p^i, ·)` is Georgii's left boundary vector (11.29). -/
theorem tendsto_matrix_pow_apply_singleton_entrance (hp0 : 0 < p) (hp1 : p < 1) {u : ℝ}
    {x : ℕ → ℕ} (hlim : Tendsto (fun n ↦ (x n : ℝ) * p ^ n) atTop (𝓝 u)) (i : ℤ) (y : ℕ) :
    Tendsto (fun n : ℕ ↦ (Kernel.ofMatrix (matrix p) ^ ((n : ℤ) + i).toNat) (x n) {y}) atTop
      (𝓝 (entrance p u i y)) := by
  have hm : Tendsto (fun n : ℕ ↦ ((n : ℤ) + i).toNat) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ⟨b + i.natAbs, fun n hn ↦ ?_⟩
    have hn' : (b : ℤ) + (i.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  have heq : ∀ᶠ n : ℕ in atTop,
      ((x n : ℝ) * p ^ n) * p ^ i = (x n : ℝ) * p ^ (((n : ℤ) + i).toNat) := by
    filter_upwards [eventually_ge_atTop i.natAbs] with n hn
    have hn' : (i.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hz : ((((n : ℤ) + i).toNat : ℕ) : ℤ) = (n : ℤ) + i := by omega
    rw [← zpow_natCast p (((n : ℤ) + i).toNat), hz, zpow_add₀ hp0.ne', zpow_natCast]
    ring
  exact tendsto_matrix_pow_apply_singleton hp0 hp1 hm
    (Tendsto.congr' heq (hlim.mul_const (p ^ i))) y

/-- **Georgii's Step-1 estimate** for Theorem (11.31): the ratio of two consecutive extinction
probabilities is at most `e · exp[-x p^m (1 - p)]`, because
`(1 - p^m)/(1 - p^{m+1}) ≤ 1 - p^m(1 - p)`. It is what forces the sequence `(x_n p^n)` to be
bounded when the ratio has a positive limit. -/
private lemma toReal_matrix_pow_apply_zero_div_le (hp0 : 0 < p) (hp1 : p < 1) (m x : ℕ) :
    ((Kernel.ofMatrix (matrix p) ^ m) x {0}).toReal
      / ((Kernel.ofMatrix (matrix p) ^ (m + 1)) x {0}).toReal
      ≤ Real.exp 1 * Real.exp (-((x : ℝ) * (p ^ m * (1 - p)))) := by
  set q : ℝ := p ^ m with hq
  have hq0 : 0 < q := pow_pos hp0 m
  have hq1 : q ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hqp : p ^ (m + 1) = q * p := by rw [hq, pow_succ]
  have hB1 : (0 : ℝ) < 1 - q * p := by nlinarith
  have hA0 : (0 : ℝ) ≤ 1 - q := by linarith
  have hAnn : (0 : ℝ) ≤ (1 - q) ^ x * Real.exp (-(1 - q)) :=
    mul_nonneg (pow_nonneg hA0 x) (Real.exp_pos _).le
  have hBpos : (0 : ℝ) < (1 - q * p) ^ x * Real.exp (-(1 - q * p)) :=
    mul_pos (pow_pos hB1 x) (Real.exp_pos _)
  rw [matrix_pow_apply_zero hp0.le hp1.le m x, matrix_pow_apply_zero hp0.le hp1.le (m + 1) x,
    ENNReal.toReal_ofReal hAnn, hqp, ENNReal.toReal_ofReal hBpos.le]
  have hsplit : ((1 - q) ^ x * Real.exp (-(1 - q))) / ((1 - q * p) ^ x * Real.exp (-(1 - q * p)))
      = ((1 - q) / (1 - q * p)) ^ x * Real.exp (q - q * p) := by
    rw [← div_mul_div_comm, ← Real.exp_sub, ← div_pow]
    congr 2
    ring
  rw [hsplit]
  have hbase : (1 - q) / (1 - q * p) ≤ 1 - q * (1 - p) := by
    rw [div_le_iff₀ hB1]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hq0.le hq0.le) hp0.le)
      (sub_nonneg.2 hp1.le)]
  have hpow : ((1 - q) / (1 - q * p)) ^ x ≤ Real.exp (-(q * (1 - p) * x)) :=
    (pow_le_pow_left₀ (by positivity) hbase x).trans
      (Real.one_sub_pow_le_exp_neg_mul (by nlinarith) x)
  have hexp : Real.exp (q - q * p) ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)
  calc ((1 - q) / (1 - q * p)) ^ x * Real.exp (q - q * p)
      ≤ Real.exp (-(q * (1 - p) * x)) * Real.exp 1 :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp 1 * Real.exp (-((x : ℝ) * (p ^ m * (1 - p)))) := by
        rw [mul_comm]
        congr 2
        rw [hq]
        ring

/-- **Georgii Theorem (11.31), Step 1 (the existence of `u`).** If the ratios
`Q^{n-1}(x_n, 0)/Q^n(x_n, 0)` converge to a positive limit `c`, then `u = lim_n x_n p^n` exists
and is nonnegative.

Georgii's estimate `toReal_matrix_pow_apply_zero_div_le` bounds the ratio by
`e · exp[-x_n p^{n-1}(1 - p)]`, so a positive limit forces `(x_n p^n)` to be bounded; every
cluster point `u` of the bounded sequence satisfies `c = ℓ^u_{-1}(0)/ℓ^u_0(0) = exp(-u(1-p)/p)`
by `tendsto_matrix_pow_apply_singleton`, so the cluster point is unique and the sequence
converges. -/
theorem exists_tendsto_mul_pow_of_tendsto_ratio (hp0 : 0 < p) (hp1 : p < 1) {x : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c)
    (hratio : Tendsto (fun n : ℕ ↦
        ((Kernel.ofMatrix (matrix p) ^ (n - 1)) (x n) {0}).toReal
          / ((Kernel.ofMatrix (matrix p) ^ n) (x n) {0}).toReal) atTop (𝓝 c)) :
    ∃ u : ℝ, 0 ≤ u ∧ Tendsto (fun n : ℕ ↦ (x n : ℝ) * p ^ n) atTop (𝓝 u) := by
  have hq1 : (0 : ℝ) < 1 - p := by linarith
  set t : ℕ → ℝ := fun n ↦ (x n : ℝ) * p ^ n with hty
  have ht0 : ∀ n, 0 ≤ t n := fun n ↦ by positivity
  set R : ℕ → ℝ := fun n ↦ ((Kernel.ofMatrix (matrix p) ^ (n - 1)) (x n) {0}).toReal
      / ((Kernel.ofMatrix (matrix p) ^ n) (x n) {0}).toReal with hRy
  -- Step 1a: the sequence `(t n)` is bounded.
  set M : ℝ := -(p * Real.log (c / (2 * Real.exp 1))) / (1 - p) with hMy
  have hbdd : ∀ᶠ n in atTop, t n ≤ M := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.1 hratio).1 (c / 2) (by linarith)] with n hn hgt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hle : R (m + 1) ≤ Real.exp 1 * Real.exp (-((x (m + 1) : ℝ) * (p ^ m * (1 - p)))) := by
      simpa only [hRy, Nat.add_sub_cancel] using
        toReal_matrix_pow_apply_zero_div_le hp0 hp1 m (x (m + 1))
    have hpm : (0 : ℝ) < p ^ m := pow_pos hp0 m
    have hrewrite : (x (m + 1) : ℝ) * (p ^ m * (1 - p)) = t (m + 1) * (1 - p) / p := by
      rw [hty]
      field_simp [pow_succ]
      ring
    rw [hrewrite] at hle
    have hexp : c / (2 * Real.exp 1) < Real.exp (-(t (m + 1) * (1 - p) / p)) := by
      have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (-(t (m + 1) * (1 - p) / p))]
    have hlog := Real.log_lt_log (by positivity) hexp
    rw [Real.log_exp] at hlog
    have hkey : t (m + 1) * (1 - p) / p < -Real.log (c / (2 * Real.exp 1)) := by linarith
    rw [div_lt_iff₀ hp0] at hkey
    rw [hMy, le_div_iff₀ hq1]
    linarith
  -- Step 1b: every cluster point of `(t n)` equals `u₀`.
  set u₀ : ℝ := -(p * Real.log c) / (1 - p) with hu₀y
  have hcluster : ∀ θ : ℕ → ℕ, Tendsto θ atTop atTop → ∀ a : ℝ,
      Tendsto (fun j ↦ t (θ j)) atTop (𝓝 a) → a = u₀ := by
    intro θ hθ a ha
    have hden : Tendsto (fun j ↦ (Kernel.ofMatrix (matrix p) ^ θ j) (x (θ j)) {0}) atTop
        (𝓝 (ENNReal.ofReal (poissonWeight (1 + a) 0))) :=
      tendsto_matrix_pow_apply_singleton hp0 hp1 hθ ha 0
    have hθ1 : Tendsto (fun j ↦ θ j - 1) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b ↦ ?_
      obtain ⟨j₀, hj₀⟩ := tendsto_atTop_atTop.1 hθ (b + 1)
      exact ⟨j₀, fun j hj ↦ by have := hj₀ j hj; omega⟩
    have hnumlim : Tendsto (fun j ↦ (x (θ j) : ℝ) * p ^ (θ j - 1)) atTop (𝓝 (a / p)) := by
      refine Tendsto.congr' ?_ (ha.div_const p)
      filter_upwards [hθ.eventually_ge_atTop 1] with j hj
      simp only [hty]
      have hpj : p ^ (θ j) = p ^ (θ j - 1) * p := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpj]
      field_simp
    have hnum : Tendsto (fun j ↦ (Kernel.ofMatrix (matrix p) ^ (θ j - 1)) (x (θ j)) {0}) atTop
        (𝓝 (ENNReal.ofReal (poissonWeight (1 + a / p) 0))) :=
      tendsto_matrix_pow_apply_singleton hp0 hp1 hθ1 hnumlim 0
    have hnumR : Tendsto (fun j ↦ ((Kernel.ofMatrix (matrix p) ^ (θ j - 1)) (x (θ j)) {0}).toReal)
        atTop (𝓝 (Real.exp (-(1 + a / p)))) := by
      have hval : (ENNReal.ofReal (poissonWeight (1 + a / p) 0)).toReal
          = Real.exp (-(1 + a / p)) := by
        rw [poissonWeight_zero, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      have h1 : Tendsto (fun j ↦ ((Kernel.ofMatrix (matrix p) ^ (θ j - 1)) (x (θ j)) {0}).toReal)
          atTop (𝓝 (ENNReal.ofReal (poissonWeight (1 + a / p) 0)).toReal) :=
        (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hnum
      rwa [hval] at h1
    have hdenR : Tendsto (fun j ↦ ((Kernel.ofMatrix (matrix p) ^ θ j) (x (θ j)) {0}).toReal)
        atTop (𝓝 (Real.exp (-(1 + a)))) := by
      have hval : (ENNReal.ofReal (poissonWeight (1 + a) 0)).toReal = Real.exp (-(1 + a)) := by
        rw [poissonWeight_zero, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      have h1 : Tendsto (fun j ↦ ((Kernel.ofMatrix (matrix p) ^ θ j) (x (θ j)) {0}).toReal)
          atTop (𝓝 (ENNReal.ofReal (poissonWeight (1 + a) 0)).toReal) :=
        (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hden
      rwa [hval] at h1
    have hRlim : Tendsto (fun j ↦ R (θ j)) atTop
        (𝓝 (Real.exp (-(1 + a / p)) / Real.exp (-(1 + a)))) :=
      hnumR.div hdenR (Real.exp_pos _).ne'
    have hRc : Tendsto (fun j ↦ R (θ j)) atTop (𝓝 c) := hratio.comp hθ
    have heq : Real.exp (-(1 + a / p)) / Real.exp (-(1 + a)) = c :=
      tendsto_nhds_unique hRlim hRc
    rw [← Real.exp_sub] at heq
    have hlog : -(1 + a / p) - -(1 + a) = Real.log c := by
      rw [← heq, Real.log_exp]
    have hpa : a - a / p = Real.log c := by linarith
    have hpne : p ≠ 0 := hp0.ne'
    have hmul : a * p - a = p * Real.log c := by
      field_simp at hpa
      linarith
    rw [hu₀y, eq_div_iff (by linarith : (1 : ℝ) - p ≠ 0)]
    linarith
  -- Step 1c: a bounded sequence with a unique cluster point converges.
  have hconv : Tendsto t atTop (𝓝 u₀) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hfreq : ∃ᶠ j in atTop, t (ns j) ∈ Set.Icc 0 M := by
      refine ((hns.eventually hbdd).mono fun j hj ↦ ?_).frequently
      exact ⟨ht0 _, hj⟩
    obtain ⟨b, _, ms, hms, hmslim⟩ :=
      tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc 0 M) hfreq
    refine ⟨ms, ?_⟩
    have hθ : Tendsto (fun j ↦ ns (ms j)) atTop atTop := hns.comp hms.tendsto_atTop
    have hb : b = u₀ := hcluster _ hθ b hmslim
    rw [← hb]
    exact hmslim
  exact ⟨u₀, ge_of_tendsto' hconv ht0, hconv⟩

/-- **Georgii Theorem (11.31), Step 1**, in full: let `(x_n)` be a sequence in `E` for which
`c = lim_n Q^{n-1}(x_n, 0)/Q^n(x_n, 0)` exists and is positive. Then `u = lim_n x_n p^n` exists
and `lim_n Q^{n+i}(x_n, ·) = ℓ^u_i` for every `i ∈ ℤ`.

This is the point at which Steps 2 and 4 of Georgii's proof read off the parameter `u` of an
extreme Gibbs measure from the limit formulas of Theorem (11.9)(c). -/
theorem exists_tendsto_matrix_pow_apply_singleton_of_tendsto_ratio (hp0 : 0 < p) (hp1 : p < 1)
    {x : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun n : ℕ ↦
        ((Kernel.ofMatrix (matrix p) ^ (n - 1)) (x n) {0}).toReal
          / ((Kernel.ofMatrix (matrix p) ^ n) (x n) {0}).toReal) atTop (𝓝 c)) :
    ∃ u : ℝ, 0 ≤ u ∧ Tendsto (fun n : ℕ ↦ (x n : ℝ) * p ^ n) atTop (𝓝 u) ∧
      ∀ (i : ℤ) (y : ℕ), Tendsto
        (fun n : ℕ ↦ (Kernel.ofMatrix (matrix p) ^ ((n : ℤ) + i).toNat) (x n) {y}) atTop
        (𝓝 (entrance p u i y)) := by
  obtain ⟨u, hu0, hu⟩ := exists_tendsto_mul_pow_of_tendsto_ratio hp0 hp1 hc hratio
  exact ⟨u, hu0, hu, fun i y ↦ tendsto_matrix_pow_apply_singleton_entrance hp0 hp1 hu i y⟩

end RowLimits

/-- **Georgii (11.29).** The right vector `e^{-uv} r^v_i` of Georgii's boundary law, as an
`ℝ≥0∞`-valued function. -/
def right (p u v : ℝ) (i : ℤ) (x : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(u * v)) * rightReal p v i x)

variable {v : ℝ}

lemma right_pos (hp0 : 0 < p) (hv : 0 ≤ v) (i : ℤ) (x : ℕ) : 0 < right p u v i x :=
  ENNReal.ofReal_pos.2 (mul_pos (Real.exp_pos _) (rightReal_pos hp0 hv i x))

/-- At `v = 0` the right vectors are identically `1`, because `α = 𝔭(1, ·)`; Georgii's boundary
law then degenerates to the entrance law `{ℓ^u_i}`. -/
@[simp] lemma right_zero (i : ℤ) (x : ℕ) : right p u 0 i x = 1 := by
  simp [right, rightReal]

/-- **Georgii (11.29).** `{ℓ^u_i, e^{-uv} r^v_i : i ∈ ℤ}` is a boundary law for `Q`: the three
conditions are `ℓ^u_i Q = ℓ^u_{i+1}` (the entrance law `isEntranceLaw`), `Q r^v_i = r^v_{i-1}`
(`tsum_matrixReal_mul_rightReal`), and the normalisation `ℓ^u_i r^v_i = e^{uv}`
(`tsum_poissonWeight_mul_rightReal`). -/
theorem isBoundaryLaw (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsBoundaryLaw (matrix p) (entrance p u) (right p u v) := by
  have hC : (0 : ℝ) ≤ Real.exp (-(u * v)) := (Real.exp_pos _).le
  refine IsBoundaryLaw.of_tsum
    (fun i x ↦ ENNReal.ofReal_pos.2 (poissonWeight_pos (rate_pos hp0 hu i) x))
    (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun i x ↦ right_pos hp0 hv i x)
    (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun i y ↦ (isEntranceLaw hp0 hp1 hu).step i y)
    (fun i x ↦ ?_) (fun i ↦ ?_)
  · have hmul : ∀ y : ℕ, matrix p x y * right p u v i y
        = ENNReal.ofReal (matrixReal p x y * (Real.exp (-(u * v)) * rightReal p v i y)) :=
      fun y ↦ (ENNReal.ofReal_mul (matrixReal_nonneg hp0.le hp1.le x y)).symm
    have hnn : ∀ y : ℕ, 0 ≤ matrixReal p x y * (Real.exp (-(u * v)) * rightReal p v i y) :=
      fun y ↦ mul_nonneg (matrixReal_nonneg hp0.le hp1.le x y)
        (mul_nonneg hC (rightReal_pos hp0 hv i y).le)
    have hcongr : (fun y : ℕ ↦ matrixReal p x y * (Real.exp (-(u * v)) * rightReal p v i y))
        = fun y : ℕ ↦ Real.exp (-(u * v)) * (matrixReal p x y * rightReal p v i y) :=
      funext fun y ↦ by ring
    have hsum : Summable
        fun y : ℕ ↦ matrixReal p x y * (Real.exp (-(u * v)) * rightReal p v i y) := by
      rw [hcongr]
      exact (summable_matrixReal_mul_rightReal hp0 hp1.le hv i x).mul_left _
    have htsum : (∑' y : ℕ, matrixReal p x y * (Real.exp (-(u * v)) * rightReal p v i y))
        = Real.exp (-(u * v)) * rightReal p v (i - 1) x := by
      rw [hcongr, tsum_mul_left, tsum_matrixReal_mul_rightReal hp0 hp1.le hv i x]
    simp only [hmul]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, htsum]
    rfl
  · have hmul : ∀ x : ℕ, entrance p u i x * right p u v i x
        = ENNReal.ofReal (poissonWeight (1 + u * p ^ i) x
            * (Real.exp (-(u * v)) * rightReal p v i x)) :=
      fun x ↦ (ENNReal.ofReal_mul (poissonWeight_nonneg (rate_pos hp0 hu i).le x)).symm
    have hnn : ∀ x : ℕ, 0 ≤ poissonWeight (1 + u * p ^ i) x
        * (Real.exp (-(u * v)) * rightReal p v i x) :=
      fun x ↦ mul_nonneg (poissonWeight_nonneg (rate_pos hp0 hu i).le x)
        (mul_nonneg hC (rightReal_pos hp0 hv i x).le)
    have hcongr : (fun x : ℕ ↦ poissonWeight (1 + u * p ^ i) x
          * (Real.exp (-(u * v)) * rightReal p v i x))
        = fun x : ℕ ↦ Real.exp (-(u * v))
            * (poissonWeight (1 + u * p ^ i) x * rightReal p v i x) := funext fun x ↦ by ring
    have hsum : Summable fun x : ℕ ↦ poissonWeight (1 + u * p ^ i) x
        * (Real.exp (-(u * v)) * rightReal p v i x) := by
      rw [hcongr]
      exact (summable_poissonWeight_mul_rightReal hp0 hu hv i).mul_left _
    have htsum : (∑' x : ℕ, poissonWeight (1 + u * p ^ i) x
        * (Real.exp (-(u * v)) * rightReal p v i x)) = 1 := by
      rw [hcongr, tsum_mul_left, tsum_poissonWeight_mul_rightReal hp0 hu hv i,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [hmul]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, htsum, ENNReal.ofReal_one]

/-- Georgii's `μ^{u,v}`, the Markov chain (11.10) of the boundary law `{ℓ^u_i, e^{-uv} r^v_i}`. -/
abbrev chain (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) : Measure (ℤ → ℕ) :=
  boundaryLawMeasure (isBoundaryLaw hp0 hp1 hu hv)

/-- `μ^{u,v} ∈ 𝒢(Q)`: Theorem (11.9)(a). -/
theorem isGibbsMeasure_chain (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (transferSpecification (matrix p) (isTransferMatrix hp0 hp1)).IsGibbsMeasure
      (chain hp0 hp1 hu hv) :=
  isGibbsMeasure_transferSpecification_boundaryLawMeasure _ _

/-- **`𝒢(γ^Q) ≠ ∅`.** Georgii's boundary law (11.29) at `u = v = 0` is the shift-invariant
Markov chain `μ_Q = μ^{0,0}`, and it is a Gibbs measure; so the non-emptiness of `𝒢(γ^Q)` is
never a side condition in this file. -/
lemma nonempty_G (hp0 : 0 < p) (hp1 : p < 1) :
    (G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))).Nonempty :=
  ⟨chain hp0 hp1 le_rfl le_rfl, inferInstance, isGibbsMeasure_chain hp0 hp1 le_rfl le_rfl⟩

/-- **Georgii (11.30).** `μ^{u,v}(σ_i = x) = 𝔭((1 + u p^i)(1 + v p^{-i}), x)`. -/
theorem chain_intervalCylinder_self (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (i : ℤ) (ω : ℤ → ℕ) :
    chain hp0 hp1 hu hv (intervalCylinder i i ω)
      = ENNReal.ofReal (poissonWeight ((1 + u * p ^ i) * (1 + v * p ^ (-i))) (ω i)) := by
  rw [chain, IsBoundaryLaw.boundaryLawMeasure_intervalCylinder_self _ i ω, entrance, right,
    ← ENNReal.ofReal_mul (poissonWeight_nonneg (rate_pos hp0 hu i).le (ω i)),
    poissonWeight_mul_exp_mul_rightReal hp0]

/-- For `u > 0` the one-site marginals of `μ^{u,0}` at the sites `0` and `1` differ: the rates
`1 + u` and `1 + u p` are different because `p < 1`. -/
theorem entrance_mul_right_zero_ne_one (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 < u) :
    entrance p u 0 0 * right p u 0 0 0 ≠ entrance p u 1 0 * right p u 0 1 0 := by
  have hlt : 1 + u * p ^ (1 : ℤ) < 1 + u * p ^ (0 : ℤ) := by
    simp only [zpow_one, zpow_zero, mul_one]
    nlinarith
  have h : poissonWeight (1 + u * p ^ (0 : ℤ)) 0 < poissonWeight (1 + u * p ^ (1 : ℤ)) 0 := by
    simp only [poissonWeight_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (poissonWeight_nonneg (rate_pos hp0 hu.le 0).le 0)).2 h
  simpa only [right_zero, mul_one, entrance] using this.ne

/-- **The Spitzer–Cox phase transition (Georgii §11.2).** For `0 < p < 1` and `u > 0` the Gibbs
measure `μ^{u,0}` of `γ^Q` is not shift invariant. -/
theorem not_mem_invariantG_chain (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 < u) :
    chain (v := 0) hp0 hp1 hu.le le_rfl ∉ invariantG
      (transferSpecification (matrix p) (isTransferMatrix hp0 hp1)) (shiftGroup ℤ ℕ) :=
  not_mem_invariantG_boundaryLawMeasure_of_marginal_ne (i := 0) (j := 1) (x := 0)
    (isBoundaryLaw hp0 hp1 hu.le le_rfl) (isTransferMatrix hp0 hp1)
    (entrance_mul_right_zero_ne_one hp0 hp1 hu)

/-- **The Spitzer–Cox phase transition (Georgii §11.2), the conclusion `|ex 𝒢(Q)| = ∞` of
Theorem (11.31).** -/
theorem infinite_extremePoints_G (hp0 : 0 < p) (hp1 : p < 1) :
    ((G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))).extremePoints
      ℝ≥0∞).Infinite :=
  infinite_extremePoints_G_of_exists_not_mem_invariantG _ _
    ⟨inferInstance, isGibbsMeasure_chain hp0 hp1 (zero_le_one' ℝ) (v := 0) le_rfl⟩
    (not_mem_invariantG_chain hp0 hp1 one_pos)

/-- **Georgii, before (11.31): the translates of `μ^{u,0}` are pairwise distinct** for `u > 0`. -/
theorem injective_map_shift_chain (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 < u) :
    Function.Injective
      fun j : ℤ ↦ (chain (v := 0) hp0 hp1 hu.le le_rfl).map (shift ℕ j).toFun :=
  injective_map_shift_of_not_mem_invariantG _ (isTransferMatrix hp0 hp1)
    ⟨inferInstance, isGibbsMeasure_chain hp0 hp1 hu.le le_rfl⟩ (not_mem_invariantG_chain hp0 hp1 hu)

/-- **Georgii, before (11.31): the measures `μ^{u,v}` are pairwise distinct.** The one-site
marginals (11.30) give `(1 + u p^i)(1 + v p^{-i}) = (1 + u' p^i)(1 + v' p^{-i})` for every `i`,
and the three indices `i = -1, 0, 1` already force `u = u'` and `v = v'`. -/
theorem eq_of_chain_eq (hp0 : 0 < p) (hp1 : p < 1) {u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (h : chain hp0 hp1 hu hv = chain hp0 hp1 hu' hv') :
    u = u' ∧ v = v' := by
  have hrate : ∀ i : ℤ, (1 + u * p ^ i) * (1 + v * p ^ (-i))
      = (1 + u' * p ^ i) * (1 + v' * p ^ (-i)) := by
    intro i
    have hc := congrArg (fun μ : Measure (ℤ → ℕ) ↦ μ (intervalCylinder i i fun _ ↦ 0)) h
    simp only [chain_intervalCylinder_self hp0 hp1 hu hv i fun _ ↦ 0,
      chain_intervalCylinder_self hp0 hp1 hu' hv' i fun _ ↦ 0, poissonWeight_zero] at hc
    have hexp := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (Real.exp_nonneg _)).1 hc
    have := Real.exp_eq_exp.1 hexp
    linarith
  have hw : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
  have hpinv : 0 < p⁻¹ := inv_pos.2 hp0
  have h0 := hrate 0
  have h1 := hrate 1
  have hm := hrate (-1)
  simp only [zpow_zero, neg_zero, mul_one, zpow_one, zpow_neg_one, neg_neg] at h0 h1 hm
  have hlt : p < p⁻¹ := by
    have hkey : (p⁻¹ - p) * p = 1 - p ^ 2 := by field_simp
    nlinarith
  have hgt : 2 < p + p⁻¹ := by
    have hkey : p + p⁻¹ - 2 = (1 - p) ^ 2 * p⁻¹ := by field_simp; ring
    nlinarith [pow_pos (show (0 : ℝ) < 1 - p by linarith) 2]
  have hdiff : (p - p⁻¹) * (u - u' - (v - v')) = 0 := by linear_combination h1 - hm
  have hsum : (u - u') * (1 - p) + (v - v') * (1 - p⁻¹) = 0 := by
    linear_combination h0 - h1 + (u * v - u' * v') * hw
  have he : u - u' = v - v' := by
    rcases mul_eq_zero.1 hdiff with hz | hz
    · exact absurd hz (by linarith)
    · linarith
  have h2 : (u - u') * (2 - p - p⁻¹) = 0 := by linear_combination hsum + (1 - p⁻¹) * he
  have hdu : u - u' = 0 := by
    rcases mul_eq_zero.1 h2 with hz | hz
    · exact hz
    · exact absurd hz (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **The Spitzer–Cox example has uncountably many phases (Georgii §11.2).** Already the
one-parameter subfamily `{μ^{u,0} : u ≥ 0}` of Gibbs measures for `γ^Q` is uncountable, so
`𝒢(γ^Q)` is not countable. Georgii's Theorem (11.31) says more, and is proved below
(`extremePoints_G_eq_range_chain`): the `μ^{u,v}` are exactly the *extreme* points of
`𝒢(γ^Q)`. -/
theorem not_countable_G (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ (G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))).Countable := by
  intro hc
  set f : ℝ → Measure (ℤ → ℕ) := fun t ↦
    chain (u := Real.exp t) (v := 0) hp0 hp1 (Real.exp_pos t).le le_rfl with hf
  have hinj : Function.Injective f := fun s t hst ↦
    Real.exp_eq_exp.1 (eq_of_chain_eq hp0 hp1 (Real.exp_pos s).le le_rfl
      (Real.exp_pos t).le le_rfl hst).1
  have hpre : f ⁻¹' (G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1)))
      = Set.univ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ, iff_true, hf]
    exact ⟨inferInstance, isGibbsMeasure_chain hp0 hp1 (Real.exp_pos t).le le_rfl⟩
  have hcount := hc.preimage hinj
  rw [hpre] at hcount
  exact Cardinal.not_countable_real hcount

end Transfer

/-! ## Georgii Theorem (11.31), Step 2: `ex 𝒢(Q) ⊆ {μ^{u,v} : u, v ≥ 0}`

Given `μ ∈ ex 𝒢(Q)`, Theorem (11.9)(c)
(`MeasureTheory.GibbsMeasure.Markov.exists_isBoundaryLaw_and_tendsto_of_mem_extremePoints`)
supplies a representing boundary law `{ℓ_i, r_i}` and two sequences realising it as a limit of
ratios of entries of powers of `Q`. Step 1 (`exists_tendsto_matrix_pow_apply_singleton_of_
tendsto_ratio`) turns the *left* sequence into a parameter `u ≥ 0` with `ℓ_i = c₁ ℓ^u_i` for
`i < 0`; the reversibility (11.28) of `α = 𝔭(1, ·)`, extended to all powers of `Q`
(`ofReal_poissonWeight_one_mul_matrix_pow_comm`), turns the *right* limits into left limits for
the second sequence, and Step 1 again gives `v ≥ 0` with `r_i = c₂ r^v_i` for `i > 0`. The
consistency equations `ℓ_i Q = ℓ_{i+1}` and `Q r_i = r_{i-1}` propagate both identities to every
`i ∈ ℤ`, and `ℓ_0 r_0 = 1 = ℓ^u_0 (e^{-uv} r^v_0)` normalises the two constants, so the two
boundary laws define the same measure (11.10). -/

section StepTwo

open Filter
open scoped Topology

variable {p : ℝ}

/-- **Georgii (11.28) in `ℝ≥0∞`**: `α(x) Q(x, y) = α(y) Q(y, x)` for `α = 𝔭(1, ·)`. No sign
hypothesis on `p` is needed — see `poissonWeight_one_mul_matrixReal_comm`. -/
lemma ofReal_poissonWeight_one_mul_matrix_comm (x y : ℕ) :
    ENNReal.ofReal (poissonWeight 1 x) * matrix p x y
      = ENNReal.ofReal (poissonWeight 1 y) * matrix p y x := by
  rw [matrix, matrix, ← ENNReal.ofReal_mul (poissonWeight_nonneg zero_le_one x),
    ← ENNReal.ofReal_mul (poissonWeight_nonneg zero_le_one y),
    poissonWeight_one_mul_matrixReal_comm]

/-- **Georgii (11.28) for every power of `Q`**: `α` is reversible for `Q^n`,
`α(x) Q^n(x, y) = α(y) Q^n(y, x)`. Georgii uses this in Step 2 of the proof of Theorem (11.31)
to convert the limit formula for the right vectors `r_i` into one for left vectors. -/
theorem ofReal_poissonWeight_one_mul_matrix_pow_comm (n : ℕ) (x y : ℕ) :
    ENNReal.ofReal (poissonWeight 1 x) * (Kernel.ofMatrix (matrix p) ^ n) x {y}
      = ENNReal.ofReal (poissonWeight 1 y) * (Kernel.ofMatrix (matrix p) ^ n) y {x} := by
  induction n generalizing x y with
  | zero =>
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · rw [Kernel.pow_zero_apply_singleton, Kernel.pow_zero_apply_singleton,
        Set.indicator_of_notMem (by simpa using hxy),
        Set.indicator_of_notMem (by simpa using Ne.symm hxy), mul_zero, mul_zero]
  | succ n ih =>
    rw [Kernel.ofMatrix_pow_succ_apply_singleton, Kernel.ofMatrix_pow_succ'_apply_singleton,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    calc ENNReal.ofReal (poissonWeight 1 x)
            * (matrix p x w * (Kernel.ofMatrix (matrix p) ^ n) w {y})
        = (ENNReal.ofReal (poissonWeight 1 x) * matrix p x w)
            * (Kernel.ofMatrix (matrix p) ^ n) w {y} := by ring
      _ = (ENNReal.ofReal (poissonWeight 1 w) * matrix p w x)
            * (Kernel.ofMatrix (matrix p) ^ n) w {y} := by
          rw [ofReal_poissonWeight_one_mul_matrix_comm]
      _ = (ENNReal.ofReal (poissonWeight 1 w) * (Kernel.ofMatrix (matrix p) ^ n) w {y})
            * matrix p w x := by ring
      _ = (ENNReal.ofReal (poissonWeight 1 y) * (Kernel.ofMatrix (matrix p) ^ n) y {w})
            * matrix p w x := by rw [ih]
      _ = ENNReal.ofReal (poissonWeight 1 y)
            * ((Kernel.ofMatrix (matrix p) ^ n) y {w} * matrix p w x) := by ring

/-- **Georgii Theorem (11.31), Step 2.** Every extreme Gibbs measure for the Spitzer–Cox matrix
is one of the measures `μ^{u,v}` of (11.29)–(11.10). -/
theorem exists_eq_chain_of_mem_extremePoints (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ (G (transferSpecification (matrix p)
      (isTransferMatrix hp0 hp1))).extremePoints ℝ≥0∞) :
    ∃ (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v), μ = chain hp0 hp1 hu hv := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.1.1
  obtain ⟨ℓ, r, hbl, rfl, ⟨x, hx⟩, ⟨z, hz⟩⟩ :=
    exists_isBoundaryLaw_and_tendsto_of_mem_extremePoints (isTransferMatrix hp0 hp1) hμ 0
  have hℓ0 : (0 : ℝ) < (ℓ 0 0).toReal :=
    ENNReal.toReal_pos (hbl.left_pos 0 0).ne' (hbl.left_ne_top 0 0)
  have hr0 : (0 : ℝ) < (r 0 0).toReal :=
    ENNReal.toReal_pos (hbl.right_pos 0 0).ne' (hbl.right_ne_top 0 0)
  have hidx : ∀ n : ℕ, ((n : ℤ) + (-1)).toNat = n - 1 := fun n ↦ by omega
  /- ### The left vectors -/
  have hratio := hx (-1) (by norm_num) 0
  simp_rw [hidx] at hratio
  obtain ⟨u, hu0, -, hurow⟩ := exists_tendsto_matrix_pow_apply_singleton_of_tendsto_ratio
    hp0 hp1 (div_pos (ENNReal.toReal_pos (hbl.left_pos (-1) 0).ne'
      (hbl.left_ne_top (-1) 0)) hℓ0) hratio
  have hE_top : ∀ (i : ℤ) (y : ℕ), entrance p u i y ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hE_ne : ∀ (i : ℤ) (y : ℕ), entrance p u i y ≠ 0 := fun i y ↦
    (ENNReal.ofReal_pos.2 (poissonWeight_pos (rate_pos hp0 hu0 i) y)).ne'
  have hdenom : Tendsto (fun n : ℕ ↦
      ((Kernel.ofMatrix (matrix p) ^ n) (x n) {0}).toReal) atTop
      (𝓝 (entrance p u 0 0).toReal) := by
    have := (ENNReal.tendsto_toReal (hE_top 0 0)).comp (hurow 0 0)
    simpa [Function.comp_def] using this
  have hleftneg : ∀ i : ℤ, i < 0 → ∀ y : ℕ,
      ℓ i y * entrance p u 0 0 = ℓ 0 0 * entrance p u i y := by
    intro i hi y
    have hnum : Tendsto (fun n : ℕ ↦
        ((Kernel.ofMatrix (matrix p) ^ ((n : ℤ) + i).toNat) (x n) {y}).toReal) atTop
        (𝓝 (entrance p u i y).toReal) :=
      ((ENNReal.tendsto_toReal (hE_top i y)).comp (hurow i y) :)
    have heq := tendsto_nhds_unique (hx i hi y)
      (hnum.div hdenom (ENNReal.toReal_pos (hE_ne 0 0) (hE_top 0 0)).ne')
    exact (ENNReal.mul_eq_mul_of_toReal_div_eq (hbl.left_ne_top i y) (hbl.left_pos 0 0).ne'
      (hbl.left_ne_top 0 0) (hE_top i y) (hE_ne 0 0) (hE_top 0 0) heq).trans (mul_comm _ _)
  have hleftstep : ∀ i : ℤ, (∀ y : ℕ, ℓ i y * entrance p u 0 0 = ℓ 0 0 * entrance p u i y) →
      ∀ y : ℕ, ℓ (i + 1) y * entrance p u 0 0 = ℓ 0 0 * entrance p u (i + 1) y := by
    intro i hi y
    rw [← hbl.tsum_left_mul i y, ← (isEntranceLaw hp0 hp1 hu0).step i y,
      ← ENNReal.tsum_mul_right (a := entrance p u 0 0) (f := fun s ↦ ℓ i s * matrix p s y),
      ← ENNReal.tsum_mul_left (a := ℓ 0 0) (f := fun s ↦ entrance p u i s * matrix p s y)]
    refine tsum_congr fun s ↦ ?_
    calc ℓ i s * matrix p s y * entrance p u 0 0
        = (ℓ i s * entrance p u 0 0) * matrix p s y := by ring
      _ = (ℓ 0 0 * entrance p u i s) * matrix p s y := by rw [hi s]
      _ = ℓ 0 0 * (entrance p u i s * matrix p s y) := by ring
  have hleft : ∀ (i : ℤ) (y : ℕ), ℓ i y * entrance p u 0 0 = ℓ 0 0 * entrance p u i y := by
    have hup : ∀ k : ℕ, ∀ y : ℕ,
        ℓ (-1 + (k : ℤ)) y * entrance p u 0 0 = ℓ 0 0 * entrance p u (-1 + (k : ℤ)) y := by
      intro k
      induction k with
      | zero => simpa using hleftneg (-1) (by norm_num)
      | succ m ihm =>
        intro y
        have hcast : (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = (-1 + (m : ℤ)) + 1 := by push_cast; ring
        rw [hcast]
        exact hleftstep (-1 + (m : ℤ)) ihm y
    intro i
    rcases lt_or_ge i (-1) with hi | hi
    · exact hleftneg i (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = -1 + (k : ℤ) := ⟨(i + 1).toNat, by omega⟩
      exact hup k
  /- ### The right vectors, via the reversibility of `α` -/
  have hα : ∀ s : ℕ, (0 : ℝ) < poissonWeight 1 s := fun s ↦ poissonWeight_pos one_pos s
  have hαreal : ∀ s : ℕ, (ENNReal.ofReal (poissonWeight 1 s)).toReal = poissonWeight 1 s :=
    fun s ↦ ENNReal.toReal_ofReal (hα s).le
  have hzform : ∀ i : ℤ, 0 < i → ∀ y : ℕ, Tendsto
      (fun n : ℕ ↦ ((Kernel.ofMatrix (matrix p) ^ ((n : ℤ) - i).toNat) (z n) {y}).toReal
        / ((Kernel.ofMatrix (matrix p) ^ n) (z n) {0}).toReal) atTop
      (𝓝 ((poissonWeight 1 y / poissonWeight 1 0)
        * ((r i y).toReal / (r 0 0).toReal))) := by
    intro i hi y
    have hpt : ∀ n : ℕ,
        ((Kernel.ofMatrix (matrix p) ^ ((n : ℤ) - i).toNat) (z n) {y}).toReal
          / ((Kernel.ofMatrix (matrix p) ^ n) (z n) {0}).toReal
        = (poissonWeight 1 y / poissonWeight 1 0)
          * (((Kernel.ofMatrix (matrix p) ^ ((n : ℤ) - i).toNat) y {z n}).toReal
            / ((Kernel.ofMatrix (matrix p) ^ n) (0 : ℕ) {z n}).toReal) := by
      intro n
      have hA := congrArg ENNReal.toReal
        (ofReal_poissonWeight_one_mul_matrix_pow_comm (p := p) ((n : ℤ) - i).toNat y (z n))
      have hB := congrArg ENNReal.toReal
        (ofReal_poissonWeight_one_mul_matrix_pow_comm (p := p) n 0 (z n))
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hαreal, hαreal] at hA hB
      rw [show ((Kernel.ofMatrix (matrix p) ^ ((n : ℤ) - i).toNat) (z n) {y}).toReal
          / ((Kernel.ofMatrix (matrix p) ^ n) (z n) {0}).toReal
          = (poissonWeight 1 (z n)
              * ((Kernel.ofMatrix (matrix p) ^ ((n : ℤ) - i).toNat) (z n) {y}).toReal)
            / (poissonWeight 1 (z n)
              * ((Kernel.ofMatrix (matrix p) ^ n) (z n) {0}).toReal) from
          (mul_div_mul_left _ _ (hα (z n)).ne').symm, ← hA, ← hB, div_mul_div_comm]
    exact ((hz i hi y).const_mul (poissonWeight 1 y / poissonWeight 1 0)).congr
      fun n ↦ (hpt n).symm
  have hr1 : (0 : ℝ) < (r 1 0).toReal :=
    ENNReal.toReal_pos (hbl.right_pos 1 0).ne' (hbl.right_ne_top 1 0)
  have hratio2 := hzform 1 one_pos 0
  rw [div_self (hα 0).ne', one_mul] at hratio2
  have hidx2 : ∀ n : ℕ, ((n : ℤ) - 1).toNat = n - 1 := fun n ↦ by omega
  simp_rw [hidx2] at hratio2
  obtain ⟨v, hv0, -, hvrow⟩ := exists_tendsto_matrix_pow_apply_singleton_of_tendsto_ratio
    hp0 hp1 (div_pos hr1 hr0) hratio2
  have hF_top : ∀ (i : ℤ) (y : ℕ), entrance p v i y ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hF_ne : ∀ (i : ℤ) (y : ℕ), entrance p v i y ≠ 0 := fun i y ↦
    (ENNReal.ofReal_pos.2 (poissonWeight_pos (rate_pos hp0 hv0 i) y)).ne'
  have hdenom2 : Tendsto (fun n : ℕ ↦
      ((Kernel.ofMatrix (matrix p) ^ n) (z n) {0}).toReal) atTop
      (𝓝 (entrance p v 0 0).toReal) := by
    have := (ENNReal.tendsto_toReal (hF_top 0 0)).comp (hvrow 0 0)
    simpa [Function.comp_def] using this
  -- the ratio identity for Georgii's `r^v`
  have hR_top : ∀ (i : ℤ) (y : ℕ), right p u v i y ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hR_ne : ∀ (i : ℤ) (y : ℕ), right p u v i y ≠ 0 := fun i y ↦ (right_pos hp0 hv0 i y).ne'
  have hrightratio : ∀ (i : ℤ) (y : ℕ),
      (right p u v i y).toReal / (right p u v 0 0).toReal
        = (poissonWeight 1 0 / poissonWeight 1 y)
          * ((entrance p v (-i) y).toReal / (entrance p v 0 0).toReal) := by
    intro i y
    have hEval : ∀ (j : ℤ) (s : ℕ), (entrance p v j s).toReal = poissonWeight (1 + v * p ^ j) s :=
      fun j s ↦ ENNReal.toReal_ofReal (poissonWeight_nonneg (rate_pos hp0 hv0 j).le s)
    have hRval : ∀ (j : ℤ) (s : ℕ), (right p u v j s).toReal
        = Real.exp (-(u * v)) * rightReal p v j s := fun j s ↦
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (rightReal_pos hp0 hv0 j s).le)
    have hexp : Real.exp (-(u * v)) ≠ 0 := (Real.exp_pos _).ne'
    have hP0 : (0 : ℝ) < poissonWeight (1 + v * p ^ (0 : ℤ)) 0 :=
      poissonWeight_pos (rate_pos hp0 hv0 0) 0
    rw [hRval, hRval, hEval, hEval, rightReal_eq_poissonWeight_div,
      rightReal_eq_poissonWeight_div, neg_zero]
    field_simp
  have hrightpos : ∀ i : ℤ, 0 < i → ∀ y : ℕ,
      r i y * right p u v 0 0 = r 0 0 * right p u v i y := by
    intro i hi y
    have hnum : Tendsto (fun n : ℕ ↦
        ((Kernel.ofMatrix (matrix p) ^ ((n : ℤ) - i).toNat) (z n) {y}).toReal) atTop
        (𝓝 (entrance p v (-i) y).toReal) := by
      have := (ENNReal.tendsto_toReal (hF_top (-i) y)).comp (hvrow (-i) y)
      simpa [Function.comp_def, sub_eq_add_neg] using this
    have heq := tendsto_nhds_unique (hzform i hi y)
      (hnum.div hdenom2 (ENNReal.toReal_pos (hF_ne 0 0) (hF_top 0 0)).ne')
    -- rewrite both sides as ratios of `r` and of `right`
    have heq' : (r i y).toReal / (r 0 0).toReal
        = (right p u v i y).toReal / (right p u v 0 0).toReal := by
      rw [hrightratio i y]
      have h0 : poissonWeight 1 y ≠ 0 := (hα y).ne'
      have h1 : poissonWeight 1 0 ≠ 0 := (hα 0).ne'
      field_simp at heq ⊢
      linarith [heq]
    exact (ENNReal.mul_eq_mul_of_toReal_div_eq (hbl.right_ne_top i y) (hbl.right_pos 0 0).ne'
      (hbl.right_ne_top 0 0) (hR_top i y) (hR_ne 0 0) (hR_top 0 0) heq').trans (mul_comm _ _)
  have hrightstep : ∀ i : ℤ, (∀ y : ℕ, r i y * right p u v 0 0 = r 0 0 * right p u v i y) →
      ∀ y : ℕ, r (i - 1) y * right p u v 0 0 = r 0 0 * right p u v (i - 1) y := by
    intro i hi y
    rw [← hbl.tsum_mul_right i y, ← (isBoundaryLaw hp0 hp1 hu0 hv0).tsum_mul_right i y,
      ← ENNReal.tsum_mul_right (a := right p u v 0 0) (f := fun s ↦ matrix p y s * r i s),
      ← ENNReal.tsum_mul_left (a := r 0 0) (f := fun s ↦ matrix p y s * right p u v i s)]
    refine tsum_congr fun s ↦ ?_
    calc matrix p y s * r i s * right p u v 0 0
        = matrix p y s * (r i s * right p u v 0 0) := by ring
      _ = matrix p y s * (r 0 0 * right p u v i s) := by rw [hi s]
      _ = r 0 0 * (matrix p y s * right p u v i s) := by ring
  have hright : ∀ (i : ℤ) (y : ℕ), r i y * right p u v 0 0 = r 0 0 * right p u v i y := by
    have hdown : ∀ k : ℕ, ∀ y : ℕ,
        r (1 - (k : ℤ)) y * right p u v 0 0 = r 0 0 * right p u v (1 - (k : ℤ)) y := by
      intro k
      induction k with
      | zero => simpa using hrightpos 1 one_pos
      | succ m ihm =>
        intro y
        have hcast : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = (1 - (m : ℤ)) - 1 := by push_cast; ring
        rw [hcast]
        exact hrightstep (1 - (m : ℤ)) ihm y
    intro i
    rcases le_or_gt i 1 with hi | hi
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = 1 - (k : ℤ) := ⟨(1 - i).toNat, by omega⟩
      exact hdown k
    · exact hrightpos i (by omega)
  /- ### Normalisation and conclusion -/
  have hnorm : entrance p u 0 0 * right p u v 0 0 = ℓ 0 0 * r 0 0 := by
    calc entrance p u 0 0 * right p u v 0 0
        = (∑' y : ℕ, ℓ 0 y * r 0 y) * (entrance p u 0 0 * right p u v 0 0) := by
          rw [hbl.tsum_left_mul_right 0, one_mul]
      _ = ∑' y : ℕ, (ℓ 0 y * r 0 y) * (entrance p u 0 0 * right p u v 0 0) :=
          ENNReal.tsum_mul_right.symm
      _ = ∑' y : ℕ, (ℓ 0 0 * r 0 0) * (entrance p u 0 y * right p u v 0 y) := by
          refine tsum_congr fun y ↦ ?_
          calc (ℓ 0 y * r 0 y) * (entrance p u 0 0 * right p u v 0 0)
              = (ℓ 0 y * entrance p u 0 0) * (r 0 y * right p u v 0 0) := by ring
            _ = (ℓ 0 0 * entrance p u 0 y) * (r 0 0 * right p u v 0 y) := by
                rw [hleft 0 y, hright 0 y]
            _ = (ℓ 0 0 * r 0 0) * (entrance p u 0 y * right p u v 0 y) := by ring
      _ = (ℓ 0 0 * r 0 0) * ∑' y : ℕ, entrance p u 0 y * right p u v 0 y := ENNReal.tsum_mul_left
      _ = ℓ 0 0 * r 0 0 := by
          rw [(isBoundaryLaw hp0 hp1 hu0 hv0).tsum_left_mul_right 0, mul_one]
  have hLR : ∀ (a b : ℤ) (s t : ℕ),
      ℓ a s * r b t = entrance p u a s * right p u v b t := by
    intro a b s t
    refine (ENNReal.mul_left_inj (a := ℓ a s * r b t)
      (mul_ne_zero (hE_ne 0 0) (hR_ne 0 0)) (ENNReal.mul_ne_top (hE_top 0 0) (hR_top 0 0))).1 ?_
    calc (ℓ a s * r b t) * (entrance p u 0 0 * right p u v 0 0)
        = (ℓ a s * entrance p u 0 0) * (r b t * right p u v 0 0) := by ring
      _ = (ℓ 0 0 * entrance p u a s) * (r 0 0 * right p u v b t) := by
          rw [hleft a s, hright b t]
      _ = (entrance p u a s * right p u v b t) * (ℓ 0 0 * r 0 0) := by ring
      _ = (entrance p u a s * right p u v b t) * (entrance p u 0 0 * right p u v 0 0) := by
          rw [hnorm]
  refine ⟨u, v, hu0, hv0,
    (isBoundaryLaw hp0 hp1 hu0 hv0).eq_boundaryLawMeasure_of_forall_intervalCylinder
      fun a b hab ω ↦ ?_⟩
  rw [hbl.boundaryLawMeasure_intervalCylinder hab ω]
  calc ℓ a (ω a) * pathProd (matrix p) a b ω * r b (ω b)
      = (ℓ a (ω a) * r b (ω b)) * pathProd (matrix p) a b ω := by ring
    _ = (entrance p u a (ω a) * right p u v b (ω b)) * pathProd (matrix p) a b ω := by
        rw [hLR a b (ω a) (ω b)]
    _ = entrance p u a (ω a) * pathProd (matrix p) a b ω * right p u v b (ω b) := by ring

end StepTwo

/-! ## Georgii Theorem (11.31), Step 3: the limits `U` and `V` under `μ^{u,v}`

By (11.30) the coordinate `σ_i` is Poisson with parameter `m_i = (1 + u p^i)(1 + v p^{-i})` under
`μ^{u,v}`, so it has mean and variance `m_i`. Chebyshev's inequality
(`tsum_indicator_ofReal_poissonWeight_le`) bounds `μ^{u,v}(|σ_i - m_i| p^{-i} ≥ ε)` by
`ε^{-2} p^{-2i} m_i`, and `∑_{i<0} p^{-2i} m_i < ∞` because `p^{-2i} m_i` is a polynomial without
constant term in `p^{|i|}`. Borel–Cantelli (`MeasureTheory.ae_eventually_notMem`) then gives
`σ_i p^{-i} - m_i p^{-i} → 0` almost surely, and `m_i p^{-i} → u`. The statement for `V` is the
mirror image. -/

section StepThree

open Filter
open scoped Topology

variable {p u v : ℝ}

/-- The one-site marginal of `μ^{u,v}` as a measure of a coordinate fibre: Georgii (11.30). -/
lemma chain_preimage_singleton (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (i : ℤ) (k : ℕ) :
    chain hp0 hp1 hu hv ((fun ω : ℤ → ℕ ↦ ω i) ⁻¹' {k})
      = ENNReal.ofReal (poissonWeight ((1 + u * p ^ i) * (1 + v * p ^ (-i))) k) := by
  have h := chain_intervalCylinder_self hp0 hp1 hu hv i (fun _ ↦ k)
  rwa [intervalCylinder_self] at h

/-- **Chebyshev plus Borel–Cantelli for a sequence of Poisson coordinates.** If the coordinate
`σ_{f n}` is Poisson with parameter `a n` under `μ`, the scaled deviations are square-summable
(`∑ c_n² a_n < ∞`) and `a_n c_n → L`, then `σ_{f n} c_n → L` almost surely.

Chebyshev (`tsum_indicator_ofReal_poissonWeight_le`) makes the centred deviations
`σ_{f n} c_n - a_n c_n` converge *completely* to `0`; the passage from complete to almost sure
convergence is `MeasureTheory.tendsto_ae_of_forall_tsum_measure_ne_top'`
(`GibbsMeasure/Mathlib/MeasureTheory/Function/CompleteConvergence.lean`). -/
theorem tendsto_ae_of_forall_measure_preimage_singleton_eq
    {μ : Measure (ℤ → ℕ)} [IsProbabilityMeasure μ] {f : ℕ → ℤ} {a c : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, 0 < c n)
    (hmarg : ∀ n k : ℕ, μ ((fun ω : ℤ → ℕ ↦ ω (f n)) ⁻¹' {k})
      = ENNReal.ofReal (poissonWeight (a n) k))
    (hsum : Summable fun n ↦ (c n) ^ 2 * a n)
    (hlim : Tendsto (fun n ↦ a n * c n) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (ω (f n) : ℝ) * c n) atTop (𝓝 L) := by
  classical
  set A : ℝ → ℕ → Set (ℤ → ℕ) := fun ε n ↦
    (fun ω : ℤ → ℕ ↦ ω (f n)) ⁻¹' {k : ℕ | ε ≤ |(k : ℝ) * c n - a n * c n|} with hA_def
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      μ (A ε n) ≤ ENNReal.ofReal ((c n) ^ 2 * a n / ε ^ 2) := by
    intro ε hε n
    set S : Set ℕ := {k : ℕ | ε ≤ |(k : ℝ) * c n - a n * c n|} with hS_def
    have hSmeas : MeasurableSet S := (Set.to_countable S).measurableSet
    have hev : Measurable fun ω : ℤ → ℕ ↦ ω (f n) := measurable_pi_apply (f n)
    have hmap : μ (A ε n)
        = ∑' k : ℕ, S.indicator (fun k ↦ ENNReal.ofReal (poissonWeight (a n) k)) k := by
      rw [hA_def]
      simp only
      rw [← Measure.map_apply hev hSmeas,
        ← Measure.tsum_indicator_apply_singleton _ S hSmeas]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k ∈ S
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk,
          Measure.map_apply hev (measurableSet_singleton k), hmarg n k]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
    have hdist : ∀ k ∈ S, ε / c n ≤ |(k : ℝ) - a n| := by
      intro k hk
      rw [hS_def, Set.mem_ofPred_eq] at hk
      rw [div_le_iff₀ (hc n)]
      calc ε ≤ |(k : ℝ) * c n - a n * c n| := hk
        _ = |(k : ℝ) - a n| * c n := by rw [← sub_mul, abs_mul, abs_of_pos (hc n)]
    refine (hmap ▸ tsum_indicator_ofReal_poissonWeight_le (ha n) (div_pos hε (hc n)) S
      hdist).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have h1 : ε ≠ 0 := hε.ne'
    have h2 : c n ≠ 0 := (hc n).ne'
    field_simp
  have hfin : ∀ ε : ℝ, 0 < ε → (∑' n : ℕ, μ (A ε n)) ≠ ⊤ := by
    intro ε hε
    have hnn : ∀ n : ℕ, 0 ≤ (c n) ^ 2 * a n / ε ^ 2 := fun n ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (ha n)) (sq_nonneg ε)
    have h2 : ∑' n : ℕ, ENNReal.ofReal ((c n) ^ 2 * a n / ε ^ 2)
        = ENNReal.ofReal (∑' n : ℕ, (c n) ^ 2 * a n / ε ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg hnn (hsum.div_const _)).symm
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (hbound ε hε))
    rw [h2]
    exact ENNReal.ofReal_ne_top
  -- the centred deviations converge completely, hence almost surely
  have hzero : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (ω (f n) : ℝ) * c n - a n * c n) atTop (𝓝 0) := by
    refine tendsto_ae_of_forall_tsum_measure_ne_top' (s := A) ?_ hfin
    intro ε _ n ω hω
    have hω' : ε ≤ |(ω (f n) : ℝ) * c n - a n * c n| := by
      simpa [Real.dist_eq] using hω
    simpa [hA_def] using hω'
  filter_upwards [hzero] with ω hω
  simpa using hω.add hlim

/-- The image of `atTop` under `n ↦ -n` is `atBot`: a limit along `i → -∞` in `ℤ` may be computed
along the sequence `i = -n`. (Mathlib's `Nat.map_cast_int_atTop` and `map_neg_atTop`.) -/
lemma map_neg_natCast_atTop : Filter.map (fun n : ℕ ↦ -(n : ℤ)) atTop = (atBot : Filter ℤ) := by
  have h : (fun n : ℕ ↦ -(n : ℤ)) = (fun x : ℤ ↦ -x) ∘ (fun n : ℕ ↦ (n : ℤ)) := rfl
  rw [h, ← Filter.map_map, Nat.map_cast_int_atTop, map_neg_atTop]

/-- **Georgii Theorem (11.31), Step 3, the limit `U`.** Under `μ^{u,v}` the limit
`U = lim_{i → -∞} σ_i p^{-i}` exists and equals `u` almost surely. -/
theorem tendsto_atBot_ae_chain (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᵐ ω ∂(chain hp0 hp1 hu hv),
      Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ (-i)) atBot (𝓝 u) := by
  have hp2 : (0 : ℝ) ≤ p ^ 2 := by positivity
  have hp2' : p ^ 2 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  have hp3 : (0 : ℝ) ≤ p ^ 3 := by positivity
  have hp3' : p ^ 3 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  set a : ℕ → ℝ := fun n ↦ (1 + u * p ^ (-(n : ℤ))) * (1 + v * p ^ ((n : ℤ))) with ha_def
  set c : ℕ → ℝ := fun n ↦ p ^ n with hc_def
  have hcpos : ∀ n, 0 < c n := fun n ↦ pow_pos hp0 n
  have hanonneg : ∀ n, 0 ≤ a n := fun n ↦ by
    have h1 : 0 ≤ u * p ^ (-(n : ℤ)) := mul_nonneg hu (zpow_nonneg hp0.le _)
    have h2 : 0 ≤ v * p ^ ((n : ℤ)) := mul_nonneg hv (zpow_nonneg hp0.le _)
    exact mul_nonneg (by linarith) (by linarith)
  have hkey1 : ∀ n : ℕ, (c n) ^ 2 * a n
      = (p ^ 2) ^ n + u * p ^ n + v * (p ^ 3) ^ n + (u * v) * (p ^ 2) ^ n := by
    intro n
    have ht : (p : ℝ) ^ n ≠ 0 := (pow_pos hp0 n).ne'
    simp only [ha_def, hc_def, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hkey2 : ∀ n : ℕ, a n * c n = p ^ n + u + v * (p ^ 2) ^ n + (u * v) * p ^ n := by
    intro n
    have ht : (p : ℝ) ^ n ≠ 0 := (pow_pos hp0 n).ne'
    simp only [ha_def, hc_def, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hsum : Summable fun n ↦ (c n) ^ 2 * a n := by
    refine Summable.congr ?_ fun n ↦ (hkey1 n).symm
    exact (((summable_geometric_of_lt_one hp2 hp2').add
      ((summable_geometric_of_lt_one hp0.le hp1).mul_left u)).add
      ((summable_geometric_of_lt_one hp3 hp3').mul_left v)).add
      ((summable_geometric_of_lt_one hp2 hp2').mul_left (u * v))
  have hlim : Tendsto (fun n ↦ a n * c n) atTop (𝓝 u) := by
    have h1 : Tendsto (fun n : ℕ ↦ p ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
    have h2 : Tendsto (fun n : ℕ ↦ (p ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hp2 hp2'
    have h3 := ((h1.add (tendsto_const_nhds (x := u))).add (h2.const_mul v)).add
      (h1.const_mul (u * v))
    simp only [zero_add, mul_zero, add_zero] at h3
    exact h3.congr fun n ↦ (hkey2 n).symm
  have hmarg : ∀ n k : ℕ, chain hp0 hp1 hu hv ((fun ω : ℤ → ℕ ↦ ω (-(n : ℤ))) ⁻¹' {k})
      = ENNReal.ofReal (poissonWeight (a n) k) := by
    intro n k
    rw [chain_preimage_singleton hp0 hp1 hu hv (-(n : ℤ)) k, ha_def, neg_neg]
  filter_upwards [tendsto_ae_of_forall_measure_preimage_singleton_eq
    (μ := chain hp0 hp1 hu hv) (f := fun n : ℕ ↦ -(n : ℤ)) hanonneg hcpos hmarg hsum hlim]
    with ω hω
  rw [← map_neg_natCast_atTop, Filter.tendsto_map'_iff]
  refine hω.congr fun n ↦ ?_
  simp [hc_def]

/-- **Georgii Theorem (11.31), Step 3, the limit `V`.** Under `μ^{u,v}` the limit
`V = lim_{i → ∞} σ_i p^i` exists and equals `v` almost surely. -/
theorem tendsto_atTop_ae_chain (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᵐ ω ∂(chain hp0 hp1 hu hv),
      Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ i) atTop (𝓝 v) := by
  have hp2 : (0 : ℝ) ≤ p ^ 2 := by positivity
  have hp2' : p ^ 2 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  have hp3 : (0 : ℝ) ≤ p ^ 3 := by positivity
  have hp3' : p ^ 3 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  set a : ℕ → ℝ := fun n ↦ (1 + u * p ^ ((n : ℤ))) * (1 + v * p ^ (-(n : ℤ))) with ha_def
  set c : ℕ → ℝ := fun n ↦ p ^ n with hc_def
  have hcpos : ∀ n, 0 < c n := fun n ↦ pow_pos hp0 n
  have hanonneg : ∀ n, 0 ≤ a n := fun n ↦ by
    have h1 : 0 ≤ u * p ^ ((n : ℤ)) := mul_nonneg hu (zpow_nonneg hp0.le _)
    have h2 : 0 ≤ v * p ^ (-(n : ℤ)) := mul_nonneg hv (zpow_nonneg hp0.le _)
    exact mul_nonneg (by linarith) (by linarith)
  have hkey1 : ∀ n : ℕ, (c n) ^ 2 * a n
      = (p ^ 2) ^ n + u * (p ^ 3) ^ n + v * p ^ n + (u * v) * (p ^ 2) ^ n := by
    intro n
    have ht : (p : ℝ) ^ n ≠ 0 := (pow_pos hp0 n).ne'
    simp only [ha_def, hc_def, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hkey2 : ∀ n : ℕ, a n * c n = p ^ n + u * (p ^ 2) ^ n + v + (u * v) * p ^ n := by
    intro n
    have ht : (p : ℝ) ^ n ≠ 0 := (pow_pos hp0 n).ne'
    simp only [ha_def, hc_def, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hsum : Summable fun n ↦ (c n) ^ 2 * a n := by
    refine Summable.congr ?_ fun n ↦ (hkey1 n).symm
    exact (((summable_geometric_of_lt_one hp2 hp2').add
      ((summable_geometric_of_lt_one hp3 hp3').mul_left u)).add
      ((summable_geometric_of_lt_one hp0.le hp1).mul_left v)).add
      ((summable_geometric_of_lt_one hp2 hp2').mul_left (u * v))
  have hlim : Tendsto (fun n ↦ a n * c n) atTop (𝓝 v) := by
    have h1 : Tendsto (fun n : ℕ ↦ p ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
    have h2 : Tendsto (fun n : ℕ ↦ (p ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hp2 hp2'
    have h3 := ((h1.add (h2.const_mul u)).add (tendsto_const_nhds (x := v))).add
      (h1.const_mul (u * v))
    simp only [zero_add, mul_zero, add_zero] at h3
    exact h3.congr fun n ↦ (hkey2 n).symm
  have hmarg : ∀ n k : ℕ, chain hp0 hp1 hu hv ((fun ω : ℤ → ℕ ↦ ω ((n : ℤ))) ⁻¹' {k})
      = ENNReal.ofReal (poissonWeight (a n) k) := by
    intro n k
    rw [chain_preimage_singleton hp0 hp1 hu hv ((n : ℤ)) k, ha_def]
  filter_upwards [tendsto_ae_of_forall_measure_preimage_singleton_eq
    (μ := chain hp0 hp1 hu hv) (f := fun n : ℕ ↦ (n : ℤ)) hanonneg hcpos hmarg hsum hlim]
    with ω hω
  rw [← Nat.map_cast_int_atTop, Filter.tendsto_map'_iff]
  refine hω.congr fun n ↦ ?_
  simp [hc_def]

end StepThree

/-! ## Georgii Theorem (11.31), Step 4, and the classification of `ex 𝒢(Q)`

Step 3 identifies `(U, V)` under `μ^{u,v}`, so the extreme decomposition (7.26) of `μ^{u,v}` is
carried by the extreme points `ν` with `ν(U = u, V = v) = 1`; by Step 2 each such `ν` is some
`μ^{u',v'}`, and Step 3 applied to `ν` forces `(u', v') = (u, v)`. Since the representing weight
is a probability measure, at least one such `ν` exists, so `μ^{u,v}` is itself extreme. -/

section StepFour

open Filter
open scoped Topology

variable {p u v : ℝ}

/-- The event `{U = u, V = v}` of Theorem (11.31): the configurations along which both boundary
limits exist and take the prescribed values. -/
def limitEvent (p u v : ℝ) : Set (ℤ → ℕ) :=
  {ω : ℤ → ℕ | Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ (-i)) atBot (𝓝 u)}
    ∩ {ω : ℤ → ℕ | Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ i) atTop (𝓝 v)}

lemma measurableSet_limitEvent (p u v : ℝ) : MeasurableSet (limitEvent p u v) :=
  (measurableSet_tendsto (𝓝 u)
      (fun i : ℤ ↦ (measurable_of_countable fun k : ℕ ↦ (k : ℝ) * p ^ (-i)).comp
        (measurable_pi_apply i))).inter
    (measurableSet_tendsto (𝓝 v)
      (fun i : ℤ ↦ (measurable_of_countable fun k : ℕ ↦ (k : ℝ) * p ^ i).comp
        (measurable_pi_apply i)))

/-- **Georgii Theorem (11.31), Step 3, packaged**: `μ^{u,v}(U = u, V = v) = 1`. -/
theorem chain_limitEvent (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    chain hp0 hp1 hu hv (limitEvent p u v) = 1 := by
  have hmem : ∀ᵐ ω ∂(chain hp0 hp1 hu hv), ω ∈ limitEvent p u v := by
    filter_upwards [tendsto_atBot_ae_chain hp0 hp1 hu hv,
      tendsto_atTop_ae_chain hp0 hp1 hu hv] with ω h1 h2 using ⟨h1, h2⟩
  have hcompl : chain hp0 hp1 hu hv (limitEvent p u v)ᶜ = 0 := ae_iff.1 hmem
  have := measure_add_measure_compl (μ := chain hp0 hp1 hu hv)
    (measurableSet_limitEvent p u v)
  rw [hcompl, add_zero, measure_univ] at this
  exact this

/-- Two different parameter pairs give disjoint limit events. -/
lemma eq_of_chain_limitEvent_ne_zero (hp0 : 0 < p) (hp1 : p < 1) {u' v' : ℝ}
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (h : chain hp0 hp1 hu' hv' (limitEvent p u v) ≠ 0) :
    u = u' ∧ v = v' := by
  have hmem : ∀ᵐ ω ∂(chain hp0 hp1 hu' hv'), ω ∈ limitEvent p u' v' := by
    filter_upwards [tendsto_atBot_ae_chain hp0 hp1 hu' hv',
      tendsto_atTop_ae_chain hp0 hp1 hu' hv'] with ω h1 h2 using ⟨h1, h2⟩
  by_contra hcon
  refine h (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hmem))
  intro hω'
  exact hcon ⟨tendsto_nhds_unique hω.1 hω'.1, tendsto_nhds_unique hω.2 hω'.2⟩

/-- **Georgii Theorem (11.31), Step 4.** Every `μ^{u,v}` is extreme in `𝒢(Q)`. -/
theorem chain_mem_extremePoints_G (hp0 : 0 < p) (hp1 : p < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    chain hp0 hp1 hu hv ∈ (G (transferSpecification (matrix p)
      (isTransferMatrix hp0 hp1))).extremePoints ℝ≥0∞ := by
  classical
  have hμG : chain hp0 hp1 hu hv ∈ G (transferSpecification (matrix p)
      (isTransferMatrix hp0 hp1)) := ⟨inferInstance, isGibbsMeasure_chain hp0 hp1 hu hv⟩
  have hG := nonempty_G hp0 hp1
  have hTmeas := measurableSet_limitEvent p u v
  have hmem : ∀ᵐ ω ∂(chain hp0 hp1 hu hv), ω ∈ limitEvent p u v := by
    filter_upwards [tendsto_atBot_ae_chain hp0 hp1 hu hv,
      tendsto_atTop_ae_chain hp0 hp1 hu hv] with ω h1 h2 using ⟨h1, h2⟩
  have hjoin := join_weightOf hG hμG
  have hzero : ∫⁻ ν, ν (limitEvent p u v)ᶜ ∂(weightOf hG (chain hp0 hp1 hu hv)) = 0 := by
    rw [← Measure.join_apply hTmeas.compl, hjoin]
    exact ae_iff.1 hmem
  have hae : ∀ᵐ ν ∂(weightOf hG (chain hp0 hp1 hu hv)), ν (limitEvent p u v)ᶜ = 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_coe hTmeas.compl)).1 hzero
  have haeex : ∀ᵐ ν ∂(weightOf hG (chain hp0 hp1 hu hv)),
      ν ∈ (G (transferSpecification (matrix p)
        (isTransferMatrix hp0 hp1))).extremePoints ℝ≥0∞ :=
    ae_iff.2 (weightOf_extremePoints_compl hG hμG)
  obtain ⟨ν, hνT, hνex⟩ := (hae.and haeex).exists
  have hνprob : IsProbabilityMeasure ν := hνex.1.1
  obtain ⟨u', v', hu', hv', rfl⟩ := exists_eq_chain_of_mem_extremePoints hp0 hp1 hνex
  have hne : chain hp0 hp1 hu' hv' (limitEvent p u v) ≠ 0 := by
    intro h0
    have := measure_add_measure_compl (μ := chain hp0 hp1 hu' hv') hTmeas
    rw [h0, hνT, measure_univ] at this
    simp at this
  obtain ⟨rfl, rfl⟩ := eq_of_chain_limitEvent_ne_zero hp0 hp1 hu' hv' hne
  exact hνex

/-- **Georgii Theorem (11.31), the classification of `ex 𝒢(Q)`.**
`ex 𝒢(γ^Q) = {μ^{u,v} : u, v ≥ 0}`. -/
theorem extremePoints_G_eq_range_chain (hp0 : 0 < p) (hp1 : p < 1) :
    (G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))).extremePoints ℝ≥0∞
      = {μ : Measure (ℤ → ℕ) |
          ∃ (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v), μ = chain hp0 hp1 hu hv} := by
  ext μ
  constructor
  · intro hμ
    exact exists_eq_chain_of_mem_extremePoints hp0 hp1 hμ
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact chain_mem_extremePoints_G hp0 hp1 hu hv

/-- The event that both boundary limits `U = lim_{i→-∞} σ_i p^{-i}` and `V = lim_{i→∞} σ_i p^i`
exist. -/
def existsLimits (p : ℝ) : Set (ℤ → ℕ) :=
  {ω : ℤ → ℕ | ∃ a : ℝ, Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ (-i)) atBot (𝓝 a)}
    ∩ {ω : ℤ → ℕ | ∃ b : ℝ, Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ i) atTop (𝓝 b)}

lemma measurableSet_existsLimits (p : ℝ) : MeasurableSet (existsLimits p) :=
  (measurableSet_exists_tendsto
      (fun i : ℤ ↦ (measurable_of_countable fun k : ℕ ↦ (k : ℝ) * p ^ (-i)).comp
        (measurable_pi_apply i))).inter
    (measurableSet_exists_tendsto
      (fun i : ℤ ↦ (measurable_of_countable fun k : ℕ ↦ (k : ℝ) * p ^ i).comp
        (measurable_pi_apply i)))

lemma limitEvent_subset_existsLimits (p u v : ℝ) : limitEvent p u v ⊆ existsLimits p :=
  fun _ hω ↦ ⟨⟨u, hω.1⟩, ⟨v, hω.2⟩⟩

/-- **Georgii Theorem (11.31), the existence of `U` and `V`.** For *every* `μ ∈ 𝒢(Q)` the limits
`U = lim_{i → -∞} σ_i p^{-i}` and `V = lim_{i → ∞} σ_i p^i` exist `μ`-almost surely: by the
extreme decomposition (7.26) it suffices to know this for the extreme points, and those are the
`μ^{u,v}` (Steps 2 and 4), for which it is Step 3. -/
theorem measure_existsLimits_eq_one_of_mem_G (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) :
    μ (existsLimits p) = 1 := by
  classical
  have hG := nonempty_G hp0 hp1
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hLmeas := measurableSet_existsLimits p
  have hcompl : μ (existsLimits p)ᶜ = 0 := by
    rw [← join_weightOf hG hμ, Measure.join_apply hLmeas.compl]
    refine (lintegral_eq_zero_iff (Measure.measurable_coe hLmeas.compl)).2 ?_
    filter_upwards [ae_iff.2 (weightOf_extremePoints_compl hG hμ)] with ν hν
    have hνprob : IsProbabilityMeasure ν := hν.1.1
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_eq_chain_of_mem_extremePoints hp0 hp1 hν
    have hmem : ∀ᵐ ω ∂(chain hp0 hp1 hu hv), ω ∈ limitEvent p u v := by
      filter_upwards [tendsto_atBot_ae_chain hp0 hp1 hu hv,
        tendsto_atTop_ae_chain hp0 hp1 hu hv] with ω h1 h2 using ⟨h1, h2⟩
    exact measure_mono_null
      (Set.compl_subset_compl.2 (limitEvent_subset_existsLimits p u v)) (ae_iff.1 hmem)
  have := measure_add_measure_compl (μ := μ) hLmeas
  rw [hcompl, add_zero, measure_univ] at this
  exact this

end StepFour

/-! ## Georgii Theorem (11.31): the parametrised representation `μ = ∫ μ^{u,v} m(du, dv)`

Georgii's index set `[0, ∞[²` is `ℝ≥0 × ℝ≥0`, and `chainFamily` is the two-parameter family
`(u, v) ↦ μ^{u,v}` on it. It is a *measurable* family (`measurable_chainFamily`): by (11.10) the
cylinder probabilities of `μ^{u,v}` are `ℓ^u_a(σ_a) Q(σ_a, σ_{a+1}) ⋯ Q(σ_{b-1}, σ_b) e^{-uv}
r^v_b(σ_b)`, jointly continuous in `(u, v)` by the explicit formulas (11.29), and a family of
probability measures is measurable as soon as its values on a generating π-system are
(`Measurable.measure_of_isPiSystem_of_isProbabilityMeasure`, applied to the centred interval
cylinders `centredCylinders 0`).

The limits `U`, `V` of Theorem (11.31) are `limAtBot p`, `limAtTop p`, and `limPair p = (U, V)`:
`limsup`s along `i = -n` resp. `i = n`, truncated to `[0, ∞[`. They are measurable, and Step 3
identifies them under `μ^{u,v}` (`map_limPair_chainFamily`: the law of `(U, V)` under `μ^{u,v}` is
`δ_{(u,v)}`).

Georgii's map `φ(ν) = (lim_{i → -∞} ν(σ_i) p^{-i}, lim_{i → ∞} ν(σ_i) p^i)` is `paramOf`, in the
equivalent form `φ(ν) = (ν(U), ν(V))`: on `ex 𝒢(Q)` the coordinates `U`, `V` are `ν`-almost surely
constant, so the two expressions agree, and this one is manifestly measurable for the evaluation
σ-algebra on measures — no interchange of limit and integral is needed.

`m` is `limitLaw p μ = μ.map (U, V)`, *by definition* the distribution of `(U, V)` under `μ`.
Writing `w_μ` for the representing weight of Theorem (7.26)
(`MeasureTheory.GibbsMeasure.weightOf`), Step 2 (`exists_eq_chain_of_mem_extremePoints`) and Step
3 give `chainFamily ∘ paramOf = id` `w_μ`-almost surely, whence Georgii's Step 4:

* `limitLaw_eq_map_paramOf`: `m = φ(w_μ)`;
* `map_chainFamily_limitLaw`: the image of `m` under `(u, v) ↦ μ^{u,v}` is `w_μ`;
* `join_map_chainFamily_limitLaw`, `measure_eq_lintegral_chainFamily`:
  `μ = ∫_{[0,∞[²} μ^{u,v} m(du, dv)`;
* `eq_limitLaw_of_join_map_chainFamily_eq`: `m` is the *only* measure on `[0, ∞[²` representing
  `μ` in this way (Georgii does not state this, but it is immediate from
  `map_limPair_chainFamily`, and it is what makes `m` well defined).
-/

section Representation

open Filter
open scoped Topology

variable {p : ℝ}

/-! ### The family `(u, v) ↦ μ^{u,v}` as a measurable family on `[0, ∞[²` -/

/-- Two parameter pairs with the same values give the same Markov chain: `IsBoundaryLaw` is a
`Prop`, so `chain hp0 hp1 hu hv` depends only on `p`, `u` and `v`. -/
lemma chain_congr (hp0 : 0 < p) (hp1 : p < 1) {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (h₁ : u = u') (h₂ : v = v') :
    chain hp0 hp1 hu hv = chain hp0 hp1 hu' hv' := by
  subst h₁; subst h₂; rfl

/-- **Georgii's family `{μ^{u,v} : u, v ≥ 0}` of (11.29) as a function on `[0, ∞[² = ℝ≥0 × ℝ≥0`.**
This is the domain over which Theorem (11.31) integrates. -/
def chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) : Measure (ℤ → ℕ) :=
  chain hp0 hp1 t.1.coe_nonneg t.2.coe_nonneg

instance isProbabilityMeasure_chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) :
    IsProbabilityMeasure (chainFamily hp0 hp1 t) :=
  inferInstanceAs (IsProbabilityMeasure (chain hp0 hp1 t.1.coe_nonneg t.2.coe_nonneg))

lemma chainFamily_toNNReal (hp0 : 0 < p) (hp1 : p < 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    chainFamily hp0 hp1 (u.toNNReal, v.toNNReal) = chain hp0 hp1 hu hv :=
  chain_congr hp0 hp1 (u.toNNReal).coe_nonneg (v.toNNReal).coe_nonneg hu hv
    (Real.coe_toNNReal u hu) (Real.coe_toNNReal v hv)

lemma isGibbsMeasure_chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) :
    (transferSpecification (matrix p) (isTransferMatrix hp0 hp1)).IsGibbsMeasure
      (chainFamily hp0 hp1 t) :=
  isGibbsMeasure_chain hp0 hp1 t.1.coe_nonneg t.2.coe_nonneg

lemma mem_G_chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) :
    chainFamily hp0 hp1 t ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1)) :=
  ⟨inferInstance, isGibbsMeasure_chainFamily hp0 hp1 t⟩

lemma chainFamily_mem_extremePoints_G (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) :
    chainFamily hp0 hp1 t
      ∈ (G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))).extremePoints ℝ≥0∞ :=
  chain_mem_extremePoints_G hp0 hp1 t.1.coe_nonneg t.2.coe_nonneg

/-- The right vectors (11.29) depend continuously on the parameter `v`. -/
lemma continuous_rightReal (i : ℤ) (x : ℕ) : Continuous fun v : ℝ ↦ rightReal p v i x := by
  unfold rightReal
  fun_prop

/-- **Georgii Theorem (11.31): the family `(u, v) ↦ μ^{u,v}` is measurable.** By (11.10) its value
on a centred interval cylinder is `ℓ^u_a(σ_a) · Q(σ_a, σ_{a+1}) ⋯ Q(σ_{b-1}, σ_b) · e^{-uv}
r^v_b(σ_b)`, a continuous function of `(u, v)`; the centred interval cylinders form a π-system
generating the product σ-algebra, so this suffices. -/
theorem measurable_chainFamily (hp0 : 0 < p) (hp1 : p < 1) :
    Measurable (chainFamily hp0 hp1) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_centredCylinders (E := ℕ) 0) (isPiSystem_centredCylinders 0) ?_
  rintro S ⟨a, b, ζ, ha, hb, rfl⟩
  have hab : a ≤ b := le_of_lt (ha.trans hb)
  have hval : ∀ t : ℝ≥0 × ℝ≥0, chainFamily hp0 hp1 t (intervalCylinder a b ζ)
      = ENNReal.ofReal (poissonWeight (1 + (t.1 : ℝ) * p ^ a) (ζ a))
          * pathProd (matrix p) a b ζ
          * ENNReal.ofReal
              (Real.exp (-((t.1 : ℝ) * (t.2 : ℝ))) * rightReal p (t.2 : ℝ) b (ζ b)) :=
    fun t ↦ (isBoundaryLaw hp0 hp1 t.1.coe_nonneg
      t.2.coe_nonneg).boundaryLawMeasure_intervalCylinder hab ζ
  simp only [hval]
  have hfst : Continuous fun t : ℝ≥0 × ℝ≥0 ↦ (t.1 : ℝ) :=
    NNReal.continuous_coe.comp continuous_fst
  have hsnd : Continuous fun t : ℝ≥0 × ℝ≥0 ↦ (t.2 : ℝ) :=
    NNReal.continuous_coe.comp continuous_snd
  have h1 : Continuous fun t : ℝ≥0 × ℝ≥0 ↦
      ENNReal.ofReal (poissonWeight (1 + (t.1 : ℝ) * p ^ a) (ζ a)) :=
    ENNReal.continuous_ofReal.comp ((continuous_poissonWeight (ζ a)).comp
      (continuous_const.add (hfst.mul continuous_const)))
  have h2 : Continuous fun t : ℝ≥0 × ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-((t.1 : ℝ) * (t.2 : ℝ))) * rightReal p (t.2 : ℝ) b (ζ b)) :=
    ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp (hfst.mul hsnd).neg).mul
        ((continuous_rightReal b (ζ b)).comp hsnd))
  exact (h1.measurable.mul measurable_const).mul h2.measurable

/-! ### The random variables `U` and `V` -/

/-- **Georgii Theorem (11.31)**, the limit `U = lim_{i → -∞} σ_i p^{-i}`, as a random variable with
values in `[0, ∞[ = ℝ≥0`. It is the `limsup` along `i = -n` truncated to `[0, ∞[`; on the event
`existsLimits p` — which by `measure_existsLimits_eq_one_of_mem_G` has full measure under every
Gibbs measure — the `limsup` is the limit, and elsewhere the value is irrelevant. -/
def limAtBot (p : ℝ) (ω : ℤ → ℕ) : ℝ≥0 :=
  (limsup (fun n : ℕ ↦ (ω (-(n : ℤ)) : ℝ) * p ^ n) atTop).toNNReal

/-- **Georgii Theorem (11.31)**, the limit `V = lim_{i → ∞} σ_i p^i`; see `limAtBot`. -/
def limAtTop (p : ℝ) (ω : ℤ → ℕ) : ℝ≥0 :=
  (limsup (fun n : ℕ ↦ (ω (n : ℤ) : ℝ) * p ^ n) atTop).toNNReal

/-- Georgii's pair `(U, V)`, whose law under `μ` is the representing measure `m` of Theorem
(11.31). -/
def limPair (p : ℝ) (ω : ℤ → ℕ) : ℝ≥0 × ℝ≥0 := (limAtBot p ω, limAtTop p ω)

lemma measurable_limAtBot (p : ℝ) : Measurable (limAtBot p) :=
  continuous_real_toNNReal.measurable.comp
    (Measurable.limsup fun n : ℕ ↦
      (measurable_of_countable fun k : ℕ ↦ (k : ℝ) * p ^ n).comp
        (measurable_pi_apply (-(n : ℤ))))

lemma measurable_limAtTop (p : ℝ) : Measurable (limAtTop p) :=
  continuous_real_toNNReal.measurable.comp
    (Measurable.limsup fun n : ℕ ↦
      (measurable_of_countable fun k : ℕ ↦ (k : ℝ) * p ^ n).comp
        (measurable_pi_apply ((n : ℤ))))

lemma measurable_limPair (p : ℝ) : Measurable (limPair p) :=
  (measurable_limAtBot p).prodMk (measurable_limAtTop p)

lemma limAtBot_eq_toNNReal {ω : ℤ → ℕ} {u : ℝ}
    (h : Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ (-i)) atBot (𝓝 u)) :
    limAtBot p ω = u.toNNReal := by
  rw [← map_neg_natCast_atTop, Filter.tendsto_map'_iff] at h
  have h' : Tendsto (fun n : ℕ ↦ (ω (-(n : ℤ)) : ℝ) * p ^ n) atTop (𝓝 u) :=
    h.congr fun n ↦ by simp
  rw [limAtBot, h'.limsup_eq]

lemma limAtTop_eq_toNNReal {ω : ℤ → ℕ} {v : ℝ}
    (h : Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ i) atTop (𝓝 v)) :
    limAtTop p ω = v.toNNReal := by
  rw [← Nat.map_cast_int_atTop, Filter.tendsto_map'_iff] at h
  have h' : Tendsto (fun n : ℕ ↦ (ω (n : ℤ) : ℝ) * p ^ n) atTop (𝓝 v) :=
    h.congr fun n ↦ by simp
  rw [limAtTop, h'.limsup_eq]

/-- Nothing is lost by letting `U` take values in `[0, ∞[` rather than in `ℝ`: whenever the limit
`lim_{i → -∞} ω_i p^{-i}` exists it is a limit of nonnegative numbers, hence `limAtBot p ω` read
back in `ℝ` is that limit. -/
lemma coe_limAtBot (hp0 : 0 < p) {ω : ℤ → ℕ} {u : ℝ}
    (h : Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ (-i)) atBot (𝓝 u)) :
    ((limAtBot p ω : ℝ≥0) : ℝ) = u := by
  have hu : 0 ≤ u :=
    ge_of_tendsto h (Eventually.of_forall fun i ↦
      mul_nonneg (Nat.cast_nonneg _) (zpow_pos hp0 _).le)
  rw [limAtBot_eq_toNNReal h, Real.coe_toNNReal u hu]

/-- Nothing is lost by letting `V` take values in `[0, ∞[`; see `coe_limAtBot`. -/
lemma coe_limAtTop (hp0 : 0 < p) {ω : ℤ → ℕ} {v : ℝ}
    (h : Tendsto (fun i : ℤ ↦ (ω i : ℝ) * p ^ i) atTop (𝓝 v)) :
    ((limAtTop p ω : ℝ≥0) : ℝ) = v := by
  have hv : 0 ≤ v :=
    ge_of_tendsto h (Eventually.of_forall fun i ↦
      mul_nonneg (Nat.cast_nonneg _) (zpow_pos hp0 _).le)
  rw [limAtTop_eq_toNNReal h, Real.coe_toNNReal v hv]

/-- **Georgii Theorem (11.31), Step 3, in the form used in Step 4**: `μ^{u,v}`-almost surely
`(U, V) = (u, v)`. -/
lemma limPair_ae_chain (hp0 : 0 < p) (hp1 : p < 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    limPair p =ᵐ[chain hp0 hp1 hu hv] fun _ ↦ (u.toNNReal, v.toNNReal) := by
  filter_upwards [tendsto_atBot_ae_chain hp0 hp1 hu hv,
    tendsto_atTop_ae_chain hp0 hp1 hu hv] with ω h1 h2
  rw [limPair, limAtBot_eq_toNNReal h1, limAtTop_eq_toNNReal h2]

/-- **Georgii Theorem (11.31), Step 3**: the law of `(U, V)` under `μ^{u,v}` is `δ_{(u,v)}`. -/
theorem map_limPair_chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) :
    (chainFamily hp0 hp1 t).map (limPair p) = Measure.dirac t := by
  have h : ((t.1 : ℝ).toNNReal, (t.2 : ℝ).toNNReal) = t := by
    rw [Real.toNNReal_coe, Real.toNNReal_coe]
  rw [chainFamily, Measure.map_congr (limPair_ae_chain hp0 hp1 t.1.coe_nonneg t.2.coe_nonneg),
    Measure.map_const, measure_univ, one_smul, h]

/-! ### Georgii's own form of `φ`, through the means of the coordinates -/

/-- **The mean of the coordinate `σ_i` under `μ^{u,v}`**, i.e. Georgii's `ν(σ_i)`: by (11.30) the
coordinate is Poisson with parameter `(1 + u p^i)(1 + v p^{-i})`, so this is its mean. -/
theorem lintegral_apply_chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) (i : ℤ) :
    ∫⁻ ω, (ω i : ℝ≥0∞) ∂(chainFamily hp0 hp1 t)
      = ENNReal.ofReal ((1 + (t.1 : ℝ) * p ^ i) * (1 + (t.2 : ℝ) * p ^ (-i))) := by
  set a : ℝ := (1 + (t.1 : ℝ) * p ^ i) * (1 + (t.2 : ℝ) * p ^ (-i)) with ha_def
  have ha : 0 ≤ a := by
    have h1 : (0 : ℝ) ≤ (t.1 : ℝ) * p ^ i := mul_nonneg t.1.coe_nonneg (zpow_pos hp0 i).le
    have h2 : (0 : ℝ) ≤ (t.2 : ℝ) * p ^ (-i) := mul_nonneg t.2.coe_nonneg (zpow_pos hp0 _).le
    exact mul_nonneg (by linarith) (by linarith)
  have hev : Measurable fun ω : ℤ → ℕ ↦ ω i := measurable_pi_apply i
  have hmap : ∀ k : ℕ, (chainFamily hp0 hp1 t).map (fun ω : ℤ → ℕ ↦ ω i) {k}
      = ENNReal.ofReal (poissonWeight a k) := fun k ↦ by
    rw [Measure.map_apply hev (measurableSet_singleton k)]
    exact chain_preimage_singleton hp0 hp1 t.1.coe_nonneg t.2.coe_nonneg i k
  rw [← lintegral_map (f := fun k : ℕ ↦ (k : ℝ≥0∞)) (measurable_of_countable _) hev,
    lintegral_countable' (μ := (chainFamily hp0 hp1 t).map fun ω : ℤ → ℕ ↦ ω i)]
  have hterm : ∀ k : ℕ, (k : ℝ≥0∞) * ((chainFamily hp0 hp1 t).map (fun ω : ℤ → ℕ ↦ ω i)) {k}
      = ENNReal.ofReal ((k : ℝ) * poissonWeight a k) := fun k ↦ by
    rw [hmap k, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (poissonWeight_nonneg ha k))
      (hasSum_natCast_mul_poissonWeight ha).summable,
    (hasSum_natCast_mul_poissonWeight ha).tsum_eq]

/-- **Georgii's `φ`, first coordinate, in Georgii's own form.** For `ν = μ^{u,v}` the limit
`lim_{i → -∞} ν(σ_i) p^{-i}` exists and equals `u`. Together with
`tendsto_toReal_lintegral_apply_chainFamily_atTop` and `paramOf_chainFamily` this says that on
`ex 𝒢(γ^Q)` the measurable map `paramOf` *is* Georgii's `φ`. -/
theorem tendsto_toReal_lintegral_apply_chainFamily_atBot (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ≥0 × ℝ≥0) :
    Tendsto (fun i : ℤ ↦ (∫⁻ ω, (ω i : ℝ≥0∞) ∂(chainFamily hp0 hp1 t)).toReal * p ^ (-i))
      atBot (𝓝 (t.1 : ℝ)) := by
  have hnn : ∀ i : ℤ, (0 : ℝ) ≤ (1 + (t.1 : ℝ) * p ^ i) * (1 + (t.2 : ℝ) * p ^ (-i)) := fun i ↦ by
    have h1 : (0 : ℝ) ≤ (t.1 : ℝ) * p ^ i := mul_nonneg t.1.coe_nonneg (zpow_pos hp0 i).le
    have h2 : (0 : ℝ) ≤ (t.2 : ℝ) * p ^ (-i) := mul_nonneg t.2.coe_nonneg (zpow_pos hp0 _).le
    exact mul_nonneg (by linarith) (by linarith)
  simp only [lintegral_apply_chainFamily hp0 hp1 t, ENNReal.toReal_ofReal (hnn _)]
  rw [← map_neg_natCast_atTop, Filter.tendsto_map'_iff]
  have hp2 : (0 : ℝ) ≤ p ^ 2 := by positivity
  have hp2' : p ^ 2 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  have hkey : ∀ n : ℕ, (1 + (t.1 : ℝ) * p ^ (-(n : ℤ))) * (1 + (t.2 : ℝ) * p ^ (-(-(n : ℤ))))
        * p ^ (-(-(n : ℤ)))
      = p ^ n + (t.1 : ℝ) + (t.2 : ℝ) * (p ^ 2) ^ n + ((t.1 : ℝ) * (t.2 : ℝ)) * p ^ n := by
    intro n
    have ht : (p : ℝ) ^ n ≠ 0 := (pow_pos hp0 n).ne'
    simp only [neg_neg, zpow_neg, zpow_natCast]
    field_simp
    ring
  have h1 : Tendsto (fun n : ℕ ↦ p ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
  have h2 : Tendsto (fun n : ℕ ↦ (p ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp2 hp2'
  have h3 := ((h1.add (tendsto_const_nhds (x := (t.1 : ℝ)))).add (h2.const_mul (t.2 : ℝ))).add
    (h1.const_mul ((t.1 : ℝ) * (t.2 : ℝ)))
  simp only [zero_add, mul_zero, add_zero] at h3
  exact h3.congr fun n ↦ (hkey n).symm

/-- **Georgii's `φ`, second coordinate, in Georgii's own form**: for `ν = μ^{u,v}` the limit
`lim_{i → ∞} ν(σ_i) p^i` exists and equals `v`; see
`tendsto_toReal_lintegral_apply_chainFamily_atBot`. -/
theorem tendsto_toReal_lintegral_apply_chainFamily_atTop (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ≥0 × ℝ≥0) :
    Tendsto (fun i : ℤ ↦ (∫⁻ ω, (ω i : ℝ≥0∞) ∂(chainFamily hp0 hp1 t)).toReal * p ^ i)
      atTop (𝓝 (t.2 : ℝ)) := by
  have hnn : ∀ i : ℤ, (0 : ℝ) ≤ (1 + (t.1 : ℝ) * p ^ i) * (1 + (t.2 : ℝ) * p ^ (-i)) := fun i ↦ by
    have h1 : (0 : ℝ) ≤ (t.1 : ℝ) * p ^ i := mul_nonneg t.1.coe_nonneg (zpow_pos hp0 i).le
    have h2 : (0 : ℝ) ≤ (t.2 : ℝ) * p ^ (-i) := mul_nonneg t.2.coe_nonneg (zpow_pos hp0 _).le
    exact mul_nonneg (by linarith) (by linarith)
  simp only [lintegral_apply_chainFamily hp0 hp1 t, ENNReal.toReal_ofReal (hnn _)]
  rw [← Nat.map_cast_int_atTop, Filter.tendsto_map'_iff]
  have hp2 : (0 : ℝ) ≤ p ^ 2 := by positivity
  have hp2' : p ^ 2 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
  have hkey : ∀ n : ℕ, (1 + (t.1 : ℝ) * p ^ ((n : ℤ))) * (1 + (t.2 : ℝ) * p ^ (-(n : ℤ)))
        * p ^ ((n : ℤ))
      = p ^ n + (t.1 : ℝ) * (p ^ 2) ^ n + (t.2 : ℝ) + ((t.1 : ℝ) * (t.2 : ℝ)) * p ^ n := by
    intro n
    have ht : (p : ℝ) ^ n ≠ 0 := (pow_pos hp0 n).ne'
    simp only [zpow_neg, zpow_natCast]
    field_simp
    ring
  have h1 : Tendsto (fun n : ℕ ↦ p ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
  have h2 : Tendsto (fun n : ℕ ↦ (p ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp2 hp2'
  have h3 := ((h1.add (h2.const_mul (t.1 : ℝ))).add (tendsto_const_nhds (x := (t.2 : ℝ)))).add
    (h1.const_mul ((t.1 : ℝ) * (t.2 : ℝ)))
  simp only [zero_add, mul_zero, add_zero] at h3
  exact h3.congr fun n ↦ (hkey n).symm

/-! ### Georgii's map `φ` and the representing measure `m` -/

/-- **Georgii's map `φ`** from Step 4 of the proof of Theorem (11.31), in the form
`φ(ν) = (ν(U), ν(V))`. On `ex 𝒢(γ^Q)` this *is* Georgii's
`φ(ν) = (lim_{i → -∞} ν(σ_i) p^{-i}, lim_{i → ∞} ν(σ_i) p^i)`: both take the value `(u, v)` at
`ν = μ^{u,v}`, by `paramOf_chainFamily` here and by
`tendsto_toReal_lintegral_apply_chainFamily_atBot` /
`tendsto_toReal_lintegral_apply_chainFamily_atTop` for Georgii's expression. Unlike Georgii's
expression this one is visibly measurable for the evaluation σ-algebra on `Measure (ℤ → ℕ)`
(`measurable_paramOf`), with no interchange of a limit and an integral. -/
def paramOf (p : ℝ) (ν : Measure (ℤ → ℕ)) : ℝ≥0 × ℝ≥0 :=
  ((∫⁻ ω, (limAtBot p ω : ℝ≥0∞) ∂ν).toNNReal, (∫⁻ ω, (limAtTop p ω : ℝ≥0∞) ∂ν).toNNReal)

lemma measurable_paramOf (p : ℝ) : Measurable (paramOf p) :=
  (ENNReal.measurable_toNNReal.comp (Measure.measurable_lintegral
      (measurable_coe_nnreal_ennreal.comp (measurable_limAtBot p)))).prodMk
    (ENNReal.measurable_toNNReal.comp (Measure.measurable_lintegral
      (measurable_coe_nnreal_ennreal.comp (measurable_limAtTop p))))

/-- `φ(μ^{u,v}) = (u, v)`: Georgii's `φ` inverts the family `chainFamily`. -/
@[simp] lemma paramOf_chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) :
    paramOf p (chainFamily hp0 hp1 t) = t := by
  have hprob : IsProbabilityMeasure (chainFamily hp0 hp1 t) := inferInstance
  have hae := limPair_ae_chain hp0 hp1 (u := (t.1 : ℝ)) (v := (t.2 : ℝ)) t.1.coe_nonneg
    t.2.coe_nonneg
  have h1 : ∫⁻ ω, (limAtBot p ω : ℝ≥0∞) ∂(chainFamily hp0 hp1 t) = (t.1 : ℝ≥0∞) := by
    rw [show ∫⁻ ω, (limAtBot p ω : ℝ≥0∞) ∂(chainFamily hp0 hp1 t)
        = ∫⁻ _, ((t.1 : ℝ≥0∞)) ∂(chainFamily hp0 hp1 t) from lintegral_congr_ae ?_,
      lintegral_const, measure_univ, mul_one]
    filter_upwards [hae] with ω hω
    have : limAtBot p ω = ((t.1 : ℝ)).toNNReal := congrArg Prod.fst hω
    rw [this, Real.toNNReal_coe]
  have h2 : ∫⁻ ω, (limAtTop p ω : ℝ≥0∞) ∂(chainFamily hp0 hp1 t) = (t.2 : ℝ≥0∞) := by
    rw [show ∫⁻ ω, (limAtTop p ω : ℝ≥0∞) ∂(chainFamily hp0 hp1 t)
        = ∫⁻ _, ((t.2 : ℝ≥0∞)) ∂(chainFamily hp0 hp1 t) from lintegral_congr_ae ?_,
      lintegral_const, measure_univ, mul_one]
    filter_upwards [hae] with ω hω
    have : limAtTop p ω = ((t.2 : ℝ)).toNNReal := congrArg Prod.snd hω
    rw [this, Real.toNNReal_coe]
  rw [paramOf, h1, h2, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe]

/-- **`paramOf` is Georgii's `φ` on `ex 𝒢(γ^Q)`.** For every extreme Gibbs measure `ν` the two
limits `lim_{i → -∞} ν(σ_i) p^{-i}` and `lim_{i → ∞} ν(σ_i) p^i` defining Georgii's `φ(ν)` exist,
and they are the two coordinates of `paramOf p ν`: by Step 2, `ν` is some `μ^{u,v}`, and there
both descriptions give `(u, v)` (`paramOf_chainFamily`,
`tendsto_toReal_lintegral_apply_chainFamily_atBot`,
`tendsto_toReal_lintegral_apply_chainFamily_atTop`). -/
theorem tendsto_toReal_lintegral_apply_of_mem_extremePoints (hp0 : 0 < p) (hp1 : p < 1)
    {ν : Measure (ℤ → ℕ)}
    (hν : ν ∈ (G (transferSpecification (matrix p)
      (isTransferMatrix hp0 hp1))).extremePoints ℝ≥0∞) :
    Tendsto (fun i : ℤ ↦ (∫⁻ ω, (ω i : ℝ≥0∞) ∂ν).toReal * p ^ (-i)) atBot
        (𝓝 ((paramOf p ν).1 : ℝ))
      ∧ Tendsto (fun i : ℤ ↦ (∫⁻ ω, (ω i : ℝ≥0∞) ∂ν).toReal * p ^ i) atTop
        (𝓝 ((paramOf p ν).2 : ℝ)) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_eq_chain_of_mem_extremePoints hp0 hp1 hν
  rw [← chainFamily_toNNReal hp0 hp1 hu hv, paramOf_chainFamily hp0 hp1]
  exact ⟨tendsto_toReal_lintegral_apply_chainFamily_atBot hp0 hp1 _,
    tendsto_toReal_lintegral_apply_chainFamily_atTop hp0 hp1 _⟩

/-- Georgii's `φ` also inverts the family in the other direction, `w_μ`-almost surely: by Step 2
almost every `ν` in the extreme decomposition of a Gibbs measure is some `μ^{u,v}`. -/
lemma chainFamily_comp_paramOf_ae_weightOf (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) :
    (chainFamily hp0 hp1 ∘ paramOf p) =ᵐ[weightOf (nonempty_G hp0 hp1) μ] id := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  filter_upwards [ae_iff.2 (weightOf_extremePoints_compl (nonempty_G hp0 hp1) hμ)] with ν hν
  have hνprob : IsProbabilityMeasure ν := hν.1.1
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_eq_chain_of_mem_extremePoints hp0 hp1 hν
  have hcf : chain hp0 hp1 hu hv = chainFamily hp0 hp1 (u.toNNReal, v.toNNReal) :=
    (chainFamily_toNNReal hp0 hp1 hu hv).symm
  simp only [Function.comp_apply, id_eq, hcf, paramOf_chainFamily hp0 hp1]

/-- **Georgii Theorem (11.31), the representing measure `m`**: the distribution of `(U, V)` under
`μ`. -/
abbrev limitLaw (p : ℝ) (μ : Measure (ℤ → ℕ)) : Measure (ℝ≥0 × ℝ≥0) := μ.map (limPair p)

instance isProbabilityMeasure_limitLaw (p : ℝ) (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (limitLaw p μ) :=
  inferInstance

@[simp] lemma limitLaw_chainFamily (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ≥0 × ℝ≥0) :
    limitLaw p (chainFamily hp0 hp1 t) = Measure.dirac t :=
  map_limPair_chainFamily hp0 hp1 t

/-- **The `μ^{u,v}` are pairwise distinct** (Georgii, before (11.31)), in the form of the
injectivity of the family on `[0, ∞[²`: `(U, V)` has law `δ_{(u,v)}` under `μ^{u,v}`. -/
lemma chainFamily_injective (hp0 : 0 < p) (hp1 : p < 1) :
    Function.Injective (chainFamily hp0 hp1) := by
  intro s t h
  have h1 : (Measure.dirac s : Measure (ℝ≥0 × ℝ≥0)) = Measure.dirac t := by
    rw [← limitLaw_chainFamily hp0 hp1 s, ← limitLaw_chainFamily hp0 hp1 t, h]
  have h2 := congrArg (fun ν : Measure (ℝ≥0 × ℝ≥0) ↦ ν {t}) h1
  simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff] at h2
  by_contra hst
  simp [hst] at h2

/-- The law of `(U, V)` is affine in `μ`: `m` for a mixture is the mixture of the `m`s. -/
lemma limitLaw_add_smul (p : ℝ) (a b : ℝ≥0∞) (μ ν : Measure (ℤ → ℕ)) :
    limitLaw p (a • μ + b • ν) = a • limitLaw p μ + b • limitLaw p ν := by
  rw [limitLaw, Measure.map_add _ _ (measurable_limPair p),
    Measure.map_smul _ (measurable_limPair p).aemeasurable,
    Measure.map_smul _ (measurable_limPair p).aemeasurable]

/-- **Georgii Theorem (11.31), Step 4**: `m = φ(w_μ)`, the image under Georgii's `φ` of the weight
of the extreme decomposition (7.26). Almost every `ν` in that decomposition is extreme, hence some
`μ^{u,v}` (Step 2), and under it `(U, V)` is almost surely the constant `φ(ν) = (u, v)` (Step 3);
so the law of `(U, V)` under the barycentre `μ = ∫ ν w_μ(dν)` is the law of `φ(ν)` under `w_μ`. -/
theorem limitLaw_eq_map_paramOf (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) :
    limitLaw p μ = (weightOf (nonempty_G hp0 hp1) μ).map (paramOf p) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  ext B hB
  have hpre : MeasurableSet (limPair p ⁻¹' B) := (measurable_limPair p) hB
  have hlhs : limitLaw p μ B = ∫⁻ ν, ν (limPair p ⁻¹' B) ∂(weightOf (nonempty_G hp0 hp1) μ) := by
    rw [Measure.map_apply (measurable_limPair p) hB]
    conv_lhs => rw [← join_weightOf (nonempty_G hp0 hp1) hμ]
    rw [Measure.join_apply hpre]
  rw [hlhs, Measure.map_apply (measurable_paramOf p) hB,
    ← lintegral_indicator_one (measurable_paramOf p hB)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.2 (weightOf_extremePoints_compl (nonempty_G hp0 hp1) hμ)] with ν hν
  have hνprob : IsProbabilityMeasure ν := hν.1.1
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_eq_chain_of_mem_extremePoints hp0 hp1 hν
  set t : ℝ≥0 × ℝ≥0 := (u.toNNReal, v.toNNReal) with ht
  rw [(chainFamily_toNNReal hp0 hp1 hu hv).symm, ← Measure.map_apply (measurable_limPair p) hB,
    map_limPair_chainFamily hp0 hp1 t, Measure.dirac_apply' _ hB]
  by_cases hmem : t ∈ B
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem
      (show chainFamily hp0 hp1 t ∈ paramOf p ⁻¹' B by
        simpa only [Set.mem_preimage, paramOf_chainFamily hp0 hp1 t] using hmem)]
    rfl
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem
      (show chainFamily hp0 hp1 t ∉ paramOf p ⁻¹' B by
        simpa only [Set.mem_preimage, paramOf_chainFamily hp0 hp1 t] using hmem)]

/-- **Georgii Theorem (11.31), Step 4**: the image of `m` under `(u, v) ↦ μ^{u,v}` is the weight
`w_μ` of the extreme decomposition (7.26). -/
theorem map_chainFamily_limitLaw (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) :
    (limitLaw p μ).map (chainFamily hp0 hp1) = weightOf (nonempty_G hp0 hp1) μ := by
  rw [limitLaw_eq_map_paramOf hp0 hp1 hμ,
    Measure.map_map (measurable_chainFamily hp0 hp1) (measurable_paramOf p),
    Measure.map_congr (chainFamily_comp_paramOf_ae_weightOf hp0 hp1 hμ), Measure.map_id]

/-- **Georgii Theorem (11.31), the integral representation.**
`μ = ∫_{[0,∞[²} μ^{u,v} m(du, dv)` for every `μ ∈ 𝒢(γ^Q)`, where `m = limitLaw p μ` is the
distribution of the pair of boundary limits `(U, V) = (lim_{i → -∞} σ_i p^{-i},
lim_{i → ∞} σ_i p^i)` under `μ`. -/
theorem join_map_chainFamily_limitLaw (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) :
    Measure.join ((limitLaw p μ).map (chainFamily hp0 hp1)) = μ := by
  rw [map_chainFamily_limitLaw hp0 hp1 hμ, join_weightOf (nonempty_G hp0 hp1) hμ]

/-- **Georgii Theorem (11.31), the integral representation, as a `bind`**: `μ` is the
`m`-mixture of the family `(u, v) ↦ μ^{u,v}`. -/
theorem bind_chainFamily_limitLaw (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) :
    (limitLaw p μ).bind (chainFamily hp0 hp1) = μ :=
  join_map_chainFamily_limitLaw hp0 hp1 hμ

/-- **Georgii Theorem (11.31), the integral representation, setwise**:
`μ(A) = ∫_{[0,∞[²} μ^{u,v}(A) m(du, dv)`. -/
theorem measure_eq_lintegral_chainFamily (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1)))
    {A : Set (ℤ → ℕ)} (hA : MeasurableSet A) :
    μ A = ∫⁻ t, chainFamily hp0 hp1 t A ∂(limitLaw p μ) := by
  conv_lhs => rw [← join_map_chainFamily_limitLaw hp0 hp1 hμ]
  rw [Measure.join_apply hA,
    lintegral_map (Measure.measurable_coe hA) (measurable_chainFamily hp0 hp1)]

/-- The representing measure of Theorem (11.31) is **unique**: any measure `m` on `[0, ∞[²` with
`μ = ∫ μ^{u,v} m(du, dv)` is the distribution of `(U, V)` under `μ`. Georgii does not state this,
but it is what makes his `m` well defined, and it follows at once from Step 3 in the form
`map_limPair_chainFamily`. No Gibbs hypothesis on `μ` is needed. -/
theorem eq_limitLaw_of_join_map_chainFamily_eq (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)} {m : Measure (ℝ≥0 × ℝ≥0)}
    (hm : Measure.join (m.map (chainFamily hp0 hp1)) = μ) : limitLaw p μ = m := by
  ext B hB
  have hpre : MeasurableSet (limPair p ⁻¹' B) := (measurable_limPair p) hB
  have hval : ∀ t : ℝ≥0 × ℝ≥0,
      chainFamily hp0 hp1 t (limPair p ⁻¹' B) = B.indicator 1 t := fun t ↦ by
    rw [← Measure.map_apply (measurable_limPair p) hB, map_limPair_chainFamily hp0 hp1 t,
      Measure.dirac_apply' _ hB]
  rw [Measure.map_apply (measurable_limPair p) hB, ← hm, Measure.join_apply hpre,
    lintegral_map (Measure.measurable_coe hpre) (measurable_chainFamily hp0 hp1)]
  simp only [hval]
  exact lintegral_indicator_one hB

end Representation

end MeasureTheory.GibbsMeasure.Markov.SpitzerCox

/-! ## Georgii's temperedness: `μ^{0,0}` is the only tempered Gibbs measure

Just before Theorem (11.31) Georgii records that `μ^{0,0}` "is the only element `μ` of `𝒢(Q)`
which is tempered in the sense that `sup_i μ(σ_i)|i|^{-r} < ∞` for some `r ≥ 1`". The supremum is
over the sites `i ≠ 0`, where `|i|^{-r}` is defined; equivalently `μ(σ_i) ≤ C |i|^r` for all
`i ≠ 0` and a finite `C`, which is how `IsTempered` states it. -/

namespace MeasureTheory.GibbsMeasure.Markov

open Filter
open scoped Topology

/-- **Georgii's temperedness**, stated just before Theorem (11.31): a random field `μ` on `ℤ`
with values in `ℤ₊ = ℕ` is *tempered* if `sup_{i ≠ 0} μ(σ_i) |i|^{-r} < ∞` for some `r ≥ 1`, i.e.
if the means of the coordinates grow at most polynomially in `|i|`. A supremum in `ℝ≥0∞` is
finite exactly when it is bounded by some `C : ℝ≥0`, which is the form used here; the site
`i = 0` is excluded because `|i|^{-r}` is not defined there, and `μ(σ_0)` is unconstrained.

The property is characterised by `isTempered_of_forall_lintegral_le` (bounded means are tempered)
and, on `𝒢(γ^Q)`, by `SpitzerCox.isTempered_iff_eq_chainFamily_zero`. -/
def IsTempered (μ : Measure (ℤ → ℕ)) : Prop :=
  ∃ r : ℝ, 1 ≤ r ∧ ∃ C : ℝ≥0, ∀ i : ℤ, i ≠ 0 →
    ∫⁻ ω, (ω i : ℝ≥0∞) ∂μ ≤ C * ENNReal.ofReal (|(i : ℝ)| ^ r)

/-- A field whose one-site means are bounded is tempered (`r = 1` already works). -/
lemma isTempered_of_forall_lintegral_le {μ : Measure (ℤ → ℕ)} {C : ℝ≥0}
    (h : ∀ i : ℤ, ∫⁻ ω, (ω i : ℝ≥0∞) ∂μ ≤ C) : IsTempered μ := by
  refine ⟨1, le_rfl, C, fun i hi ↦ (h i).trans ?_⟩
  have h1 : (1 : ℝ) ≤ |(i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hi)
  calc (C : ℝ≥0∞) = (C : ℝ≥0∞) * 1 := (mul_one _).symm
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (|(i : ℝ)| ^ (1 : ℝ)) := by
        gcongr
        rw [Real.rpow_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1


namespace SpitzerCox

variable {p : ℝ}

/-- The integrand `σ_i` of Georgii's mean `μ(σ_i)`, as a measurable `ℝ≥0∞`-valued map. -/
lemma measurable_lintegrand (i : ℤ) :
    Measurable fun ω : ℤ → ℕ ↦ ((ω i : ℕ) : ℝ≥0∞) :=
  (measurable_of_countable _).comp (measurable_pi_apply i)

/-- **`μ(σ_i) ≥ p^i μ(U)` for `μ ∈ 𝒢(Q)`.** By (11.31) and (11.30) the mean of `σ_i` is
`∫ (1 + u p^i)(1 + v p^{-i}) m(du, dv)`, and `(1 + u p^i)(1 + v p^{-i}) ≥ u p^i`. -/
lemma ofReal_zpow_mul_lintegral_fst_limitLaw_le (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) (i : ℤ) :
    ENNReal.ofReal (p ^ i) * (∫⁻ t, (t.1 : ℝ≥0∞) ∂(limitLaw p μ))
      ≤ ∫⁻ ω, ((ω i : ℕ) : ℝ≥0∞) ∂μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hinv : p ^ i * p ^ (-i) = 1 := by rw [← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero]
  calc ENNReal.ofReal (p ^ i) * ∫⁻ t, (t.1 : ℝ≥0∞) ∂(limitLaw p μ)
      = ∫⁻ t, ENNReal.ofReal (p ^ i) * (t.1 : ℝ≥0∞) ∂(limitLaw p μ) :=
        (lintegral_const_mul _ measurable_fst.coe_nnreal_ennreal).symm
    _ ≤ ∫⁻ t, ∫⁻ ω, ((ω i : ℕ) : ℝ≥0∞) ∂(chainFamily hp0 hp1 t) ∂(limitLaw p μ) := by
        refine lintegral_mono fun t ↦ ?_
        rw [lintegral_apply_chainFamily hp0 hp1 t i, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (zpow_pos hp0 i).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (0 : ℝ) ≤ (t.1 : ℝ) := t.1.coe_nonneg
        have h2 : (0 : ℝ) ≤ (t.2 : ℝ) := t.2.coe_nonneg
        have h4 : (0 : ℝ) < p ^ (-i) := zpow_pos hp0 (-i)
        have hexp : (1 + (t.1 : ℝ) * p ^ i) * (1 + (t.2 : ℝ) * p ^ (-i))
            = 1 + (t.2 : ℝ) * p ^ (-i) + (t.1 : ℝ) * p ^ i
              + (t.1 : ℝ) * (t.2 : ℝ) * (p ^ i * p ^ (-i)) := by ring
        rw [hexp, hinv, mul_one]
        have h5 : (0 : ℝ) ≤ (t.2 : ℝ) * p ^ (-i) := mul_nonneg h2 h4.le
        have h6 : (0 : ℝ) ≤ (t.1 : ℝ) * (t.2 : ℝ) := mul_nonneg h1 h2
        have h7 : p ^ i * (t.1 : ℝ) = (t.1 : ℝ) * p ^ i := mul_comm _ _
        linarith
    _ = ∫⁻ ω, ((ω i : ℕ) : ℝ≥0∞) ∂μ := by
        conv_rhs => rw [← bind_chainFamily_limitLaw hp0 hp1 hμ]
        exact (Measure.lintegral_bind (measurable_chainFamily hp0 hp1).aemeasurable
          (by rw [bind_chainFamily_limitLaw hp0 hp1 hμ]
              exact (measurable_lintegrand i).aemeasurable)).symm

/-- **`μ(σ_i) ≥ p^{-i} μ(V)` for `μ ∈ 𝒢(Q)`**, the mirror image of
`ofReal_zpow_mul_lintegral_fst_limitLaw_le`. -/
lemma ofReal_zpow_neg_mul_lintegral_snd_limitLaw_le (hp0 : 0 < p) (hp1 : p < 1)
    {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) (i : ℤ) :
    ENNReal.ofReal (p ^ (-i)) * (∫⁻ t, (t.2 : ℝ≥0∞) ∂(limitLaw p μ))
      ≤ ∫⁻ ω, ((ω i : ℕ) : ℝ≥0∞) ∂μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hinv : p ^ i * p ^ (-i) = 1 := by rw [← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero]
  calc ENNReal.ofReal (p ^ (-i)) * ∫⁻ t, (t.2 : ℝ≥0∞) ∂(limitLaw p μ)
      = ∫⁻ t, ENNReal.ofReal (p ^ (-i)) * (t.2 : ℝ≥0∞) ∂(limitLaw p μ) :=
        (lintegral_const_mul _ measurable_snd.coe_nnreal_ennreal).symm
    _ ≤ ∫⁻ t, ∫⁻ ω, ((ω i : ℕ) : ℝ≥0∞) ∂(chainFamily hp0 hp1 t) ∂(limitLaw p μ) := by
        refine lintegral_mono fun t ↦ ?_
        rw [lintegral_apply_chainFamily hp0 hp1 t i, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (zpow_pos hp0 (-i)).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (0 : ℝ) ≤ (t.1 : ℝ) := t.1.coe_nonneg
        have h2 : (0 : ℝ) ≤ (t.2 : ℝ) := t.2.coe_nonneg
        have h3 : (0 : ℝ) < p ^ i := zpow_pos hp0 i
        have hexp : (1 + (t.1 : ℝ) * p ^ i) * (1 + (t.2 : ℝ) * p ^ (-i))
            = 1 + (t.2 : ℝ) * p ^ (-i) + (t.1 : ℝ) * p ^ i
              + (t.1 : ℝ) * (t.2 : ℝ) * (p ^ i * p ^ (-i)) := by ring
        rw [hexp, hinv, mul_one]
        have h5 : (0 : ℝ) ≤ (t.1 : ℝ) * p ^ i := mul_nonneg h1 h3.le
        have h6 : (0 : ℝ) ≤ (t.1 : ℝ) * (t.2 : ℝ) := mul_nonneg h1 h2
        have h7 : p ^ (-i) * (t.2 : ℝ) = (t.2 : ℝ) * p ^ (-i) := mul_comm _ _
        linarith
    _ = ∫⁻ ω, ((ω i : ℕ) : ℝ≥0∞) ∂μ := by
        conv_rhs => rw [← bind_chainFamily_limitLaw hp0 hp1 hμ]
        exact (Measure.lintegral_bind (measurable_chainFamily hp0 hp1).aemeasurable
          (by rw [bind_chainFamily_limitLaw hp0 hp1 hμ]
              exact (measurable_lintegrand i).aemeasurable)).symm

/-- The arithmetic core of Georgii's temperedness remark: a constant `A` with
`p^{-n} A ≤ C n^r` for every `n ≥ 1` vanishes, because `n^r p^n → 0`. -/
lemma eq_zero_of_forall_ofReal_zpow_mul_le {r : ℝ} {C : ℝ≥0} (hp0 : 0 < p)
    (hp1 : p < 1) {A : ℝ≥0∞}
    (hA : ∀ n : ℕ, ENNReal.ofReal ((p ^ (n + 1))⁻¹) * A
      ≤ (C : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) + 1) ^ r)) : A = 0 := by
  have hppos : ∀ n : ℕ, (0 : ℝ) < p ^ (n + 1) := fun n ↦ pow_pos hp0 _
  have hlim : Tendsto
      (fun n : ℕ ↦ (C : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) + 1) ^ (⌈r⌉₊) * p ^ (n + 1)))
      atTop (𝓝 0) := by
    have hsum := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) ⌈r⌉₊
      (by rw [Real.norm_eq_abs, abs_of_pos hp0]; exact hp1)).tendsto_atTop_zero
    have hshift := hsum.comp (tendsto_add_atTop_nat 1)
    have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (⌈r⌉₊) * p ^ (n + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hshift
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hreal)
      (Or.inr ENNReal.coe_ne_top)
  refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)) bot_le
  have hxpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : ((n : ℝ) + 1) ^ r ≤ ((n : ℝ) + 1) ^ (⌈r⌉₊ : ℕ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil r)
    rwa [Real.rpow_natCast] at h
  have hcancel : ENNReal.ofReal ((p ^ (n + 1))⁻¹) * ENNReal.ofReal (p ^ (n + 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (hppos n).ne', ENNReal.ofReal_one]
  calc A = ENNReal.ofReal ((p ^ (n + 1))⁻¹) * A * ENNReal.ofReal (p ^ (n + 1)) := by
        rw [mul_comm (ENNReal.ofReal ((p ^ (n + 1))⁻¹)) A, mul_assoc, hcancel, mul_one]
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) + 1) ^ r) * ENNReal.ofReal (p ^ (n + 1)) := by
        gcongr ?_ * ENNReal.ofReal (p ^ (n + 1))
        exact hA n
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) + 1) ^ r * p ^ (n + 1)) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hxpos.le r)]
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) + 1) ^ (⌈r⌉₊ : ℕ) * p ^ (n + 1)) := by
        gcongr

/-- **Georgii, just before Theorem (11.31): `μ^{0,0}` is the only tempered element of `𝒢(Q)`.**
By (11.31) and (11.30), `μ(σ_i) = ∫ (1 + u p^i)(1 + v p^{-i}) m(du, dv) ≥ p^i ∫ u m(du)`, and
symmetrically `μ(σ_i) ≥ p^{-i} ∫ v m(dv)`. Along `i = -n` the factor `p^i = p^{-n}` grows
geometrically while a tempered `μ` only allows polynomial growth, so `∫ u m(du) = 0`; along
`i = n` the same argument gives `∫ v m(dv) = 0`. Hence `m = δ_{(0,0)}` and `μ = μ^{0,0}`. -/
theorem eq_chainFamily_zero_of_isTempered (hp0 : 0 < p) (hp1 : p < 1) {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1)))
    (htemp : IsTempered μ) : μ = chainFamily hp0 hp1 0 := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  obtain ⟨r, hr1, C, hC⟩ := htemp
  have habs : ∀ n : ℕ, |((-((n : ℤ) + 1) : ℤ) : ℝ)| = (n : ℝ) + 1 := fun n ↦ by
    push_cast
    rw [abs_of_nonpos (neg_nonpos.2 (by positivity)), neg_neg]
  have habs' : ∀ n : ℕ, |((((n : ℤ) + 1) : ℤ) : ℝ)| = (n : ℝ) + 1 := fun n ↦ by
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have hzpow : ∀ n : ℕ, p ^ (-((n : ℤ) + 1)) = (p ^ (n + 1))⁻¹ := fun n ↦ by
    rw [zpow_neg, ← zpow_natCast p (n + 1)]
    norm_num
  -- `∫ u m(du) = 0`
  have hU : ∫⁻ t, (t.1 : ℝ≥0∞) ∂(limitLaw p μ) = 0 := by
    refine eq_zero_of_forall_ofReal_zpow_mul_le (r := r) (C := C) hp0 hp1 fun n ↦ ?_
    rw [← hzpow n]
    refine (ofReal_zpow_mul_lintegral_fst_limitLaw_le hp0 hp1 hμ (-((n : ℤ) + 1))).trans ?_
    have := hC (-((n : ℤ) + 1)) (by omega)
    rwa [habs n] at this
  -- `∫ v m(dv) = 0`
  have hV : ∫⁻ t, (t.2 : ℝ≥0∞) ∂(limitLaw p μ) = 0 := by
    refine eq_zero_of_forall_ofReal_zpow_mul_le (r := r) (C := C) hp0 hp1 fun n ↦ ?_
    rw [← hzpow n]
    refine (ofReal_zpow_neg_mul_lintegral_snd_limitLaw_le hp0 hp1 hμ ((n : ℤ) + 1)).trans ?_
    have := hC ((n : ℤ) + 1) (by omega)
    rwa [habs' n] at this
  -- `m = δ_{(0,0)}`
  have hae : ∀ᵐ t ∂(limitLaw p μ), t = (0 : ℝ≥0 × ℝ≥0) := by
    have h1 := (lintegral_eq_zero_iff measurable_fst.coe_nnreal_ennreal).1 hU
    have h2 := (lintegral_eq_zero_iff measurable_snd.coe_nnreal_ennreal).1 hV
    filter_upwards [h1, h2] with t ht1 ht2
    have e1 : t.1 = 0 := by simpa using ht1
    have e2 : t.2 = 0 := by simpa using ht2
    exact Prod.ext e1 e2
  have hm : limitLaw p μ = Measure.dirac (0 : ℝ≥0 × ℝ≥0) := by
    have h1 : (limitLaw p μ).map id = (limitLaw p μ).map (fun _ ↦ (0 : ℝ≥0 × ℝ≥0)) :=
      Measure.map_congr (by filter_upwards [hae] with t ht using ht)
    rwa [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h1
  calc μ = (limitLaw p μ).bind (chainFamily hp0 hp1) :=
        (bind_chainFamily_limitLaw hp0 hp1 hμ).symm
    _ = chainFamily hp0 hp1 0 := by
        rw [hm, Measure.dirac_bind (measurable_chainFamily hp0 hp1)]

/-- `μ^{0,0} = μ_Q` is tempered: all its one-site means are `1` (Georgii (11.30) at
`u = v = 0`). -/
theorem isTempered_chainFamily_zero (hp0 : 0 < p) (hp1 : p < 1) :
    IsTempered (chainFamily hp0 hp1 0) := by
  refine isTempered_of_forall_lintegral_le (C := 1) fun i ↦ ?_
  rw [lintegral_apply_chainFamily hp0 hp1 0 i]
  simp

/-- **Georgii's temperedness remark before Theorem (11.31), as an equivalence.** -/
theorem isTempered_iff_eq_chainFamily_zero (hp0 : 0 < p) (hp1 : p < 1) {μ : Measure (ℤ → ℕ)}
    (hμ : μ ∈ G (transferSpecification (matrix p) (isTransferMatrix hp0 hp1))) :
    IsTempered μ ↔ μ = chainFamily hp0 hp1 0 :=
  ⟨eq_chainFamily_zero_of_isTempered hp0 hp1 hμ, fun h ↦ h ▸ isTempered_chainFamily_zero hp0 hp1⟩

end SpitzerCox

end MeasureTheory.GibbsMeasure.Markov


