/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Forward differences: Lipschitz and Hölder bounds on lattices

For `f : M → E` on an additive group with values in a seminormed group and steps `h μ : M`, the
forward differences `Δ_[h μ] f z = f (z + h μ) - f z` (`fwdDiff`) control the increments of `f`
along the lattice they generate:

* `norm_add_nsmul_sub_le_sum`: `‖f (y + n • h) - f y‖ ≤ ∑_{i < n} ‖Δ_[h] f (y + i • h)‖`;
* `norm_add_sum_zsmul_sub_le`: if `‖Δ_[h μ] f‖ ≤ K μ`, then
  `‖f (y + ∑ μ, m μ • h μ) - f y‖ ≤ ∑ μ, |m μ| K μ`;
* `norm_add_sum_zsmul_sub_le_mul_exp` (kernels): if `‖Δ_[h μ] f z‖ ≤ K μ exp (-ψ z)` for an
  envelope `ψ` with `|ψ (z + h μ) - ψ z| ≤ c`, the same bound holds with the factor
  `exp (c ∑ |m μ|) exp (-ψ y)`; and `norm_add_sum_zsmul_sub_le_rpow_mul_rpow_mul_exp` adds a sup
  bound `‖f z‖ ≤ A exp (-ψ z)` and interpolates: for `0 ≤ α ≤ 1` the increment is at most
  `(A (1 + exp (c ℓ)))^(1-α) (L exp (c ℓ))^α exp (-ψ y)`, `ℓ = ∑ |m μ|`, `L = ∑ |m μ| K μ`.
  For a kernel `f = G (·, y₀)` with `ψ = δ d(·, y₀)` this is the localized Hölder bound of a
  kernel with exponential decay.

On the lattice `ι → ℤ` with Mathlib's sup metric and the unit steps `Pi.single μ 1`:

* `lipschitzWith_of_nnnorm_fwdDiff_le`: `‖Δ_[e_μ] f‖ ≤ K` gives `LipschitzWith (#ι K) f`;
* `holderWith_of_nnnorm_le_of_nnnorm_fwdDiff_le`: with `‖f‖ ≤ A` also, `f` is `α`-Hölder with
  constant `(#ι K)^α (2A)^(1-α)` for `0 ≤ α ≤ 1` (by `HolderWith.interpolate`);
* `holderWith_of_nnnorm_le_of_nnnorm_smul_fwdDiff_le` (spacing `ξ`): the field on the lattice
  `ξ ℤ^ι` with scaled derivative `‖ξ⁻¹ Δ_[e_μ] f‖ ≤ K` and sup `‖f‖ ≤ A` is `α`-Hölder in the
  physical distance `ξ ‖x - y‖_∞` with constant `(#ι K)^α (2A)^(1-α)`; in lattice units its
  constant is that times `ξ^α`. These are the sup, derivative and Hölder norms at scale `ξ`: the
  Hölder norm is Mathlib's `HolderWith` (`eHolderNorm`), and the bound is scale invariant.

On the discrete torus `ι → ZMod n`: `norm_sub_le_sum_natAbs_valMinAbs_mul` bounds `‖f y - f x‖` by
the periodic `ℓ¹` distance `∑ μ |(y - x)_μ|` (via `ZMod.valMinAbs`) times `K`.

Searched (pin `d13f23b7`): `Mathlib/Algebra/Group/ForwardDiff.lean` (`fwdDiff`, Newton's formula,
no norms); `Mathlib/Topology/MetricSpace/{Holder,HolderNorm}.lean` (`HolderWith`, `interpolate`,
`eHolderNorm`; no lattice or difference criterion); open Mathlib PR #42954 adds products of Hölder
functions (`HolderWith.mul`), not used here.
-/

@[expose] public section

open Finset fwdDiff
open scoped NNReal

variable {M E : Type*} [AddCommGroup M] [SeminormedAddCommGroup E]

/-! ### Telescoping along steps -/

/-- **Telescoping along a step**: `‖f (y + n • h) - f y‖ ≤ ∑_{i < n} ‖Δ_[h] f (y + i • h)‖`. -/
theorem norm_add_nsmul_sub_le_sum (f : M → E) (h y : M) (n : ℕ) :
    ‖f (y + n • h) - f y‖ ≤ ∑ i ∈ range n, ‖Δ_[h] f (y + i • h)‖ := by
  have key : ∑ i ∈ range n, Δ_[h] f (y + i • h) = f (y + n • h) - f y := by
    have := sum_range_sub (fun i ↦ f (y + i • h)) n
    simp only [zero_smul, add_zero] at this
    rw [← this]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [fwdDiff, succ_nsmul, add_assoc]
  rw [← key]
  exact norm_sum_le _ _

/-- **A step under a slowly varying envelope.** If `‖Δ_[h] f z‖ ≤ K exp (-ψ z)` and
`|ψ (z + h) - ψ z| ≤ c` for every `z`, with `c ≥ 0`, then for every `m : ℤ`
`‖f (y + m • h) - f y‖ ≤ |m| K exp (c |m|) exp (-ψ y)`. -/
theorem norm_add_zsmul_sub_le_mul_exp {f : M → E} {ψ : M → ℝ} {h : M} {K c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ z, ‖Δ_[h] f z‖ ≤ K * Real.exp (-ψ z)) (hψ : ∀ z, |ψ (z + h) - ψ z| ≤ c) (y : M)
    (m : ℤ) :
    ‖f (y + m • h) - f y‖ ≤ |(m : ℝ)| * K * Real.exp (c * |(m : ℝ)|) * Real.exp (-ψ y) := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hf y)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  -- the envelope changes by at most `c` per step
  have hψn : ∀ (z : M) (n : ℕ), |ψ (z + n • h) - ψ z| ≤ n * c := fun z n ↦ by
    have := norm_add_nsmul_sub_le_sum ψ h z n
    simp only [Real.norm_eq_abs] at this
    refine this.trans ((sum_le_sum fun i _ ↦ hψ (z + i • h)).trans ?_)
    simp
  -- a sum of `n` differences at points where `ψ ≥ ψ y - c n`
  have hsum : ∀ (z : M) (n : ℕ), (∀ i < n, ψ y - n * c ≤ ψ (z + i • h)) →
      ∑ i ∈ range n, ‖Δ_[h] f (z + i • h)‖ ≤ n * K * Real.exp (c * n) * Real.exp (-ψ y) := by
    intro z n hz
    calc ∑ i ∈ range n, ‖Δ_[h] f (z + i • h)‖
        ≤ ∑ _i ∈ range n, K * (Real.exp (c * n) * Real.exp (-ψ y)) := by
          refine sum_le_sum fun i hi ↦ (hf _).trans (mul_le_mul_of_nonneg_left ?_ hK)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [hz i (mem_range.1 hi)])
      _ = n * K * Real.exp (c * n) * Real.exp (-ψ y) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [natCast_zsmul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    refine (norm_add_nsmul_sub_le_sum f h y n).trans (hsum y n fun i hi ↦ ?_)
    have h1 := hψn y i
    have h2 : (i : ℝ) * c ≤ n * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hc
    linarith [neg_abs_le (ψ (y + i • h) - ψ y)]
  · rw [neg_zsmul, natCast_zsmul, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n), ← norm_neg, neg_sub]
    have hy : y + -(n • h) + n • h = y := by abel
    have := norm_add_nsmul_sub_le_sum f h (y + -(n • h)) n
    rw [hy] at this
    refine this.trans (hsum _ n fun i hi ↦ ?_)
    -- `y + -(n • h) + i • h` lies `n - i` steps before `y`
    have hyi : y + -(n • h) + i • h + (n - i) • h = y := by
      rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hi.le]
      abel
    have h1 := hψn (y + -(n • h) + i • h) (n - i)
    rw [hyi] at h1
    have h2 : ((n - i : ℕ) : ℝ) * c ≤ n * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n i) hc
    linarith [le_abs_self (ψ y - ψ (y + -(n • h) + i • h))]

/-- **Bounded differences along one step**: if `‖Δ_[h] f z‖ ≤ K` for every `z`, then
`‖f (y + m • h) - f y‖ ≤ |m| K`. -/
theorem norm_add_zsmul_sub_le {f : M → E} {h : M} {K : ℝ} (hf : ∀ z, ‖Δ_[h] f z‖ ≤ K) (y : M)
    (m : ℤ) : ‖f (y + m • h) - f y‖ ≤ |(m : ℝ)| * K := by
  simpa using norm_add_zsmul_sub_le_mul_exp (ψ := 0) (c := 0) le_rfl (by simpa using hf)
    (by simp) y m

variable {ι : Type*}

/-- **Bounded differences along several steps**: if `‖Δ_[h μ] f z‖ ≤ K μ` for every `μ` and `z`,
then `‖f (y + ∑ μ ∈ s, m μ • h μ) - f y‖ ≤ ∑ μ ∈ s, |m μ| K μ`. -/
theorem norm_add_sum_zsmul_sub_le {f : M → E} {h : ι → M} {K : ι → ℝ}
    (hf : ∀ μ z, ‖Δ_[h μ] f z‖ ≤ K μ) (s : Finset ι) (y : M) (m : ι → ℤ) :
    ‖f (y + ∑ μ ∈ s, m μ • h μ) - f y‖ ≤ ∑ μ ∈ s, |(m μ : ℝ)| * K μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert ν s hν ih =>
    rw [sum_insert hν, sum_insert hν,
      show y + (m ν • h ν + ∑ μ ∈ s, m μ • h μ) = y + ∑ μ ∈ s, m μ • h μ + m ν • h ν by abel]
    calc ‖f (y + ∑ μ ∈ s, m μ • h μ + m ν • h ν) - f y‖
        ≤ ‖f (y + ∑ μ ∈ s, m μ • h μ + m ν • h ν) - f (y + ∑ μ ∈ s, m μ • h μ)‖ +
          ‖f (y + ∑ μ ∈ s, m μ • h μ) - f y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |(m ν : ℝ)| * K ν + ∑ μ ∈ s, |(m μ : ℝ)| * K μ :=
        add_le_add (norm_add_zsmul_sub_le (hf ν) _ _) ih

/-- **Several steps under a slowly varying envelope.** If `‖Δ_[h μ] f z‖ ≤ K μ exp (-ψ z)` and
`|ψ (z + h μ) - ψ z| ≤ c` for every `μ` and `z`, with `c ≥ 0`, then
`‖f (y + ∑ μ ∈ s, m μ • h μ) - f y‖ ≤ (∑ μ ∈ s, |m μ| K μ) exp (c ∑ μ ∈ s, |m μ|) exp (-ψ y)`. -/
theorem norm_add_sum_zsmul_sub_le_mul_exp {f : M → E} {ψ : M → ℝ} {h : ι → M} {K : ι → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ μ z, ‖Δ_[h μ] f z‖ ≤ K μ * Real.exp (-ψ z))
    (hψ : ∀ μ z, |ψ (z + h μ) - ψ z| ≤ c) (s : Finset ι) (y : M) (m : ι → ℤ) :
    ‖f (y + ∑ μ ∈ s, m μ • h μ) - f y‖ ≤
      (∑ μ ∈ s, |(m μ : ℝ)| * K μ) * Real.exp (c * ∑ μ ∈ s, |(m μ : ℝ)|) *
        Real.exp (-ψ y) := by
  classical
  have hK : ∀ μ, 0 ≤ K μ := fun μ ↦
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf μ y)) (Real.exp_pos _)
  induction s using Finset.induction_on with
  | empty => simp
  | insert ν s hν ih =>
    set y' := y + ∑ μ ∈ s, m μ • h μ
    set ℓ := ∑ μ ∈ s, |(m μ : ℝ)|
    set L := ∑ μ ∈ s, |(m μ : ℝ)| * K μ
    have hL : 0 ≤ L := sum_nonneg fun μ _ ↦ mul_nonneg (abs_nonneg _) (hK μ)
    have hℓ : 0 ≤ ℓ := sum_nonneg fun μ _ ↦ abs_nonneg _
    -- the envelope at `y'` is at least `ψ y - c ℓ`
    have hψy' : ψ y - c * ℓ ≤ ψ y' := by
      have := norm_add_sum_zsmul_sub_le (f := ψ) (K := fun _ ↦ c)
        (fun μ z ↦ by simpa only [fwdDiff, Real.norm_eq_abs] using hψ μ z) s y m
      rw [Real.norm_eq_abs, ← sum_mul, mul_comm] at this
      linarith [neg_abs_le (ψ y' - ψ y)]
    have hstep := norm_add_zsmul_sub_le_mul_exp hc (hf ν) (hψ ν) y' (m ν)
    have hexp : Real.exp (-ψ y') ≤ Real.exp (c * ℓ) * Real.exp (-ψ y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [sum_insert hν, sum_insert hν, sum_insert hν,
      show y + (m ν • h ν + ∑ μ ∈ s, m μ • h μ) = y' + m ν • h ν by simp only [y']; abel]
    have hmν : 0 ≤ |(m ν : ℝ)| := abs_nonneg _
    calc ‖f (y' + m ν • h ν) - f y‖ ≤ ‖f (y' + m ν • h ν) - f y'‖ + ‖f y' - f y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |(m ν : ℝ)| * K ν * Real.exp (c * |(m ν : ℝ)|) * (Real.exp (c * ℓ) * Real.exp (-ψ y)) +
          L * Real.exp (c * ℓ) * Real.exp (-ψ y) :=
          add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hexp
            (mul_nonneg (mul_nonneg hmν (hK ν)) (Real.exp_pos _).le))) ih
      _ ≤ (|(m ν : ℝ)| * K ν + L) * Real.exp (c * (|(m ν : ℝ)| + ℓ)) * Real.exp (-ψ y) := by
          have h1 : Real.exp (c * ℓ) ≤ Real.exp (c * (|(m ν : ℝ)| + ℓ)) :=
            Real.exp_le_exp.2 (by nlinarith)
          have h2 : Real.exp (c * |(m ν : ℝ)|) * Real.exp (c * ℓ) =
              Real.exp (c * (|(m ν : ℝ)| + ℓ)) := by
            rw [← Real.exp_add]
            ring_nf
          have hKν := hK ν
          calc |(m ν : ℝ)| * K ν * Real.exp (c * |(m ν : ℝ)|) *
                (Real.exp (c * ℓ) * Real.exp (-ψ y)) + L * Real.exp (c * ℓ) * Real.exp (-ψ y)
              = |(m ν : ℝ)| * K ν * (Real.exp (c * |(m ν : ℝ)|) * Real.exp (c * ℓ)) *
                  Real.exp (-ψ y) + L * Real.exp (c * ℓ) * Real.exp (-ψ y) := by ring
            _ ≤ |(m ν : ℝ)| * K ν * Real.exp (c * (|(m ν : ℝ)| + ℓ)) * Real.exp (-ψ y) +
                  L * Real.exp (c * (|(m ν : ℝ)| + ℓ)) * Real.exp (-ψ y) := by
                rw [h2]
                gcongr
            _ = _ := by ring

/-- `min a b ≤ a ^ (1 - α) * b ^ α` for `a, b ≥ 0` and `0 ≤ α ≤ 1`. -/
theorem min_le_rpow_mul_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min a b ≤ a ^ (1 - α) * b ^ α := by
  have hm : 0 ≤ min a b := le_min ha hb
  calc min a b = min a b ^ (1 - α + α) := by rw [sub_add_cancel, Real.rpow_one]
    _ = min a b ^ (1 - α) * min a b ^ α := Real.rpow_add' hm (by simp)
    _ ≤ a ^ (1 - α) * b ^ α :=
        mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) (by linarith))
          (Real.rpow_le_rpow hm (min_le_right _ _) hα0) (Real.rpow_nonneg hm _)
          (Real.rpow_nonneg ha _)

/-- **The discrete Hölder bound under a slowly varying envelope.** If `‖f z‖ ≤ A exp (-ψ z)`,
`‖Δ_[h μ] f z‖ ≤ K μ exp (-ψ z)` and `|ψ (z + h μ) - ψ z| ≤ c` for every `μ` and `z`, with
`c ≥ 0` and `0 ≤ α ≤ 1`, then with `ℓ = ∑ μ ∈ s, |m μ|` and `L = ∑ μ ∈ s, |m μ| K μ`
`‖f (y + ∑ μ ∈ s, m μ • h μ) - f y‖ ≤ (A (1 + exp (c ℓ)))^(1-α) (L exp (c ℓ))^α exp (-ψ y)`. -/
theorem norm_add_sum_zsmul_sub_le_rpow_mul_rpow_mul_exp {f : M → E} {ψ : M → ℝ} {h : ι → M}
    {A c α : ℝ} {K : ι → ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : ∀ z, ‖f z‖ ≤ A * Real.exp (-ψ z)) (hf : ∀ μ z, ‖Δ_[h μ] f z‖ ≤ K μ * Real.exp (-ψ z))
    (hψ : ∀ μ z, |ψ (z + h μ) - ψ z| ≤ c) (s : Finset ι) (y : M) (m : ι → ℤ) :
    ‖f (y + ∑ μ ∈ s, m μ • h μ) - f y‖ ≤
      (A * (1 + Real.exp (c * ∑ μ ∈ s, |(m μ : ℝ)|))) ^ (1 - α) *
        ((∑ μ ∈ s, |(m μ : ℝ)| * K μ) * Real.exp (c * ∑ μ ∈ s, |(m μ : ℝ)|)) ^ α *
          Real.exp (-ψ y) := by
  set y' := y + ∑ μ ∈ s, m μ • h μ
  set ℓ := ∑ μ ∈ s, |(m μ : ℝ)|
  set L := ∑ μ ∈ s, |(m μ : ℝ)| * K μ
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA y)) (Real.exp_pos _)
  have hK : ∀ μ, 0 ≤ K μ := fun μ ↦
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf μ y)) (Real.exp_pos _)
  have hL : 0 ≤ L := sum_nonneg fun μ _ ↦ mul_nonneg (abs_nonneg _) (hK μ)
  have hψy' : ψ y - c * ℓ ≤ ψ y' := by
    have := norm_add_sum_zsmul_sub_le (f := ψ) (K := fun _ ↦ c)
      (fun μ z ↦ by simpa only [fwdDiff, Real.norm_eq_abs] using hψ μ z) s y m
    rw [Real.norm_eq_abs, ← sum_mul, mul_comm] at this
    linarith [neg_abs_le (ψ y' - ψ y)]
  have hsup : ‖f y' - f y‖ ≤ A * (1 + Real.exp (c * ℓ)) * Real.exp (-ψ y) := by
    have hexp : Real.exp (-ψ y') ≤ Real.exp (c * ℓ) * Real.exp (-ψ y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc ‖f y' - f y‖ ≤ ‖f y'‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ A * (Real.exp (c * ℓ) * Real.exp (-ψ y)) + A * Real.exp (-ψ y) :=
          add_le_add ((hA y').trans (mul_le_mul_of_nonneg_left hexp hA0)) (hA y)
      _ = A * (1 + Real.exp (c * ℓ)) * Real.exp (-ψ y) := by ring
  have hdiff := norm_add_sum_zsmul_sub_le_mul_exp hc hf hψ s y m
  have hmin := min_le_rpow_mul_rpow (by positivity : 0 ≤ A * (1 + Real.exp (c * ℓ)))
    (by positivity : 0 ≤ L * Real.exp (c * ℓ)) hα0 hα1
  calc ‖f y' - f y‖ ≤ min (A * (1 + Real.exp (c * ℓ))) (L * Real.exp (c * ℓ)) *
        Real.exp (-ψ y) := by
        rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le]
        exact le_min hsup hdiff
    _ ≤ _ := mul_le_mul_of_nonneg_right hmin (Real.exp_pos _).le

/-! ### The lattice `ℤ^ι` -/

section Lattice

variable [Fintype ι] [DecidableEq ι] {f : (ι → ℤ) → E}

/-- On `ℤ^ι` every site is reached from `x` by the unit steps: `x + ∑ μ, (y - x) μ • e_μ = y`. -/
theorem add_sum_zsmul_single_sub (x y : ι → ℤ) :
    x + ∑ μ, (y - x) μ • (Pi.single μ 1 : ι → ℤ) = y := by
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single, add_sub_cancel]

/-- **Bounded unit differences give a Lipschitz map** on `ℤ^ι` with the sup metric: if
`‖Δ_[e_μ] f‖ ≤ K` for every `μ`, then `f` is `#ι K`-Lipschitz. -/
theorem lipschitzWith_of_nnnorm_fwdDiff_le {K : ℝ≥0}
    (hK : ∀ μ x, ‖Δ_[(Pi.single μ 1 : ι → ℤ)] f x‖₊ ≤ K) :
    LipschitzWith (Fintype.card ι * K) f := by
  refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
  have h := norm_add_sum_zsmul_sub_le (f := f) (K := fun _ ↦ (K : ℝ))
    (fun μ z ↦ by exact_mod_cast hK μ z) univ x (y - x)
  rw [add_sum_zsmul_single_sub] at h
  rw [dist_eq_norm, dist_eq_norm]
  refine h.trans ?_
  push_cast
  rw [← sum_mul]
  have hs : ∑ μ, |((y - x) μ : ℝ)| ≤ Fintype.card ι * ‖y - x‖ := calc
    ∑ μ, |((y - x) μ : ℝ)| ≤ ∑ _μ : ι, ‖y - x‖ := sum_le_sum fun μ _ ↦ by
        have := norm_le_pi_norm (y - x) μ
        rwa [Int.norm_eq_abs] at this
    _ = Fintype.card ι * ‖y - x‖ := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc (∑ μ, |((y - x) μ : ℝ)|) * K ≤ (Fintype.card ι * ‖y - x‖) * K :=
        mul_le_mul_of_nonneg_right hs K.2
    _ = _ := by ring

/-- **Discrete Hölder bound on `ℤ^ι`**: if `‖f‖ ≤ A` and `‖Δ_[e_μ] f‖ ≤ K` for every `μ`, then
for `0 ≤ α ≤ 1` the map `f` is `α`-Hölder for the sup metric with constant
`(#ι K)^α (2A)^(1-α)`. -/
theorem holderWith_of_nnnorm_le_of_nnnorm_fwdDiff_le {A K α : ℝ≥0} (hα : α ≤ 1)
    (hA : ∀ x, ‖f x‖₊ ≤ A) (hK : ∀ μ x, ‖Δ_[(Pi.single μ 1 : ι → ℤ)] f x‖₊ ≤ K) :
    HolderWith ((Fintype.card ι * K) ^ (α : ℝ) * (2 * A) ^ ((1 - α : ℝ≥0) : ℝ)) α f := by
  have h1 : HolderWith (Fintype.card ι * K) 1 f :=
    holderWith_one.2 (lipschitzWith_of_nnnorm_fwdDiff_le hK)
  have h0 : HolderWith (2 * A) 0 f := fun x y ↦ by
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_nndist, ENNReal.coe_le_coe]
    calc nndist (f x) (f y) ≤ ‖f x‖₊ + ‖f y‖₊ := by
          rw [nndist_eq_nnnorm]
          exact nnnorm_sub_le _ _
      _ ≤ A + A := add_le_add (hA x) (hA y)
      _ = 2 * A := (two_mul A).symm
  have h := h1.interpolate h0 (add_tsub_cancel_of_le hα)
  rwa [one_mul, zero_mul, add_zero] at h

/-- **Discrete Hölder bound at spacing `ξ`.** For a field on the lattice `ξ ℤ^ι`, with sup
`‖f‖ ≤ A` and scaled unit derivative `‖ξ⁻¹ • Δ_[e_μ] f‖ ≤ K` for every `μ`, the map `f` is
`α`-Hölder in lattice units with constant `(#ι K)^α (2A)^(1-α) ξ^α`, i.e. with constant
`(#ι K)^α (2A)^(1-α)` in the physical distance `ξ ‖x - y‖_∞`, for `0 ≤ α ≤ 1`. -/
theorem holderWith_of_nnnorm_le_of_nnnorm_smul_fwdDiff_le [NormedSpace ℝ E] {A K α ξ : ℝ≥0}
    (hξ : 0 < ξ) (hα : α ≤ 1) (hA : ∀ x, ‖f x‖₊ ≤ A)
    (hK : ∀ μ x, ‖(ξ⁻¹ : ℝ) • Δ_[(Pi.single μ 1 : ι → ℤ)] f x‖₊ ≤ K) :
    HolderWith ((Fintype.card ι * K) ^ (α : ℝ) * (2 * A) ^ ((1 - α : ℝ≥0) : ℝ) * ξ ^ (α : ℝ)) α
      f := by
  have hK' : ∀ μ x, ‖Δ_[(Pi.single μ 1 : ι → ℤ)] f x‖₊ ≤ ξ * K := fun μ x ↦ by
    have h := hK μ x
    rw [nnnorm_smul, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (by exact_mod_cast hξ))] at h
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    have hξ' : (0 : ℝ) < ξ := by exact_mod_cast hξ
    rwa [inv_mul_le_iff₀ hξ'] at h
  have h := holderWith_of_nnnorm_le_of_nnnorm_fwdDiff_le hα hA hK'
  convert h using 1
  rw [mul_left_comm (Fintype.card ι : ℝ≥0) ξ K, NNReal.mul_rpow (x := ξ)]
  ring

end Lattice

/-! ### The discrete torus -/

/-- **Bounded unit differences on the discrete torus**: if `‖Δ_[e_μ] f‖ ≤ K` for every `μ`, then
`‖f y - f x‖` is at most `K` times the periodic `ℓ¹` distance `∑ μ |(y - x)_μ|`. -/
theorem norm_sub_le_sum_natAbs_valMinAbs_mul [Fintype ι] [DecidableEq ι] {n : ℕ}
    {f : (ι → ZMod n) → E} {K : ℝ}
    (hK : ∀ μ x, ‖Δ_[(Pi.single μ 1 : ι → ZMod n)] f x‖ ≤ K) (x y : ι → ZMod n) :
    ‖f y - f x‖ ≤ (∑ μ, ((y - x) μ).valMinAbs.natAbs : ℕ) * K := by
  have h := norm_add_sum_zsmul_sub_le (f := f) (K := fun _ ↦ K) hK univ x
    (fun μ ↦ ((y - x) μ).valMinAbs)
  have hy : x + ∑ μ, ((y - x) μ).valMinAbs • (Pi.single μ 1 : ι → ZMod n) = y := by
    simp only [← Pi.single_smul, zsmul_eq_mul, mul_one, ZMod.coe_valMinAbs,
      Finset.univ_sum_single, add_sub_cancel]
  rw [hy, ← sum_mul] at h
  refine h.trans_eq ?_
  simp only [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
