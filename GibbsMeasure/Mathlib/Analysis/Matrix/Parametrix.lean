/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic.NoncommRing
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Ring.Finset
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm

/-!
# Parametrices and random-walk expansions of inverses

Let `h i` be cutoffs with `∑ i, h i * h i = 1` (a quadratic partition of unity) and let `G i` be
local inverses of `A`, in the sense `h i * A * G i * h i = h i * h i`. Then the **parametrix**
`G* = ∑ i, h i * G i * h i` inverts `A` up to a defect built from commutators:

`A * G* = 1 - ∑ i, ⁅h i, A⁆ * G i * h i` (`Parametrix.mul_sum_eq_one_sub`),

and symmetrically on the left (`Parametrix.sum_mul_eq_one_sub`). Local inverses of a Dirichlet
restriction `P A P` (`P h = h`, `G = P G`, `(P A P) G = P`) satisfy the local identity
(`Parametrix.mul_mul_mul_eq_mul_of_corner`). In a matrix ring with a weighted norm in which the
defect is small, `A⁻¹ = G* ∑ₙ Tⁿ` (the uniform weighted-kernel inverse,
`Matrix.isUnit_and_weightedRowNorm_ringInverse_le`), and expanding the powers of the sum
`T = ∑ i, T i` gives the **random-walk expansion**

`A⁻¹ = ∑_ω P ω₀ * T ω₁ * ⋯ * T ωₙ`, over all walks `ω = (ω₀, …, ωₙ)` of cubes, `n ≥ 0`,

absolutely convergent, with the walks of length `n` contributing at most `C qⁿ` in the weighted
norm (`Matrix.isUnit_and_hasSum_walkProd_of_weightedRowNorm`,
`Matrix.weightedRowNorm_sum_map_norm_walkProd_le`, and the column forms). The hypotheses bound
the norms of the *majorants* `∑ i, |T i|` (entrywise norms); a finite-overlap count turns
per-cube bounds into these (`Matrix.weightedRowNorm_sum_map_norm_le_of_card_le`): if every row
meets at most `N` of the `T i` and `‖T i‖_w ≤ ε`, the majorant has norm at most `N ε`, uniformly
in the volume.

## Sign convention

Dimock II (118)–(121) writes `A G* = 1 + ∑ K_z G_z h_z` with `K_z = [A, h_z]` and then
`A G* = 1 - ∑ R_z` with `R_z = K_z G_z h_z`; these disagree in sign. Here the defect is
`T i = ⁅h i, A⁆ * G i * h i = -[A, h i] G i h i`, so that `A G* = 1 - ∑ T i`, as in Dimock I
(91)–(92) and the QED3 manuscript (9.36) (`C_□ = -[F, h_□]`). The partition identity and the
corrected Neumann product were checked by Codex 2026-10-20 (`ParametrixSign.lean`, source
coordination).

## Main results

* `Parametrix.mul_sum_eq_one_sub`, `Parametrix.sum_mul_eq_one_sub`: the parametrix identities.
* `Parametrix.mul_mul_mul_eq_mul_of_corner`, `Parametrix.mul_mul_mul_eq_mul_of_corner_left`:
  inverses of restrictions satisfy the local identities.
* `Parametrix.walkProd`, `Parametrix.sum_walkProd`: walk terms and
  `∑_{|ω| = n} P ω₀ T ω₁ ⋯ T ωₙ = (∑ P) (∑ T)ⁿ`.
* `Matrix.sum_norm_walkProd_apply_le`: the walks of length `n` are dominated entrywise by
  `(∑ |P|) (∑ |T|)ⁿ`.
* `Matrix.hasSum_walkProd`: the walk series converges absolutely to `∑ₙ (∑ P) (∑ T)ⁿ` when the
  majorants are summable.
* `Matrix.isUnit_and_hasSum_walkProd_of_weightedRowNorm` (and `Col`): **the random-walk
  expansion** of `A⁻¹`, with `‖A⁻¹‖_w ≤ C / (1 - q)`.

## References

* J. Dimock, *The renormalization group according to Balaban I. Small fields*, arXiv:1108.1335,
  §2.4, (84)–(99); *II. Large fields*, arXiv:1212.5562, §2.5, (113)–(131).
* The QED3 field-strength manuscript, §9.6, (9.33)–(9.41).
-/

@[expose] public section

open scoped NNReal

namespace Parametrix

variable {𝒜 ι : Type*}

section Ring

variable [Ring 𝒜] [Fintype ι] {A : 𝒜} {h G : ι → 𝒜}

/-- **The parametrix identity** (Dimock I (90)–(92), QED3 (9.36)). For a quadratic partition of
unity `∑ i, h i * h i = 1` and local inverses `h i * A * G i * h i = h i * h i`,
`A * ∑ i, h i * G i * h i = 1 - ∑ i, ⁅h i, A⁆ * G i * h i`. -/
theorem mul_sum_eq_one_sub (hpart : ∑ i, h i * h i = 1)
    (hloc : ∀ i, h i * A * G i * h i = h i * h i) :
    A * ∑ i, h i * G i * h i = 1 - ∑ i, ⁅h i, A⁆ * G i * h i := by
  rw [← hpart, eq_sub_iff_add_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hloc i, Ring.lie_def]
  noncomm_ring

/-- **The left parametrix identity** (QED3 (9.37)). For a quadratic partition of unity and left
local inverses `h i * G i * A * h i = h i * h i`,
`(∑ i, h i * G i * h i) * A = 1 - ∑ i, h i * G i * ⁅A, h i⁆`. -/
theorem sum_mul_eq_one_sub (hpart : ∑ i, h i * h i = 1)
    (hloc : ∀ i, h i * G i * A * h i = h i * h i) :
    (∑ i, h i * G i * h i) * A = 1 - ∑ i, h i * G i * ⁅A, h i⁆ := by
  rw [← hpart, eq_sub_iff_add_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hloc i, Ring.lie_def]
  noncomm_ring

end Ring

section Corner

variable [Ring 𝒜] {A h G P : 𝒜}

/-- **An inverse of the restriction is a local inverse.** If `h` is supported in the range of
`P` (`h * P = h`), `G` maps into it (`P * G = G`) and `G` right-inverts the restriction
(`P * A * P * G = P`), then `h * A * G * h = h * h`. For a diagonal projection `P` onto an
enlarged cube, `P A P` is the Dirichlet restriction of `A` to the cube. -/
theorem mul_mul_mul_eq_mul_of_corner (hhP : h * P = h) (hPG : P * G = G)
    (hG : P * A * P * G = P) : h * A * G * h = h * h := by
  have key : h * A * G = h := by
    calc h * A * G = h * P * A * (P * G) := by rw [hhP, hPG]
      _ = h * (P * A * P * G) := by noncomm_ring
      _ = h := by rw [hG, hhP]
  rw [key]

/-- **An inverse of the restriction is a left local inverse**: `P * h = h`, `G * P = G` and
`G * P * A * P = P` give `h * G * A * h = h * h`. -/
theorem mul_mul_mul_eq_mul_of_corner_left (hPh : P * h = h) (hGP : G * P = G)
    (hG : G * P * A * P = P) : h * G * A * h = h * h := by
  have key : G * A * h = h := by
    calc G * A * h = G * P * A * (P * h) := by rw [hPh, hGP]
      _ = G * P * A * P * h := by noncomm_ring
      _ = h := by rw [hG, hPh]
  calc h * G * A * h = h * (G * A * h) := by noncomm_ring
    _ = h * h := by rw [key]

end Corner

section Walk

/-- The term `P ω₀ * T ω₁ * ⋯ * T ωₙ` of a walk `ω = (ω₀, …, ωₙ)` in a parametrix expansion. -/
def walkProd [Monoid 𝒜] (P T : ι → 𝒜) {n : ℕ} (ω : Fin (n + 1) → ι) : 𝒜 :=
  P (ω 0) * (List.ofFn fun k : Fin n ↦ T (ω k.succ)).prod

@[simp]
theorem walkProd_zero [Monoid 𝒜] (P T : ι → 𝒜) (ω : Fin 1 → ι) : walkProd P T ω = P (ω 0) := by
  simp [walkProd]

theorem walkProd_cons [Monoid 𝒜] (P T : ι → 𝒜) {n : ℕ} (i : ι) (ω : Fin (n + 1) → ι) :
    walkProd P T (Fin.cons i ω : Fin (n + 2) → ι) = P i * walkProd T T ω := by
  simp [walkProd, List.ofFn_succ]

/-- **The walks of length `n` sum to the `n`-th term of the Neumann series**:
`∑_{|ω| = n} P ω₀ T ω₁ ⋯ T ωₙ = (∑ P) (∑ T)ⁿ`. -/
theorem sum_walkProd [Semiring 𝒜] [Fintype ι] (P T : ι → 𝒜) (n : ℕ) :
    ∑ ω : Fin (n + 1) → ι, walkProd P T ω = (∑ i, P i) * (∑ i, T i) ^ n := by
  rw [Fintype.sum_pow_eq_sum_prod_ofFn, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ ι) _ _ fun x ↦ by
    simp [walkProd, Fin.consEquiv]).symm

end Walk

end Parametrix

namespace Matrix

open Parametrix

variable {ι l m n X R : Type*}

/-- **Entrywise majorant of a product**: `‖(M * N) i k‖ ≤ (|M| * |N|) i k`, where
`|M| = M.map ‖·‖`. -/
theorem norm_mul_apply_le_mul_map_norm [Fintype m] [NonUnitalSeminormedRing R]
    (M : Matrix l m R) (N : Matrix m n R) (i : l) (k : n) :
    ‖(M * N) i k‖ ≤ (M.map (‖·‖) * N.map (‖·‖)) i k := by
  rw [mul_apply, mul_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)

theorem nnnorm_sum_map_norm_apply [Fintype ι] [SeminormedAddCommGroup R] (M : ι → Matrix m n R)
    (i : m) (j : n) : ‖(∑ k, (M k).map (‖·‖)) i j‖₊ = ∑ k, ‖M k i j‖₊ := by
  ext
  simp only [sum_apply, map_apply, coe_nnnorm, NNReal.coe_sum]
  exact Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)

section UnitCube

variable [DecidableEq n] [Fintype n]

/-- The majorant of the diagonal parametrix of unit cubes:
`∑ x, |single x x (d x)| = |diagonal d|`. -/
theorem sum_map_norm_single_eq [SeminormedAddCommGroup R] (d : n → R) :
    ∑ x, (single x x (d x)).map (‖·‖) = (diagonal d).map (‖·‖) := by
  ext i j
  rw [sum_apply, Finset.sum_eq_single i (fun x _ hx ↦ by simp [single, hx]) (by simp)]
  by_cases h : i = j <;> simp [single, diagonal, h]

/-- The majorant of the unit-cube defects: `∑ y, |M * single y y (d y)| = |M * diagonal d|`. -/
theorem sum_map_norm_mul_single_eq [NonUnitalSeminormedRing R] (M : Matrix l n R) (d : n → R) :
    ∑ y, (M * single y y (d y)).map (‖·‖) = (M * diagonal d).map (‖·‖) := by
  ext i j
  rw [sum_apply, Finset.sum_eq_single j
    (fun y _ hy ↦ by simp [mul_single_apply_of_ne (hbj := Ne.symm hy)]) (by simp)]
  simp [mul_diagonal]

end UnitCube

section Majorant

variable [Fintype ι] [Fintype m] [Fintype n] [SeminormedAddCommGroup R] {w : m → n → ℝ≥0}

theorem weightedRowNorm_sum_le_sum_map_norm (M : ι → Matrix m n R) :
    weightedRowNorm w (∑ k, M k) ≤ weightedRowNorm w (∑ k, (M k).map (‖·‖)) :=
  weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun i j ↦ by
    rw [nnnorm_sum_map_norm_apply, sum_apply]
    exact nnnorm_sum_le _ _

theorem weightedColNorm_sum_le_sum_map_norm (M : ι → Matrix m n R) :
    weightedColNorm w (∑ k, M k) ≤ weightedColNorm w (∑ k, (M k).map (‖·‖)) :=
  weightedColNorm_mono (fun _ _ ↦ le_rfl) fun i j ↦ by
    rw [nnnorm_sum_map_norm_apply, sum_apply]
    exact nnnorm_sum_le _ _

/-- **Finite overlap turns per-cube bounds into a majorant bound.** If the matrices meeting row
`i` lie in a set of at most `N` indices and each has weighted row norm at most `ε`, the majorant
`∑ k, |M k|` has weighted row norm at most `N ε`. Nothing depends on the number of rows or of
matrices. -/
theorem weightedRowNorm_sum_map_norm_le_of_card_le {M : ι → Matrix m n R} {N : ℕ} {ε : ℝ≥0}
    (hcard : ∀ i, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ j, M k i j = 0)
    (hε : ∀ k, weightedRowNorm w (M k) ≤ ε) :
    weightedRowNorm w (∑ k, (M k).map (‖·‖)) ≤ N * ε := by
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  obtain ⟨s, hs, hzero⟩ := hcard i
  simp_rw [nnnorm_sum_map_norm_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦
    Finset.sum_eq_zero fun j _ ↦ by simp [hzero k hk j]]
  calc ∑ k ∈ s, ∑ j, w i j * ‖M k i j‖₊ ≤ ∑ k ∈ s, ε :=
        Finset.sum_le_sum fun k _ ↦ (sum_le_weightedRowNorm i).trans (hε k)
    _ ≤ N * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hs) _

/-- **Finite overlap turns per-cube bounds into a majorant bound**, column form. -/
theorem weightedColNorm_sum_map_norm_le_of_card_le {M : ι → Matrix m n R} {N : ℕ} {ε : ℝ≥0}
    (hcard : ∀ j, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ i, M k i j = 0)
    (hε : ∀ k, weightedColNorm w (M k) ≤ ε) :
    weightedColNorm w (∑ k, (M k).map (‖·‖)) ≤ N * ε := by
  refine weightedColNorm_le_iff.2 fun j ↦ ?_
  obtain ⟨s, hs, hzero⟩ := hcard j
  simp_rw [nnnorm_sum_map_norm_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hzero k hk i]]
  calc ∑ k ∈ s, ∑ i, w i j * ‖M k i j‖₊ ≤ ∑ k ∈ s, ε :=
        Finset.sum_le_sum fun k _ ↦ (sum_le_weightedColNorm j).trans (hε k)
    _ ≤ N * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hs) _

end Majorant

section Walk

variable [Fintype ι] [Fintype X] [DecidableEq X] [NormedRing R]

/-- **The walks of length `n` are dominated entrywise** by `(∑ |P|) (∑ |T|)ⁿ`. -/
theorem sum_norm_walkProd_apply_le (P T : ι → Matrix X X R) (n : ℕ) (x y : X) :
    ∑ ω : Fin (n + 1) → ι, ‖walkProd P T ω x y‖ ≤
      ((∑ i, (P i).map (‖·‖)) * (∑ i, (T i).map (‖·‖)) ^ n) x y := by
  induction n generalizing P x with
  | zero =>
    refine le_of_eq ?_
    rw [pow_zero, mul_one, sum_apply]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun ω ↦ by simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ ↦ ι)
      (fun p ↦ ‖walkProd P T (Fin.cons p.1 p.2 : Fin (n + 2) → ι) x y‖) _ fun _ ↦ rfl,
      Fintype.sum_prod_type]
    simp_rw [walkProd_cons]
    calc ∑ i, ∑ ω : Fin (n + 1) → ι, ‖(P i * walkProd T T ω) x y‖
        ≤ ∑ i, ∑ ω : Fin (n + 1) → ι, ∑ z, ‖P i x z‖ * ‖walkProd T T ω z y‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun ω _ ↦
            norm_mul_apply_le_mul_map_norm _ _ _ _
      _ = ∑ i, ∑ z, ‖P i x z‖ * ∑ ω : Fin (n + 1) → ι, ‖walkProd T T ω z y‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i, ∑ z, ‖P i x z‖ * ((∑ i, (T i).map (‖·‖)) * (∑ i, (T i).map (‖·‖)) ^ n) z y :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (ih T z) (norm_nonneg _)
      _ = ((∑ i, (P i).map (‖·‖)) * (∑ i, (T i).map (‖·‖)) ^ (n + 1)) x y := by
          rw [pow_succ', mul_apply, Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [sum_apply]
          exact (Finset.sum_mul _ _ _).symm

/-- **The walk series converges absolutely**: if the entries of the majorants
`(∑ |P|) (∑ |T|)ⁿ` are summable in `n`, then the walk terms are summable over all walks of all
lengths, with sum `∑ₙ (∑ P) (∑ T)ⁿ`. -/
theorem hasSum_walkProd [CompleteSpace R] (P T : ι → Matrix X X R)
    (hmaj : ∀ x y, Summable fun n ↦ ((∑ i, (P i).map (‖·‖)) * (∑ i, (T i).map (‖·‖)) ^ n) x y) :
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦ walkProd P T ω.2)
      (∑' n, (∑ i, P i) * (∑ i, T i) ^ n) := by
  have habs : ∀ x y, Summable fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦ ‖walkProd P T ω.2 x y‖ :=
    fun x y ↦ (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun _ ↦ Summable.of_finite, Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [tsum_fintype]; exact sum_norm_walkProd_apply_le P T n x y) (hmaj x y)⟩
  have hs : Summable fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦ walkProd P T ω.2 :=
    Pi.summable.2 fun x ↦ Pi.summable.2 fun y ↦ (habs x y).of_norm
  have : RegularSpace (Matrix X X R) := inferInstanceAs (RegularSpace (X → X → R))
  have hg := hs.hasSum.sigma fun n ↦ hasSum_fintype fun ω : Fin (n + 1) → ι ↦ walkProd P T ω
  simp_rw [sum_walkProd] at hg
  rw [hg.tsum_eq]
  exact hs.hasSum

variable {w : X → X → ℝ≥0}

/-- **The walks of length `n` contribute at most `C qⁿ`** in a weighted row norm:
`‖∑_{|ω| = n} |P ω₀ T ω₁ ⋯ T ωₙ|‖_w ≤ ‖∑ |P|‖_w ‖∑ |T|‖_wⁿ`. -/
theorem weightedRowNorm_sum_map_norm_walkProd_le (hw : ∀ x y z, w x z ≤ w x y * w y z)
    (P T : ι → Matrix X X R) (n : ℕ) :
    weightedRowNorm w (∑ ω : Fin (n + 1) → ι, (walkProd P T ω).map (‖·‖)) ≤
      weightedRowNorm w (∑ i, (P i).map (‖·‖)) * weightedRowNorm w (∑ i, (T i).map (‖·‖)) ^ n :=
  (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun x y ↦ by
    rw [nnnorm_sum_map_norm_apply, ← NNReal.coe_le_coe, NNReal.coe_sum]
    exact (sum_norm_walkProd_apply_le P T n x y).trans (Real.le_norm_self _)).trans
    (weightedRowNorm_mul_pow_le hw _ _ n)

/-- **The walks of length `n` contribute at most `C qⁿ`** in a weighted column norm. -/
theorem weightedColNorm_sum_map_norm_walkProd_le (hw : ∀ x y z, w x z ≤ w x y * w y z)
    (P T : ι → Matrix X X R) (n : ℕ) :
    weightedColNorm w (∑ ω : Fin (n + 1) → ι, (walkProd P T ω).map (‖·‖)) ≤
      weightedColNorm w (∑ i, (P i).map (‖·‖)) * weightedColNorm w (∑ i, (T i).map (‖·‖)) ^ n :=
  (weightedColNorm_mono (fun _ _ ↦ le_rfl) fun x y ↦ by
    rw [nnnorm_sum_map_norm_apply, ← NNReal.coe_le_coe, NNReal.coe_sum]
    exact (sum_norm_walkProd_apply_le P T n x y).trans (Real.le_norm_self _)).trans
    (weightedColNorm_mul_pow_le hw _ _ n)

variable [CompleteSpace R] [IsStablyFiniteRing R] {A : Matrix X X R} {P T : ι → Matrix X X R}
  {C q : ℝ≥0}

/-- **The random-walk expansion of an inverse**, row form (Dimock I Lemma 6, II Theorem 2.2,
QED3 (9.38)–(9.41)). If `A * ∑ P = 1 - ∑ T` and, for a positive submultiplicative weight, the
majorants satisfy `‖∑ |P|‖_w ≤ C` and `‖∑ |T|‖_w ≤ q < 1`, then `A` is a unit,
`A⁻¹ = ∑_ω P ω₀ T ω₁ ⋯ T ωₙ` over all walks, absolutely convergent, and `‖A⁻¹‖_w ≤ C / (1 - q)`;
the walks of length `n` contribute at most `C qⁿ` (`weightedRowNorm_sum_map_norm_walkProd_le`). -/
theorem isUnit_and_hasSum_walkProd_of_weightedRowNorm (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (hAS : A * ∑ i, P i = 1 - ∑ i, T i)
    (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) :
    IsUnit A ∧ HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦ walkProd P T ω.2) (Ring.inverse A) ∧
      weightedRowNorm w (Ring.inverse A) ≤ C / (1 - q) := by
  obtain ⟨hA, hinv, hbd⟩ := isUnit_and_weightedRowNorm_ringInverse_le hw0 hw hAS
    ((weightedRowNorm_sum_le_sum_map_norm P).trans hP)
    ((weightedRowNorm_sum_le_sum_map_norm T).trans hT) hq
  refine ⟨hA, ?_, hbd⟩
  have hsum := summable_pow_of_weightedRowNorm_lt_one hw0 hw
    (((weightedRowNorm_sum_le_sum_map_norm T).trans hT).trans_lt hq)
  rw [hinv, ← hsum.tsum_mul_left]
  refine hasSum_walkProd P T fun x y ↦ Summable.of_nnnorm_bounded
    (g := fun k ↦ C * q ^ k * (w x y)⁻¹)
    (((NNReal.summable_geometric hq).mul_left C).mul_right _) fun k ↦ ?_
  rw [← div_eq_mul_inv]
  refine (nnnorm_le_weightedRowNorm_div x y (hw0 x y)).trans (div_le_div_of_nonneg_right ?_ zero_le)
  exact (weightedRowNorm_mul_pow_le hw _ _ k).trans (mul_le_mul' hP (pow_le_pow_left₀ zero_le hT k))

/-- **The random-walk expansion of an inverse**, column form. -/
theorem isUnit_and_hasSum_walkProd_of_weightedColNorm (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (hAS : A * ∑ i, P i = 1 - ∑ i, T i)
    (hP : weightedColNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedColNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) :
    IsUnit A ∧ HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦ walkProd P T ω.2) (Ring.inverse A) ∧
      weightedColNorm w (Ring.inverse A) ≤ C / (1 - q) := by
  obtain ⟨hA, hinv, hbd⟩ := isUnit_and_weightedColNorm_ringInverse_le hw0 hw hAS
    ((weightedColNorm_sum_le_sum_map_norm P).trans hP)
    ((weightedColNorm_sum_le_sum_map_norm T).trans hT) hq
  refine ⟨hA, ?_, hbd⟩
  have hsum := summable_pow_of_weightedColNorm_lt_one hw0 hw
    (((weightedColNorm_sum_le_sum_map_norm T).trans hT).trans_lt hq)
  rw [hinv, ← hsum.tsum_mul_left]
  refine hasSum_walkProd P T fun x y ↦ Summable.of_nnnorm_bounded
    (g := fun k ↦ C * q ^ k * (w x y)⁻¹)
    (((NNReal.summable_geometric hq).mul_left C).mul_right _) fun k ↦ ?_
  rw [← div_eq_mul_inv]
  refine (nnnorm_le_weightedColNorm_div x y (hw0 x y)).trans (div_le_div_of_nonneg_right ?_ zero_le)
  exact (weightedColNorm_mul_pow_le hw _ _ k).trans (mul_le_mul' hP (pow_le_pow_left₀ zero_le hT k))

/-- **The random-walk expansion of a partition-of-unity parametrix** (Dimock I Lemma 6, Dimock II
Theorem 2.2, QED3 Proposition 9.7). Let `∑ i, h i * h i = 1` and let `G i` be local inverses,
`h i * A * G i * h i = h i * h i`. Suppose each row meets at most `Nₚ` of the first factors
`h i * G i * h i` and at most `Nₜ` of the defects `⁅h i, A⁆ * G i * h i`, and that, in the
weighted row norm of a positive submultiplicative weight, `‖h i * G i * h i‖_w ≤ c` and
`‖⁅h i, A⁆ * G i * h i‖_w ≤ ε` with `Nₜ ε < 1`. Then `A` is a unit, `A⁻¹` is the absolutely
convergent sum over all walks of cubes of `(h G h)_{ω₀} T_{ω₁} ⋯ T_{ωₙ}`, and
`‖A⁻¹‖_w ≤ Nₚ c / (1 - Nₜ ε)`. -/
theorem isUnit_and_hasSum_walkProd_of_parametrix (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) {h G : ι → Matrix X X R}
    (hpart : ∑ i, h i * h i = 1) (hloc : ∀ i, h i * A * G i * h i = h i * h i) {Nₚ Nₜ : ℕ}
    {c ε : ℝ≥0}
    (hNₚ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₚ ∧ ∀ i ∉ s, ∀ y, (h i * G i * h i) x y = 0)
    (hNₜ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₜ ∧ ∀ i ∉ s, ∀ y, (⁅h i, A⁆ * G i * h i) x y = 0)
    (hc : ∀ i, weightedRowNorm w (h i * G i * h i) ≤ c)
    (hε : ∀ i, weightedRowNorm w (⁅h i, A⁆ * G i * h i) ≤ ε) (hq : Nₜ * ε < 1) :
    IsUnit A ∧
      HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦
        walkProd (fun i ↦ h i * G i * h i) (fun i ↦ ⁅h i, A⁆ * G i * h i) ω.2) (Ring.inverse A) ∧
      weightedRowNorm w (Ring.inverse A) ≤ Nₚ * c / (1 - Nₜ * ε) :=
  isUnit_and_hasSum_walkProd_of_weightedRowNorm hw0 hw (mul_sum_eq_one_sub hpart hloc)
    (weightedRowNorm_sum_map_norm_le_of_card_le hNₚ hc)
    (weightedRowNorm_sum_map_norm_le_of_card_le hNₜ hε) hq

end Walk

end Matrix
