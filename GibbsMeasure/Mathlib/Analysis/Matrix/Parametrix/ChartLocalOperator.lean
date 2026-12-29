/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Dirichlet
public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Parametrices from the inverses of local operators on partial charts

Let `K` be an operator on `m` and, for each `i`, `K'ᵢ` an invertible operator on an auxiliary
index set `m'ᵢ` with a partial chart `πᵢ : m'ᵢ ≃. m`, and `Kᵍᵢ` an operator on `m` that agrees
with `K'ᵢ` along `πᵢ` on the rows of the support of `eᵢ` and the columns of the support of `fᵢ`.
Let `∑ᵢ fᵢ² = 1`, `eᵢ = 1` on the support of `fᵢ`, the support of `eᵢ` in the range of `πᵢ`, and
`f'ᵢ`, `e'ᵢ` the functions read along the chart (`f'ᵢ = 0` off its domain). With the local
inverses `Cᵢ = res K'ᵢ⁻¹ ext` (`chartInverse`), `hᵢ = diag fᵢ`, `Eᵢ = diag eᵢ` and
`C₀ = ∑ᵢ hᵢ Cᵢ hᵢ`:

`K C₀ = 1 + ∑ᵢ (1 - Eᵢ) K hᵢ Cᵢ hᵢ + ∑ᵢ Eᵢ (K - Kᵍᵢ) hᵢ Cᵢ hᵢ`
`  + ∑ᵢ res (⁅E'ᵢ K'ᵢ, h'ᵢ⁆ K'ᵢ⁻¹ h'ᵢ) ext`

(`Matrix.mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq`). This is the identity
(3.95) of Bałaban (Comm. Math. Phys. 99 (1985), 389), for `K = Q'G'²Q'*`, `K'ᵢ` the coarse
operator `Q'G'²_□Q'*` of the localized sequence of a cube on its own coarse lattice
(`C_□ = K'ᵢ⁻¹`),
`Kᵍᵢ` the same operator with `G'_□` extended by zero and the global averaging, and `eᵢ` the
characteristic function of `□̃`: the three sums are the separation term, the change of domain and
the commutator. The commutator is taken on the local lattice, where `C_□` inverts `Q'G'²_□Q'*`,
and transported: the chart is partial (a local block point need not be a global one), so it is
not a product of operators on `m`.

* `Matrix.toMatrix_symm_mul_toMatrix_mul_cutoffDiagonal`: the range projection `res ext` fixes a
  cutoff supported in the range of the chart;
* `Matrix.cutoffDiagonal_mul_mul_toMatrix_symm_mul_cutoffDiagonal_eq`: `E Kᵍ res h' = res E' K' h'`
  under the agreement;
* `Matrix.cutoffDiagonal_mul_mul_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal`: the local
  identity `E Kᵍ h C h = h² + res (⁅E' K', h'⁆ K'⁻¹ h') ext`;
* `Matrix.mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq`: (3.95);
* `Matrix.mul_chartInverse_mul_chartInverse_mul_conjTranspose_apply`: the entries of `A G² Aᴴ`,
  `G` a local inverse extended by zero along a total chart, are those of the local `A' M⁻² A'ᴴ`
  on rows that agree along the chart; `PEquiv.ofInjOn_val_trans_symm_eq_some_iff`: the chart
  between two subtypes of one type;
* `Matrix.isUnit_and_hasSum_sum_cutoffDiagonal_mul_chartInverse_mul_pow`: (3.96) corrected, the
  series `(Q'G'²Q'*)⁻¹ = ∑ₙ C₀ Rⁿ` when the powers of `R` are summable
  (`Summable.hasSum_mul_pow_ringInverse`), with the square of `G'` on the left side.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.87), (3.95)–(3.96).
-/

@[expose] public section

noncomputable section

open Finset Parametrix PEquiv

namespace Matrix

variable {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']

section Chart

/-- **The range projection of a chart fixes a cutoff supported in its range**: if `f` vanishes off
the range of `π`, then `res ext h = h` for `h = diag f`. -/
theorem toMatrix_symm_mul_toMatrix_mul_cutoffDiagonal (π : m' ≃. m) {f : m → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∃ y, π y = some x) :
    (π.symm.toMatrix * π.toMatrix : Matrix m m ℂ) * cutoffDiagonal f = cutoffDiagonal f := by
  ext a b
  simp only [cutoffDiagonal]
  rw [mul_diagonal, PEquiv.mul_toMatrix_apply, diagonal_apply]
  by_cases hb : f b = 0
  · by_cases hab : a = b
    · subst hab
      simp [hb]
    · simp [hb, hab]
  obtain ⟨y, hy⟩ := hf b hb
  rw [(PEquiv.eq_some_iff π).2 hy]
  dsimp only
  rw [PEquiv.toMatrix_apply]
  by_cases hab : a = b
  · subst hab
    simp [Option.mem_def, (PEquiv.eq_some_iff π).2 hy]
  · have hne : π.symm a ≠ some y := fun h ↦
      hab (Option.some_inj.1 (((PEquiv.eq_some_iff π).1 h).symm.trans hy))
    simp [Option.mem_def, hne, hab]

/-- **A local operator transported along a partial chart**: if `Kᵍ x z = K' y w` whenever
`π y = x`, `π w = z`, `e x ≠ 0` and `f z ≠ 0`, the support of `e` lies in the range of `π`, and
`e'`, `f'` are `e`, `f` read along `π` with `f' = 0` off its domain, then
`E Kᵍ res h' = res E' K' h'`. -/
theorem cutoffDiagonal_mul_mul_toMatrix_symm_mul_cutoffDiagonal_eq (π : m' ≃. m)
    {Kg : Matrix m m ℂ} {K' : Matrix m' m' ℂ} {f e : m → ℝ} {f' e' : m' → ℝ}
    (hf' : ∀ y x, π y = some x → f' y = f x) (hf'0 : ∀ y, π y = none → f' y = 0)
    (he' : ∀ y x, π y = some x → e' y = e x) (heπ : ∀ x, e x ≠ 0 → ∃ y, π y = some x)
    (hK : ∀ y w x z, π y = some x → π w = some z → e x ≠ 0 → f z ≠ 0 → Kg x z = K' y w) :
    cutoffDiagonal e * Kg * (π.symm.toMatrix : Matrix m m' ℂ) * cutoffDiagonal f' =
      π.symm.toMatrix * (cutoffDiagonal e' * K' * cutoffDiagonal f') := by
  ext x w
  simp only [cutoffDiagonal]
  rw [mul_diagonal, PEquiv.mul_toMatrix_apply, PEquiv.toMatrix_mul_apply, PEquiv.symm_symm]
  rcases hw : π w with - | z <;> rcases hx : π.symm x with - | y
  · simp [hf'0 w hw]
  · simp [hf'0 w hw]
  · have hex : e x = 0 := by
      by_contra h
      obtain ⟨y, hy⟩ := heπ x h
      rw [(PEquiv.eq_some_iff π).2 hy] at hx
      exact Option.some_ne_none _ hx
    simp [hex]
  · have hy : π y = some x := (PEquiv.eq_some_iff π).1 hx
    dsimp only
    simp only [diagonal_mul, mul_diagonal, he' y x hy, hf' w z hw]
    by_cases hex : e x = 0
    · simp [hex]
    by_cases hfz : f z = 0
    · simp [hfz]
    rw [hK y w x z hy hw hex hfz]

/-- **The local identity of an inverse on a partial chart** (the step of Bałaban, Comm. Math.
Phys. 99 (1985), 389, from `Q'G'²_□Q'* C_□ = 1` to (3.95)): under the hypotheses of
`cutoffDiagonal_mul_mul_toMatrix_symm_mul_cutoffDiagonal_eq`, with `K'` invertible and `e = 1` on
the support of `f`, `E Kᵍ h C h = h² + res (⁅E' K', h'⁆ K'⁻¹ h') ext` for
`C = chartInverse π K'`. -/
theorem cutoffDiagonal_mul_mul_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal (π : m' ≃. m)
    {Kg : Matrix m m ℂ} {K' : Matrix m' m' ℂ} (hK' : IsUnit K') {f e : m → ℝ} {f' e' : m' → ℝ}
    (hf' : ∀ y x, π y = some x → f' y = f x) (hf'0 : ∀ y, π y = none → f' y = 0)
    (he' : ∀ y x, π y = some x → e' y = e x) (he : ∀ x, f x ≠ 0 → e x = 1)
    (heπ : ∀ x, e x ≠ 0 → ∃ y, π y = some x)
    (hK : ∀ y w x z, π y = some x → π w = some z → e x ≠ 0 → f z ≠ 0 → Kg x z = K' y w) :
    cutoffDiagonal e * Kg * cutoffDiagonal f * chartInverse π K' * cutoffDiagonal f =
      cutoffDiagonal f * cutoffDiagonal f +
        (π.symm.toMatrix : Matrix m m' ℂ) * (⁅cutoffDiagonal e' * K', cutoffDiagonal f'⁆ *
          Ring.inverse K' * cutoffDiagonal f') * (π.toMatrix : Matrix m' m ℂ) := by
  have h1 : cutoffDiagonal f * (π.symm.toMatrix : Matrix m m' ℂ) =
      (π.symm.toMatrix : Matrix m m' ℂ) * cutoffDiagonal f' :=
    diagonal_mul_toMatrix_symm_eq π fun y x hy ↦ congrArg (fun r : ℝ ↦ (r : ℂ)) (hf' y x hy)
  have h2 : (π.toMatrix : Matrix m' m ℂ) * cutoffDiagonal f =
      cutoffDiagonal f' * (π.toMatrix : Matrix m' m ℂ) :=
    toMatrix_mul_diagonal_eq π fun y x hy ↦ congrArg (fun r : ℝ ↦ (r : ℂ)) (hf' y x hy)
  have h3 := cutoffDiagonal_mul_mul_toMatrix_symm_mul_cutoffDiagonal_eq π hf' hf'0 he' heπ hK
  have h3' : ∀ Y : Matrix m' m ℂ, cutoffDiagonal e * (Kg * ((π.symm.toMatrix : Matrix m m' ℂ) *
      (cutoffDiagonal f' * Y))) =
      (π.symm.toMatrix : Matrix m m' ℂ) * (cutoffDiagonal e' * (K' * (cutoffDiagonal f' * Y))) :=
    fun Y ↦ by simpa only [Matrix.mul_assoc] using congrArg (· * Y) h3
  have hP := toMatrix_symm_mul_toMatrix_mul_cutoffDiagonal π (f := f) fun x hx ↦
    heπ x (by rw [he x hx]; exact one_ne_zero)
  have hP' : ∀ Y : Matrix m m ℂ, (π.symm.toMatrix : Matrix m m' ℂ) *
      ((π.toMatrix : Matrix m' m ℂ) * (cutoffDiagonal f * Y)) = cutoffDiagonal f * Y :=
    fun Y ↦ by simpa only [Matrix.mul_assoc] using congrArg (· * Y) hP
  have h4 : cutoffDiagonal f' * cutoffDiagonal e' * cutoffDiagonal f' =
      cutoffDiagonal f' * cutoffDiagonal f' := by
    simp only [cutoffDiagonal, diagonal_mul_diagonal]
    congr 1
    funext y
    by_cases hy : f' y = 0
    · simp [hy]
    · rcases hπ : π y with - | x
      · exact absurd (hf'0 y hπ) hy
      · have hfx : f x ≠ 0 := by rwa [← hf' y x hπ]
        simp [he' y x hπ, he x hfx]
  have hKK : K' * Ring.inverse K' = 1 := Ring.mul_inverse_cancel K' hK'
  have h5 : cutoffDiagonal f' * (cutoffDiagonal e' * K') * Ring.inverse K' * cutoffDiagonal f' =
      cutoffDiagonal f' * cutoffDiagonal f' := by
    rw [← h4]
    calc cutoffDiagonal f' * (cutoffDiagonal e' * K') * Ring.inverse K' * cutoffDiagonal f'
        = cutoffDiagonal f' * cutoffDiagonal e' * (K' * Ring.inverse K') * cutoffDiagonal f' := by
          simp only [Matrix.mul_assoc]
      _ = cutoffDiagonal f' * cutoffDiagonal e' * cutoffDiagonal f' := by
          rw [hKK, Matrix.mul_one]
  have h6 : cutoffDiagonal e' * K' * cutoffDiagonal f' * Ring.inverse K' * cutoffDiagonal f' =
      ⁅cutoffDiagonal e' * K', cutoffDiagonal f'⁆ * Ring.inverse K' * cutoffDiagonal f' +
        cutoffDiagonal f' * cutoffDiagonal f' := by
    rw [Ring.lie_def, ← h5]
    noncomm_ring
  have hL : cutoffDiagonal e * Kg * cutoffDiagonal f * chartInverse π K' * cutoffDiagonal f =
      (π.symm.toMatrix : Matrix m m' ℂ) * ((cutoffDiagonal e' * K' * cutoffDiagonal f' *
        Ring.inverse K' * cutoffDiagonal f') * (π.toMatrix : Matrix m' m ℂ)) := by
    simp only [chartInverse, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cutoffDiagonal f) (π.symm.toMatrix : Matrix m m' ℂ), h1, h2]
    simp only [Matrix.mul_assoc]
    rw [h3']
  have hR : (π.symm.toMatrix : Matrix m m' ℂ) * (cutoffDiagonal f' * cutoffDiagonal f' *
      (π.toMatrix : Matrix m' m ℂ)) = cutoffDiagonal f * cutoffDiagonal f := by
    rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc (cutoffDiagonal f'), ← h2,
      Matrix.mul_assoc, hP' (cutoffDiagonal f)]
  rw [hL, h6, Matrix.add_mul, Matrix.mul_add, hR]
  simp only [Matrix.mul_assoc]
  exact add_comm _ _

end Chart

section Family

/-- **The identity (3.95) of Bałaban, Comm. Math. Phys. 99 (1985), 389**, for local operators
on partial charts: for a quadratic partition of unity `∑ᵢ fᵢ² = 1`, local inverses
`Cᵢ = chartInverse πᵢ K'ᵢ` and the hypotheses of
`cutoffDiagonal_mul_mul_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal` for each `i`,
`K C₀ = 1 + ∑ᵢ (1 - Eᵢ) K hᵢ Cᵢ hᵢ + ∑ᵢ Eᵢ (K - Kᵍᵢ) hᵢ Cᵢ hᵢ +
∑ᵢ res (⁅E'ᵢ K'ᵢ, h'ᵢ⁆ K'ᵢ⁻¹ h'ᵢ) ext`,
`C₀ = ∑ᵢ hᵢ Cᵢ hᵢ` ((3.87)); the right side is `1 - R`. -/
theorem mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (π : ∀ i, X i ≃. m)
    (K : Matrix m m ℂ) {Kg : ι → Matrix m m ℂ} {K' : ∀ i, Matrix (X i) (X i) ℂ}
    (hK' : ∀ i, IsUnit (K' i)) {f e : ι → m → ℝ} {f' e' : ∀ i, X i → ℝ}
    (hpart : ∀ x, ∑ i, f i x ^ 2 = 1)
    (hf' : ∀ i y x, π i y = some x → f' i y = f i x) (hf'0 : ∀ i y, π i y = none → f' i y = 0)
    (he' : ∀ i y x, π i y = some x → e' i y = e i x) (he : ∀ i x, f i x ≠ 0 → e i x = 1)
    (heπ : ∀ i x, e i x ≠ 0 → ∃ y, π i y = some x)
    (hK : ∀ i y w x z, π i y = some x → π i w = some z → e i x ≠ 0 → f i z ≠ 0 →
      Kg i x z = K' i y w) :
    K * ∑ i, cutoffDiagonal (f i) * chartInverse (π i) (K' i) * cutoffDiagonal (f i) =
      1 + ∑ i, (1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i) *
          chartInverse (π i) (K' i) * cutoffDiagonal (f i) +
        ∑ i, cutoffDiagonal (e i) * (K - Kg i) * cutoffDiagonal (f i) *
          chartInverse (π i) (K' i) * cutoffDiagonal (f i) +
        ∑ i, ((π i).symm.toMatrix : Matrix m (X i) ℂ) * (⁅cutoffDiagonal (e' i) * K' i,
          cutoffDiagonal (f' i)⁆ * Ring.inverse (K' i) * cutoffDiagonal (f' i)) *
          ((π i).toMatrix : Matrix (X i) m ℂ) := by
  have key : ∀ i, K * (cutoffDiagonal (f i) * chartInverse (π i) (K' i) * cutoffDiagonal (f i)) =
      cutoffDiagonal (f i) * cutoffDiagonal (f i) +
        ((1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i) * chartInverse (π i) (K' i) *
            cutoffDiagonal (f i) +
          cutoffDiagonal (e i) * (K - Kg i) * cutoffDiagonal (f i) * chartInverse (π i) (K' i) *
            cutoffDiagonal (f i) +
          ((π i).symm.toMatrix : Matrix m (X i) ℂ) * (⁅cutoffDiagonal (e' i) * K' i,
            cutoffDiagonal (f' i)⁆ * Ring.inverse (K' i) * cutoffDiagonal (f' i)) *
            ((π i).toMatrix : Matrix (X i) m ℂ)) :=
    fun i ↦ by
      have hloc := cutoffDiagonal_mul_mul_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal
        (π i) (Kg := Kg i) (hK' i) (hf' i) (hf'0 i) (he' i) (he i) (heπ i) (hK i)
      rw [← sub_eq_zero, ← sub_eq_zero.2 hloc]
      noncomm_ring
  have h1 := sum_cutoffDiagonal_mul_self_eq_one f hpart
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ key i, Finset.sum_add_distrib, h1,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

/-- **The inverse of `Q'G'²Q'*` as the series (3.96)**, corrected: under the hypotheses of
`mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq`, with `R` minus the three sums of
(3.95) (so `K C₀ = 1 - R`), if the powers of `R` are summable then `K` is invertible and
`K⁻¹ = ∑ₙ C₀ Rⁿ` (Bałaban, Comm. Math. Phys. 99 (1985), 389, (3.96), with the square of `G'`
on the left side). -/
theorem isUnit_and_hasSum_sum_cutoffDiagonal_mul_chartInverse_mul_pow {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (π : ∀ i, X i ≃. m)
    (K : Matrix m m ℂ) {Kg : ι → Matrix m m ℂ} {K' : ∀ i, Matrix (X i) (X i) ℂ}
    (hK' : ∀ i, IsUnit (K' i)) {f e : ι → m → ℝ} {f' e' : ∀ i, X i → ℝ}
    (hpart : ∀ x, ∑ i, f i x ^ 2 = 1)
    (hf' : ∀ i y x, π i y = some x → f' i y = f i x) (hf'0 : ∀ i y, π i y = none → f' i y = 0)
    (he' : ∀ i y x, π i y = some x → e' i y = e i x) (he : ∀ i x, f i x ≠ 0 → e i x = 1)
    (heπ : ∀ i x, e i x ≠ 0 → ∃ y, π i y = some x)
    (hK : ∀ i y w x z, π i y = some x → π i w = some z → e i x ≠ 0 → f i z ≠ 0 →
      Kg i x z = K' i y w) {R : Matrix m m ℂ}
    (hR : R = -(∑ i, (1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i) *
          chartInverse (π i) (K' i) * cutoffDiagonal (f i) +
        ∑ i, cutoffDiagonal (e i) * (K - Kg i) * cutoffDiagonal (f i) *
          chartInverse (π i) (K' i) * cutoffDiagonal (f i) +
        ∑ i, ((π i).symm.toMatrix : Matrix m (X i) ℂ) * (⁅cutoffDiagonal (e' i) * K' i,
          cutoffDiagonal (f' i)⁆ * Ring.inverse (K' i) * cutoffDiagonal (f' i)) *
          ((π i).toMatrix : Matrix (X i) m ℂ)))
    (hsum : Summable (R ^ ·)) :
    IsUnit K ∧ HasSum (fun n : ℕ ↦ (∑ i, cutoffDiagonal (f i) * chartInverse (π i) (K' i) *
      cutoffDiagonal (f i)) * R ^ n) (Ring.inverse K) := by
  have has : K * ∑ i, cutoffDiagonal (f i) * chartInverse (π i) (K' i) * cutoffDiagonal (f i) =
      1 - R := by
    rw [mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq π K hK' hpart hf' hf'0 he'
      he heπ hK, hR, sub_neg_eq_add]
    abel
  exact ⟨hsum.isUnit_of_mul_eq_one_sub has, hsum.hasSum_mul_pow_ringInverse has⟩

end Family

section Square

/-- **The square of a local inverse on a total chart, read through compatible rows** (the entries
of `Q'G'²_□Q'*` with `G'_□` extended by zero, Bałaban, Comm. Math. Phys. 99 (1985), 389,
(3.95)): if `σ` is
total and the rows `x`, `z` of `A` agree along `σ` with the rows `y`, `w` of `A'`, then
`(A G G Aᴴ)(x, z) = (A' M⁻¹ M⁻¹ A'ᴴ)(y, w)` for `G = chartInverse σ M`. -/
theorem mul_chartInverse_mul_chartInverse_mul_conjTranspose_apply {l l' n n' : Type*}
    [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n'] (σ : n' ≃. n)
    (hσ : ∀ t, ∃ s, σ t = some s) (A : Matrix l n ℂ) (A' : Matrix l' n' ℂ) (M : Matrix n' n' ℂ)
    {x z : l} {y w : l'} (hx : ∀ t s, σ t = some s → A x s = A' y t)
    (hz : ∀ t s, σ t = some s → A z s = A' w t) :
    (A * (chartInverse σ M * chartInverse σ M) * Aᴴ) x z =
      (A' * Ring.inverse M * Ring.inverse M * A'ᴴ) y w := by
  have hσ' : ∀ t, (σ t).isSome := fun t ↦ by
    obtain ⟨s, hs⟩ := hσ t
    simp [hs]
  have hPtP : (σ.toMatrix : Matrix n' n ℂ) * (σ.symm.toMatrix : Matrix n n' ℂ) = 1 := by
    rw [← PEquiv.toMatrix_trans, PEquiv.trans_symm_eq_iff_forall_isSome.2 hσ',
      PEquiv.toMatrix_refl]
  have hAP : ∀ t, (A * (σ.symm.toMatrix : Matrix n n' ℂ)) x t = A' y t := fun t ↦ by
    obtain ⟨s, hs⟩ := hσ t
    rw [PEquiv.mul_toMatrix_apply, PEquiv.symm_symm, hs]
    exact hx t s hs
  have hPA : ∀ t, ((σ.toMatrix : Matrix n' n ℂ) * Aᴴ) t z = star (A' w t) := fun t ↦ by
    obtain ⟨s, hs⟩ := hσ t
    rw [PEquiv.toMatrix_mul_apply, hs]
    exact (conjTranspose_apply A z s).trans (congrArg star (hz t s hs))
  have e : A * (chartInverse σ M * chartInverse σ M) * Aᴴ =
      A * (σ.symm.toMatrix : Matrix n n' ℂ) * Ring.inverse M * Ring.inverse M *
        ((σ.toMatrix : Matrix n' n ℂ) * Aᴴ) := by
    simp only [chartInverse, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (σ.toMatrix : Matrix n' n ℂ) (σ.symm.toMatrix : Matrix n n' ℂ), hPtP,
      Matrix.one_mul]
  rw [e]
  generalize hB : A * (σ.symm.toMatrix : Matrix n n' ℂ) = B at hAP ⊢
  generalize hC : (σ.toMatrix : Matrix n' n ℂ) * Aᴴ = C at hPA ⊢
  simp only [Matrix.mul_apply, hAP, hPA, conjTranspose_apply]

end Square

end Matrix

namespace PEquiv

/-- **The chart between two subtypes of one type**: for predicates `p`, `q` on `α`, the partial
equivalence `{a // p a} ≃. {a // q a}` through `α` sends `y` to `x` iff they have the same
value. -/
theorem ofInjOn_val_trans_symm_eq_some_iff {α : Type*} {p q : α → Prop} [Fintype {a // p a}]
    [Fintype {a // q a}] [DecidableEq {a // p a}] [DecidableEq {a // q a}] {y : {a // p a}}
    {x : {a // q a}} :
    ((ofInjOn (Subtype.val : {a // p a} → α) Finset.univ Subtype.val_injective.injOn).trans
      (ofInjOn (Subtype.val : {a // q a} → α) Finset.univ Subtype.val_injective.injOn).symm) y =
        some x ↔ x.1 = y.1 := by
  rw [trans_eq_some]
  constructor
  · rintro ⟨b, hb, hx⟩
    exact (ofInjOn_symm_eq_some_iff.1 hx).2.trans (ofInjOn_eq_some_iff.1 hb).2.symm
  · intro h
    exact ⟨y.1, ofInjOn_apply_of_mem (Finset.mem_univ _),
      ofInjOn_symm_eq_some_iff.2 ⟨Finset.mem_univ _, h⟩⟩

end PEquiv

/-- info: 'Matrix.toMatrix_symm_mul_toMatrix_mul_cutoffDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.toMatrix_symm_mul_toMatrix_mul_cutoffDiagonal

/-- info: 'Matrix.cutoffDiagonal_mul_mul_toMatrix_symm_mul_cutoffDiagonal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.cutoffDiagonal_mul_mul_toMatrix_symm_mul_cutoffDiagonal_eq

/-- info: 'Matrix.cutoffDiagonal_mul_mul_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.cutoffDiagonal_mul_mul_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal

/-- info: 'Matrix.mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq

/-- info: 'Matrix.isUnit_and_hasSum_sum_cutoffDiagonal_mul_chartInverse_mul_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_and_hasSum_sum_cutoffDiagonal_mul_chartInverse_mul_pow

/-- info: 'Matrix.mul_chartInverse_mul_chartInverse_mul_conjTranspose_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_chartInverse_mul_chartInverse_mul_conjTranspose_apply

/-- info: 'PEquiv.ofInjOn_val_trans_symm_eq_some_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PEquiv.ofInjOn_val_trans_symm_eq_some_iff
