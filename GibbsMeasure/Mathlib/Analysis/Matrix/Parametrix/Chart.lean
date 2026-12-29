/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Matrix.PEquiv
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.RowPerturbation
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ColPerturbation
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient

/-!
# Local inverses on charts

FBM1 §3.3 builds the local inverse of a cube from an operator `A'` on an auxiliary index set:
`S = res A'⁻¹ ext`, where `ext` extends a function over the enlarged cube by zero and `res`
restricts back. For a chart `π : m' ≃. m` (a partial equivalence of the auxiliary index set with
the enlarged cube), `ext = π.toMatrix` and `res = π.symm.toMatrix` (`Mathlib/Data/Matrix/PEquiv`),
and `S = Matrix.chartInverse π A'`.

## Main results

* `Matrix.cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal`: if the rows of `A` under a
  cutoff `h` agree along `π` with rows of `A'`, then `h A S h = h²` (FBM1 (local-right-identity));
  `Matrix.cutoffDiagonal_mul_chartInverse_mul_mul_cutoffDiagonal` is the column version
  (FBM1 (local-left-identity)).
* `Matrix.weightedRowNorm_toMatrix_symm_mul_mul_toMatrix_le`: restriction and extension do not
  increase weighted row norms when the weight of `m` is dominated by that of `m'` along `π`.
* `Matrix.polymerKernel_of_parametrix`: the polymer kernels of any parametrix with bounded
  majorants.
* `Matrix.weightedRowNorm_rowRestrict_transport_sub_le`: a perturbation transported to a chart.
* `Matrix.ringInverse_localOfRef_eq`, `Matrix.chartInverse_localOfRef_eq`: the resolvent identity
  `R'⁻¹ = R⁻¹ (1 - E R'⁻¹)` of a row-local perturbation `R' = R + 1_S (A - R)`, and its form along
  a chart.
* `Matrix.parametrix_of_rowRestrict_chart`, `Matrix.polymerKernel_of_rowRestrict_chart`: the
  parametrix of a quadratic partition of unity from references `R_k` on charts `π_k`, with the
  local operators `R_k + 1_{S_k} (π_k.toMatrix A π_k.symm.toMatrix - R_k)` on `m'` and the local
  inverses `res_k (…)⁻¹ ext_k`, and its polymer kernels.

The local inverses read `A` only through its rows over the charts, so two operators that agree
there have the same local inverses: this is what makes them independent of the global volume.
-/

@[expose] public section

noncomputable section

open Finset Parametrix PEquiv
open scoped NNReal

namespace Matrix

variable {ι κ m m' : Type*}

section Chart

variable [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']

/-- **The local inverse on a chart** (FBM1 §3.3, `S = res A'⁻¹ ext`): the inverse of an operator
`A'` on the auxiliary index set `m'`, restricted to the image of the chart `π : m' ≃. m` and
extended by zero. -/
def chartInverse (π : m' ≃. m) (A' : Matrix m' m' ℂ) : Matrix m m ℂ :=
  π.symm.toMatrix * Ring.inverse A' * π.toMatrix

omit [Fintype m] in
theorem chartInverse_apply_of_eq_some (π : m' ≃. m) (A' : Matrix m' m' ℂ) {x y : m'} {a b : m}
    (hx : π x = some a) (hy : π y = some b) : chartInverse π A' a b = Ring.inverse A' x y :=
  toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some π _ hx hy

/-- The entries of `M S` at a column in the image of the chart, `S = res A'⁻¹ ext`. -/
theorem mul_chartInverse_apply_of_eq_some (π : m' ≃. m) (M : Matrix m m ℂ) (A' : Matrix m' m' ℂ)
    (a : m) {y : m'} {b : m} (hy : π y = some b) :
    (M * chartInverse π A') a b =
      ∑ z, (M * π.symm.toMatrix : Matrix m m' ℂ) a z * Ring.inverse A' z y := by
  rw [chartInverse, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_toMatrix_apply,
    (eq_some_iff π).2 hy]
  rfl

/-- **The local right identity** (FBM1 (local-right-identity)): if every row of `A` under the
cutoff `f` is, along the chart `π`, a row of the invertible `A'`, then `h A S h = h²` for
`S = res A'⁻¹ ext` and `h = diag f`. -/
theorem cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal (π : m' ≃. m)
    {A : Matrix m m ℂ} {A' : Matrix m' m' ℂ} (hA' : IsUnit A') {f : m → ℝ}
    (hrow : ∀ a, f a ≠ 0 → ∃ x, π x = some a ∧
      ∀ y, A' x y = (A * π.symm.toMatrix : Matrix m m' ℂ) a y) :
    cutoffDiagonal f * A * chartInverse π A' * cutoffDiagonal f =
      cutoffDiagonal f * cutoffDiagonal f := by
  ext a b
  simp only [cutoffDiagonal, Matrix.mul_assoc, diagonal_mul, mul_diagonal, diagonal_apply]
  by_cases ha : f a = 0
  · simp [ha]
  obtain ⟨x, hx, hrow⟩ := hrow a ha
  have hAS : (A * chartInverse π A') a b = if a = b then 1 else 0 := by
    have h1 : A * chartInverse π A' = (A * (π.symm.toMatrix : Matrix m m' ℂ)) *
        (Ring.inverse A' * (π.toMatrix : Matrix m' m ℂ)) := by
      simp only [chartInverse, Matrix.mul_assoc]
    have h2 : ((A * (π.symm.toMatrix : Matrix m m' ℂ)) *
        (Ring.inverse A' * (π.toMatrix : Matrix m' m ℂ))) a b =
        (A' * (Ring.inverse A' * (π.toMatrix : Matrix m' m ℂ))) x b := by
      simp only [Matrix.mul_apply, hrow]
    rw [h1, h2, ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hA', Matrix.one_mul,
      toMatrix_apply, hx]
    simp
  rw [hAS]
  split_ifs with hab
  · subst hab
    ring
  · simp

/-- **The local left identity** (FBM1 (local-left-identity)): if every column of `A` under the
cutoff `f` is, along `π`, a column of the invertible `A'`, then `h S A h = h²`. -/
theorem cutoffDiagonal_mul_chartInverse_mul_mul_cutoffDiagonal (π : m' ≃. m)
    {A : Matrix m m ℂ} {A' : Matrix m' m' ℂ} (hA' : IsUnit A') {f : m → ℝ}
    (hcol : ∀ b, f b ≠ 0 → ∃ y, π y = some b ∧
      ∀ x, A' x y = (π.toMatrix * A : Matrix m' m ℂ) x b) :
    cutoffDiagonal f * chartInverse π A' * A * cutoffDiagonal f =
      cutoffDiagonal f * cutoffDiagonal f := by
  ext a b
  simp only [cutoffDiagonal, Matrix.mul_assoc, diagonal_mul, mul_diagonal, diagonal_apply]
  by_cases hb : f b = 0
  · simp [hb]
  obtain ⟨y, hy, hcol⟩ := hcol b hb
  have hSA : (chartInverse π A' * A) a b = if a = b then 1 else 0 := by
    have h1 : chartInverse π A' * A = ((π.symm.toMatrix : Matrix m m' ℂ) * Ring.inverse A') *
        ((π.toMatrix : Matrix m' m ℂ) * A) := by
      simp only [chartInverse, Matrix.mul_assoc]
    have h2 : (((π.symm.toMatrix : Matrix m m' ℂ) * Ring.inverse A') *
        ((π.toMatrix : Matrix m' m ℂ) * A)) a b =
        (((π.symm.toMatrix : Matrix m m' ℂ) * Ring.inverse A') * A') a y := by
      simp only [Matrix.mul_apply, hcol]
    rw [h1, h2, Matrix.mul_assoc, Ring.inverse_mul_cancel _ hA', Matrix.mul_one,
      toMatrix_apply]
    by_cases hab : a = b <;> simp [hab, Option.mem_def, eq_some_iff π, hy, eq_comm]
  rw [hSA]
  split_ifs with hab
  · subst hab
    ring
  · simp

variable {ω : m → m → ℝ≥0} {ω' : m' → m' → ℝ≥0}

/-- **Restriction and extension do not increase weighted row norms**: if `ω a b ≤ ω' x y` whenever
`π x = a` and `π y = b`, then `‖res M ext‖_ω ≤ ‖M‖_ω'`. -/
theorem weightedRowNorm_toMatrix_symm_mul_mul_toMatrix_le (π : m' ≃. m) (M : Matrix m' m' ℂ)
    (hω : ∀ x y a b, π x = some a → π y = some b → ω a b ≤ ω' x y) :
    weightedRowNorm ω (π.symm.toMatrix * M * π.toMatrix : Matrix m m ℂ) ≤ weightedRowNorm ω' M := by
  refine weightedRowNorm_le_iff.2 fun a ↦ ?_
  rcases hxa : π.symm a with - | x
  · simp [toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left π M hxa]
  have hx : π x = some a := (eq_some_iff π).1 hxa
  have hentry : ∀ b, ω a b * ‖(π.symm.toMatrix * M * π.toMatrix : Matrix m m ℂ) a b‖₊ ≤
      ∑ y, if π y = some b then ω' x y * ‖M x y‖₊ else 0 := fun b ↦ by
    rcases hyb : π.symm b with - | y
    · simp [toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right π M a hyb]
    have hy : π y = some b := (eq_some_iff π).1 hyb
    rw [toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some π M hx hy]
    calc ω a b * ‖M x y‖₊ ≤ ω' x y * ‖M x y‖₊ :=
          mul_le_mul_of_nonneg_right (hω x y a b hx hy) zero_le
      _ = if π y = some b then ω' x y * ‖M x y‖₊ else 0 := by simp [hy]
      _ ≤ _ := Finset.single_le_sum (f := fun y ↦ if π y = some b then ω' x y * ‖M x y‖₊ else 0)
          (fun _ _ ↦ zero_le) (mem_univ y)
  calc ∑ b, ω a b * ‖(π.symm.toMatrix * M * π.toMatrix : Matrix m m ℂ) a b‖₊
      ≤ ∑ b, ∑ y, if π y = some b then ω' x y * ‖M x y‖₊ else 0 := sum_le_sum fun b _ ↦ hentry b
    _ = ∑ y, ∑ b, if π y = some b then ω' x y * ‖M x y‖₊ else 0 := Finset.sum_comm
    _ ≤ ∑ y, ω' x y * ‖M x y‖₊ := sum_le_sum fun y _ ↦ by
        rcases hy : π y with - | b
        · simp
        · simp only [Option.some_inj]
          rw [Finset.sum_ite_eq]
          simp
    _ ≤ weightedRowNorm ω' M := sum_le_weightedRowNorm x

/-- **The local inverses on a chart do not increase weighted row norms.** -/
theorem weightedRowNorm_chartInverse_le (π : m' ≃. m) (A' : Matrix m' m' ℂ)
    (hω : ∀ x y a b, π x = some a → π y = some b → ω a b ≤ ω' x y) :
    weightedRowNorm ω (chartInverse π A') ≤ weightedRowNorm ω' (Ring.inverse A') :=
  weightedRowNorm_toMatrix_symm_mul_mul_toMatrix_le π _ hω

omit [Fintype m'] in
/-- **The transported operator on the rows of a chart**: on the rows of `S`, the local operator
`R + 1_S (π.toMatrix A π.symm.toMatrix - R)` has the rows of `A` along `π`. -/
theorem localOfRef_toMatrix_mul_mul_toMatrix_symm_apply (π : m' ≃. m) {S : Finset m'}
    (A : Matrix m m ℂ) (R : Matrix m' m' ℂ) {x : m'} (hxS : x ∈ S) {a : m} (hx : π x = some a)
    (y : m') :
    localOfRef S (π.toMatrix * A * π.symm.toMatrix) R x y =
      (A * π.symm.toMatrix : Matrix m m' ℂ) a y := by
  simp only [localOfRef, Matrix.add_apply, rowRestrict_apply, hxS, ↓reduceIte, Matrix.sub_apply,
    toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some π A hx, add_sub_cancel]

end Chart

section LocalOfRef

variable [Fintype m] [DecidableEq m]

/-- **The resolvent identity of a row-local perturbation**: for `R` and `R' = R + E`,
`E = rowRestrict S (A - R)`, both invertible, `R'⁻¹ = R⁻¹ (1 - E R'⁻¹)`. -/
theorem ringInverse_localOfRef_eq {S : Finset m} {A R : Matrix m m ℂ} (hR : IsUnit R)
    (hR' : IsUnit (localOfRef S A R)) :
    Ring.inverse (localOfRef S A R) =
      Ring.inverse R * (1 - rowRestrict S (A - R) * Ring.inverse (localOfRef S A R)) := by
  have h1 : localOfRef S A R * Ring.inverse (localOfRef S A R) = 1 :=
    Ring.mul_inverse_cancel _ hR'
  have h2 : (1 : Matrix m m ℂ) - rowRestrict S (A - R) * Ring.inverse (localOfRef S A R) =
      R * Ring.inverse (localOfRef S A R) := by
    rw [← h1, localOfRef, Matrix.add_mul]
    abel
  rw [h2, Ring.inverse_mul_cancel_left _ _ hR]

/-- **The resolvent identity of a row-local perturbation along a chart**: for `R` and
`R' = R + E` on `m'`, `E = rowRestrict S (A - R)` with `S` in the domain of `π : m' ≃. m`, both
invertible, `res R'⁻¹ ext = (res R⁻¹ ext) (res (1 - E R'⁻¹) ext)`. -/
theorem chartInverse_localOfRef_eq [Fintype m'] [DecidableEq m'] (π : m' ≃. m)
    {S : Finset m'} (hS : ∀ x ∈ S, (π x).isSome) {A R : Matrix m' m' ℂ} (hR : IsUnit R)
    (hR' : IsUnit (localOfRef S A R)) :
    chartInverse π (localOfRef S A R) = chartInverse π R *
      (π.symm.toMatrix * (1 - rowRestrict S (A - R) * Ring.inverse (localOfRef S A R)) *
        π.toMatrix) := by
  set Y := 1 - rowRestrict S (A - R) * Ring.inverse (localOfRef S A R) with hY
  have hP : π.toMatrix * (π.symm.toMatrix * (Y * π.toMatrix)) = Y * π.toMatrix := by
    ext x b
    rw [PEquiv.toMatrix_mul_apply]
    rcases hx : π x with - | a
    · change (0 : ℂ) = _
      rw [PEquiv.mul_toMatrix_apply]
      rcases hb : π.symm b with - | z
      · rfl
      · have hz : π z = some b := (PEquiv.eq_some_iff π).1 hb
        have hxz : x ≠ z := fun h ↦ by
          rw [h, hz] at hx
          exact Option.some_ne_none _ hx
        have hxS : x ∉ S := fun h ↦ by simpa [hx] using hS x h
        change (0 : ℂ) = Y x z
        simp [hY, Matrix.sub_apply, Matrix.one_apply_ne hxz, Matrix.mul_apply, rowRestrict_apply,
          hxS]
    · change ((π.symm.toMatrix : Matrix m m' ℂ) * (Y * (π.toMatrix : Matrix m' m ℂ))) a b = _
      rw [PEquiv.toMatrix_mul_apply, show π.symm a = some x from (PEquiv.eq_some_iff π).2 hx]
  unfold chartInverse
  rw [ringInverse_localOfRef_eq hR hR', ← hY]
  simp only [Matrix.mul_assoc, hP]

end LocalOfRef

section Polymer

/-- **Polymer kernels of a parametrix** (FBM1 (polymer-propagator-bound),
(polymer-propagator-sum)): if `A ∑ₖ Pₖ = 1 - ∑ₖ Tₖ` with majorants `N(∑ |Pₖ|) ≤ N (2G)` and
`N(∑ |Tₖ|) ≤ N (c (2G))`, every walk of length `j` is supported on at most `K (j + 1)` cubes,
`r ≥ 1` and `r^K (N (c (2G))) ≤ 1/2`, then `A` is invertible, every polymer kernel `S(Z)`
converges absolutely with `‖S(Z)‖ ≤ 2 r^K (N (2G)) / r^{#Z}`, and `∑_Z S(Z) = A⁻¹`. -/
theorem polymerKernel_of_parametrix [Fintype ι] [Fintype m] [DecidableEq m] [Fintype κ]
    [DecidableEq κ] {ω : m → m → ℝ≥0} (hω0 : ∀ i j, ω i j ≠ 0)
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {A : Matrix m m ℂ} {P T : ι → Matrix m m ℂ}
    {G c : ℝ≥0} {N : ℕ} (hAS : A * ∑ k, P k = 1 - ∑ k, T k)
    (hPm : weightedRowNorm ω (∑ k, (P k).map (‖·‖)) ≤ N * (2 * G))
    (hTm : weightedRowNorm ω (∑ k, (T k).map (‖·‖)) ≤ N * (c * (2 * G)))
    {supp : (j : ℕ) × (Fin (j + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω', #(supp ω') ≤ K * (ω'.1 + 1)) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * (N * (c * (2 * G))) ≤ 1 / 2) :
    IsUnit A ∧
      (∀ Z, Summable fun ω' : (j : ℕ) × (Fin (j + 1) → ι) ↦
        if supp ω' = Z then (1 : Matrix m m ℂ) * walkProd P T ω'.2 else 0) ∧
      (∀ Z, weightedRowNorm ω (polymerKernel supp 1 P T Z) ≤ 2 * r ^ K * (N * (2 * G)) / r ^ #Z) ∧
      ∑ Z, polymerKernel supp 1 P T Z = Ring.inverse A := by
  have hrK : 1 ≤ r ^ K := one_le_pow₀ hr
  have hq : (N : ℝ≥0) * (c * (2 * G)) ≤ 1 / 2 :=
    (le_mul_of_one_le_left zero_le hrK).trans hrq
  have hq1 : (N : ℝ≥0) * (c * (2 * G)) < 1 := hq.trans_lt (by norm_num)
  have hP1 : weightedRowNorm ω (∑ i, ((1 : Matrix m m ℂ) * P i).map (‖·‖)) ≤ N * (2 * G) := by
    simpa only [Matrix.one_mul] using hPm
  obtain ⟨hU, hsum, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hω0 hωm hAS hPm hTm hq1
  have hpq : r ^ K * ((N : ℝ≥0) * (c * (2 * G))) < 1 := hrq.trans_lt (by norm_num)
  refine ⟨hU, fun Z ↦ summable_polymerKernel hω0 hωm supp 1 P T hP1 hTm hq1 Z, fun Z ↦ ?_, ?_⟩
  · refine (weightedRowNorm_polymerKernel_le hω0 hωm hsupp 1 P T hP1 hTm hr hpq Z).trans ?_
    have hden : (1 : ℝ≥0) / 2 ≤ 1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hpq.le]
      have := NNReal.coe_le_coe.2 hrq
      push_cast at this ⊢
      linarith
    rw [← NNReal.coe_le_coe]
    have hrZ : (0 : ℝ) < (r : ℝ) ^ #Z := pow_pos (by
      have := NNReal.coe_le_coe.2 hr
      push_cast at this
      linarith) _
    rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_pow, div_le_div_iff_of_pos_right hrZ]
    have hden' : (1 : ℝ) / 2 ≤ ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ) := by
      exact_mod_cast hden
    have hpos : (0 : ℝ) < ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ) := by
      linarith
    have hnum : (0 : ℝ) ≤ (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hrK0 : (0 : ℝ) ≤ (r : ℝ) ^ K := pow_nonneg (NNReal.coe_nonneg _) _
    calc (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) /
          ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ))
        ≤ (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) / (1 / 2)) := by
          gcongr
      _ = 2 * (r : ℝ) ^ K * (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := by ring
  · rw [sum_polymerKernel hω0 hωm supp 1 P T hP1 hTm hq1]
    simpa only [Matrix.one_mul] using hsum.tsum_eq

end Polymer

section Parametrix

variable [Fintype ι] [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']
  {ω : m → m → ℝ≥0} {ω' : m' → m' → ℝ≥0}

/-- **The parametrix from local operators near bases on charts**: the conclusions
of `parametrix_of_rowRestrict_chart` for local operators `Rₖ + 1_{Sₖ} (Aₖ^♯ - Rₖ)` within
`v` of bases `Bₖ` with `‖Bₖ⁻¹‖ ≤ G` (`v G ≤ 1/2`); the references `Rₖ` need not be invertible. -/
theorem parametrix_of_localOfRef_chart (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (S : ι → Finset m')
    (hS : ∀ k a, f k a ≠ 0 → ∃ x ∈ S k, π k x = some a)
    (B : ι → Matrix m' m' ℂ) (hB : ∀ k, IsUnit (B k)) {G v c : ℝ≥0}
    (hBG : ∀ k, weightedRowNorm ω' (Ring.inverse (B k)) ≤ G)
    (hV : ∀ k, weightedRowNorm ω'
      (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k) - B k) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), A⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    (hNT : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ e, ⁅cutoffDiagonal (f k), A⁆ x e = 0) :
    (∀ k, IsUnit (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) ∧
      weightedRowNorm ω'
        (Ring.inverse (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k))) ≤
          2 * G) ∧
    A * ∑ k, cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k) =
      1 - ∑ k, ⁅cutoffDiagonal (f k), A⁆ *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k) ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (2 * G) ∧
    weightedRowNorm ω (∑ k, (⁅cutoffDiagonal (f k), A⁆ *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (c * (2 * G)) := by
  set h : ι → Matrix m m ℂ := fun k ↦ cutoffDiagonal (f k) with hhdef
  set Aloc := fun k ↦ localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)
    with hAloc
  set Gk := fun k ↦ chartInverse (π k) (Aloc k) with hGk
  have hloc : ∀ k, IsUnit (Aloc k) ∧ weightedRowNorm ω' (Ring.inverse (Aloc k)) ≤ 2 * G :=
    fun k ↦ by
    have := isUnit_add_and_weightedRowNorm_ringInverse_add_le hω'0 hω'm (hB k) (hBG k)
      (hV k) hvG
    rwa [add_sub_cancel] at this
  have hGn : ∀ k, weightedRowNorm ω (Gk k) ≤ 2 * G := fun k ↦
    (weightedRowNorm_chartInverse_le (π k) (Aloc k) (hπ k)).trans (hloc k).2
  have hpartM : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [hhdef, cutoffDiagonal, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← hpart b]
      push_cast
      simp [sq]
    · simp [hab]
  have hlocid : ∀ k, h k * A * Gk k * h k = h k * h k := fun k ↦
    cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal (π k) (hloc k).1 fun a ha ↦ by
      obtain ⟨x, hxS, hx⟩ := hS k a ha
      exact ⟨x, hx, localOfRef_toMatrix_mul_mul_toMatrix_symm_apply (π k) A (R k) hxS hx⟩
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hf0 k a)]
      exact hf1 k a) hωd
  have hsand : ∀ k (X : Matrix m m ℂ),
      weightedRowNorm ω (X * Gk k * h k) ≤ weightedRowNorm ω X * weightedRowNorm ω (Gk k) :=
    fun k X ↦ (weightedRowNorm_mul_le hωm _ _).trans ((mul_le_mul_of_nonneg_left (hh1 k)
      zero_le).trans (by rw [mul_one]; exact weightedRowNorm_mul_le hωm _ _))
  have hNₚ : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ y, (h k * Gk k * h k) x y = 0 :=
    fun x ↦ by
      obtain ⟨s, hs, hs0⟩ := hNP x
      refine ⟨s, hs, fun k hk y ↦ ?_⟩
      simp [hhdef, cutoffDiagonal, mul_diagonal, diagonal_mul, hs0 k hk]
  have hNₜ : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ y,
      (⁅h k, A⁆ * Gk k * h k) x y = 0 := fun x ↦ by
    obtain ⟨s, hs, hs0⟩ := hNT x
    refine ⟨s, hs, fun k hk y ↦ ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_eq_zero fun e _ ↦ by rw [hs0 k hk e, zero_mul]
  have hP : ∀ k, weightedRowNorm ω (h k * Gk k * h k) ≤ 2 * G := fun k ↦
    (hsand k (h k)).trans ((mul_le_of_le_one_left zero_le (hh1 k)).trans (hGn k))
  have hT : ∀ k, weightedRowNorm ω (⁅h k, A⁆ * Gk k * h k) ≤ c * (2 * G) :=
    fun k ↦ (hsand k _).trans (mul_le_mul' (hc k) (hGn k))
  exact ⟨hloc, mul_sum_eq_one_sub hpartM hlocid,
    weightedRowNorm_sum_map_norm_le_of_card_le hNₚ hP,
    weightedRowNorm_sum_map_norm_le_of_card_le hNₜ hT⟩

/-- **The parametrix from references on charts** (FBM1 §3.3). Let `∑ₖ fₖ² = 1` with
`0 ≤ fₖ ≤ 1`, `hₖ = diag fₖ`, and for each `k` a chart `πₖ : m' ≃. m` along which `ω` is dominated
by `ω'`, a reference `Rₖ` on `m'` with `‖Rₖ⁻¹‖ ≤ G`, and a row set `Sₖ` of `m'` covering the cutoff
along `πₖ` on which the transport `Aₖ^♯ = πₖ.toMatrix A πₖ.symm.toMatrix` is within `v` of `Rₖ`
(`v G ≤ 1/2`); let `‖⁅hₖ, A⁆‖ ≤ c`. If every row meets at most `N` cutoffs and commutators, the
local operators `A'ₖ = Rₖ + 1_{Sₖ} (Aₖ^♯ - Rₖ)` are invertible with `‖A'ₖ⁻¹‖ ≤ 2G`, the local
inverses `Gₖ = res A'ₖ⁻¹ ext` give `A ∑ₖ hₖ Gₖ hₖ = 1 - ∑ₖ ⁅hₖ, A⁆ Gₖ hₖ`, and the majorants of the
two families are bounded by `N (2G)` and `N (c (2G))`. -/
theorem parametrix_of_rowRestrict_chart (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω' (Ring.inverse (R k)) ≤ G) (S : ι → Finset m')
    (hS : ∀ k a, f k a ≠ 0 → ∃ x ∈ S k, π k x = some a)
    (hV : ∀ k, weightedRowNorm ω'
      (rowRestrict (S k) ((π k).toMatrix * A * (π k).symm.toMatrix - R k)) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), A⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    (hNT : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ e, ⁅cutoffDiagonal (f k), A⁆ x e = 0) :
    (∀ k, IsUnit (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) ∧
      weightedRowNorm ω'
        (Ring.inverse (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k))) ≤
          2 * G) ∧
    A * ∑ k, cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k) =
      1 - ∑ k, ⁅cutoffDiagonal (f k), A⁆ *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k) ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (2 * G) ∧
    weightedRowNorm ω (∑ k, (⁅cutoffDiagonal (f k), A⁆ *
        chartInverse (π k) (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
          cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (c * (2 * G)) :=
  parametrix_of_localOfRef_chart hωm hωd hω'0 hω'm f hf0 hf1 hpart A π hπ R S hS R hR hRG
    (fun k ↦ by rw [localOfRef, add_sub_cancel_left]; exact hV k) hvG hc hNP hNT

/-- **The transported perturbation on the rows of a chart is bounded by the perturbation**: if on
the rows of `S` the reference `R` has the rows of `D` along `π`, and the weight of `m'` is
dominated by that of `m` on the entries of `A - D`, then
`‖1_S (π.toMatrix A π.symm.toMatrix - R)‖_ω' ≤ ‖A - D‖_ω`. -/
theorem weightedRowNorm_rowRestrict_transport_sub_le (π : m' ≃. m) {S : Finset m'}
    (A D : Matrix m m ℂ) (R : Matrix m' m' ℂ)
    (hR : ∀ x ∈ S, ∃ a, π x = some a ∧ ∀ y, R x y = (D * π.symm.toMatrix : Matrix m m' ℂ) a y)
    (hω : ∀ x ∈ S, ∀ y a b, π x = some a → π y = some b → (A - D) a b ≠ 0 → ω' x y ≤ ω a b) :
    weightedRowNorm ω' (rowRestrict S (π.toMatrix * A * π.symm.toMatrix - R)) ≤
      weightedRowNorm ω (A - D) := by
  refine weightedRowNorm_le_iff.2 fun x ↦ ?_
  by_cases hxS : x ∈ S
  swap
  · simp [rowRestrict_apply, hxS]
  obtain ⟨a, hx, hRx⟩ := hR x hxS
  have hentry : ∀ y, ω' x y * ‖rowRestrict S (π.toMatrix * A * π.symm.toMatrix - R) x y‖₊ ≤
      ∑ b, if π y = some b then ω a b * ‖(A - D) a b‖₊ else 0 := fun y ↦ by
    rw [rowRestrict_apply, ite_eq_left_of_eq_true _ _ (eq_true hxS), Matrix.sub_apply, hRx,
      toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some π A hx, ← Matrix.sub_apply, ← Matrix.sub_mul,
      mul_toMatrix_symm_apply]
    rcases hy : π y with - | b
    · simp
    · rw [Finset.sum_eq_single b (fun b' _ hb' ↦ ite_eq_right_of_eq_false _ _
        (eq_false fun h ↦ hb' (Option.some_inj.1 h).symm)) (by simp),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      by_cases h0 : (A - D) a b = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_right (hω x hxS y a b hx hy h0) zero_le
  calc ∑ y, ω' x y * ‖rowRestrict S (π.toMatrix * A * π.symm.toMatrix - R) x y‖₊
      ≤ ∑ y, ∑ b, if π y = some b then ω a b * ‖(A - D) a b‖₊ else 0 :=
        sum_le_sum fun y _ ↦ hentry y
    _ = ∑ b, ∑ y, if π y = some b then ω a b * ‖(A - D) a b‖₊ else 0 := Finset.sum_comm
    _ ≤ ∑ b, ω a b * ‖(A - D) a b‖₊ := sum_le_sum fun b _ ↦ by
        rcases hb : π.symm b with - | y
        · have hn : ∀ y', ¬ π y' = some b := fun y' h ↦ by
            have h' := (eq_some_iff π).2 h
            rw [hb] at h'
            simp at h'
          simp [hn]
        · have hiff : ∀ y', π y' = some b ↔ y' = y := fun y' ↦
            ⟨fun h ↦ π.inj h ((eq_some_iff π).1 hb), fun h ↦ h ▸ (eq_some_iff π).1 hb⟩
          simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
    _ ≤ weightedRowNorm ω (A - D) := sum_le_weightedRowNorm a

/-- **Polymer kernels from local operators near bases on charts**: the conclusions of
`polymerKernel_of_rowRestrict_chart` under the hypotheses of `parametrix_of_localOfRef_chart`. -/
theorem polymerKernel_of_localOfRef_chart [Fintype κ] [DecidableEq κ]
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hω0 : ∀ i j, ω i j ≠ 0)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (S : ι → Finset m')
    (hS : ∀ k a, f k a ≠ 0 → ∃ x ∈ S k, π k x = some a)
    (B : ι → Matrix m' m' ℂ) (hB : ∀ k, IsUnit (B k)) {G v c : ℝ≥0}
    (hBG : ∀ k, weightedRowNorm ω' (Ring.inverse (B k)) ≤ G)
    (hV : ∀ k, weightedRowNorm ω'
      (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k) - B k) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), A⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    (hNT : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ e, ⁅cutoffDiagonal (f k), A⁆ x e = 0)
    {supp : (j : ℕ) × (Fin (j + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω'', #(supp ω'') ≤ K * (ω''.1 + 1)) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * (N * (c * (2 * G))) ≤ 1 / 2) :
    IsUnit A ∧
      (∀ Z, weightedRowNorm ω (polymerKernel supp 1
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k)) Z) ≤ 2 * r ^ K * (N * (2 * G)) / r ^ #Z) ∧
      ∑ Z, polymerKernel supp 1
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k)) Z = Ring.inverse A := by
  obtain ⟨-, hAS, hPm, hTm⟩ := parametrix_of_localOfRef_chart hωm hωd hω'0 hω'm f hf0 hf1
    hpart A π hπ R S hS B hB hBG hV hvG hc hNP hNT
  obtain ⟨hU, -, hb, hs⟩ := polymerKernel_of_parametrix hω0 hωm hAS hPm hTm hsupp hr hrq
  exact ⟨hU, hb, hs⟩

/-- **Polymer kernels from references on charts**: under the hypotheses of
`parametrix_of_rowRestrict_chart`, if every walk of length `j` is supported on at most `K (j + 1)`
cubes, `r ≥ 1` and `r^K (N (c (2G))) ≤ 1/2`, then `A` is invertible, every polymer kernel `S(Z)`
of the walk expansion with the local inverses `res A'ₖ⁻¹ ext` converges absolutely with
`‖S(Z)‖ ≤ 2 r^K (N (2G)) / r^{#Z}`, and `∑_Z S(Z) = A⁻¹`. -/
theorem polymerKernel_of_rowRestrict_chart [Fintype κ] [DecidableEq κ]
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hω0 : ∀ i j, ω i j ≠ 0)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω' (Ring.inverse (R k)) ≤ G) (S : ι → Finset m')
    (hS : ∀ k a, f k a ≠ 0 → ∃ x ∈ S k, π k x = some a)
    (hV : ∀ k, weightedRowNorm ω'
      (rowRestrict (S k) ((π k).toMatrix * A * (π k).symm.toMatrix - R k)) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), A⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    (hNT : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ e, ⁅cutoffDiagonal (f k), A⁆ x e = 0)
    {supp : (j : ℕ) × (Fin (j + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω'', #(supp ω'') ≤ K * (ω''.1 + 1)) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * (N * (c * (2 * G))) ≤ 1 / 2) :
    IsUnit A ∧
      (∀ Z, weightedRowNorm ω (polymerKernel supp 1
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k)) Z) ≤ 2 * r ^ K * (N * (2 * G)) / r ^ #Z) ∧
      ∑ Z, polymerKernel supp 1
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * chartInverse (π k)
            (localOfRef (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k)) Z = Ring.inverse A := by
  obtain ⟨-, hAS, hPm, hTm⟩ := parametrix_of_rowRestrict_chart hωm hωd hω'0 hω'm f hf0 hf1
    hpart A π hπ R hR hRG S hS hV hvG hc hNP hNT
  obtain ⟨hU, -, hb, hs⟩ := polymerKernel_of_parametrix hω0 hωm hAS hPm hTm hsupp hr hrq
  exact ⟨hU, hb, hs⟩

/-- **The transported perturbation on the columns of a chart is bounded by the perturbation**: if
on the columns of `S` the reference `R` has the columns of `D` along `π`, and the weight of `m'`
is dominated by that of `m` on the entries of `A - D`, then
`‖(π.toMatrix A π.symm.toMatrix - R) 1_S‖_ω' ≤ ‖A - D‖_ω`. -/
theorem weightedRowNorm_colRestrict_transport_sub_le (π : m' ≃. m) {S : Finset m'}
    (A D : Matrix m m ℂ) (R : Matrix m' m' ℂ)
    (hR : ∀ y ∈ S, ∃ b, π y = some b ∧ ∀ x, R x y = (π.toMatrix * D : Matrix m' m ℂ) x b)
    (hω : ∀ x y, y ∈ S → ∀ a b, π x = some a → π y = some b → (A - D) a b ≠ 0 →
      ω' x y ≤ ω a b) :
    weightedRowNorm ω' (colRestrict S (π.toMatrix * A * π.symm.toMatrix - R)) ≤
      weightedRowNorm ω (A - D) := by
  refine weightedRowNorm_le_iff.2 fun x ↦ ?_
  have hcol : ∀ y ∈ S, ∀ b, π y = some b → ∀ x,
      colRestrict S (π.toMatrix * A * π.symm.toMatrix - R) x y =
        Option.casesOn (π x) 0 fun a ↦ (A - D) a b := fun y hy b hyb x ↦ by
    obtain ⟨b', hyb', hRy⟩ := hR y hy
    obtain rfl : b' = b := Option.some_inj.1 (hyb'.symm.trans hyb)
    rw [colRestrict_apply, ite_eq_left_of_eq_true _ _ (eq_true hy), Matrix.sub_apply, hRy,
      toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right π A x hyb', toMatrix_mul_apply,
      toMatrix_mul_apply]
    rcases π x with - | a
    · simp
    · rfl
  rcases hx : π x with - | a
  · have h0 : ∀ y, colRestrict S (π.toMatrix * A * π.symm.toMatrix - R) x y = 0 := fun y ↦ by
      by_cases hy : y ∈ S
      · obtain ⟨b, hyb, -⟩ := hR y hy
        rw [hcol y hy b hyb x, hx]
      · rw [colRestrict_apply, ite_eq_right_of_eq_false _ _ (eq_false hy)]
    simp [h0]
  have hentry : ∀ y, ω' x y * ‖colRestrict S (π.toMatrix * A * π.symm.toMatrix - R) x y‖₊ ≤
      ∑ b, if π y = some b then ω a b * ‖(A - D) a b‖₊ else 0 := fun y ↦ by
    by_cases hy : y ∈ S
    · obtain ⟨b, hyb, -⟩ := hR y hy
      rw [hcol y hy b hyb x, hx, Finset.sum_eq_single b (fun b' _ hb' ↦ ite_eq_right_of_eq_false _ _
        (eq_false fun h ↦ hb' (Option.some_inj.1 (hyb.symm.trans h)).symm)) (by simp),
        ite_eq_left_of_eq_true _ _ (eq_true hyb)]
      by_cases h0 : (A - D) a b = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_right (hω x y hy a b hx hyb h0) zero_le
    · rw [colRestrict_apply, ite_eq_right_of_eq_false _ _ (eq_false hy)]
      simp
  calc ∑ y, ω' x y * ‖colRestrict S (π.toMatrix * A * π.symm.toMatrix - R) x y‖₊
      ≤ ∑ y, ∑ b, if π y = some b then ω a b * ‖(A - D) a b‖₊ else 0 :=
        sum_le_sum fun y _ ↦ hentry y
    _ = ∑ b, ∑ y, if π y = some b then ω a b * ‖(A - D) a b‖₊ else 0 := Finset.sum_comm
    _ ≤ ∑ b, ω a b * ‖(A - D) a b‖₊ := sum_le_sum fun b _ ↦ by
        rcases hb : π.symm b with - | y
        · have hn : ∀ y', ¬ π y' = some b := fun y' h ↦ by
            have h' := (eq_some_iff π).2 h
            rw [hb] at h'
            simp at h'
          simp [hn]
        · have hiff : ∀ y', π y' = some b ↔ y' = y := fun y' ↦
            ⟨fun h ↦ π.inj h ((eq_some_iff π).1 hb), fun h ↦ h ▸ (eq_some_iff π).1 hb⟩
          simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
    _ ≤ weightedRowNorm ω (A - D) := sum_le_weightedRowNorm a

/-- **The left parametrix from local operators near bases on charts**: the conclusions
of `parametrixLeft_of_colRestrict_chart` for local operators `Rₖ + (Aₖ^♯ - Rₖ) 1_{Sₖ}` within
`v` of bases `Bₖ` with `‖Bₖ⁻¹‖ ≤ G` (`v G ≤ 1/2`); the references `Rₖ` need not be invertible. -/
theorem parametrixLeft_of_localOfRefCol_chart (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (S : ι → Finset m')
    (hS : ∀ k b, f k b ≠ 0 → ∃ y ∈ S k, π k y = some b)
    (B : ι → Matrix m' m' ℂ) (hB : ∀ k, IsUnit (B k)) {G v c : ℝ≥0}
    (hBG : ∀ k, weightedRowNorm ω' (Ring.inverse (B k)) ≤ G)
    (hV : ∀ k, weightedRowNorm ω'
      (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k) - B k) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅A, cutoffDiagonal (f k)⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0) :
    (∀ k, IsUnit (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) ∧
      weightedRowNorm ω'
        (Ring.inverse (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k))) ≤
          2 * G) ∧
    (∑ k, cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * cutoffDiagonal (f k)) * A =
      1 - ∑ k, cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * ⁅A, cutoffDiagonal (f k)⁆ ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (2 * G) ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * ⁅A, cutoffDiagonal (f k)⁆).map (‖·‖)) ≤ N * (c * (2 * G)) := by
  set h : ι → Matrix m m ℂ := fun k ↦ cutoffDiagonal (f k) with hhdef
  set Aloc := fun k ↦ localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)
    with hAloc
  set Gk := fun k ↦ chartInverse (π k) (Aloc k) with hGk
  have hloc : ∀ k, IsUnit (Aloc k) ∧ weightedRowNorm ω' (Ring.inverse (Aloc k)) ≤ 2 * G :=
    fun k ↦ by
    have := isUnit_add_and_weightedRowNorm_ringInverse_add_le hω'0 hω'm (hB k) (hBG k)
      (hV k) hvG
    rwa [add_sub_cancel] at this
  have hGn : ∀ k, weightedRowNorm ω (Gk k) ≤ 2 * G := fun k ↦
    (weightedRowNorm_chartInverse_le (π k) (Aloc k) (hπ k)).trans (hloc k).2
  have hpartM : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [hhdef, cutoffDiagonal, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← hpart b]
      push_cast
      simp [sq]
    · simp [hab]
  have hlocid : ∀ k, h k * Gk k * A * h k = h k * h k := fun k ↦
    cutoffDiagonal_mul_chartInverse_mul_mul_cutoffDiagonal (π k) (hloc k).1 fun b hb ↦ by
      obtain ⟨y, hyS, hy⟩ := hS k b hb
      refine ⟨y, hy, fun x ↦ ?_⟩
      simp only [hAloc, localOfRefCol, Matrix.add_apply, colRestrict_apply, hyS, ↓reduceIte,
          Matrix.sub_apply]
      rw [add_sub_cancel, toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right _ A x hy]
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hf0 k a)]
      exact hf1 k a) hωd
  have hsand : ∀ k (X : Matrix m m ℂ),
      weightedRowNorm ω (h k * Gk k * X) ≤ weightedRowNorm ω (Gk k) * weightedRowNorm ω X :=
    fun k X ↦ (weightedRowNorm_mul_le hωm _ _).trans (mul_le_mul_of_nonneg_right
      ((weightedRowNorm_mul_le hωm _ _).trans
        ((mul_le_mul_of_nonneg_right (hh1 k) zero_le).trans (by rw [one_mul]))) zero_le)
  have hNₚ : ∀ (X : ι → Matrix m m ℂ) x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ y,
      (h k * Gk k * X k) x y = 0 := fun X x ↦ by
    obtain ⟨s, hs, hs0⟩ := hNP x
    refine ⟨s, hs, fun k hk y ↦ ?_⟩
    simp [hhdef, cutoffDiagonal, Matrix.mul_assoc, diagonal_mul, hs0 k hk]
  have hP : ∀ k, weightedRowNorm ω (h k * Gk k * h k) ≤ 2 * G := fun k ↦
    (hsand k (h k)).trans ((mul_le_of_le_one_right zero_le (hh1 k)).trans (hGn k))
  have hT : ∀ k, weightedRowNorm ω (h k * Gk k * ⁅A, h k⁆) ≤ c * (2 * G) :=
    fun k ↦ (hsand k _).trans (by rw [mul_comm]; exact mul_le_mul' (hc k) (hGn k))
  exact ⟨hloc, sum_mul_eq_one_sub hpartM hlocid,
    weightedRowNorm_sum_map_norm_le_of_card_le (hNₚ h) hP,
    weightedRowNorm_sum_map_norm_le_of_card_le (hNₚ fun k ↦ ⁅A, h k⁆) hT⟩

/-- **The left parametrix from references on charts** (FBM1 §3.3, (local-left-identity)). In the
setting of `parametrix_of_rowRestrict_chart`, with the columns: for each `k` a reference `Rₖ` on
`m'` with `‖Rₖ⁻¹‖ ≤ G` and a column set `Sₖ` of `m'` covering the cutoff along `πₖ` on which
`Aₖ^♯ = πₖ.toMatrix A πₖ.symm.toMatrix` is within `v` of `Rₖ` (`v G ≤ 1/2`), and
`‖⁅A, hₖ⁆‖ ≤ c`. Then the local operators `A'ₖ = Rₖ + (Aₖ^♯ - Rₖ) 1_{Sₖ}` are invertible with
`‖A'ₖ⁻¹‖ ≤ 2G`, the local inverses `Gₖ = res A'ₖ⁻¹ ext` give
`(∑ₖ hₖ Gₖ hₖ) A = 1 - ∑ₖ hₖ Gₖ ⁅A, hₖ⁆`, and the majorants of the two families are bounded by
`N (2G)` and `N (c (2G))`. -/
theorem parametrixLeft_of_colRestrict_chart (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω' (Ring.inverse (R k)) ≤ G) (S : ι → Finset m')
    (hS : ∀ k b, f k b ≠ 0 → ∃ y ∈ S k, π k y = some b)
    (hV : ∀ k, weightedRowNorm ω'
      (colRestrict (S k) ((π k).toMatrix * A * (π k).symm.toMatrix - R k)) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅A, cutoffDiagonal (f k)⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0) :
    (∀ k, IsUnit (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) ∧
      weightedRowNorm ω'
        (Ring.inverse (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k))) ≤
          2 * G) ∧
    (∑ k, cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * cutoffDiagonal (f k)) * A =
      1 - ∑ k, cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * ⁅A, cutoffDiagonal (f k)⁆ ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (2 * G) ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) *
        chartInverse (π k) (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix)
          (R k)) * ⁅A, cutoffDiagonal (f k)⁆).map (‖·‖)) ≤ N * (c * (2 * G)) :=
  parametrixLeft_of_localOfRefCol_chart hωm hωd hω'0 hω'm f hf0 hf1 hpart A π hπ R S hS R hR hRG
    (fun k ↦ by rw [localOfRefCol, add_sub_cancel_left]; exact hV k) hvG hc hNP

/-- **Left polymer kernels from local operators near bases on charts**: the conclusions of
`polymerKernelLeft_of_colRestrict_chart` under the hypotheses of
`parametrixLeft_of_localOfRefCol_chart`. -/
theorem polymerKernelLeft_of_localOfRefCol_chart [Fintype κ] [DecidableEq κ]
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hω0 : ∀ i j, ω i j ≠ 0)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (S : ι → Finset m')
    (hS : ∀ k b, f k b ≠ 0 → ∃ y ∈ S k, π k y = some b)
    (B : ι → Matrix m' m' ℂ) (hB : ∀ k, IsUnit (B k)) {G v c : ℝ≥0}
    (hBG : ∀ k, weightedRowNorm ω' (Ring.inverse (B k)) ≤ G)
    (hV : ∀ k, weightedRowNorm ω'
      (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k) - B k) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅A, cutoffDiagonal (f k)⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    {supp : (j : ℕ) × (Fin (j + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω'', #(supp ω'') ≤ K * (ω''.1 + 1)) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * (N * (c * (2 * G))) ≤ 1 / 2) :
    IsUnit A ∧
      (∀ Z, weightedRowNorm ω (polymerKernelLeft supp
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              ⁅A, cutoffDiagonal (f k)⁆) Z) ≤ 2 * r ^ K * (N * (2 * G)) / r ^ #Z) ∧
      ∑ Z, polymerKernelLeft supp
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              ⁅A, cutoffDiagonal (f k)⁆) Z = Ring.inverse A := by
  obtain ⟨-, hSA, hPm, hTm⟩ := parametrixLeft_of_localOfRefCol_chart hωm hωd hω'0 hω'm f hf0 hf1
    hpart A π hπ R S hS B hB hBG hV hvG hc hNP
  set P := fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
    (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) * cutoffDiagonal (f k)
  set T := fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
    (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
      ⁅A, cutoffDiagonal (f k)⁆
  have hrK : 1 ≤ r ^ K := one_le_pow₀ hr
  have hq : (N : ℝ≥0) * (c * (2 * G)) ≤ 1 / 2 :=
    (le_mul_of_one_le_left zero_le hrK).trans hrq
  have hq1 : (N : ℝ≥0) * (c * (2 * G)) < 1 := hq.trans_lt (by norm_num)
  obtain ⟨hU, hsum, -⟩ := isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm hω0 hωm hSA hPm hTm
    hq1
  have hpq : r ^ K * ((N : ℝ≥0) * (c * (2 * G))) < 1 := hrq.trans_lt (by norm_num)
  refine ⟨hU, fun Z ↦ ?_, ?_⟩
  · refine (weightedRowNorm_polymerKernelLeft_le hω0 hωm hsupp P T hPm hTm hr hpq Z).trans ?_
    have hden : (1 : ℝ≥0) / 2 ≤ 1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hpq.le]
      have := NNReal.coe_le_coe.2 hrq
      push_cast at this ⊢
      linarith
    rw [← NNReal.coe_le_coe]
    have hrZ : (0 : ℝ) < (r : ℝ) ^ #Z := pow_pos (by
      have := NNReal.coe_le_coe.2 hr
      push_cast at this
      linarith) _
    rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_pow, div_le_div_iff_of_pos_right hrZ]
    have hden' : (1 : ℝ) / 2 ≤ ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ) := by
      exact_mod_cast hden
    have hnum : (0 : ℝ) ≤ (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hrK0 : (0 : ℝ) ≤ (r : ℝ) ^ K := pow_nonneg (NNReal.coe_nonneg _) _
    calc (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) /
          ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ))
        ≤ (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) / (1 / 2)) := by
          gcongr
      _ = 2 * (r : ℝ) ^ K * (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := by ring
  · rw [sum_polymerKernelLeft hω0 hωm supp P T hPm hTm hq1]
    exact hsum.tsum_eq

/-- **Left polymer kernels from references on charts**: under the hypotheses of
`parametrixLeft_of_colRestrict_chart`, if every walk of length `j` is supported on at most
`K (j + 1)` cubes, `r ≥ 1` and `r^K (N (c (2G))) ≤ 1/2`, then `A` is invertible, every left
polymer kernel `S'(Z)` with the local inverses `res A'ₖ⁻¹ ext` has
`‖S'(Z)‖ ≤ 2 r^K (N (2G)) / r^{#Z}`, and `∑_Z S'(Z) = A⁻¹`. -/
theorem polymerKernelLeft_of_colRestrict_chart [Fintype κ] [DecidableEq κ]
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hω0 : ∀ i j, ω i j ≠ 0)
    (hωd : ∀ i, ω i i ≤ 1) (hω'0 : ∀ i j, ω' i j ≠ 0) (hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k)
    (f : ι → m → ℝ) (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1)
    (hpart : ∀ x, ∑ k, f k x ^ 2 = 1) (A : Matrix m m ℂ) (π : ι → (m' ≃. m))
    (hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y)
    (R : ι → Matrix m' m' ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω' (Ring.inverse (R k)) ≤ G) (S : ι → Finset m')
    (hS : ∀ k b, f k b ≠ 0 → ∃ y ∈ S k, π k y = some b)
    (hV : ∀ k, weightedRowNorm ω'
      (colRestrict (S k) ((π k).toMatrix * A * (π k).symm.toMatrix - R k)) ≤ v)
    (hvG : v * G ≤ 1 / 2) (hc : ∀ k, weightedRowNorm ω ⁅A, cutoffDiagonal (f k)⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    {supp : (j : ℕ) × (Fin (j + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω'', #(supp ω'') ≤ K * (ω''.1 + 1)) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * (N * (c * (2 * G))) ≤ 1 / 2) :
    IsUnit A ∧
      (∀ Z, weightedRowNorm ω (polymerKernelLeft supp
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              ⁅A, cutoffDiagonal (f k)⁆) Z) ≤ 2 * r ^ K * (N * (2 * G)) / r ^ #Z) ∧
      ∑ Z, polymerKernelLeft supp
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              cutoffDiagonal (f k))
          (fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
            (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
              ⁅A, cutoffDiagonal (f k)⁆) Z = Ring.inverse A := by
  obtain ⟨-, hSA, hPm, hTm⟩ := parametrixLeft_of_colRestrict_chart hωm hωd hω'0 hω'm f hf0 hf1
    hpart A π hπ R hR hRG S hS hV hvG hc hNP
  set P := fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
    (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) * cutoffDiagonal (f k)
  set T := fun k ↦ cutoffDiagonal (f k) * chartInverse (π k)
    (localOfRefCol (S k) ((π k).toMatrix * A * (π k).symm.toMatrix) (R k)) *
      ⁅A, cutoffDiagonal (f k)⁆
  have hrK : 1 ≤ r ^ K := one_le_pow₀ hr
  have hq : (N : ℝ≥0) * (c * (2 * G)) ≤ 1 / 2 :=
    (le_mul_of_one_le_left zero_le hrK).trans hrq
  have hq1 : (N : ℝ≥0) * (c * (2 * G)) < 1 := hq.trans_lt (by norm_num)
  obtain ⟨hU, hsum, -⟩ := isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm hω0 hωm hSA hPm hTm
    hq1
  have hpq : r ^ K * ((N : ℝ≥0) * (c * (2 * G))) < 1 := hrq.trans_lt (by norm_num)
  refine ⟨hU, fun Z ↦ ?_, ?_⟩
  · refine (weightedRowNorm_polymerKernelLeft_le hω0 hωm hsupp P T hPm hTm hr hpq Z).trans ?_
    have hden : (1 : ℝ≥0) / 2 ≤ 1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hpq.le]
      have := NNReal.coe_le_coe.2 hrq
      push_cast at this ⊢
      linarith
    rw [← NNReal.coe_le_coe]
    have hrZ : (0 : ℝ) < (r : ℝ) ^ #Z := pow_pos (by
      have := NNReal.coe_le_coe.2 hr
      push_cast at this
      linarith) _
    rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_pow, div_le_div_iff_of_pos_right hrZ]
    have hden' : (1 : ℝ) / 2 ≤ ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ) := by
      exact_mod_cast hden
    have hnum : (0 : ℝ) ≤ (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hrK0 : (0 : ℝ) ≤ (r : ℝ) ^ K := pow_nonneg (NNReal.coe_nonneg _) _
    calc (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) /
          ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ))
        ≤ (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) / (1 / 2)) := by
          gcongr
      _ = 2 * (r : ℝ) ^ K * (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := by ring
  · rw [sum_polymerKernelLeft hω0 hωm supp P T hPm hTm hq1]
    exact hsum.tsum_eq

end Parametrix

section Holder

/-- **Extension by a chart does not increase weighted row norms** of rectangular matrices: if
`ω r b ≤ ω' r y` whenever `π y = b`, then `‖M π.toMatrix‖_ω ≤ ‖M‖_ω'`. -/
theorem weightedRowNorm_mul_toMatrix_le {l m m' : Type*} [Fintype l] [Fintype m] [Fintype m']
    [DecidableEq m] (π : m' ≃. m) (M : Matrix l m' ℂ) {ω : l → m → ℝ≥0} {ω' : l → m' → ℝ≥0}
    (hω : ∀ r y b, π y = some b → ω r b ≤ ω' r y) :
    weightedRowNorm ω (M * π.toMatrix) ≤ weightedRowNorm ω' M := by
  refine weightedRowNorm_le_iff.2 fun r ↦ ?_
  have hentry : ∀ b, ω r b * ‖(M * π.toMatrix : Matrix l m ℂ) r b‖₊ ≤
      ∑ y, if π y = some b then ω' r y * ‖M r y‖₊ else 0 := fun b ↦ by
    rw [mul_toMatrix_apply]
    rcases hb : π.symm b with - | y
    · simp
    · have hy : π y = some b := (eq_some_iff π).1 hb
      calc ω r b * ‖M r y‖₊ ≤ ω' r y * ‖M r y‖₊ :=
            mul_le_mul_of_nonneg_right (hω r y b hy) zero_le
        _ = if π y = some b then ω' r y * ‖M r y‖₊ else 0 := by simp [hy]
        _ ≤ _ := Finset.single_le_sum (f := fun y ↦ if π y = some b then ω' r y * ‖M r y‖₊ else 0)
            (fun _ _ ↦ zero_le) (mem_univ y)
  calc ∑ b, ω r b * ‖(M * π.toMatrix : Matrix l m ℂ) r b‖₊
      ≤ ∑ b, ∑ y, if π y = some b then ω' r y * ‖M r y‖₊ else 0 := sum_le_sum fun b _ ↦ hentry b
    _ = ∑ y, ∑ b, if π y = some b then ω' r y * ‖M r y‖₊ else 0 := Finset.sum_comm
    _ ≤ ∑ y, ω' r y * ‖M r y‖₊ := sum_le_sum fun y _ ↦ by
        rcases π y with - | b
        · simp
        · simp
    _ ≤ weightedRowNorm ω' M := sum_le_weightedRowNorm r

/-- **The Hölder quotient restricted along a chart**: if `π` maps the lifts `(fst' q, σ)` and
`(snd' q, σ)` to `(fst q, σ)` and `(snd q, σ)`, the Hölder quotient restricted along `π` is the
Hölder quotient of the lifts. -/
theorem holderQuotient_mul_toMatrix_symm {Q V V' s : Type*} [Fintype V] [Fintype s]
    [DecidableEq V] [DecidableEq V'] [DecidableEq s] (π : (V' × s) ≃. (V × s))
    (fst snd : Q → V) (fst' snd' : Q → V') (D : Q → ℝ) (U : Q → ℂ)
    (hfst : ∀ q σ, π (fst' q, σ) = some (fst q, σ))
    (hsnd : ∀ q σ, π (snd' q, σ) = some (snd q, σ)) :
    holderQuotient (s := s) fst snd D U * π.symm.toMatrix =
      holderQuotient (s := s) fst' snd' D U := by
  ext r y
  rw [PEquiv.mul_toMatrix_apply, PEquiv.symm_symm, holderQuotient_apply_of_scalar]
  rcases hy : π y with - | b
  · have h1 : y ≠ (snd' r.1, r.2) := fun h ↦ by
      rw [h, hsnd] at hy
      exact Option.some_ne_none _ hy
    have h2 : y ≠ (fst' r.1, r.2) := fun h ↦ by
      rw [h, hfst] at hy
      exact Option.some_ne_none _ hy
    simp [h1, h2]
  · have e1 : b = (snd r.1, r.2) ↔ y = (snd' r.1, r.2) :=
      ⟨fun h ↦ π.inj (h ▸ hy) (hsnd r.1 r.2), fun h ↦ by
        rw [h, hsnd] at hy
        exact (Option.some_inj.1 hy).symm⟩
    have e2 : b = (fst r.1, r.2) ↔ y = (fst' r.1, r.2) :=
      ⟨fun h ↦ π.inj (h ▸ hy) (hfst r.1 r.2), fun h ↦ by
        rw [h, hfst] at hy
        exact (Option.some_inj.1 hy).symm⟩
    dsimp only
    rw [holderQuotient_apply_of_scalar]
    simp only [e1, e2]

end Holder

end Matrix
