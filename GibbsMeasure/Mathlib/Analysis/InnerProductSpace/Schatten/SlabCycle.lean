/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Powers
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Positive

/-!
# Traces of slab cycles: Hölder with a closing, folds and their monotonicity

The transfer-matrix trace of a torus cut along a chain is a trace `tr (U Y_0 ⋯ Y_{n-1})` of slab
operators `Y_j` on one Hilbert space, closed by a bounded operator `U` (the closing translation and
the fermion parity). The mirror spaces of the cuts may be different pieces of the one space (the
site-plane and link-plane collars of an alternating chain); the statements below need no block
structure.

* `enorm_tsum_inner_mul_prod_ofFn_le` (**the cycle Hölder inequality with a closing**, the
  equal-exponent case `s_j = n` of [LP1] `eq:slab-schatten-holder`, the case LP1 applies in the
  proof of `prop:slab-fold-holder`): `|tr (U ∏_j Y_j)| ≤ ‖U‖ ∏_j ‖Y_j‖_n`, `n` the number of
  factors. Unequal exponents `∑_j 1/s_j = 1` are not stated here.
* `enorm_tsum_inner_mul_prod_ofFn_pow_le`, its root-free form with the folds,
  `|tr (U ∏_j Y_j)|^{2N} ≤ ‖U‖^{2N} ∏_j tr ((Y_j† Y_j)^N)` for `2N` compact factors and every
  bounded `U`; `enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one`, the same for a contraction
  `U` without the factor `‖U‖^{2N}`.
* `enorm_tsum_inner_mul_prod_ofFn_comp_comp_le` (**the cycle Hölder inequality for a word of
  pairs**): `|tr (U ∏_j A_j Y_j A'_j Y'_j)| ≤ ‖U‖ ∏_j ‖A_j‖ ‖A'_j‖ ∏_j ‖Y_j‖_{2n} ‖Y'_j‖_{2n}` for
  bounded letters `A`, `A'`; `enorm_tsum_inner_mul_prod_ofFn_comp_adjoint_pow_le`, its root-free
  form for the cycle `∏_j A_j T_j A'_j T_{σ j}†` of compact `T_j` and a permutation `σ`,
  `|tr|^n ≤ (‖U‖ ∏_j ‖A_j‖ ‖A'_j‖)^n ∏_j tr ((T_j† T_j)^n)` (the operator bound of [LP1]
  `eq:diag-mixed-trace` in the proof of `prop:diag-coordinate-insertions`, `T_j = K_j^{1/2} M_0`,
  `A_j = B_j`, `A'_j = u_j`, `σ j = j - 1`); `enorm_tsum_inner_mul_prod_ofFn_adjoint_mul_mul_le`,
  one compact `R`: `|tr (U ∏_a R† X_a R)| ≤ ‖U‖ ∏_a ‖X_a‖ tr ((R† R)^n)` (`R = T^{1/2}`, `T ≥ 0`).
  `enorm_tsum_inner_mul_adjoint_mul_apply_le`, one factor and no compactness:
  `|tr (U R† R)| ≤ ‖U‖ ∑ᵢ ‖R eᵢ‖²`; `enorm_tsum_inner_prod_ofFn_two_le`, its use for the cycle of
  two slabs closed at a link plane, `|tr (U T'₀† T'₀)| ≤ tr (T'₀† T'₀)` for a contraction `U`
  ([LP1] `prop:slab-fold-holder` at a link plane).
  The identification of the operator traces with the chamber functional is not in this file.
* `prod_ofFn_conj_eq` (**the telescoping of a fold**, operator algebra only): in a monoid, the
  list factor `s < k` is `T^{k-s} x T^{-(k-1-s)}`, LP1's reflected pair `s' = k-1-s` translated by
  `s'v` (`V_{(s'+1)v} Y⋆Y V_{s'v}⁻¹`, `T = V_v`, the pair `k - 1` leftmost), and the list
  multiplies to `T^k x^k`.
* `tsum_inner_fold_eq` (the operator side of [LP1] `eq:slab-fold-holder`, first line): the fold
  word closed by `T^{-k}` has the trace of `(Y⋆ Y)^k`. LP1's partition-function side
  `Z_{𝕋⁰}[fold G] = ‖𝔖[G]‖_{2k}^{2k}` also needs the trace formula `eq:slab-trace` and the
  operator rules `eq:slab-operator-rules`, which are not in this file.
* `hasSum_inner_adjoint_comp_pow_apply`: the fold trace is the nonnegative real
  `‖Y‖_{2k}^{2k}` (`tsum_enorm_inner_adjoint_comp_pow_apply_eq`).
* `tsum_enorm_inner_adjoint_mul_pow_mul_le` (**the fold bound across the number of slabs**, one
  direction and one operator): `tr ((Y⋆ Y)^{Nk}) ≤ (tr ((Y⋆ Y)^N))^k`, from
  `‖Y‖_{2Nk} ≤ ‖Y‖_{2N}`. [VT] `eq:transfer-fold-upper`,
  `Z_{(s,s,s)}(O) ≤ Z_{(s₀,s₀,s₀)}(O)^{r³}`, applies such a step successively in the three
  directions, with a different transfer operator in each; that iteration is not in this file.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `eq:slab-schatten-holder`, `eq:slab-fold-holder`, `eq:slab-operator-rules`.
* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-trace`, `eq:transfer-fold-upper`.
-/

@[expose] public section

open Filter Topology Finset ENNReal
open scoped InnerProduct InnerProductSpace

/-! ### The telescoping of a fold -/

/-- **The telescoping of a fold**: in a monoid, for a unit `u`,
`∏_{s < k} u^{k-s} x u^{-(k-1-s)} = u^k x^k` (the factors listed from `s = 0`). -/
theorem prod_ofFn_conj_eq {M : Type*} [Monoid M] (u : Mˣ) (x : M) (k : ℕ) :
    (List.ofFn fun s : Fin k ↦ ((u ^ (k - s.val) : Mˣ) : M) * x *
      ((u⁻¹ ^ (k - 1 - s.val) : Mˣ) : M)).prod = ((u ^ k : Mˣ) : M) * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have e : (List.ofFn fun s : Fin k ↦ ((u ^ (k + 1 - (Fin.succ s).val) : Mˣ) : M) * x *
        ((u⁻¹ ^ (k + 1 - 1 - (Fin.succ s).val) : Mˣ) : M)) =
        List.ofFn fun s : Fin k ↦ ((u ^ (k - s.val) : Mˣ) : M) * x *
          ((u⁻¹ ^ (k - 1 - s.val) : Mˣ) : M) := by
      refine congrArg List.ofFn (funext fun s ↦ ?_)
      rw [Fin.val_succ, show k + 1 - (s.val + 1) = k - s.val by omega,
        show k + 1 - 1 - (s.val + 1) = k - 1 - s.val by omega]
    rw [e, ih, Fin.val_zero, Nat.sub_zero, show k + 1 - 1 - 0 = k by omega]
    calc ((u ^ (k + 1) : Mˣ) : M) * x * ((u⁻¹ ^ k : Mˣ) : M) * (((u ^ k : Mˣ) : M) * x ^ k)
        = ((u ^ (k + 1) : Mˣ) : M) * x * (((u⁻¹ ^ k : Mˣ) : M) * ((u ^ k : Mˣ) : M)) * x ^ k := by
          simp only [mul_assoc]
      _ = ((u ^ (k + 1) : Mˣ) : M) * x ^ (k + 1) := by
          rw [← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, mul_one, mul_assoc,
            ← pow_succ']

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The cycle Hölder inequality with a closing** (the equal-exponent case of [LP1]
`eq:slab-schatten-holder`): for `n ≥ 1` operators `Y_j` and a bounded `U`,
`|tr (U Y_0 ⋯ Y_{n-1})| ≤ ‖U‖ ∏_j ‖Y_j‖_n`, in every Hilbert basis. -/
theorem enorm_tsum_inner_mul_prod_ofFn_le {ι : Type*} (b : HilbertBasis ι ℂ E) {n : ℕ}
    (hn : n ≠ 0) (U : E →L[ℂ] E) (Y : Fin n → E →L[ℂ] E) :
    ‖∑' i, ⟪b i, (U * (List.ofFn Y).prod) (b i)⟫_ℂ‖ₑ ≤
      ENNReal.ofReal ‖U‖ * ∏ j, (Y j).eSchattenNorm n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine enorm_tsum_le_tsum_enorm.trans ((tsum_enorm_inner_apply_le_eSchattenNorm_one b _).trans ?_)
  rw [mul_def]
  refine (eSchattenNorm_comp_le_norm_mul one_pos U _).trans (mul_le_mul_right
    (eSchattenNorm_prod_ofFn_le Y (p := fun _ ↦ ((k + 1 : ℕ) : ℝ)) (fun _ ↦ hn0) ?_) _)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_one]
  field_simp

/-- **The cycle Hölder inequality with the folds**: for `2N` compact operators `Y_j` and a
bounded `U`, `|tr (U ∏_j Y_j)|^{2N} ≤ ‖U‖^{2N} ∏_j tr ((Y_j† Y_j)^N)`. -/
theorem enorm_tsum_inner_mul_prod_ofFn_pow_le {ι : Type*} (b : HilbertBasis ι ℂ E) {N : ℕ}
    (hN : N ≠ 0) (U : E →L[ℂ] E) (Y : Fin (2 * N) → E →L[ℂ] E)
    (hY : ∀ j, Tendsto (Y j).approximationNumber atTop (𝓝 0)) :
    ‖∑' i, ⟪b i, (U * (List.ofFn Y).prod) (b i)⟫_ℂ‖ₑ ^ (2 * N) ≤
      ENNReal.ofReal ‖U‖ ^ (2 * N) * ∏ j, ∑' i, ‖⟪b i, (((Y j)† * Y j) ^ N) (b i)⟫_ℂ‖ₑ := by
  simp only [mul_def, tsum_enorm_inner_adjoint_comp_pow_apply_eq b (hY _) hN]
  have h := enorm_tsum_inner_mul_prod_ofFn_le b (by omega : 2 * N ≠ 0) U Y
  refine (pow_le_pow_left₀ zero_le h (2 * N)).trans_eq ?_
  rw [mul_pow, ← prod_pow]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.rpow_natCast]
  push_cast
  rfl

/-- **The cycle Hölder inequality with the folds for a contraction**: for `2N` compact operators
`Y_j` and `‖U‖ ≤ 1`, `|tr (U ∏_j Y_j)|^{2N} ≤ ∏_j tr ((Y_j† Y_j)^N)`. -/
theorem enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one {ι : Type*}
    (b : HilbertBasis ι ℂ E) {N : ℕ} (hN : N ≠ 0) {U : E →L[ℂ] E} (hU : ‖U‖ ≤ 1)
    (Y : Fin (2 * N) → E →L[ℂ] E) (hY : ∀ j, Tendsto (Y j).approximationNumber atTop (𝓝 0)) :
    ‖∑' i, ⟪b i, (U * (List.ofFn Y).prod) (b i)⟫_ℂ‖ₑ ^ (2 * N) ≤
      ∏ j, ∑' i, ‖⟪b i, (((Y j)† * Y j) ^ N) (b i)⟫_ℂ‖ₑ :=
  (enorm_tsum_inner_mul_prod_ofFn_pow_le b hN U Y hY).trans
    (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 hU)))

/-- **The cycle Hölder inequality for a word of pairs**: for `n ≥ 1` pairs `A_j Y_j A'_j Y'_j`
with bounded letters `A_j`, `A'_j`, `2n` factors `Y_j`, `Y'_j` and a bounded closing `U`,
`|tr (U ∏_j A_j Y_j A'_j Y'_j)| ≤ ‖U‖ ∏_j ‖A_j‖ ‖A'_j‖ ∏_j ‖Y_j‖_{2n} ‖Y'_j‖_{2n}`. -/
theorem enorm_tsum_inner_mul_prod_ofFn_comp_comp_le {ι : Type*} (b : HilbertBasis ι ℂ E) {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hn : n ≠ 0) (U : E →L[ℂ] E) (A : Fin n → E →L[ℂ] E)
    (Y : Fin n → F →L[ℂ] E) (A' : Fin n → F →L[ℂ] F) (Y' : Fin n → E →L[ℂ] F) :
    ‖∑' i, ⟪b i, (U * (List.ofFn fun j ↦ (A j ∘L Y j) ∘L (A' j ∘L Y' j)).prod) (b i)⟫_ℂ‖ₑ ≤
      ENNReal.ofReal ‖U‖ * (∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖A' j‖)) *
        ∏ j, ((Y j).eSchattenNorm (2 * n) * (Y' j).eSchattenNorm (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have htriple : (2 * n : ℝ).HolderTriple (2 * n) n :=
    ⟨by field_simp; ring, by positivity, by positivity⟩
  refine (enorm_tsum_inner_mul_prod_ofFn_le b hn U _).trans ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ ?_) _
  refine (eSchattenNorm_comp_le htriple _ _).trans ?_
  calc _ ≤ (ENNReal.ofReal ‖A j‖ * (Y j).eSchattenNorm (2 * n)) *
        (ENNReal.ofReal ‖A' j‖ * (Y' j).eSchattenNorm (2 * n)) :=
      mul_le_mul' (eSchattenNorm_comp_le_norm_mul (by positivity) _ _)
        (eSchattenNorm_comp_le_norm_mul (by positivity) _ _)
    _ = _ := by ring

/-- Square-operator form of `enorm_tsum_inner_mul_prod_ofFn_comp_comp_le`. -/
theorem enorm_tsum_inner_mul_prod_ofFn_mul_mul_le {ι : Type*} (b : HilbertBasis ι ℂ E) {n : ℕ}
    (hn : n ≠ 0) (U : E →L[ℂ] E) (A Y A' Y' : Fin n → E →L[ℂ] E) :
    ‖∑' i, ⟪b i, (U * (List.ofFn fun j ↦ A j * Y j * (A' j * Y' j)).prod) (b i)⟫_ℂ‖ₑ ≤
      ENNReal.ofReal ‖U‖ * (∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖A' j‖)) *
        ∏ j, ((Y j).eSchattenNorm (2 * n) * (Y' j).eSchattenNorm (2 * n)) :=
  enorm_tsum_inner_mul_prod_ofFn_comp_comp_le b hn U A Y A' Y'

/-- A rectangular cycle with a permutation of the adjoints has one squared
Schatten norm per transfer. The two families of bounded letters act on its two
Hilbert spaces. -/
theorem enorm_tsum_inner_mul_prod_ofFn_mul_adjoint_le {ι : Type*} (b : HilbertBasis ι ℂ E)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n : ℕ} (hn : n ≠ 0) (U : E →L[ℂ] E) (A : Fin n → E →L[ℂ] E)
    (A' : Fin n → F →L[ℂ] F) (T : Fin n → F →L[ℂ] E) (σ : Equiv.Perm (Fin n)) :
    ‖∑' i, ⟪b i, (U * (List.ofFn fun j ↦
      (A j ∘L T j) ∘L (A' j ∘L (T (σ j))†)).prod) (b i)⟫_ℂ‖ₑ ≤
      ENNReal.ofReal ‖U‖ * (∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖A' j‖)) *
        ∏ j, (T j).eSchattenNorm (2 * n) ^ 2 := by
  have h := enorm_tsum_inner_mul_prod_ofFn_comp_comp_le b hn U A T A' fun j ↦ (T (σ j))†
  simp only [eSchattenNorm_adjoint] at h
  rw [Finset.prod_mul_distrib (f := fun j ↦ (T j).eSchattenNorm (2 * n)),
    Equiv.prod_comp σ fun j ↦ (T j).eSchattenNorm (2 * n)] at h
  simpa only [pow_two, Finset.prod_mul_distrib] using h

/-- **The trace of a cycle of sandwiched letters**, root-free: for compact rectangular
`T_j : F → E`, the trace on `E` is bounded by positive Gram moments traced on `F`. -/
theorem enorm_tsum_inner_mul_prod_ofFn_comp_adjoint_pow_le {ι : Type*} (b : HilbertBasis ι ℂ E)
    {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (c : HilbertBasis κ ℂ F) {n : ℕ} (hn : n ≠ 0) (U : E →L[ℂ] E)
    (A : Fin n → E →L[ℂ] E) (A' : Fin n → F →L[ℂ] F) (T : Fin n → F →L[ℂ] E)
    (σ : Equiv.Perm (Fin n)) (hT : ∀ j, Tendsto (T j).approximationNumber atTop (𝓝 0)) :
    ‖∑' i, ⟪b i, (U * (List.ofFn fun j ↦
      (A j ∘L T j) ∘L (A' j ∘L (T (σ j))†)).prod) (b i)⟫_ℂ‖ₑ ^ n ≤
      (ENNReal.ofReal ‖U‖ * ∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖A' j‖)) ^ n *
        ∏ j, ∑' i, ‖⟪c i, (((T j)† ∘L T j) ^ n) (c i)⟫_ℂ‖ₑ := by
  have h := enorm_tsum_inner_mul_prod_ofFn_mul_adjoint_le b hn U A A' T σ
  refine (pow_le_pow_left₀ zero_le h n).trans_eq ?_
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, tsum_enorm_inner_adjoint_comp_pow_apply_eq c (hT j) hn,
    ENNReal.rpow_natCast]

/-- Square-operator form of `enorm_tsum_inner_mul_prod_ofFn_comp_adjoint_pow_le`. -/
theorem enorm_tsum_inner_mul_prod_ofFn_mul_adjoint_pow_le {ι : Type*} (b : HilbertBasis ι ℂ E)
    {n : ℕ} (hn : n ≠ 0) (U : E →L[ℂ] E) (A A' T : Fin n → E →L[ℂ] E)
    (σ : Equiv.Perm (Fin n)) (hT : ∀ j, Tendsto (T j).approximationNumber atTop (𝓝 0)) :
    ‖∑' i, ⟪b i, (U * (List.ofFn fun j ↦ A j * T j * (A' j * (T (σ j))†)).prod) (b i)⟫_ℂ‖ₑ ^
        n ≤
      (ENNReal.ofReal ‖U‖ * ∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖A' j‖)) ^ n *
        ∏ j, ∑' i, ‖⟪b i, (((T j)† * T j) ^ n) (b i)⟫_ℂ‖ₑ :=
  enorm_tsum_inner_mul_prod_ofFn_comp_adjoint_pow_le b b hn U A A' T σ hT

/-- The trace of a cycle of rectangular positive sandwiches has one squared
Schatten norm per transfer, with bounded letters on both Hilbert spaces. -/
theorem enorm_tsum_inner_prod_ofFn_adjoint_comp_comp_le {ι : Type*}
    (b : HilbertBasis ι ℂ E) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {n : ℕ} (hn : n ≠ 0)
    (T : Fin n → E →L[ℂ] F) (A : Fin n → F →L[ℂ] F) (U : Fin n → E →L[ℂ] E) :
    ‖∑' i, ⟪b i, (List.ofFn fun j ↦ (T j)† ∘L A j ∘L T j ∘L U j).prod (b i)⟫_ℂ‖ₑ ≤
      (∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖U j‖)) *
        ∏ j, (T j).eSchattenNorm (2 * n) ^ 2 := by
  have hp : 0 < (2 * n : ℝ) := by
    have : 0 < n := Nat.pos_of_ne_zero hn
    positivity
  have h := enorm_tsum_inner_mul_prod_ofFn_comp_comp_le b hn (1 : E →L[ℂ] E)
    (fun _ ↦ 1) (fun j ↦ (T j)†) A (fun j ↦ T j ∘L U j)
  simp only [one_mul, eSchattenNorm_adjoint, comp_assoc] at h
  have h1 : ENNReal.ofReal ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
    ENNReal.ofReal_le_one.2 norm_id_le
  have hletters : ENNReal.ofReal ‖(1 : E →L[ℂ] E)‖ *
      (∏ j, ENNReal.ofReal ‖(1 : E →L[ℂ] E)‖ * ENNReal.ofReal ‖A j‖) ≤
        ∏ j, ENNReal.ofReal ‖A j‖ :=
    (mul_le_mul_right (Finset.prod_le_prod fun _ _ ↦
      mul_le_of_le_one_left zero_le h1) _).trans (mul_le_of_le_one_left zero_le h1)
  refine h.trans ((mul_le_mul' hletters (Finset.prod_le_prod fun j _ ↦
    mul_le_mul_right (eSchattenNorm_comp_le_mul_norm hp (T j) (U j)) _)).trans_eq ?_)
  simp only [Finset.prod_mul_distrib, pow_two]
  ring

/-- Real Schatten form of the rectangular positive-sandwich cycle bound. -/
theorem norm_tsum_inner_prod_ofFn_adjoint_comp_comp_le {ι : Type*}
    (b : HilbertBasis ι ℂ E) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {n : ℕ} (hn : n ≠ 0)
    (T : Fin n → E →L[ℂ] F) (A : Fin n → F →L[ℂ] F) (U : Fin n → E →L[ℂ] E)
    (hT : ∀ j, (T j).IsSchatten (2 * n)) :
    ‖∑' i, ⟪b i, (List.ofFn fun j ↦ (T j)† ∘L A j ∘L T j ∘L U j).prod (b i)⟫_ℂ‖ ≤
      (∏ j, (‖A j‖ * ‖U j‖)) * ∏ j, (T j).schattenNorm (2 * n) ^ 2 := by
  have h := enorm_tsum_inner_prod_ofFn_adjoint_comp_comp_le b hn T A U
  rw [← ofReal_norm] at h
  have hfin : (∏ j, (ENNReal.ofReal ‖A j‖ * ENNReal.ofReal ‖U j‖)) *
      ∏ j, (T j).eSchattenNorm (2 * n) ^ 2 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun j _ ↦ ENNReal.pow_ne_top (hT j))
  have hr := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (norm_nonneg _), schattenNorm] using hr

/-- **The trace of a sandwiched cycle** (one compact `R`, [LP1] the bound of the proof of
`prop:diag-coordinate-insertions` for `R = T^{1/2}`, `T ≥ 0`): for bounded `X_a` and `U`,
`|tr (U ∏_a R† X_a R)| ≤ ‖U‖ ∏_a ‖X_a‖ tr ((R† R)^n)`. -/
theorem enorm_tsum_inner_mul_prod_ofFn_adjoint_mul_mul_le {ι : Type*} (b : HilbertBasis ι ℂ E)
    {n : ℕ} (hn : n ≠ 0) (U : E →L[ℂ] E) (X : Fin n → E →L[ℂ] E) {R : E →L[ℂ] E}
    (hR : Tendsto R.approximationNumber atTop (𝓝 0)) :
    ‖∑' i, ⟪b i, (U * (List.ofFn fun a ↦ R† * (X a * R)).prod) (b i)⟫_ℂ‖ₑ ≤
      ENNReal.ofReal ‖U‖ * (∏ a, ENNReal.ofReal ‖X a‖) *
        ∑' i, ‖⟪b i, ((R† * R) ^ n) (b i)⟫_ℂ‖ₑ := by
  have h := enorm_tsum_inner_mul_prod_ofFn_comp_comp_le b hn U (fun _ ↦ 1) (fun _ ↦ R†) X
    fun _ ↦ R
  simp only [eSchattenNorm_adjoint] at h
  refine h.trans (mul_le_mul' (mul_le_mul_right (Finset.prod_le_prod fun a _ ↦ ?_) _)
    (le_of_eq ?_))
  · exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le)
  · simp only [mul_def]
    rw [tsum_enorm_inner_adjoint_comp_pow_apply_eq b hR hn, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_two, ← pow_mul, ENNReal.rpow_natCast]

/-- **The trace of a fold of one factor closed by a bounded operator**, with no compactness:
`|tr (U R† R)| ≤ ‖U‖ ∑ᵢ ‖R eᵢ‖²` (Cauchy–Schwarz for the trace pairing,
`‖(U R†)† eᵢ‖ = ‖R U† eᵢ‖`, and `∑ᵢ ‖R U† eᵢ‖² ≤ ‖U‖² ∑ᵢ ‖R eᵢ‖²`). -/
theorem enorm_tsum_inner_mul_adjoint_mul_apply_le {ι : Type*} (b : HilbertBasis ι ℂ E)
    (U R : E →L[ℂ] E) :
    ‖∑' i, ⟪b i, (U * (R† * R)) (b i)⟫_ℂ‖ₑ ≤ ENNReal.ofReal ‖U‖ * ∑' i, ‖R (b i)‖ₑ ^ 2 := by
  have h := enorm_tsum_inner_comp_apply_sq_le (U ∘L adjoint R) R b
  rw [adjoint_comp, adjoint_adjoint, comp_assoc] at h
  have h2 := tsum_enorm_apply_comp_sq_le R (adjoint U) b b
  rw [(adjoint (𝕜 := ℂ) (E := E) (F := E)).enorm_map U, ← ofReal_norm] at h2
  refine (ENNReal.rpow_le_rpow_iff two_pos).1 ?_
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
  refine h.trans ?_
  rw [pow_two (∑' i, ‖R (b i)‖ₑ ^ 2), ← mul_assoc]
  exact mul_le_mul_left h2 _

/-- **The cycle of two slab operators closed at a link plane** (the chain site → link → site of
[LP1] `prop:slab-fold-holder` at a link plane): if `T₁ = U T'₀†` with `‖U‖ ≤ 1`, `T₀ = T'₀`,
`T'₁ = T'₀†` and `T'₀` is Hilbert–Schmidt, then `|tr (T₁ T₀)| ≤ |tr (T'₁ T'₀)|`, the right side
being `∑ᵢ ‖T'₀ eᵢ‖²`. -/
theorem enorm_tsum_inner_prod_ofFn_two_le {ι : Type*} (b : HilbertBasis ι ℂ E)
    {T T' : Fin (0 + 2) → E →L[ℂ] E} {U : E →L[ℂ] E} (hU : ‖U‖ ≤ 1) (h1 : T 1 = U * (T' 0)†)
    (h0 : T 0 = T' 0) (h1' : T' 1 = (T' 0)†) (hT : ∑' i, ‖T' 0 (b i)‖ₑ ^ 2 ≠ ∞) :
    ‖∑' i, ⟪b i, (List.ofFn fun l : Fin (0 + 2) ↦ T l.rev).prod (b i)⟫_ℂ‖ₑ ≤
      ‖∑' i, ⟪b i, (List.ofFn fun l : Fin (0 + 2) ↦ T' l.rev).prod (b i)⟫_ℂ‖ₑ := by
  have hprod (S : Fin (0 + 2) → E →L[ℂ] E) :
      (List.ofFn fun l : Fin (0 + 2) ↦ S l.rev).prod = S 1 * S 0 := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    rfl
  rw [hprod, hprod, h1, h0, h1', mul_assoc]
  exact le_of_le_of_eq ((enorm_tsum_inner_mul_adjoint_mul_apply_le b U _).trans
    (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hU)))
    (enorm_tsum_inner_adjoint_comp_apply b hT).symm

/-- **The trace of a closed fold word** (the operator side of [LP1] `eq:slab-fold-holder`,
first line): the fold word `∏_{s<k} T^{k-s} Y⋆Y T^{-(k-1-s)}` closed by `T^{-k}` has the trace of
`(Y⋆ Y)^k`. The identification with the folded partition function is not part of this
statement. -/
theorem tsum_inner_fold_eq {ι : Type*} (b : HilbertBasis ι ℂ E) (T : (E →L[ℂ] E)ˣ)
    (Y : E →L[ℂ] E) (k : ℕ) :
    ∑' i, ⟪b i, (((T⁻¹ ^ k : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
        (List.ofFn fun s : Fin k ↦ ((T ^ (k - s.val) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) *
          (Y† * Y) * ((T⁻¹ ^ (k - 1 - s.val) : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)).prod) (b i)⟫_ℂ =
      ∑' i, ⟪b i, ((Y† * Y) ^ k) (b i)⟫_ℂ := by
  rw [prod_ofFn_conj_eq, ← mul_assoc, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one,
    one_mul]

/-- **The fold trace is the nonnegative real `‖Y‖_{2k}^{2k}`**: `tr ((Y⋆ Y)^k)` has sum the real
`(∑ |⟪b i, (Y⋆ Y)^k b i⟫|).toReal` when it is finite. -/
theorem hasSum_inner_adjoint_comp_pow_apply {ι : Type*} (b : HilbertBasis ι ℂ E)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Y : E →L[ℂ] F)
    (k : ℕ) (h : ∑' i, ‖⟪b i, ((Y† ∘L Y) ^ k) (b i)⟫_ℂ‖ₑ ≠ ⊤) :
    HasSum (fun i ↦ ⟪b i, ((Y† ∘L Y) ^ k) (b i)⟫_ℂ)
      ((∑' i, ‖⟪b i, ((Y† ∘L Y) ^ k) (b i)⟫_ℂ‖ₑ).toReal : ℂ) :=
  hasSum_inner_apply_of_nonneg b
    (CStarAlgebra.pow_nonneg _ k
      (nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self Y))) h

/-- Square-operator form of `hasSum_inner_adjoint_comp_pow_apply`. -/
theorem hasSum_inner_adjoint_mul_pow_apply {ι : Type*} (b : HilbertBasis ι ℂ E) (Y : E →L[ℂ] E)
    (k : ℕ) (h : ∑' i, ‖⟪b i, ((Y† * Y) ^ k) (b i)⟫_ℂ‖ₑ ≠ ⊤) :
    HasSum (fun i ↦ ⟪b i, ((Y† * Y) ^ k) (b i)⟫_ℂ)
      ((∑' i, ‖⟪b i, ((Y† * Y) ^ k) (b i)⟫_ℂ‖ₑ).toReal : ℂ) :=
  hasSum_inner_adjoint_comp_pow_apply b Y k h

/-- **The fold bound across the number of slabs**, one direction and one operator (one step of
[VT] `eq:transfer-fold-upper`): `tr ((Y⋆ Y)^{Nk}) ≤ (tr ((Y⋆ Y)^N))^k` for compact `Y` and
`N, k ≥ 1`, from `‖Y‖_{2Nk} ≤ ‖Y‖_{2N}`. -/
theorem tsum_enorm_inner_adjoint_mul_pow_mul_le {ι : Type*} (b : HilbertBasis ι ℂ E)
    {Y : E →L[ℂ] E} (hY : Tendsto Y.approximationNumber atTop (𝓝 0)) {N k : ℕ} (hN : N ≠ 0)
    (hk : k ≠ 0) :
    ∑' i, ‖⟪b i, ((Y† * Y) ^ (N * k)) (b i)⟫_ℂ‖ₑ ≤
      (∑' i, ‖⟪b i, ((Y† * Y) ^ N) (b i)⟫_ℂ‖ₑ) ^ k := by
  simp only [mul_def]
  rw [tsum_enorm_inner_adjoint_comp_pow_apply_eq b hY (Nat.mul_ne_zero hN hk),
    tsum_enorm_inner_adjoint_comp_pow_apply_eq b hY hN, ← ENNReal.rpow_natCast _ k,
    ← ENNReal.rpow_mul]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hle : Y.eSchattenNorm (2 * ((N * k : ℕ) : ℝ)) ≤ Y.eSchattenNorm (2 * (N : ℝ)) := by
    refine eSchattenNorm_le_eSchattenNorm_of_le (by have := Nat.pos_of_ne_zero hN; positivity)
      ?_ Y
    push_cast
    have : (0 : ℝ) ≤ N := by positivity
    nlinarith
  calc Y.eSchattenNorm (2 * ((N * k : ℕ) : ℝ)) ^ ((2 * (N * k) : ℕ) : ℝ)
      ≤ Y.eSchattenNorm (2 * (N : ℝ)) ^ ((2 * (N * k) : ℕ) : ℝ) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = Y.eSchattenNorm (2 * (N : ℝ)) ^ (((2 * N : ℕ) : ℝ) * (k : ℝ)) := by
        congr 1
        push_cast
        ring

end ContinuousLinearMap
