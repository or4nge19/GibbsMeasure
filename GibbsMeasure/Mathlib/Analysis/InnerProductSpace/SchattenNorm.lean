/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SingularValues
public import GibbsMeasure.Mathlib.Analysis.MeanInequalities.Majorization
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.MeanInequalities

/-!
# Schatten norms of linear maps between finite-dimensional inner product spaces

The **Schatten `p`-norm** of `T : E →ₗ[𝕜] F` is the `ℓᵖ` norm of its singular values,
`‖T‖_p = (∑ᵢ sᵢ(T)ᵖ)^{1/p}` (`LinearMap.schattenNorm`). In finite dimension every operator is in
every Schatten class, so the class itself carries no information; the content is in the norm
inequalities, which are the finite-dimensional forms of the Schatten-ideal facts used for traces
of products of propagators.

## Main results

* `LinearMap.schattenNorm_comp_le` (**Hölder**): for `p⁻¹ + q⁻¹ = r⁻¹`,
  `‖A ∘ B‖_r ≤ ‖A‖_p ‖B‖_q`. Horn's inequality `LinearMap.prod_singularValues_comp_le` and weak
  log-majorization `Finset.sum_range_rpow_le_of_prod_range_le` give
  `∑ sᵢ(A ∘ B)ʳ ≤ ∑ (sᵢ(A) sᵢ(B))ʳ`, then Hölder's inequality for sums.
* `LinearMap.schattenNorm_add_le` (**Minkowski**, `1 ≤ p`): Ky Fan's inequality
  `∑_{i<k} sᵢ(S + T) ≤ ∑_{i<k} sᵢ(S) + ∑_{i<k} sᵢ(T)` (`LinearMap.sum_singularValues_add_le`),
  weak majorization `Finset.sum_range_rpow_le_of_sum_range_le`, then Minkowski for sums.
* `LinearMap.norm_trace_le_schattenNorm_one`: `|tr T| ≤ ‖T‖₁`; with Hölder,
  `|tr (A ∘ B)| ≤ ‖A‖_p ‖B‖_q` for conjugate `p, q` (`LinearMap.norm_trace_comp_le`) and
  `|tr (A₀ ⋯ A_k)| ≤ ∏ⱼ ‖Aⱼ‖_{pⱼ}` for `∑ⱼ pⱼ⁻¹ = 1` (`LinearMap.norm_trace_prod_ofFn_le`); in
  particular `k` factors of exponent `k` (`LinearMap.norm_trace_prod_ofFn_le_prod_schattenNorm`).
* `LinearMap.schattenNorm_comp_le_norm_mul`, `LinearMap.schattenNorm_comp_le_mul_norm`:
  `‖A ∘ B‖_p ≤ ‖A‖ ‖B‖_p` and `‖A ∘ B‖_p ≤ ‖A‖_p ‖B‖`.
* `LinearMap.norm_le_schattenNorm`, `LinearMap.schattenNorm_eq_zero_iff`,
  `LinearMap.schattenNorm_smul`, `LinearMap.schattenNorm_adjoint`; the Hilbert–Schmidt case
  `‖T‖₂² = ∑ᵢ ‖T eᵢ‖²` (`LinearMap.schattenNorm_two_sq`).

Cyclicity of the trace is Mathlib's `LinearMap.trace_comp_comm'`.

## References

* [Rajendra Bhatia, *Matrix Analysis*, Chapter IV][bhatia1997]
* Raphaël Ponge, *Schatten classes*, slides 3–9, 16, 53–56 (2025).
-/

@[expose] public section

open Module Finset Real
open scoped InnerProductSpace

/-- `(∑ᵢ (c xᵢ)ᵖ)^{1/p} = c (∑ᵢ xᵢᵖ)^{1/p}` for `c, xᵢ ≥ 0` and `p ≠ 0`. -/
theorem Real.sum_mul_rpow_rpow_inv {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) {p : ℝ} (hp : p ≠ 0) :
    (∑ i ∈ s, (c * x i) ^ p) ^ p⁻¹ = c * (∑ i ∈ s, x i ^ p) ^ p⁻¹ := by
  rw [sum_congr rfl fun i hi ↦ mul_rpow hc (hx i hi), ← mul_sum,
    mul_rpow (rpow_nonneg hc p) (sum_nonneg fun i hi ↦ rpow_nonneg (hx i hi) p),
    rpow_rpow_inv hc hp]

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- The **Schatten `p`-norm** `‖T‖_p = (∑ᵢ sᵢ(T)ᵖ)^{1/p}` of a linear map between
finite-dimensional inner product spaces: the `ℓᵖ` norm of its (positive) singular values. It is a
norm for `1 ≤ p` (`LinearMap.schattenNorm_add_le`); `p = 2` is the Hilbert–Schmidt norm
(`LinearMap.schattenNorm_two_sq`) and `p = 1` the trace norm. -/
noncomputable def schattenNorm (T : E →ₗ[𝕜] F) (p : ℝ) : ℝ :=
  (T.singularValues.sum fun _ s ↦ s ^ p) ^ p⁻¹

variable (T : E →ₗ[𝕜] F) {p q r : ℝ}

theorem sum_singularValues_rpow_nonneg : 0 ≤ T.singularValues.sum fun _ s ↦ s ^ p :=
  sum_nonneg fun i _ ↦ rpow_nonneg (T.singularValues_nonneg i) p

theorem schattenNorm_nonneg : 0 ≤ T.schattenNorm p :=
  rpow_nonneg T.sum_singularValues_rpow_nonneg _

/-- The sum defining `‖T‖_p` may run over any range containing the first `rank T` indices. -/
theorem sum_singularValues_rpow_eq_sum_range (hp : p ≠ 0) {N : ℕ}
    (hN : finrank 𝕜 (range T) ≤ N) :
    (T.singularValues.sum fun _ s ↦ s ^ p) = ∑ i ∈ Finset.range N, T.singularValues i ^ p := by
  rw [Finsupp.sum, support_singularValues]
  refine sum_subset (Finset.range_subset_range.2 hN) fun i _ hi ↦ ?_
  rw [(T.singularValues_eq_zero_iff_le_finrank_range).2 (by simpa using hi), zero_rpow hp]

theorem schattenNorm_eq_sum_range (hp : p ≠ 0) {N : ℕ} (hN : finrank 𝕜 (range T) ≤ N) :
    T.schattenNorm p = (∑ i ∈ Finset.range N, T.singularValues i ^ p) ^ p⁻¹ := by
  rw [schattenNorm, T.sum_singularValues_rpow_eq_sum_range hp hN]

theorem schattenNorm_rpow (hp : p ≠ 0) :
    T.schattenNorm p ^ p = T.singularValues.sum fun _ s ↦ s ^ p :=
  rpow_inv_rpow T.sum_singularValues_rpow_nonneg hp

@[simp]
theorem schattenNorm_adjoint : (adjoint T).schattenNorm p = T.schattenNorm p := by
  simp [schattenNorm]

@[simp]
theorem schattenNorm_zero (hp : p ≠ 0) : (0 : E →ₗ[𝕜] F).schattenNorm p = 0 := by
  simp [schattenNorm, zero_rpow (inv_ne_zero hp)]

/-- Every singular value is at most the Schatten norm. -/
theorem singularValues_le_schattenNorm (hp : 0 < p) (j : ℕ) :
    T.singularValues j ≤ T.schattenNorm p := by
  by_cases! hj : finrank 𝕜 (range T) ≤ j
  · rw [(T.singularValues_eq_zero_iff_le_finrank_range).2 hj]
    exact T.schattenNorm_nonneg
  rw [T.schattenNorm_eq_sum_range hp.ne' le_rfl]
  have : T.singularValues j ^ p ≤
      ∑ i ∈ Finset.range (finrank 𝕜 (range T)), T.singularValues i ^ p :=
    single_le_sum (fun i _ ↦ rpow_nonneg (T.singularValues_nonneg i) p) (Finset.mem_range.2 hj)
  calc T.singularValues j = (T.singularValues j ^ p) ^ p⁻¹ :=
        (rpow_rpow_inv (T.singularValues_nonneg j) hp.ne').symm
    _ ≤ _ := rpow_le_rpow (rpow_nonneg (T.singularValues_nonneg j) p) this (inv_nonneg.2 hp.le)

/-- The operator norm is at most every Schatten norm. -/
theorem norm_le_schattenNorm (hp : 0 < p) :
    ‖LinearMap.toContinuousLinearMap T‖ ≤ T.schattenNorm p := by
  rw [← singularValues_zero_eq_norm]
  exact T.singularValues_le_schattenNorm hp 0

theorem schattenNorm_eq_zero_iff (hp : 0 < p) : T.schattenNorm p = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schattenNorm_zero hp.ne'⟩
  have h0 := T.norm_le_schattenNorm hp
  rw [h] at h0
  exact LinearMap.toContinuousLinearMap.map_eq_zero_iff.1 (norm_le_zero_iff.1 h0)

theorem schattenNorm_smul (hp : 0 < p) (c : 𝕜) :
    (c • T).schattenNorm p = ‖c‖ * T.schattenNorm p := by
  rw [schattenNorm_eq_sum_range _ hp.ne' (finrank_range_le _),
    T.schattenNorm_eq_sum_range hp.ne' (finrank_range_le T)]
  simp_rw [singularValues_smul]
  exact sum_mul_rpow_rpow_inv _ (norm_nonneg c) (fun i _ ↦ T.singularValues_nonneg i) hp.ne'

/-- **The Hilbert–Schmidt norm**: `‖T‖₂² = ∑ᵢ ‖T eᵢ‖²` for every orthonormal basis `e`. -/
theorem schattenNorm_two_sq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 E) :
    T.schattenNorm 2 ^ 2 = ∑ i, ‖T (e i)‖ ^ 2 := by
  set hT := T.isSymmetric_adjoint_comp_self
  have h1 : RCLike.re (trace 𝕜 E (adjoint T ∘ₗ T)) = ∑ i, ‖T (e i)‖ ^ 2 := by
    rw [trace_eq_sum_inner _ e, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]
  rw [← h1, hT.re_trace_eq_sum_eigenvalues rfl, ← rpow_two,
    T.schattenNorm_eq_sum_range two_ne_zero (finrank_range_le T),
    rpow_inv_rpow (sum_nonneg fun i _ ↦ rpow_nonneg (T.singularValues_nonneg i) _) two_ne_zero,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by rw [rpow_two, T.sq_singularValues_fin rfl i]

/-! ### Products -/

/-- `‖A ∘ B‖_p ≤ ‖A‖ ‖B‖_p`. -/
theorem schattenNorm_comp_le_norm_mul (hp : 0 < p) (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) :
    (A ∘ₗ B).schattenNorm p ≤ ‖LinearMap.toContinuousLinearMap A‖ * B.schattenNorm p := by
  rw [schattenNorm_eq_sum_range _ hp.ne' (finrank_range_le _),
    B.schattenNorm_eq_sum_range hp.ne' (finrank_range_le B),
    ← sum_mul_rpow_rpow_inv _ (norm_nonneg _) (fun i _ ↦ B.singularValues_nonneg i) hp.ne']
  refine rpow_le_rpow (sum_nonneg fun i _ ↦ rpow_nonneg (singularValues_nonneg _ i) p)
    (sum_le_sum fun i _ ↦ rpow_le_rpow (singularValues_nonneg _ i)
      (singularValues_comp_le_norm_mul A B i) hp.le) (inv_nonneg.2 hp.le)

/-- `‖A ∘ B‖_p ≤ ‖A‖_p ‖B‖`. -/
theorem schattenNorm_comp_le_mul_norm (hp : 0 < p) (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) :
    (A ∘ₗ B).schattenNorm p ≤ A.schattenNorm p * ‖LinearMap.toContinuousLinearMap B‖ := by
  have hAB : finrank 𝕜 (range (A ∘ₗ B)) ≤ finrank 𝕜 E + finrank 𝕜 F :=
    (finrank_range_le _).trans (Nat.le_add_right _ _)
  have hA : finrank 𝕜 (range A) ≤ finrank 𝕜 E + finrank 𝕜 F :=
    (finrank_range_le _).trans (Nat.le_add_left _ _)
  rw [schattenNorm_eq_sum_range _ hp.ne' hAB, A.schattenNorm_eq_sum_range hp.ne' hA, mul_comm,
    ← sum_mul_rpow_rpow_inv _ (norm_nonneg _) (fun i _ ↦ A.singularValues_nonneg i) hp.ne']
  refine rpow_le_rpow (sum_nonneg fun i _ ↦ rpow_nonneg (singularValues_nonneg _ i) p)
    (sum_le_sum fun i _ ↦ rpow_le_rpow (singularValues_nonneg _ i) ?_ hp.le) (inv_nonneg.2 hp.le)
  rw [mul_comm]
  exact singularValues_comp_le_mul_norm A B i

/-- **Hölder's inequality for Schatten norms**: if `p⁻¹ + q⁻¹ = r⁻¹`, then
`‖A ∘ B‖_r ≤ ‖A‖_p ‖B‖_q`. -/
theorem schattenNorm_comp_le (hpqr : p.HolderTriple q r) (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) :
    (A ∘ₗ B).schattenNorm r ≤ A.schattenNorm p * B.schattenNorm q := by
  obtain ⟨hp, hq, hr⟩ := hpqr.all_pos
  set N := finrank 𝕜 E + finrank 𝕜 F
  have hAB : finrank 𝕜 (range (A ∘ₗ B)) ≤ N := (finrank_range_le _).trans (Nat.le_add_right _ _)
  have hA : finrank 𝕜 (range A) ≤ N := (finrank_range_le _).trans (Nat.le_add_left _ _)
  have hB : finrank 𝕜 (range B) ≤ N := (finrank_range_le _).trans (Nat.le_add_right _ _)
  rw [schattenNorm_eq_sum_range _ hr.ne' hAB, A.schattenNorm_eq_sum_range hp.ne' hA,
    B.schattenNorm_eq_sum_range hq.ne' hB]
  set a := fun i ↦ A.singularValues i
  set b := fun i ↦ B.singularValues i
  have ha : ∀ i, 0 ≤ a i := A.singularValues_nonneg
  have hb : ∀ i, 0 ≤ b i := B.singularValues_nonneg
  -- Horn's inequality and weak log-majorization
  have h1 : ∑ i ∈ Finset.range N, (A ∘ₗ B).singularValues i ^ r ≤
      ∑ i ∈ Finset.range N, (a i * b i) ^ r :=
    sum_range_rpow_le_of_prod_range_le (singularValues_antitone _) (singularValues_nonneg _)
      (fun i ↦ mul_nonneg (ha i) (hb i)) hr fun k _ ↦ by
        rw [prod_mul_distrib]
        exact prod_singularValues_comp_le A B k
  -- Hölder's inequality for sums, with the conjugate exponents `p / r` and `q / r`
  have h2 : ∑ i ∈ Finset.range N, (a i * b i) ^ r ≤
      (∑ i ∈ Finset.range N, a i ^ p) ^ (r / p) * (∑ i ∈ Finset.range N, b i ^ q) ^ (r / q) := by
    have key := inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) hpqr.holderConjugate_div_div
      (f := fun i ↦ a i ^ r) (g := fun i ↦ b i ^ r) (fun i _ ↦ rpow_nonneg (ha i) r)
      (fun i _ ↦ rpow_nonneg (hb i) r)
    have e : ∀ (x s : ℝ), 0 ≤ x → 0 < s → (x ^ r) ^ (s / r) = x ^ s := fun x s hx hs ↦ by
      rw [← rpow_mul hx, mul_div_cancel₀ _ hr.ne']
    simp only [e _ _ (ha _) hp, e _ _ (hb _) hq, one_div_div] at key
    simpa only [mul_rpow (ha _) (hb _)] using key
  have hS : ∀ (x : ℕ → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ ∑ i ∈ Finset.range N, x i ^ s :=
    fun x s hx ↦ sum_nonneg fun i _ ↦ rpow_nonneg (hx i) s
  calc (∑ i ∈ Finset.range N, (A ∘ₗ B).singularValues i ^ r) ^ r⁻¹
      ≤ ((∑ i ∈ Finset.range N, a i ^ p) ^ (r / p) *
          (∑ i ∈ Finset.range N, b i ^ q) ^ (r / q)) ^ r⁻¹ :=
        rpow_le_rpow (hS _ _ (singularValues_nonneg _)) (h1.trans h2) (inv_nonneg.2 hr.le)
    _ = (∑ i ∈ Finset.range N, a i ^ p) ^ p⁻¹ * (∑ i ∈ Finset.range N, b i ^ q) ^ q⁻¹ := by
        have ep : r / p * r⁻¹ = p⁻¹ := by field_simp
        have eq : r / q * r⁻¹ = q⁻¹ := by field_simp
        rw [mul_rpow (rpow_nonneg (hS _ _ ha) _) (rpow_nonneg (hS _ _ hb) _),
          ← rpow_mul (hS _ _ ha), ← rpow_mul (hS _ _ hb), ep, eq]

/-! ### Traces -/

/-- `|tr T| ≤ ‖T‖₁`. -/
theorem norm_trace_le_schattenNorm_one (T : E →ₗ[𝕜] E) : ‖trace 𝕜 E T‖ ≤ T.schattenNorm 1 := by
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  rw [trace_eq_sum_inner T b, T.schattenNorm_eq_sum_range one_ne_zero (finrank_range_le T)]
  simp only [rpow_one, inv_one]
  rw [← Fin.sum_univ_eq_sum_range]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hb : ‖b i‖ = 1 := b.orthonormal.1 i
  calc ‖⟪b i, T (b i)⟫_𝕜‖ ≤ ‖b i‖ * ‖T (b i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖b i‖ * (T.singularValues i * ‖b i‖) := by
        refine mul_le_mul_of_nonneg_left (T.norm_apply_le_singularValues_mul_norm fun k hk ↦ ?_)
          (norm_nonneg _)
        rw [orthonormal_iff_ite.1 b.orthonormal]
        simp [Fin.ne_of_lt hk]
    _ = T.singularValues i := by rw [hb, mul_one, one_mul]

/-- **Hölder's inequality for the trace**: `|tr (A ∘ B)| ≤ ‖A‖_p ‖B‖_q` for conjugate `p, q`. -/
theorem norm_trace_comp_le (hpq : p.HolderConjugate q) (A : F →ₗ[𝕜] E) (B : E →ₗ[𝕜] F) :
    ‖trace 𝕜 E (A ∘ₗ B)‖ ≤ A.schattenNorm p * B.schattenNorm q :=
  (norm_trace_le_schattenNorm_one _).trans (schattenNorm_comp_le hpq A B)

/-- **Hölder's inequality for products**: `‖A₀ ⋯ A_k‖_r ≤ ∏ⱼ ‖Aⱼ‖_{pⱼ}` for
`r⁻¹ = ∑ⱼ pⱼ⁻¹`. -/
theorem schattenNorm_prod_ofFn_le {k : ℕ} (A : Fin (k + 1) → Module.End 𝕜 E)
    {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 < p j) {r : ℝ} (hr : r⁻¹ = ∑ j, (p j)⁻¹) :
    (List.ofFn A).prod.schattenNorm r ≤ ∏ j, (A j).schattenNorm (p j) := by
  induction k generalizing r with
  | zero =>
    rw [Fin.sum_univ_one, inv_inj] at hr
    simp [hr]
  | succ k ih =>
    set r' := (∑ j : Fin (k + 1), (p j.succ)⁻¹)⁻¹
    have hr' : 0 < r' := inv_pos.2 (sum_pos (fun j _ ↦ inv_pos.2 (hp _)) univ_nonempty)
    have htriple : (p 0).HolderTriple r' r :=
      ⟨by rw [hr, Fin.sum_univ_succ, inv_inv], hp 0, hr'⟩
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_eq_comp, Fin.prod_univ_succ]
    refine (schattenNorm_comp_le htriple _ _).trans (mul_le_mul_of_nonneg_left
      (ih (fun j ↦ A j.succ) (fun j ↦ hp j.succ) (inv_inv _)) (schattenNorm_nonneg _))

/-- **Hölder's inequality for the trace of a product**: `|tr (A₀ ⋯ A_k)| ≤ ∏ⱼ ‖Aⱼ‖_{pⱼ}` for
`∑ⱼ pⱼ⁻¹ = 1`. -/
theorem norm_trace_prod_ofFn_le {k : ℕ} (A : Fin (k + 1) → Module.End 𝕜 E)
    {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 < p j) (h : ∑ j, (p j)⁻¹ = 1) :
    ‖trace 𝕜 E (List.ofFn A).prod‖ ≤ ∏ j, (A j).schattenNorm (p j) :=
  (norm_trace_le_schattenNorm_one _).trans (schattenNorm_prod_ofFn_le A hp (by rw [h, inv_one]))

/-- `k + 1` factors of exponent `k + 1`: `|tr (A₀ ⋯ A_k)| ≤ ∏ⱼ ‖Aⱼ‖_{k+1}`. -/
theorem norm_trace_prod_ofFn_le_prod_schattenNorm {k : ℕ} (A : Fin (k + 1) → Module.End 𝕜 E) :
    ‖trace 𝕜 E (List.ofFn A).prod‖ ≤ ∏ j, (A j).schattenNorm (k + 1) :=
  norm_trace_prod_ofFn_le A (fun _ ↦ by positivity) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity))

/-! ### Ky Fan's inequality and the triangle inequality -/

/-- If `C` has rank at most `k` and `‖C y‖ ≤ ‖y‖`, then `|tr (C ∘ X)| ≤ ∑_{i<k} sᵢ(X)`. -/
theorem norm_trace_comp_le_sum_singularValues {C : F →ₗ[𝕜] E} {k : ℕ}
    (hC : finrank 𝕜 (range C) ≤ k) (hC₁ : ∀ y, ‖C y‖ ≤ ‖y‖) (X : E →ₗ[𝕜] F) :
    ‖trace 𝕜 E (C ∘ₗ X)‖ ≤ ∑ i ∈ Finset.range k, X.singularValues i := by
  have hrank : finrank 𝕜 (range (C ∘ₗ X)) ≤ k :=
    (Submodule.finrank_mono (range_comp_le_range X C)).trans hC
  refine (norm_trace_le_schattenNorm_one _).trans ?_
  rw [schattenNorm_eq_sum_range _ one_ne_zero hrank]
  simp only [rpow_one, inv_one]
  exact sum_le_sum fun i _ ↦ by
    simpa using C.singularValues_comp_le_of_forall zero_le_one (fun y ↦ by simpa using hC₁ y) X i

/-- **Ky Fan's maximum principle**, attained: there is a contraction `C` of rank at most `k` with
`tr (C ∘ T) = ∑_{i<k} sᵢ(T)`, namely `C y = ∑ᵢ ⟪uᵢ, y⟫ vᵢ` over the first `k` positive singular
values, `vᵢ` the right singular vectors and `uᵢ = T vᵢ / sᵢ`. -/
theorem exists_trace_comp_eq_sum_singularValues (k : ℕ) :
    ∃ C : F →ₗ[𝕜] E, finrank 𝕜 (range C) ≤ k ∧ (∀ y, ‖C y‖ ≤ ‖y‖) ∧
      trace 𝕜 E (C ∘ₗ T) = ∑ i ∈ Finset.range k, (T.singularValues i : 𝕜) := by
  classical
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  set I : Finset (Fin (finrank 𝕜 E)) := {i | (i : ℕ) < k ∧ T.singularValues i ≠ 0}
  have hI : ∀ i : I, T.singularValues (i : Fin (finrank 𝕜 E)) ≠ 0 := fun i ↦ by
    have := i.2
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2
  have hTb : ∀ i j, ⟪T (b i), T (b j)⟫_𝕜 =
      if i = j then ((T.singularValues i ^ 2 : ℝ) : 𝕜) else 0 := T.inner_apply_eigenvectorBasis
  set u : I → F := fun i ↦ ((T.singularValues (i : Fin (finrank 𝕜 E)))⁻¹ : 𝕜) • T (b i)
  have huT : ∀ i : I, ⟪u i, T (b i)⟫_𝕜 = (T.singularValues (i : Fin (finrank 𝕜 E)) : 𝕜) :=
    fun i ↦ by
      have h0 : (T.singularValues (i : Fin (finrank 𝕜 E)) : 𝕜) ≠ 0 := by exact_mod_cast hI i
      simp only [u, inner_smul_left, hTb, ite_true, map_inv₀, RCLike.conj_ofReal]
      push_cast
      field_simp
  have hu : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : (T.singularValues (i : Fin (finrank 𝕜 E)) : 𝕜) ≠ 0 := by exact_mod_cast hI i
      simp only [ite_true, u, inner_smul_right, huT]
      field_simp
    · have hij' : (i : Fin (finrank 𝕜 E)) ≠ j := fun h ↦ hij (Subtype.ext h)
      simp [u, inner_smul_left, inner_smul_right, hTb, hij, hij']
  set C : F →ₗ[𝕜] E := ∑ i : I, (innerₛₗ 𝕜 (u i)).smulRight (b i)
  have hCapp : ∀ y, C y = ∑ i : I, ⟪u i, y⟫_𝕜 • b i := fun y ↦ by
    simp [C, LinearMap.sum_apply]
  refine ⟨C, ?_, fun y ↦ ?_, ?_⟩
  · -- the range lies in the span of the `b i`, `i ∈ I`
    have hle : range C ≤ Submodule.span 𝕜 (Set.range fun i : I ↦ b i) := by
      rintro _ ⟨y, rfl⟩
      rw [hCapp]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans ?_)
    rw [Fintype.card_coe]
    calc #I ≤ #({i | (i : ℕ) < k} : Finset (Fin (finrank 𝕜 E))) :=
          card_le_card fun i hi ↦ by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi.1
      _ ≤ k := by simp [Fin.card_filter_val_lt]
  · -- `C` is a contraction, by Bessel's inequality
    have hb : Orthonormal 𝕜 fun i : I ↦ b i := b.orthonormal.comp _ Subtype.val_injective
    have h2 : ‖C y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hCapp, ← inner_self_eq_norm_sq (𝕜 := 𝕜), hb.inner_sum, map_sum]
      simp only [RCLike.conj_mul]
      norm_cast
      exact hu.sum_inner_products_le y
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  · have hCT : C ∘ₗ T = ∑ i : I, ((innerₛₗ 𝕜 (u i)) ∘ₗ T).smulRight (b i) := by
      ext x
      simp [C, LinearMap.sum_apply]
    rw [hCT, map_sum]
    simp only [trace_smulRight, comp_apply, innerₛₗ_apply_apply, huT]
    rw [Finset.sum_coe_sort I (fun i ↦ (T.singularValues i : 𝕜)), ← RCLike.ofReal_sum,
      ← RCLike.ofReal_sum]
    congr 1
    -- drop the vanishing singular values and the indices `≥ dim E`
    have h1 : I = ({i | (i : ℕ) < k} : Finset (Fin (finrank 𝕜 E))).filter
        (fun i : Fin (finrank 𝕜 E) ↦ T.singularValues (i : ℕ) ≠ 0) := by
      ext i; simp [I]
    rw [h1, Finset.sum_filter_ne_zero, Finset.sum_filter,
      Fin.sum_univ_eq_sum_range (fun m ↦ if m < k then T.singularValues m else 0),
      ← Finset.sum_filter]
    refine Finset.sum_subset (fun m hm ↦ ?_) fun m hm hm' ↦ ?_
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hm).2
    · refine T.singularValues_of_finrank_le ?_
      by_contra h
      exact hm' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (not_le.1 h), Finset.mem_range.1 hm⟩)

/-- **Ky Fan's inequality**: `∑_{i<k} sᵢ(S + T) ≤ ∑_{i<k} sᵢ(S) + ∑_{i<k} sᵢ(T)`. -/
theorem sum_singularValues_add_le (S T : E →ₗ[𝕜] F) (k : ℕ) :
    ∑ i ∈ Finset.range k, (S + T).singularValues i ≤
      ∑ i ∈ Finset.range k, S.singularValues i + ∑ i ∈ Finset.range k, T.singularValues i := by
  obtain ⟨C, hC, hC₁, htr⟩ := (S + T).exists_trace_comp_eq_sum_singularValues k
  have h := congrArg RCLike.re htr
  rw [comp_add, map_add, map_add, ← RCLike.ofReal_sum, RCLike.ofReal_re] at h
  rw [← h]
  exact add_le_add ((RCLike.re_le_norm _).trans (norm_trace_comp_le_sum_singularValues hC hC₁ S))
    ((RCLike.re_le_norm _).trans (norm_trace_comp_le_sum_singularValues hC hC₁ T))

/-- **Minkowski's inequality for Schatten norms**: `‖S + T‖_p ≤ ‖S‖_p + ‖T‖_p` for `1 ≤ p`. -/
theorem schattenNorm_add_le (hp : 1 ≤ p) (S T : E →ₗ[𝕜] F) :
    (S + T).schattenNorm p ≤ S.schattenNorm p + T.schattenNorm p := by
  have hp₀ : p ≠ 0 := by positivity
  set N := finrank 𝕜 E
  rw [schattenNorm_eq_sum_range _ hp₀ (finrank_range_le _),
    S.schattenNorm_eq_sum_range hp₀ (finrank_range_le _),
    T.schattenNorm_eq_sum_range hp₀ (finrank_range_le _)]
  have h1 : ∑ i ∈ Finset.range N, (S + T).singularValues i ^ p ≤
      ∑ i ∈ Finset.range N, (S.singularValues i + T.singularValues i) ^ p :=
    sum_range_rpow_le_of_sum_range_le (singularValues_antitone _) (singularValues_nonneg _)
      (fun i ↦ add_nonneg (S.singularValues_nonneg i) (T.singularValues_nonneg i)) hp
      fun k _ ↦ by rw [sum_add_distrib]; exact sum_singularValues_add_le S T k
  have h2 := Lp_add_le_of_nonneg (Finset.range N) hp (f := fun i ↦ S.singularValues i)
    (g := fun i ↦ T.singularValues i) (fun i _ ↦ S.singularValues_nonneg i)
    (fun i _ ↦ T.singularValues_nonneg i)
  simp only [one_div] at h2
  exact (rpow_le_rpow (sum_nonneg fun i _ ↦ rpow_nonneg (singularValues_nonneg _ i) p) h1
    (inv_nonneg.2 (by linarith))).trans h2


end LinearMap
