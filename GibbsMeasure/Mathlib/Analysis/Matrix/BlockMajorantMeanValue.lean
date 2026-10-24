/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Mean value bounds for block majorants

For a curve `t ↦ F t` of complex matrices on `[0, 1]`, differentiable entrywise with derivative
`F' t`, every bound on the derivative by a nonnegative combination of moduli of entries passes to
the increment `F 1 - F 0`: a combination of moduli is the modulus of a linear functional with unit
phases chosen at the increment, to which the mean value inequality applies
(`Matrix.sum_mul_norm_sub_le_of_hasDerivWithinAt`). Choosing a maximizing row in each block,

* `Matrix.sum_sum_mul_blockMajorant_sub_le_of_hasDerivWithinAt`: for weights `α ≥ 0`, a bound
  `∑_{y, y'} α(y, y') |F' t|(y, y') ≤ K` on `[0, 1)` gives the same bound for `F 1 - F 0`; with
  `α = 1` this is the total sum of the block majorant;
* `Matrix.blockMajorantNorm_sub_le_of_hasDerivWithinAt`: `‖F' t‖_w ≤ K` on `[0, 1)` gives
  `‖F 1 - F 0‖_w ≤ K` for the block majorant norm (`Matrix.blockMajorantNorm`).

For a curve `G : ℂ → Matrix m n ℂ` differentiable at the real points of `[0, 1]` the same holds
for `G T - G 0`, `T ∈ [0, 1]` (`Matrix.blockMajorantNorm_sub_le_of_hasDerivAt_ofReal`,
`Matrix.sum_sum_blockMajorant_sub_le_of_hasDerivAt_ofReal`), through
`Matrix.hasDerivWithinAt_apply_ofReal`, `HasDerivAt.comp_ofReal` and the rescaled curve
`u ↦ G (T u)` (`Matrix.hasDerivAt_comp_ofReal_mul`).

These are the segment integrations of [TP1] §7.2 (the bounds for `F_*(A + A₁) - F_*(A)` and for
`D_*(A + B) - D_*(A)`).

## References

* [TP1] *Terminal measure and pressure*, §7.2.
-/

@[expose] public section

open Finset Set
open scoped NNReal

namespace Matrix

variable {Y m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
/-- **Mean value bound for combinations of moduli of entries**: if `t ↦ F t` is differentiable
entrywise on `[0, 1]` with derivative `F' t` and `∑_i c_i ‖F' t (r i) (k i)‖ ≤ K` on `[0, 1)` for
weights `c ≥ 0`, then `∑_i c_i ‖(F 1 - F 0) (r i) (k i)‖ ≤ K`. -/
theorem sum_mul_norm_sub_le_of_hasDerivWithinAt {I : Type*} [Fintype I] (r : I → m) (k : I → n)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) {F F' : ℝ → Matrix m n ℂ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      HasDerivWithinAt (fun t ↦ F t a b) (F' t a b) (Icc 0 1) t) {K : ℝ}
    (hK : ∀ t ∈ Ico (0 : ℝ) 1, ∑ i, c i * ‖F' t (r i) (k i)‖ ≤ K) :
    ∑ i, c i * ‖(F 1 - F 0) (r i) (k i)‖ ≤ K := by
  set G := F 1 - F 0 with hG
  -- unit phases at the increment
  set u : I → ℂ := fun i ↦ if G (r i) (k i) = 0 then 0 else
    starRingEnd ℂ (G (r i) (k i)) / (‖G (r i) (k i)‖ : ℂ) with hu
  have hug : ∀ i, u i * G (r i) (k i) = ‖G (r i) (k i)‖ := fun i ↦ by
    by_cases h : G (r i) (k i) = 0
    · simp [hu, h]
    · have h' : (‖G (r i) (k i)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      simp only [hu, h, ite_false]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self h', mul_one]
  have hun : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ by
    by_cases h : G (r i) (k i) = 0
    · simp [hu, h]
    · have h0 : ‖G (r i) (k i)‖ ≠ 0 := norm_ne_zero_iff.2 h
      simp only [hu, h, ite_false, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
        div_self h0, le_refl]
  -- the scalar functional
  set φ : ℝ → ℂ := fun t ↦ ∑ i, ((c i : ℝ) : ℂ) * u i * F t (r i) (k i) with hφ
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
      (∑ i, ((c i : ℝ) : ℂ) * u i * F' t (r i) (k i)) (Icc 0 1) t := fun t ht ↦
    HasDerivWithinAt.fun_sum fun i _ ↦ (hF t ht (r i) (k i)).const_mul _
  have hφb : ∀ t ∈ Ico (0 : ℝ) 1, ‖∑ i, ((c i : ℝ) : ℂ) * u i * F' t (r i) (k i)‖ ≤ K :=
    fun t ht ↦ (norm_sum_le univ fun i ↦ ((c i : ℝ) : ℂ) * u i * F' t (r i) (k i)).trans
      ((sum_le_sum fun i _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hun i))
        (hc i)).trans (hK t ht))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hφd hφb 1
    (right_mem_Icc.2 zero_le_one)
  have hval : φ 1 - φ 0 = ((∑ i, c i * ‖G (r i) (k i)‖ : ℝ) : ℂ) := by
    simp only [hφ, ← sum_sub_distrib, ← mul_sub]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← Matrix.sub_apply, ← hG, hug]
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun i _ ↦
    mul_nonneg (hc i) (norm_nonneg _)), sub_zero, mul_one] at hmv
  exact hmv

variable [DecidableEq Y]

/-- A block majorant is the row sum of a maximizing row of its block (none if the block is
empty). -/
theorem exists_blockMajorant_eq_sum (p : m → Y) (q : n → Y) (A : Matrix m n ℂ) (y y' : Y) :
    ∃ S : Finset m, (∀ a ∈ S, p a = y) ∧ #S ≤ 1 ∧
      blockMajorant p q A y y' =
        ∑ a ∈ S, ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ := by
  by_cases hs : (univ.filter fun a ↦ p a = y).Nonempty
  · obtain ⟨a, ha, hmax⟩ := exists_max_image _
      (fun a ↦ ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖) hs
    refine ⟨{a}, fun a' ha' ↦ by rw [mem_singleton.1 ha']; exact (mem_filter.1 ha).2,
      by simp, ?_⟩
    rw [sum_singleton]
    exact le_antisymm (blockMajorant_le (sum_nonneg fun _ _ ↦ norm_nonneg _) fun a' ha' ↦
      hmax a' (mem_filter.2 ⟨mem_univ _, ha'⟩))
      (sum_norm_le_blockMajorant p q A (mem_filter.1 ha).2 y')
  · refine ⟨∅, fun a ha ↦ absurd ha (notMem_empty a), by simp, ?_⟩
    rw [sum_empty]
    refine le_antisymm (blockMajorant_le le_rfl fun a ha ↦ absurd ⟨a, mem_filter.2
      ⟨mem_univ a, ha⟩⟩ hs) (blockMajorant_nonneg _ _ _ _ _)

/-- **Mean value bound for weighted sums of block majorants**: if `t ↦ F t` is differentiable
entrywise on `[0, 1]` and `∑_{y, y'} α(y, y') |F' t|(y, y') ≤ K` on `[0, 1)` for weights `α ≥ 0`,
then `∑_{y, y'} α(y, y') |F 1 - F 0|(y, y') ≤ K`. -/
theorem sum_sum_mul_blockMajorant_sub_le_of_hasDerivWithinAt [Fintype Y] (p : m → Y)
    (q : n → Y) {F F' : ℝ → Matrix m n ℂ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      HasDerivWithinAt (fun t ↦ F t a b) (F' t a b) (Icc 0 1) t)
    (α : Y → Y → ℝ) (hα : ∀ y y', 0 ≤ α y y') {K : ℝ}
    (hK : ∀ t ∈ Ico (0 : ℝ) 1, ∑ y, ∑ y', α y y' * blockMajorant p q (F' t) y y' ≤ K) :
    ∑ y, ∑ y', α y y' * blockMajorant p q (F 1 - F 0) y y' ≤ K := by
  choose S hSp hScard hSeq using exists_blockMajorant_eq_sum p q (F 1 - F 0)
  -- the selected entries
  have hsum : ∀ X : Matrix m n ℂ,
      ∑ i : (y : Y) × (y' : Y) × (S y y' × univ.filter (fun b ↦ q b = y')),
        α i.1 i.2.1 * ‖X i.2.2.1 i.2.2.2‖ =
      ∑ y, ∑ y', α y y' * ∑ a ∈ S y y', ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖X a b‖ := by
    intro X
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun y' _ ↦ ?_
    rw [Fintype.sum_prod_type, mul_sum, ← sum_coe_sort (S y y')]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum, ← sum_coe_sort (univ.filter fun b ↦ q b = y')]
  have h := sum_mul_norm_sub_le_of_hasDerivWithinAt
    (I := (y : Y) × (y' : Y) × (S y y' × univ.filter (fun b ↦ q b = y')))
    (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) (fun i ↦ α i.1 i.2.1) (fun i ↦ hα _ _) hF (K := K)
    (fun t ht ↦ by
      rw [hsum]
      refine le_trans (sum_le_sum fun y _ ↦ sum_le_sum fun y' _ ↦
        mul_le_mul_of_nonneg_left ?_ (hα y y')) (hK t ht)
      calc ∑ a ∈ S y y', ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖F' t a b‖
          ≤ ∑ _a ∈ S y y', blockMajorant p q (F' t) y y' :=
            sum_le_sum fun a ha ↦ sum_norm_le_blockMajorant p q _ (hSp y y' a ha) y'
        _ = #(S y y') * blockMajorant p q (F' t) y y' := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * blockMajorant p q (F' t) y y' :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hScard y y')
              (blockMajorant_nonneg _ _ _ _ _)
        _ = blockMajorant p q (F' t) y y' := one_mul _)
  rw [hsum] at h
  refine le_of_eq_of_le (sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ ?_) h
  rw [hSeq]

/-- **Mean value bound for the block majorant norm**: if `t ↦ F t` is differentiable entrywise on
`[0, 1]` and `‖F' t‖_w ≤ K` on `[0, 1)`, then `‖F 1 - F 0‖_w ≤ K`. -/
theorem blockMajorantNorm_sub_le_of_hasDerivWithinAt [Fintype Y] {w : Y → Y → ℝ≥0}
    (p : m → Y) (q : n → Y) {F F' : ℝ → Matrix m n ℂ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      HasDerivWithinAt (fun t ↦ F t a b) (F' t a b) (Icc 0 1) t) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Ico (0 : ℝ) 1, (blockMajorantNorm w p q (F' t) : ℝ) ≤ K) :
    (blockMajorantNorm w p q (F 1 - F 0) : ℝ) ≤ K := by
  have hnn : ∀ (X : Matrix m n ℂ) (y y' : Y),
      ((‖(of (blockMajorant p q X)) y y'‖₊ : ℝ≥0) : ℝ) = blockMajorant p q X y y' :=
    fun X y y' ↦ by rw [coe_nnnorm, of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
  have hnn' : ∀ (X : Matrix m n ℂ) (y y' : Y),
      ‖(of (blockMajorant p q X)) y y'‖ = blockMajorant p q X y y' :=
    fun X y y' ↦ by rw [of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
  rw [blockMajorantNorm, ← Real.coe_toNNReal K hK0, NNReal.coe_le_coe, weightedSchurNorm_le_iff]
  refine ⟨weightedRowNorm_le_iff.2 fun y₀ ↦ ?_, weightedColNorm_le_iff.2 fun y₀' ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal K hK0, NNReal.coe_sum]
    simp only [NNReal.coe_mul, hnn]
    have hsel : ∀ f : Y → Y → ℝ, ∑ y, ∑ y', (if y = y₀ then (w y y' : ℝ) else 0) * f y y' =
        ∑ y', (w y₀ y' : ℝ) * f y₀ y' := fun f ↦ by
      rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ by simp [hy]) (by simp)]
      simp
    have h := sum_sum_mul_blockMajorant_sub_le_of_hasDerivWithinAt p q hF
      (fun y y' ↦ if y = y₀ then (w y y' : ℝ) else 0)
      (fun y y' ↦ by split_ifs <;> simp) (K := K) (fun t ht ↦ by
        rw [hsel]
        refine le_trans ?_ (hK t ht)
        have h1 := NNReal.coe_le_coe.2 ((sum_le_weightedRowNorm (w := w)
          (A := of (blockMajorant p q (F' t))) y₀).trans weightedRowNorm_le_weightedSchurNorm)
        push_cast at h1
        simp only [hnn'] at h1
        exact h1)
    rwa [hsel] at h
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal K hK0, NNReal.coe_sum]
    simp only [NNReal.coe_mul, hnn]
    have hsel : ∀ f : Y → Y → ℝ, ∑ y, ∑ y', (if y' = y₀' then (w y y' : ℝ) else 0) * f y y' =
        ∑ y, (w y y₀' : ℝ) * f y y₀' := fun f ↦ sum_congr rfl fun y _ ↦ by
      rw [Finset.sum_eq_single y₀' (fun y' _ hy' ↦ by simp [hy']) (by simp)]
      simp
    have h := sum_sum_mul_blockMajorant_sub_le_of_hasDerivWithinAt p q hF
      (fun y y' ↦ if y' = y₀' then (w y y' : ℝ) else 0)
      (fun y y' ↦ by split_ifs <;> simp) (K := K) (fun t ht ↦ by
        rw [hsel]
        refine le_trans ?_ (hK t ht)
        have h1 := NNReal.coe_le_coe.2 ((sum_le_weightedColNorm (w := w)
          (A := of (blockMajorant p q (F' t))) y₀').trans weightedColNorm_le_weightedSchurNorm)
        push_cast at h1
        simp only [hnn'] at h1
        exact h1)
    rwa [hsel] at h

omit [Fintype m] [Fintype n] in
/-- The entries of a complex curve of matrices restricted to the real segment. -/
theorem hasDerivWithinAt_apply_ofReal [Finite m] [Finite n] {G : ℂ → Matrix m n ℂ}
    {G' : ℝ → Matrix m n ℂ} (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' t) (t : ℂ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      HasDerivWithinAt (fun t : ℝ ↦ G t a b) (G' t a b) (Icc 0 1) t := fun t ht a b ↦ by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact (HasDerivAt.comp_ofReal (e := fun s ↦ G s a b)
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hG t ht) a) b)).hasDerivWithinAt

omit [Fintype m] [Fintype n] in
/-- A complex curve of matrices along the real segment `[0, T] ⊆ [0, 1]`, rescaled to `[0, 1]`:
`u ↦ G (T u)` has derivative `T G' (T t)` at the real points of `[0, 1]`. -/
theorem hasDerivAt_comp_ofReal_mul [Finite m] [Finite n] {G : ℂ → Matrix m n ℂ}
    {G' : ℝ → Matrix m n ℂ} (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' t) (t : ℂ)) {T : ℝ}
    (hT : T ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℂ ↦ G (T * u)) ((T : ℂ) • G' (T * t)) (t : ℂ) := fun t ht ↦ by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have h1 := hG (T * t) ⟨mul_nonneg hT.1 ht.1, (mul_le_of_le_one_left ht.1 hT.2).trans ht.2⟩
  rw [Complex.ofReal_mul] at h1
  have h2 : HasDerivAt (fun u : ℂ ↦ (T : ℂ) * u) (T : ℂ) (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul (T : ℂ)
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
  have h3 := (hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 a) b).comp (t : ℂ) h2
  rw [mul_comm] at h3
  exact h3

/-- **Mean value bound for the block majorant norm along a real segment** of a complex curve:
`‖G' t‖_w ≤ K` on `[0, 1)` gives `‖G T - G 0‖_w ≤ K` for `T ∈ [0, 1]`. -/
theorem blockMajorantNorm_sub_le_of_hasDerivAt_ofReal [Fintype Y] {w : Y → Y → ℝ≥0}
    (p : m → Y) (q : n → Y) {G : ℂ → Matrix m n ℂ} {G' : ℝ → Matrix m n ℂ}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' t) (t : ℂ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Ico (0 : ℝ) 1, (blockMajorantNorm w p q (G' t) : ℝ) ≤ K) {T : ℝ}
    (hT : T ∈ Icc (0 : ℝ) 1) :
    (blockMajorantNorm w p q (G T - G 0) : ℝ) ≤ K := by
  have hTn : ‖(T : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT.1]; exact hT.2
  have h := blockMajorantNorm_sub_le_of_hasDerivWithinAt (w := w) p q
    (F := fun t : ℝ ↦ G (T * t)) (hasDerivWithinAt_apply_ofReal (hasDerivAt_comp_ofReal_mul hG hT))
    hK0 fun t ht ↦ (NNReal.coe_le_coe.2 (blockMajorantNorm_smul_le hTn _)).trans
      (hK _ ⟨mul_nonneg hT.1 ht.1, (mul_le_of_le_one_left ht.1 hT.2).trans_lt ht.2⟩)
  simpa only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero] using h

/-- **Mean value bound for the total of the block majorant along a real segment** of a complex
curve: `∑_{y, y'} |G' t|(y, y') ≤ K` on `[0, 1)` gives `∑_{y, y'} |G T - G 0|(y, y') ≤ K` for
`T ∈ [0, 1]`. -/
theorem sum_sum_blockMajorant_sub_le_of_hasDerivAt_ofReal [Fintype Y] (p : m → Y)
    (q : n → Y) {G : ℂ → Matrix m n ℂ} {G' : ℝ → Matrix m n ℂ}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' t) (t : ℂ)) {K : ℝ}
    (hK : ∀ t ∈ Ico (0 : ℝ) 1, ∑ y, ∑ y', blockMajorant p q (G' t) y y' ≤ K) {T : ℝ}
    (hT : T ∈ Icc (0 : ℝ) 1) :
    ∑ y, ∑ y', blockMajorant p q (G T - G 0) y y' ≤ K := by
  have hTn : ‖(T : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT.1]; exact hT.2
  have h := sum_sum_mul_blockMajorant_sub_le_of_hasDerivWithinAt p q
    (F := fun t : ℝ ↦ G (T * t)) (hasDerivWithinAt_apply_ofReal (hasDerivAt_comp_ofReal_mul hG hT))
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (K := K) fun t ht ↦ by
      simp only [one_mul]
      exact (sum_sum_blockMajorant_smul_le p q _ _).trans ((mul_le_of_le_one_left
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) hTn).trans
        (hK _ ⟨mul_nonneg hT.1 ht.1, (mul_le_of_le_one_left ht.1 hT.2).trans_lt ht.2⟩))
  simpa only [one_mul, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero] using h

end Matrix
