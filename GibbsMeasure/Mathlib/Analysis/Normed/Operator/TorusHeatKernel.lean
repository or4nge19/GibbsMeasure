/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventGradient
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The heat kernel of the discrete torus

The heat kernel of the cycle `ℤ/n` is the periodisation `P_τ(a) = ∑_{k ≡ a} p_τ(k)`
(`cycleHeatKernel`) of the heat kernel `p_τ` of `ℤ` (`latticeHeatKernel`); the heat kernel of the
torus `(ℤ/n)^ι` is the product `K_τ(z) = ∏_ν P_τ(z_ν)` (`torusHeatKernel`). It is the kernel of
the lattice heat semigroup: `exp (-t Δ_h) = ∑_z K_{t/h²}(z) T_z` on `(ι → ZMod n) → E`
(`LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_eq_sum`), from the kernel identity of each
direction and the group algebra of the torus.

## Main statements

* `cycleHeatKernel_le`: `P_τ ≤ 1/n + 2 p_τ(0)`, from mass one and the total variation
  `∑_a |P_τ(a+1) - P_τ(a)| ≤ ∑_k |p_τ(k+1) - p_τ(k)| = 2 p_τ(0)`;
* `sum_cycleHeatKernel_mul_exp_le`, `sum_abs_cycleHeatKernel_sub_mul_exp_le`: exponential moments
  of the kernel and of its difference in the periodic distance `|a| = |a.valMinAbs|`;
* the corresponding statements for `torusHeatKernel` with `∑_ν |z_ν|`;
* `sum_abs_torusHeatKernel_sub_le`, `sum_abs_torusHeatKernel_sub_le_inv_sqrt`: the `ℓ¹` gradient
  bound `‖D_μ K_t‖₁ ≤ 2 p_t(0) ≤ t^{-1/2}` on the torus, uniformly in `n` and `d`;
* `sum_torusHeatKernel_sq_le`, `sum_torusHeatKernel_sub_sq_le`: **rs17 (30.1), third line**,
  `‖K_{m²}‖₂² ≤ 5^d / m^d` and `‖D_μ K_{m²}‖₂² ≤ 15 · 20^d / m^{d+2}` for `1 ≤ m ≤ n`;
* `sum_truncatedHeatKernel`, `truncatedHeatKernel_nonneg`, `sum_abs_truncatedHeatKernel_sub_le`:
  **rs17 (30.1), first line**, for `K_{2,T} = ∫_0^T K_t dt` (`truncatedHeatKernel`):
  `‖K_{2,T}‖₁ = T` and `‖D_μ K_{2,T}‖₁ ≤ 2 √T`, so `‖K_{p,m}‖₁ ≤ 4 m^p` at `T = m²`;
* `sum_abs_torusHeatKernel_sub_inv_le`, `LatticeResolvent.norm_latticeDerivCLM_mul_exp_add_le`,
  `LatticeResolvent.norm_latticeDerivCLM_mul_exp_le_exp`: **rs17 (51.3)**, the large-time half:
  `‖K_τ - n^{-d}‖₁ ≤ 2 ((1 + 2 n p_τ(0))^d - 1)`, so `e^{-T Δ}` is within `1/2` of the mean at
  `T = (8 d n)²`; since `D_μ` kills constants, `‖D_μ e^{-t Δ_1}‖ ≤ (2 d n)⁻¹ e^{-(log 2) t / T}`
  for `t ≥ T`, uniformly in `n` (no Fourier expansion).
-/

@[expose] public section

open Finset NormedSpace

/-! ### Sums along the classes modulo `n` -/

namespace ZMod

variable {n : ℕ} [NeZero n]

/-- **Summing a series on `ℤ` class by class modulo `n`**:
`∑_k g(k) F(k mod n) = ∑_a (∑_{k ≡ a} g(k)) F(a)`. -/
theorem tsum_smul_intCast {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {g : ℤ → ℝ} (hg : Summable g) (F : ZMod n → V) :
    ∑' k : ℤ, g k • F k = ∑ a, (∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a}, g k) • F a := by
  have hs : Summable fun k : ℤ ↦ g k • F k := by
    refine Summable.of_norm_bounded (hg.abs.mul_right (∑ a, ‖F a‖)) fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (fun a _ ↦ norm_nonneg (F a)) (mem_univ _)) (abs_nonneg _)
  rw [← (hs.hasSum.tsum_fiberwise ((↑) : ℤ → ZMod n)).tsum_eq, tsum_fintype]
  refine sum_congr rfl fun a _ ↦ ?_
  refine (tsum_congr fun k ↦ ?_).trans ((hg.subtype _).tsum_smul_const (F a))
  have hk : ((k : ℤ) : ZMod n) = a := k.2
  rw [hk]
  rfl

omit [NeZero n] in
/-- **Shifting a class**: `∑_{k ≡ a + c} g(k) = ∑_{k ≡ a} g(k + c)`. -/
theorem tsum_preimage_intCast_add (g : ℤ → ℝ) (a : ZMod n) (c : ℤ) :
    ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a + c}, g k =
      ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a}, g (k + c) := by
  let e : ((↑) : ℤ → ZMod n) ⁻¹' {a} ≃ ((↑) : ℤ → ZMod n) ⁻¹' {a + c} :=
    (Equiv.addRight c).subtypeEquiv fun k ↦ by simp
  exact (e.tsum_eq fun k ↦ g k).symm

/-- The periodic distance is at most the length of any integer lift:
`|(k mod n).valMinAbs| ≤ |k|`. -/
theorem abs_valMinAbs_intCast_le (k : ℤ) : |((k : ZMod n).valMinAbs : ℝ)| ≤ |(k : ℝ)| := by
  have h := ZMod.natAbs_min_of_le_div_two n _ k (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)
  have h' : |(k : ZMod n).valMinAbs| ≤ |k| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast h'

end ZMod

/-! ### The heat kernel of the cycle -/

/-- **The heat kernel of the cycle `ℤ/n`**: `P_τ(a) = ∑_{k ≡ a} p_τ(k)`, the periodisation of the
heat kernel of `ℤ` (`latticeHeatKernel`); the kernel of `exp (τ (T + T⁻¹ - 2))` for the unit step
`T` (`LatticeResolvent.exp_smul_translateUnit_single_eq_sum`). -/
noncomputable def cycleHeatKernel (n : ℕ) (τ : ℝ) (a : ZMod n) : ℝ :=
  ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a}, latticeHeatKernel τ k

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem cycleHeatKernel_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (a : ZMod n) : 0 ≤ cycleHeatKernel n τ a :=
  tsum_nonneg fun k ↦ latticeHeatKernel_nonneg hτ k

/-- **The kernel identity on the cycle**: `∑_k p_τ(k) F(k mod n) = ∑_a P_τ(a) F(a)`. -/
theorem tsum_latticeHeatKernel_smul_intCast {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (τ : ℝ) (F : ZMod n → V) :
    ∑' k : ℤ, latticeHeatKernel τ k • F k = ∑ a, cycleHeatKernel n τ a • F a :=
  ZMod.tsum_smul_intCast (hasSum_latticeHeatKernel τ).summable F

/-- **Mass one**: `∑_a P_τ(a) = 1`. -/
theorem sum_cycleHeatKernel (τ : ℝ) : ∑ a : ZMod n, cycleHeatKernel n τ a = 1 := by
  have h := tsum_latticeHeatKernel_smul_intCast (n := n) (V := ℝ) τ fun _ ↦ 1
  simp only [smul_eq_mul, mul_one] at h
  rw [← h, (hasSum_latticeHeatKernel τ).tsum_eq]

/-- **The cycle kernel is at most `1/n + 2 p_τ(0)`** for `τ ≥ 0`: one step changes `P_τ` by at
most the class sum of `|p_τ(k + 1) - p_τ(k)|`, so `P_τ(a) - P_τ(b)` is at most the total variation
`2 p_τ(0)` (`hasSum_abs_latticeHeatKernel_sub`), and some `P_τ(b) ≤ 1/n`. -/
theorem cycleHeatKernel_le {τ : ℝ} (hτ : 0 ≤ τ) (a : ZMod n) :
    cycleHeatKernel n τ a ≤ (n : ℝ)⁻¹ + 2 * latticeHeatKernel τ 0 := by
  set p := latticeHeatKernel τ
  set P := cycleHeatKernel n τ
  set G : ZMod n → ℝ := fun b ↦ ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {b}, |p (k + 1) - p k|
  have htv := hasSum_abs_latticeHeatKernel_sub hτ
  have hsp : Summable p := (hasSum_latticeHeatKernel τ).summable
  have hsp1 : Summable fun k : ℤ ↦ p (k + 1) :=
    hsp.comp_injective (add_left_injective 1)
  have hstep : ∀ b, P b ≤ P (b + 1) + G b := fun b ↦ by
    have h1 : P (b + 1) = ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {b}, p (k + 1) := by
      have := ZMod.tsum_preimage_intCast_add p b 1
      rwa [Int.cast_one] at this
    have hadd : ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {b}, (p (k + 1) + |p (k + 1) - p k|) =
        ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {b}, p (k + 1) + G b :=
      (hsp1.subtype _).tsum_add (htv.summable.subtype _)
    rw [h1, ← hadd]
    refine (hsp.subtype _).tsum_le_tsum (fun k ↦ ?_)
      ((hsp1.subtype _).add (htv.summable.subtype _))
    have := neg_abs_le (p (k + 1) - p k)
    linarith
  have hG0 : ∀ b, 0 ≤ G b := fun b ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  have hGsum : ∑ b, G b = 2 * p 0 := by
    have h := ZMod.tsum_smul_intCast (n := n) (V := ℝ) htv.summable fun _ ↦ 1
    simp only [smul_eq_mul, mul_one] at h
    rw [← h, htv.tsum_eq]
  have htele : ∀ c : ℕ, P a ≤ P (a + c) + ∑ i ∈ range c, G (a + i) := fun c ↦ by
    induction c with
    | zero => simp
    | succ c ih =>
      have := hstep (a + c)
      rw [add_assoc] at this
      rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
      linarith
  have hinj : ∀ c ≤ n, ∑ i ∈ range c, G (a + i) ≤ ∑ b, G b := fun c hc ↦ by
    rw [← sum_image (f := G) (g := fun i : ℕ ↦ a + (i : ZMod n)) ?_]
    · exact sum_le_univ_sum_of_nonneg hG0
    · intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      have h := add_left_cancel hij
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h
      exact h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨b, -, hb⟩ := exists_le_of_sum_le (s := univ) univ_nonempty (f := P)
    (g := fun _ ↦ (n : ℝ)⁻¹) (by
      rw [sum_cycleHeatKernel, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
        mul_inv_cancel₀ hn])
  have h := htele (b - a).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
  linarith [hinj _ (ZMod.val_lt (b - a)).le]

/-- **The exponential moment of the cycle kernel** in the periodic distance: for `τ, s ≥ 0`,
`∑_a P_τ(a) e^{s |a|} ≤ ∑_k p_τ(k) e^{s |k|} ≤ 2 exp (τ (e^s + e^{-s} - 2))`. -/
theorem sum_cycleHeatKernel_mul_exp_le {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∑ a : ZMod n, cycleHeatKernel n τ a * Real.exp (s * |(a.valMinAbs : ℝ)|) ≤
      2 * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2)) := by
  obtain ⟨hsm, hle⟩ := hasSum_le_latticeHeatKernel_mul_exp_abs hτ s
  refine le_trans ?_ hle
  simp_rw [← smul_eq_mul (a := cycleHeatKernel n τ _)]
  rw [← tsum_latticeHeatKernel_smul_intCast]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ hsm
  · rw [smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (latticeHeatKernel_nonneg hτ k)
    exact mul_le_mul_of_nonneg_left (ZMod.abs_valMinAbs_intCast_le k) hs
  · refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsm
    · exact smul_nonneg (latticeHeatKernel_nonneg hτ k) (Real.exp_pos _).le
    · rw [smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (latticeHeatKernel_nonneg hτ k)
      exact mul_le_mul_of_nonneg_left (ZMod.abs_valMinAbs_intCast_le k) hs

/-- **The exponential moment of the differenced cycle kernel**: for `τ, s ≥ 0`,
`∑_a |P_τ(a - 1) - P_τ(a)| e^{s |a|} ≤ (e^s - e^{-s}) exp (τ (e^s + e^{-s} - 2)) + 2 p_τ(0)`
(`hasSum_le_abs_latticeHeatKernel_sub_mul_exp_abs`; a class sum of differences is at most the
class sum of their absolute values). -/
theorem sum_abs_cycleHeatKernel_sub_mul_exp_le {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∑ a : ZMod n, |cycleHeatKernel n τ (a - 1) - cycleHeatKernel n τ a| *
        Real.exp (s * |(a.valMinAbs : ℝ)|) ≤
      (Real.exp s - Real.exp (-s)) * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2)) +
        2 * latticeHeatKernel τ 0 := by
  obtain ⟨hsm, hle⟩ := hasSum_le_abs_latticeHeatKernel_sub_mul_exp_abs hτ hs
  set f : ℤ → ℝ := fun k ↦ |latticeHeatKernel τ (k - 1) - latticeHeatKernel τ k| with hf
  have hsp : Summable (latticeHeatKernel τ) := (hasSum_latticeHeatKernel τ).summable
  have hsp1 : Summable fun k : ℤ ↦ latticeHeatKernel τ (k - 1) :=
    hsp.comp_injective (sub_left_injective (b := (1 : ℤ)))
  have hfs : Summable f := (hsp1.sub hsp).abs
  have hstep : ∀ a : ZMod n, |cycleHeatKernel n τ (a - 1) - cycleHeatKernel n τ a| ≤
      ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a}, f k := fun a ↦ by
    have h1 : cycleHeatKernel n τ (a - 1) =
        ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a}, latticeHeatKernel τ (k - 1) := by
      have := ZMod.tsum_preimage_intCast_add (latticeHeatKernel τ) a (-1)
      rwa [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at this
    have hsub : ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a},
        (latticeHeatKernel τ (k - 1) - latticeHeatKernel τ k) =
        ∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a}, latticeHeatKernel τ (k - 1) -
          cycleHeatKernel n τ a :=
      (hsp1.subtype _).tsum_sub (hsp.subtype _)
    rw [h1, ← hsub, ← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm ((hsp1.sub hsp).subtype _).norm
  have hneg : Summable fun k : ℤ ↦ f k * Real.exp (s * |(k : ℝ)|) := by
    refine (hsm.comp_injective neg_injective).congr fun k ↦ ?_
    simp only [Function.comp_apply, hf, Int.cast_neg, abs_neg]
    rw [show -k + 1 = -(k - 1) by ring, latticeHeatKernel_neg, latticeHeatKernel_neg, abs_sub_comm]
  have hle' : ∀ k : ℤ, f k * Real.exp (s * |(((k : ZMod n)).valMinAbs : ℝ)|) ≤
      f k * Real.exp (s * |(k : ℝ)|) := fun k ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (ZMod.abs_valMinAbs_intCast_le k) hs)) (abs_nonneg _)
  calc ∑ a : ZMod n, |cycleHeatKernel n τ (a - 1) - cycleHeatKernel n τ a| *
        Real.exp (s * |(a.valMinAbs : ℝ)|)
      ≤ ∑ a : ZMod n, (∑' k : ((↑) : ℤ → ZMod n) ⁻¹' {a}, f k) *
          Real.exp (s * |(a.valMinAbs : ℝ)|) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hstep a) (Real.exp_pos _).le
    _ = ∑' k : ℤ, f k * Real.exp (s * |(((k : ZMod n)).valMinAbs : ℝ)|) := by
        have := ZMod.tsum_smul_intCast (V := ℝ) hfs
          fun a : ZMod n ↦ Real.exp (s * |(a.valMinAbs : ℝ)|)
        simp only [smul_eq_mul] at this
        exact this.symm
    _ ≤ ∑' k : ℤ, f k * Real.exp (s * |(k : ℝ)|) :=
        Summable.tsum_le_tsum hle' (Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle' hneg) hneg
    _ = ∑' k : ℤ, |latticeHeatKernel τ (k + 1) - latticeHeatKernel τ k| *
          Real.exp (s * |(k : ℝ)|) := by
        rw [← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        simp only [Equiv.neg_apply, hf, Int.cast_neg, abs_neg]
        rw [show -k - 1 = -(k + 1) by ring, latticeHeatKernel_neg, latticeHeatKernel_neg,
          abs_sub_comm]
    _ ≤ _ := hle

/-! ### The heat kernel of the torus -/

/-- **The heat kernel of the torus `(ℤ/n)^ι`**: `K_τ(z) = ∏_ν P_τ(z_ν)`, the kernel of the lattice
heat semigroup (`LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_eq_sum`). -/
noncomputable def torusHeatKernel {ι : Type*} [Fintype ι] (n : ℕ) (τ : ℝ) (z : ι → ZMod n) : ℝ :=
  ∏ ν, cycleHeatKernel n τ (z ν)

variable {ι : Type*} [Fintype ι]

omit [NeZero n] in
theorem torusHeatKernel_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (z : ι → ZMod n) :
    0 ≤ torusHeatKernel n τ z :=
  prod_nonneg fun _ _ ↦ cycleHeatKernel_nonneg hτ _

/-- **Mass one**: `∑_z K_τ(z) = 1`. -/
theorem sum_torusHeatKernel [DecidableEq ι] (τ : ℝ) :
    ∑ z : ι → ZMod n, torusHeatKernel n τ z = 1 := by
  simp only [torusHeatKernel]
  rw [← Fintype.prod_sum (fun _ a ↦ cycleHeatKernel n τ a)]
  simp [sum_cycleHeatKernel]

/-- **The torus kernel is at most `(1/n + 2 p_τ(0))^d`**. -/
theorem torusHeatKernel_le {τ : ℝ} (hτ : 0 ≤ τ) (z : ι → ZMod n) :
    torusHeatKernel n τ z ≤ ((n : ℝ)⁻¹ + 2 * latticeHeatKernel τ 0) ^ Fintype.card ι :=
  (prod_le_prod₀ (fun _ _ ↦ cycleHeatKernel_nonneg hτ _)
    fun _ _ ↦ cycleHeatKernel_le hτ _).trans_eq (by rw [prod_const, card_univ])

/-- **The exponential moment of the torus kernel** in the `ℓ¹` periodic distance: for `τ, s ≥ 0`,
`∑_z K_τ(z) e^{s ∑_ν |z_ν|} ≤ (2 exp (τ (e^s + e^{-s} - 2)))^d`. -/
theorem sum_torusHeatKernel_mul_exp_le [DecidableEq ι] {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∑ z : ι → ZMod n, torusHeatKernel n τ z * Real.exp (s * ∑ ν, |((z ν).valMinAbs : ℝ)|) ≤
      (2 * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2))) ^ Fintype.card ι := by
  have h : ∀ z : ι → ZMod n,
      torusHeatKernel n τ z * Real.exp (s * ∑ ν, |((z ν).valMinAbs : ℝ)|) =
        ∏ ν, cycleHeatKernel n τ (z ν) * Real.exp (s * |((z ν).valMinAbs : ℝ)|) := fun z ↦ by
    rw [torusHeatKernel, mul_sum, Real.exp_sum, ← prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum fun _ a ↦ cycleHeatKernel n τ a * Real.exp (s * |(a.valMinAbs : ℝ)|)]
  exact (prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (cycleHeatKernel_nonneg hτ a)
    (Real.exp_pos _).le) fun _ _ ↦ sum_cycleHeatKernel_mul_exp_le hτ hs).trans_eq
    (by rw [prod_const, card_univ])

/-- **The exponential moment of the differenced torus kernel**: for `τ, s ≥ 0` and a direction
`μ`, `∑_z |K_τ(z - e_μ) - K_τ(z)| e^{s ∑_ν |z_ν|}` is at most the one-dimensional bound
(`sum_abs_cycleHeatKernel_sub_mul_exp_le`) times `(2 exp (τ (e^s + e^{-s} - 2)))^{d-1}`. -/
theorem sum_abs_torusHeatKernel_sub_mul_exp_le [DecidableEq ι] {τ s : ℝ} (hτ : 0 ≤ τ)
    (hs : 0 ≤ s) (μ : ι) :
    ∑ z : ι → ZMod n, |torusHeatKernel n τ (z - Pi.single μ 1) - torusHeatKernel n τ z| *
        Real.exp (s * ∑ ν, |((z ν).valMinAbs : ℝ)|) ≤
      ((Real.exp s - Real.exp (-s)) * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2)) +
        2 * latticeHeatKernel τ 0) *
        (2 * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2))) ^ (Fintype.card ι - 1) := by
  set P := cycleHeatKernel n τ
  set e : ZMod n → ℝ := fun a ↦ Real.exp (s * |(a.valMinAbs : ℝ)|) with he
  set F : ι → ZMod n → ℝ := fun ν a ↦
    if ν = μ then |P (a - 1) - P a| * e a else P a * e a with hF
  have hFoff : ∀ w : ι → ZMod n,
      ∏ ν ∈ univ.erase μ, F ν (w ν) = ∏ ν ∈ univ.erase μ, P (w ν) * e (w ν) :=
    fun w ↦ prod_congr rfl fun ν hν ↦ by simp [hF, ne_of_mem_erase hν]
  have hK : ∀ w : ι → ZMod n,
      torusHeatKernel n τ w = P (w μ) * ∏ ν ∈ univ.erase μ, P (w ν) :=
    fun w ↦ (mul_prod_erase univ _ (mem_univ μ)).symm
  have h : ∀ z : ι → ZMod n,
      |torusHeatKernel n τ (z - Pi.single μ 1) - torusHeatKernel n τ z| *
        Real.exp (s * ∑ ν, |((z ν).valMinAbs : ℝ)|) = ∏ ν, F ν (z ν) := fun z ↦ by
    have hoff : ∏ ν ∈ univ.erase μ, P ((z - Pi.single μ (1 : ZMod n) : ι → ZMod n) ν) =
        ∏ ν ∈ univ.erase μ, P (z ν) :=
      prod_congr rfl fun ν hν ↦ by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hν), sub_zero]
    rw [hK, hK, hoff, Pi.sub_apply, Pi.single_eq_same, ← sub_mul, abs_mul,
      abs_of_nonneg (prod_nonneg fun _ _ ↦ cycleHeatKernel_nonneg hτ _), mul_sum, Real.exp_sum,
      ← mul_prod_erase univ (fun ν ↦ Real.exp (s * |((z ν).valMinAbs : ℝ)|)) (mem_univ μ),
      ← mul_prod_erase univ (fun ν ↦ F ν (z ν)) (mem_univ μ), hFoff, prod_mul_distrib]
    simp only [hF, he, ↓reduceIte]
    ring
  simp_rw [h]
  rw [← Fintype.prod_sum F, ← mul_prod_erase univ (fun ν ↦ ∑ a, F ν a) (mem_univ μ)]
  have hμ : ∑ a, F μ a = ∑ a : ZMod n, |P (a - 1) - P a| * e a := by simp [hF]
  have hE : ∀ ν ∈ univ.erase μ, ∑ a, F ν a ≤ 2 * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2)) :=
    fun ν hν ↦ by
      simpa [hF, ne_of_mem_erase hν] using sum_cycleHeatKernel_mul_exp_le (n := n) hτ hs
  refine mul_le_mul (hμ ▸ sum_abs_cycleHeatKernel_sub_mul_exp_le hτ hs) ?_
    (prod_nonneg fun ν _ ↦ sum_nonneg fun a _ ↦ ?_) ?_
  · refine (prod_le_prod₀ (fun ν _ ↦ sum_nonneg fun a _ ↦ ?_) hE).trans_eq ?_
    · simp only [hF]
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      · exact mul_nonneg (cycleHeatKernel_nonneg hτ a) (Real.exp_pos _).le
    · rw [prod_const, card_erase_of_mem (mem_univ μ), card_univ]
  · simp only [hF]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    · exact mul_nonneg (cycleHeatKernel_nonneg hτ a) (Real.exp_pos _).le
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
      (Real.exp_pos _).le) (mul_nonneg zero_le_two (latticeHeatKernel_nonneg hτ 0))

/-- **The `ℓ¹` norm of the differenced torus kernel**: `∑_z |K_τ(z - e_μ) - K_τ(z)| ≤ 2 p_τ(0)`
for `τ ≥ 0`, uniformly in `n` and `d`: the differenced direction contributes the total variation
of the cycle kernel (`sum_abs_cycleHeatKernel_sub_mul_exp_le` at `s = 0`), the others their mass
one. -/
theorem sum_abs_torusHeatKernel_sub_le [DecidableEq ι] {τ : ℝ} (hτ : 0 ≤ τ) (μ : ι) :
    ∑ z : ι → ZMod n, |torusHeatKernel n τ (z - Pi.single μ 1) - torusHeatKernel n τ z| ≤
      2 * latticeHeatKernel τ 0 := by
  set P := cycleHeatKernel n τ
  set F : ι → ZMod n → ℝ := fun ν a ↦ if ν = μ then |P (a - 1) - P a| else P a with hF
  have hK : ∀ w : ι → ZMod n,
      torusHeatKernel n τ w = P (w μ) * ∏ ν ∈ univ.erase μ, P (w ν) :=
    fun w ↦ (mul_prod_erase univ _ (mem_univ μ)).symm
  have h : ∀ z : ι → ZMod n,
      |torusHeatKernel n τ (z - Pi.single μ 1) - torusHeatKernel n τ z| = ∏ ν, F ν (z ν) :=
    fun z ↦ by
      have hoff : ∏ ν ∈ univ.erase μ, P ((z - Pi.single μ (1 : ZMod n) : ι → ZMod n) ν) =
          ∏ ν ∈ univ.erase μ, P (z ν) :=
        prod_congr rfl fun ν hν ↦ by
          rw [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hν), sub_zero]
      rw [hK, hK, hoff, Pi.sub_apply, Pi.single_eq_same, ← sub_mul, abs_mul,
        abs_of_nonneg (prod_nonneg fun _ _ ↦ cycleHeatKernel_nonneg hτ _),
        ← mul_prod_erase univ (fun ν ↦ F ν (z ν)) (mem_univ μ)]
      congr 1
      · simp [hF]
      · exact prod_congr rfl fun ν hν ↦ by simp [hF, P, ne_of_mem_erase hν]
  simp_rw [h]
  rw [← Fintype.prod_sum F, ← mul_prod_erase univ (fun ν ↦ ∑ a, F ν a) (mem_univ μ)]
  have hμ : ∑ a, F μ a ≤ 2 * latticeHeatKernel τ 0 := by
    have h0 := sum_abs_cycleHeatKernel_sub_mul_exp_le (n := n) hτ le_rfl
    simp only [zero_mul, Real.exp_zero, mul_one, neg_zero, sub_self, zero_add] at h0
    simpa [hF] using h0
  have hE : ∏ ν ∈ univ.erase μ, ∑ a, F ν a = 1 :=
    prod_eq_one fun ν hν ↦ by simpa [hF, ne_of_mem_erase hν] using sum_cycleHeatKernel τ
  rw [hE, mul_one]
  exact hμ

/-- **The `ℓ¹` gradient bound of the torus heat kernel** (rs17 §51.1, sharper than
`2 t^{-1/2}`): `∑_z |K_t(z - e_μ) - K_t(z)| ≤ t^{-1/2}` for `t > 0`, from
`p_t(0) ≤ (4t)^{-1/2}` (`latticeHeatKernel_zero_le_inv_sqrt`). -/
theorem sum_abs_torusHeatKernel_sub_le_inv_sqrt [DecidableEq ι] {t : ℝ} (ht : 0 < t) (μ : ι) :
    ∑ z : ι → ZMod n, |torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z| ≤
      (√t)⁻¹ := by
  refine (sum_abs_torusHeatKernel_sub_le ht.le μ).trans ?_
  have hp := latticeHeatKernel_zero_le_inv_sqrt ht
  have h4 : √(4 * t) = 2 * √t := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h4, mul_inv] at hp
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  linarith

/-! ### The kernel of the lattice heat semigroup -/

namespace LatticeResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The lattice heat semigroup of the torus is convolution with `torusHeatKernel`**: on
`(ι → ZMod n) → E`, `exp (-t Δ_h) = ∑_z K_{t/h²}(z) T_z` with `T_z f = f (· + z)`. The `d`
directions commute; in each, `exp (τ (T_ν + T_ν⁻¹ - 2)) = ∑_a P_τ(a) T_{a e_ν}` (the kernel
identity `NormedSpace.hasSum_latticeHeatKernel_smul_zpow`, classes modulo `n`), and the product is
computed in the group algebra `ℝ[(ℤ/n)^ι]` (`AddMonoidAlgebra.lift`). -/
theorem exp_neg_smul_latticeLaplacianCLM_eq_sum [DecidableEq ι] (h t : ℝ) :
    exp ((-t) • latticeLaplacianCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) h) =
      ∑ z : ι → ZMod n, torusHeatKernel n (t * (h ^ 2)⁻¹) z • translateCLM z := by
  let +nondep : NormedAlgebra ℚ (((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E)) :=
    .restrictScalars ℚ ℝ _
  set τ := t * (h ^ 2)⁻¹ with hτ
  set e : ι → ι → ZMod n := fun ν ↦ Pi.single ν 1 with he
  set A : ι → ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E) := fun ν ↦
    τ • (translateCLM (e ν) + translateCLM (-e ν) - 2) with hA
  have hsum : (-t) • latticeLaplacianCLM E e h = ∑ ν, A ν := by
    have h2 : (2 : ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E)) = (2 : ℝ) • 1 := by
      rw [two_smul, one_add_one_eq_two]
    simp only [hA, ← smul_sum, sum_sub_distrib, sum_const, card_univ, h2, latticeLaplacianCLM,
      neighbourSumCLM, ← ContinuousLinearMap.one_def, hτ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    module
  have hc : ∀ v w : ι → ZMod n,
      Commute (translateCLM v : ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E)) (translateCLM w) :=
    commute_translateCLM
  have hcomm : ((univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute A) :=
    fun μ _ ν _ _ ↦
      ((((((hc _ _).add_right (hc _ _)).add_left ((hc _ _).add_right (hc _ _))).sub_right
        (Commute.ofNat_right _ 2)).sub_left ((Commute.ofNat_left 2 _).sub_right
        (Commute.ofNat_left 2 2))).smul_left τ).smul_right τ
  rw [hsum, exp_sum_of_commute _ _ hcomm]
  let F : Multiplicative (ι → ZMod n) →* (((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E)) :=
    { toFun := fun v ↦ translateCLM v.toAdd
      map_one' := translateCLM_zero
      map_mul' := fun a b ↦ translateCLM_add _ _ }
  let φ := AddMonoidAlgebra.lift ℝ (((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E)) (ι → ZMod n) F
  set c : ι → AddMonoidAlgebra ℝ (ι → ZMod n) := fun ν ↦
    ∑ a : ZMod n, AddMonoidAlgebra.single (Pi.single ν a) (cycleHeatKernel n τ a) with hcdef
  have hdir : ∀ ν, exp (A ν) = φ (c ν) := fun ν ↦ by
    have h1 := (NormedSpace.hasSum_latticeHeatKernel_smul_zpow (translateUnit E (e ν)) τ).tsum_eq
    simp only [translateUnit_zpow] at h1
    have hk : ∀ k : ℤ, k • e ν = Pi.single ν (k : ZMod n) := fun k ↦ by
      funext μ
      by_cases hμ : μ = ν
      · subst hμ; simp [he]
      · simp [he, Pi.single_eq_of_ne hμ]
    simp only [hk] at h1
    rw [tsum_latticeHeatKernel_smul_intCast τ fun a : ZMod n ↦
      (translateCLM (Pi.single ν a : ι → ZMod n) :
        ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E))] at h1
    rw [hcdef, map_sum]
    simp only [φ, AddMonoidAlgebra.lift_single]
    exact h1.symm
  refine (noncommProd_congr rfl (fun ν _ ↦ hdir ν) _).trans ?_
  refine (map_noncommProd univ c (fun μ _ ν _ _ ↦ Commute.all (c μ) (c ν)) φ).symm.trans ?_
  refine (congrArg φ (noncommProd_eq_prod univ c)).trans ?_
  have hprod : ∏ ν, c ν =
      ∑ z : ι → ZMod n, AddMonoidAlgebra.single z (torusHeatKernel n τ z) := by
    simp only [hcdef]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [AddMonoidAlgebra.prod_single, univ_sum_single]
    rfl
  rw [hprod, map_sum]
  simp [φ, F]

/-- **The lattice heat semigroup of the torus, pointwise**:
`(exp (-t Δ_h) f)(x) = ∑_z K_{t/h²}(z) f(x + z)`. -/
theorem exp_neg_smul_latticeLaplacianCLM_apply [DecidableEq ι] (h t : ℝ)
    (f : (ι → ZMod n) → E) (x : ι → ZMod n) :
    exp ((-t) • latticeLaplacianCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) h) f x =
      ∑ z : ι → ZMod n, torusHeatKernel n (t * (h ^ 2)⁻¹) z • f (x + z) := by
  rw [exp_neg_smul_latticeLaplacianCLM_eq_sum]
  simp

/-- **The two-point heat kernel of the torus**: `(exp (-t Δ_h) δ_z)(x) = K_{t/h²}(z - x)`. -/
theorem exp_neg_smul_latticeLaplacianCLM_single_apply [DecidableEq ι] (h t : ℝ)
    (z x : ι → ZMod n) :
    exp ((-t) • latticeLaplacianCLM ℝ (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) h)
      (Pi.single z 1) x = torusHeatKernel n (t * (h ^ 2)⁻¹) (z - x) := by
  rw [exp_neg_smul_latticeLaplacianCLM_apply, sum_eq_single (z - x)]
  · simp
  · intro w _ hw
    rw [Pi.single_eq_of_ne (fun hxz ↦ hw (by rw [← hxz]; abel)), smul_zero]
  · simp

end LatticeResolvent

/-- **The torus kernel is continuous in time**: `K_t(z) = (exp (-t Δ_1) δ_z)(0)`. -/
theorem continuous_torusHeatKernel (z : ι → ZMod n) :
    Continuous fun t ↦ torusHeatKernel n t z := by
  classical
  let +nondep : NormedAlgebra ℚ (((ι → ZMod n) → ℝ) →L[ℝ] ((ι → ZMod n) → ℝ)) :=
    .restrictScalars ℚ ℝ _
  have h : ∀ t, torusHeatKernel n t z = exp ((-t) • LatticeResolvent.latticeLaplacianCLM ℝ
      (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1) (Pi.single z 1) 0 := fun t ↦ by
    rw [LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_single_apply]
    simp
  simp_rw [h]
  exact (continuous_apply 0).comp ((ContinuousLinearMap.apply ℝ _ (Pi.single z 1)).continuous.comp
    (exp_continuous.comp (continuous_neg.smul continuous_const)))

/-! ### The time scale `(t + 1)^{-1/2}` -/

/-- **The time scale of the torus kernel**: for `0 ≤ t ≤ n²`,
`1/n + 2 p_t(0) ≤ 5 (t + 1)^{-1/2}` (`latticeHeatKernel_zero_le_inv_sqrt` for `t ≥ 1`,
`latticeHeatKernel_zero_le_one` below). -/
theorem inv_natCast_add_two_mul_latticeHeatKernel_zero_le {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ (n : ℝ) ^ 2) :
    (n : ℝ)⁻¹ + 2 * latticeHeatKernel t 0 ≤ 5 * (√(t + 1))⁻¹ := by
  set r := (√(t + 1))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hr2 : r ^ 2 = (t + 1)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt (by linarith)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hp0 := latticeHeatKernel_nonneg ht 0
  have h1 : (n : ℝ)⁻¹ ≤ 2 * r := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, hr2, inv_pow,
      ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
      div_le_iff₀ (by norm_num)]
    nlinarith
  have h2 : 2 * latticeHeatKernel t 0 ≤ 3 * r := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, hr2]
    rcases le_or_gt 1 t with ht1 | ht1
    · have hp := latticeHeatKernel_zero_le_inv_sqrt (by linarith : 0 < t)
      have hsq : latticeHeatKernel t 0 ^ 2 ≤ (4 * t)⁻¹ := by
        rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 4 * t), ← inv_pow]
        exact pow_le_pow_left₀ hp0 hp 2
      have : (2 : ℝ) ^ 2 * (4 * t)⁻¹ ≤ 3 ^ 2 * (t + 1)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      nlinarith
    · have hp := latticeHeatKernel_zero_le_one ht
      have : (2 : ℝ) ^ 2 ≤ 3 ^ 2 * (t + 1)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith [pow_le_one₀ hp0 hp (n := 2)]
  linarith

/-- **The gradient of the heat semigroup at half time, on the time scale**: for `t ≥ 0`,
`‖D_μ e^{-(t/2) Δ_1}‖ ≤ 3 (t + 1)^{-1/2}` (`norm_latticeDerivCLM_mul_exp_le` for `t ≥ 1`, the
crude bound `‖D_μ‖ ‖e^{-(t/2) Δ_1}‖ ≤ 2` below). -/
theorem LatticeResolvent.norm_latticeDerivCLM_mul_exp_half_le {X E : Type*} [AddCommGroup X]
    [Fintype X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (e : ι → X) {t : ℝ}
    (ht : 0 ≤ t) (μ : ι) :
    ‖LatticeResolvent.latticeDerivCLM E e 1 μ *
        exp ((-(t / 2)) • LatticeResolvent.latticeLaplacianCLM E e 1)‖ ≤ 3 * (√(t + 1))⁻¹ := by
  set r := (√(t + 1))⁻¹ with hr
  have hr2 : r ^ 2 = (t + 1)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt (by linarith)]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hr2]
  rcases le_or_gt 1 t with ht1 | ht1
  · have h := LatticeResolvent.norm_latticeDerivCLM_mul_exp_le (E := E) e one_pos
      (by linarith : 0 < t / 2) μ
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [inv_pow, Real.sq_sqrt (by linarith), inv_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have hD : ‖LatticeResolvent.latticeDerivCLM E e 1 μ‖ ≤ 2 := by
      rw [LatticeResolvent.latticeDerivCLM, inv_one, one_smul]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(1 : (X → E) →L[ℝ] (X → E))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith [LatticeResolvent.norm_translateCLM_le (E := E) (e μ)]
    have hS := LatticeResolvent.norm_exp_neg_smul_latticeLaplacianCLM_le_one (E := E) e 1
      (by linarith : 0 ≤ t / 2)
    have h := (norm_mul_le _ _).trans (mul_le_mul hD hS (norm_nonneg _) zero_le_two)
    rw [mul_one] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    nlinarith

/-- **The torus kernel on the time scale**: `K_t ≤ (5 (t + 1)^{-1/2})^d` for `0 ≤ t ≤ n²`. -/
theorem torusHeatKernel_le_pow {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ (n : ℝ) ^ 2) (z : ι → ZMod n) :
    torusHeatKernel n t z ≤ (5 * (√(t + 1))⁻¹) ^ Fintype.card ι :=
  (torusHeatKernel_le ht z).trans (pow_le_pow_left₀ (add_nonneg (by positivity)
    (mul_nonneg zero_le_two (latticeHeatKernel_nonneg ht 0)))
    (inv_natCast_add_two_mul_latticeHeatKernel_zero_le ht htn) _)

/-- **The differenced torus kernel, pointwise**: for `t ≥ 0`,
`|K_t(z - e_μ) - K_t(z)| ≤ ‖D_μ e^{-(t/2) Δ_1}‖ (1/n + 2 p_{t/2}(0))^d`: split the heat time,
`D_μ e^{-t Δ_1} δ_z = (D_μ e^{-(t/2) Δ_1}) (e^{-(t/2) Δ_1} δ_z)`. -/
theorem abs_torusHeatKernel_sub_le [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t) (z : ι → ZMod n)
    (μ : ι) :
    |torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z| ≤
      ‖LatticeResolvent.latticeDerivCLM ℝ (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1 μ *
          exp ((-(t / 2)) • LatticeResolvent.latticeLaplacianCLM ℝ
            (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1)‖ *
        ((n : ℝ)⁻¹ + 2 * latticeHeatKernel (t / 2) 0) ^ Fintype.card ι := by
  let +nondep : NormedAlgebra ℚ (((ι → ZMod n) → ℝ) →L[ℝ] ((ι → ZMod n) → ℝ)) :=
    .restrictScalars ℚ ℝ _
  set Δ := LatticeResolvent.latticeLaplacianCLM ℝ
    (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1
  set S := exp ((-(t / 2)) • Δ)
  set D := LatticeResolvent.latticeDerivCLM ℝ
    (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1 μ
  have hsplit : exp ((-t) • Δ) = S * S := by
    rw [← exp_add_of_commute (Commute.refl _), ← add_smul]
    congr 2
    ring
  have hkey : torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z =
      (D * S) (S (Pi.single z 1)) 0 := by
    change _ = D ((S * S) (Pi.single z 1)) 0
    rw [← hsplit, LatticeResolvent.latticeDerivCLM_apply,
      LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_single_apply,
      LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_single_apply]
    simp
  rw [hkey, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm ((D * S) (S (Pi.single z 1))) 0).trans
    (((D * S).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (add_nonneg (by positivity)
    (mul_nonneg zero_le_two (latticeHeatKernel_nonneg (by linarith) 0))) _)).2 fun x ↦ ?_
  rw [LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_single_apply, one_pow, inv_one, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (torusHeatKernel_nonneg (by linarith) _)]
  exact torusHeatKernel_le (by linarith) _

/-- **The differenced torus kernel on the time scale**: for `0 ≤ t ≤ n²`,
`|K_t(z - e_μ) - K_t(z)| ≤ 3 r (10 r)^d` with `r = (t + 1)^{-1/2}`. -/
theorem abs_torusHeatKernel_sub_le_pow [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ (n : ℝ) ^ 2) (z : ι → ZMod n) (μ : ι) :
    |torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z| ≤
      3 * (√(t + 1))⁻¹ * (10 * (√(t + 1))⁻¹) ^ Fintype.card ι := by
  refine (abs_torusHeatKernel_sub_le ht z μ).trans (mul_le_mul
    (LatticeResolvent.norm_latticeDerivCLM_mul_exp_half_le _ ht μ) (pow_le_pow_left₀
      (add_nonneg (by positivity) (mul_nonneg zero_le_two
        (latticeHeatKernel_nonneg (by linarith) 0))) ?_ _) (pow_nonneg (add_nonneg (by positivity)
          (mul_nonneg zero_le_two (latticeHeatKernel_nonneg (by linarith) 0))) _) (by positivity))
  refine (inv_natCast_add_two_mul_latticeHeatKernel_zero_le (by linarith) (by linarith)).trans ?_
  have h2 : (√(t / 2 + 1))⁻¹ ≤ 2 * (√(t + 1))⁻¹ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ← div_eq_mul_inv,
      inv_le_comm₀ (by linarith) (by positivity), inv_div, div_le_iff₀ (by norm_num)]
    linarith
  linarith

/-! ### Truncation in time -/

/-- **Minkowski's inequality for a time integral of finitely many functions**: if
`∑_{z ∈ S} f_t(z)² ≤ B` on `Ι 0 T` and each `f_·(z)` is integrable, then
`∑_{z ∈ S} (∫_0^T f_t(z) dt)² ≤ T² B`. -/
theorem sum_sq_intervalIntegral_le {Z : Type*} (S : Finset Z) {f : ℝ → Z → ℝ} {T B : ℝ}
    (hT : 0 ≤ T) (hf : ∀ z ∈ S, IntervalIntegrable (fun t ↦ f t z) MeasureTheory.volume 0 T)
    (hB : ∀ t ∈ Set.uIoc 0 T, ∑ z ∈ S, f t z ^ 2 ≤ B) :
    ∑ z ∈ S, (∫ t in (0)..T, f t z) ^ 2 ≤ T ^ 2 * B := by
  set F : Z → ℝ := fun z ↦ ∫ t in (0)..T, f t z
  set Q := ∑ z ∈ S, F z ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B ∨ T = 0 := by
    rcases eq_or_lt_of_le hT with h | h
    · exact Or.inr h.symm
    · exact Or.inl ((sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hB T (by
        simp [Set.uIoc, h.le, h])))
  rcases hB0 with hB0 | hT0
  · have hint : Q = ∫ t in (0)..T, ∑ z ∈ S, F z * f t z := by
      rw [intervalIntegral.integral_finsetSum fun z hz ↦ (hf z hz).const_mul _]
      exact sum_congr rfl fun z _ ↦ by rw [intervalIntegral.integral_const_mul, sq]
    have hle : Q ≤ √Q * √B * T := by
      calc Q ≤ ‖∫ t in (0)..T, ∑ z ∈ S, F z * f t z‖ := by rw [← hint]; exact le_abs_self _
        _ ≤ √Q * √B * |T - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [Real.norm_eq_abs]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ ↦
            (abs_mul _ _).le).trans ?_)
          refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
          simp only [sq_abs]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB t ht)) (Real.sqrt_nonneg _)
        _ = √Q * √B * T := by rw [sub_zero, abs_of_nonneg hT]
    have hsq : √Q ≤ √B * T := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg Q) with h | h
      · rw [← h]; positivity
      · have : √Q * √Q ≤ √Q * (√B * T) := by
          rw [Real.mul_self_sqrt hQ0]; linarith
        exact le_of_mul_le_mul_left this h
    calc Q = √Q ^ 2 := (Real.sq_sqrt hQ0).symm
      _ ≤ (√B * T) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      _ = T ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB0]; ring
  · simp [Q, F, hT0]

/-- **The truncated heat kernel of the torus**, `K_{2,T}(w) = ∫_0^T K_t(w) dt` (rs17 §30.1 with
`T = m²`): the heat-time integral of `torusHeatKernel` up to `T`. -/
noncomputable def truncatedHeatKernel (n : ℕ) (T : ℝ) (w : ι → ZMod n) : ℝ :=
  ∫ t in (0)..T, torusHeatKernel n t w

/-! ### The truncated kernel in `ℓ¹` (rs17 (30.1), first line) -/

omit [NeZero n] in
theorem truncatedHeatKernel_nonneg {T : ℝ} (hT : 0 ≤ T) (w : ι → ZMod n) :
    0 ≤ truncatedHeatKernel n T w :=
  intervalIntegral.integral_nonneg hT fun _ ht ↦ torusHeatKernel_nonneg ht.1 w

/-- **rs17 (30.1), first line, `p = 2`**: the truncated kernel has mass `T`,
`∑_z K_{2,T}(z) = T`; it is nonnegative for `T ≥ 0` (`truncatedHeatKernel_nonneg`), so at
`T = m²`, `‖K_{2,m}‖₁ = m² ≤ 4 m²`. -/
theorem sum_truncatedHeatKernel [DecidableEq ι] (T : ℝ) :
    ∑ z : ι → ZMod n, truncatedHeatKernel n T z = T := by
  unfold truncatedHeatKernel
  rw [← intervalIntegral.integral_finsetSum fun z _ ↦
    (continuous_torusHeatKernel z).intervalIntegrable 0 T]
  simp [sum_torusHeatKernel]

/-- **rs17 (30.1), first line, `p = 1`**: the difference `K_{1,T}` of the truncated kernel in a
direction `μ` has `∑_z |K_{2,T}(z - e_μ) - K_{2,T}(z)| ≤ 2 √T` for `T ≥ 0`, the heat-time integral
of `∑_z |K_t(z - e_μ) - K_t(z)| ≤ t^{-1/2}` (`sum_abs_torusHeatKernel_sub_le_inv_sqrt`); at
`T = m²`, `‖K_{1,m}‖₁ ≤ 2 m ≤ 4 m`. -/
theorem sum_abs_truncatedHeatKernel_sub_le [DecidableEq ι] {T : ℝ} (hT : 0 ≤ T) (μ : ι) :
    ∑ z : ι → ZMod n, |truncatedHeatKernel n T (z - Pi.single μ 1) - truncatedHeatKernel n T z| ≤
      2 * √T := by
  have hi (z : ι → ZMod n) : IntervalIntegrable (fun t ↦ torusHeatKernel n t (z - Pi.single μ 1) -
      torusHeatKernel n t z) MeasureTheory.volume 0 T :=
    ((continuous_torusHeatKernel _).sub (continuous_torusHeatKernel z)).intervalIntegrable 0 T
  have hsub (z : ι → ZMod n) : truncatedHeatKernel n T (z - Pi.single μ 1) -
      truncatedHeatKernel n T z = ∫ t in (0)..T,
        (torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z) :=
    (intervalIntegral.integral_sub ((continuous_torusHeatKernel _).intervalIntegrable 0 T)
      ((continuous_torusHeatKernel z).intervalIntegrable 0 T)).symm
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  calc ∑ z : ι → ZMod n, |truncatedHeatKernel n T (z - Pi.single μ 1) -
        truncatedHeatKernel n T z|
      ≤ ∑ z : ι → ZMod n, ∫ t in (0)..T,
          |torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z| :=
        sum_le_sum fun z _ ↦ by rw [hsub]; exact intervalIntegral.abs_integral_le_integral_abs hT
    _ = ∫ t in (0)..T, ∑ z : ι → ZMod n,
          |torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z| :=
        (intervalIntegral.integral_finsetSum fun z _ ↦ (hi z).abs).symm
    _ ≤ ∫ t in (0)..T, t ^ (-(1 / 2) : ℝ) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hT
          ((continuous_finsetSum _ fun z _ ↦ ((continuous_torusHeatKernel _).sub
            (continuous_torusHeatKernel z)).abs).intervalIntegrable 0 T)
          (intervalIntegral.intervalIntegrable_rpow' hr) fun t ht ↦ ?_
        refine (sum_abs_torusHeatKernel_sub_le_inv_sqrt ht.1 μ).trans_eq ?_
        rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
    _ = 2 * √T := by
        rw [integral_rpow (Or.inl hr), Real.zero_rpow (by norm_num), sub_zero,
          Real.sqrt_eq_rpow]
        norm_num
        ring

/-! ### The kernel at the end of the truncation (rs17 (30.1), third line) -/

/-- **rs17 (30.1), third line, `p = 2`**: for a scale `1 ≤ m ≤ n`,
`∑_z K_{m²}(z)² ≤ 5^d / m^d`, i.e. `‖p_{m²}‖₂ ≤ H_d m^{-d/2}` (`‖K‖₂² ≤ sup K · ∑ K`). -/
theorem sum_torusHeatKernel_sq_le [DecidableEq ι] {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ z : ι → ZMod n, torusHeatKernel n (m ^ 2) z ^ 2 ≤
      5 ^ Fintype.card ι / m ^ Fintype.card ι := by
  have ht : (0 : ℝ) ≤ m ^ 2 := by positivity
  have hr : (√(m ^ 2 + 1))⁻¹ ≤ m⁻¹ :=
    inv_anti₀ (by linarith) (Real.le_sqrt_of_sq_le (by linarith))
  have hsup := torusHeatKernel_le_pow (n := n) (ι := ι) ht (pow_le_pow_left₀ (by linarith) hmn 2)
  calc ∑ z : ι → ZMod n, torusHeatKernel n (m ^ 2) z ^ 2
      ≤ ∑ z : ι → ZMod n, (5 * (√(m ^ 2 + 1))⁻¹) ^ Fintype.card ι * torusHeatKernel n (m ^ 2) z :=
        sum_le_sum fun z _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hsup z) (torusHeatKernel_nonneg ht z)
    _ = (5 * (√(m ^ 2 + 1))⁻¹) ^ Fintype.card ι := by rw [← mul_sum, sum_torusHeatKernel, mul_one]
    _ ≤ (5 * m⁻¹) ^ Fintype.card ι :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 5 ^ Fintype.card ι / m ^ Fintype.card ι := by rw [mul_pow, inv_pow, div_eq_mul_inv]

/-- **rs17 (30.1), third line, `p = 1`**: for a scale `1 ≤ m ≤ n` and a direction `μ`,
`∑_z (K_{m²}(z - e_μ) - K_{m²}(z))² ≤ 15 · 20^d / m^{d+2}`, i.e.
`‖D_μ p_{m²}‖₂ ≤ H_d m^{-1-d/2}` (`‖F‖₂² ≤ sup |F| · ∑ |F|`, with `∑ |F| ≤ 2^{d-1} · 2 p_{m²}(0)`
from `sum_abs_torusHeatKernel_sub_mul_exp_le` at `s = 0`). -/
theorem sum_torusHeatKernel_sub_sq_le [DecidableEq ι] {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (μ : ι) :
    ∑ z : ι → ZMod n, (torusHeatKernel n (m ^ 2) (z - Pi.single μ 1) -
        torusHeatKernel n (m ^ 2) z) ^ 2 ≤
      15 * 20 ^ Fintype.card ι / m ^ (Fintype.card ι + 2) := by
  set d := Fintype.card ι
  set t := m ^ 2 with htdef
  have ht : (0 : ℝ) ≤ t := by positivity
  have htn : t ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hmn 2
  set r := (√(t + 1))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hrm : r ≤ m⁻¹ := inv_anti₀ (by linarith) (Real.le_sqrt_of_sq_le (by linarith))
  set g : (ι → ZMod n) → ℝ := fun z ↦
    |torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z| with hg
  have hsup : ∀ z, g z ≤ 3 * r * (10 * r) ^ d := fun z ↦
    abs_torusHeatKernel_sub_le_pow ht htn z μ
  have hp : 2 * latticeHeatKernel t 0 ≤ 5 * r := by
    have := inv_natCast_add_two_mul_latticeHeatKernel_zero_le (n := n) ht htn
    have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    linarith
  have hmass : ∑ z, g z ≤ 5 * r * 2 ^ d := by
    have h := sum_abs_torusHeatKernel_sub_mul_exp_le (n := n) ht le_rfl μ
    simp only [zero_mul, Real.exp_zero, mul_one, Real.exp_neg] at h
    refine (le_of_eq (by simp [hg])).trans (h.trans ?_)
    norm_num at hp ⊢
    calc 2 * latticeHeatKernel t 0 * 2 ^ (d - 1) ≤ 5 * r * 2 ^ (d - 1) := by gcongr
      _ ≤ 5 * r * 2 ^ d := by
          gcongr
          · exact one_le_two
          · exact Nat.sub_le d 1
  calc ∑ z, (torusHeatKernel n t (z - Pi.single μ 1) - torusHeatKernel n t z) ^ 2
      = ∑ z, g z * g z := sum_congr rfl fun z _ ↦ by rw [hg, ← sq, sq_abs]
    _ ≤ ∑ z, 3 * r * (10 * r) ^ d * g z :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hsup z) (abs_nonneg _)
    _ ≤ 3 * r * (10 * r) ^ d * (5 * r * 2 ^ d) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 15 * (2 ^ d * 10 ^ d) * r ^ (d + 2) := by rw [mul_pow]; ring
    _ = 15 * 20 ^ d * r ^ (d + 2) := by rw [← mul_pow]; norm_num
    _ ≤ 15 * 20 ^ d * m⁻¹ ^ (d + 2) := by gcongr
    _ = 15 * 20 ^ d / m ^ (d + 2) := by rw [inv_pow, div_eq_mul_inv]

/-! ### Large times: exponential decay of the gradient of the semigroup -/

/-- **The torus kernel is `ℓ¹`-close to uniform**: with `p = p_τ(0)`,
`∑_z |K_τ(z) - n^{-d}| ≤ 2 ((1 + 2 n p)^d - 1)` (mass one and `K_τ ≤ (1/n + 2p)^d`). -/
theorem sum_abs_torusHeatKernel_sub_inv_le [DecidableEq ι] {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ z : ι → ZMod n, |torusHeatKernel n τ z - ((n : ℝ) ^ Fintype.card ι)⁻¹| ≤
      2 * ((1 + 2 * n * latticeHeatKernel τ 0) ^ Fintype.card ι - 1) := by
  set d := Fintype.card ι with hd
  set N : ℝ := (n : ℝ) ^ d with hN
  set B : ℝ := ((n : ℝ)⁻¹ + 2 * latticeHeatKernel τ 0) ^ d with hB
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : 0 ≤ latticeHeatKernel τ 0 := latticeHeatKernel_nonneg hτ 0
  have hcard : (Fintype.card (ι → ZMod n) : ℝ) = N := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow]
  have habs (a : ℝ) : |a| = 2 * max a 0 - a := by
    rcases le_total a 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  have hNB : N⁻¹ ≤ B := by
    rw [hN, hB, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hsum : ∑ z : ι → ZMod n, (torusHeatKernel n τ z - N⁻¹) = 0 := by
    rw [sum_sub_distrib, sum_torusHeatKernel, sum_const, card_univ, nsmul_eq_mul, hcard,
      mul_inv_cancel₀ (by positivity), sub_self]
  calc ∑ z, |torusHeatKernel n τ z - N⁻¹|
      = 2 * ∑ z, max (torusHeatKernel n τ z - N⁻¹) 0 - ∑ z, (torusHeatKernel n τ z - N⁻¹) := by
        simp_rw [habs]; rw [sum_sub_distrib, mul_sum]
    _ ≤ 2 * ∑ _z : ι → ZMod n, (B - N⁻¹) - 0 := by
        rw [hsum]
        gcongr with z
        exact max_le (by linarith [torusHeatKernel_le (n := n) hτ z]) (by linarith)
    _ = 2 * ((1 + 2 * n * latticeHeatKernel τ 0) ^ d - 1) := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard, sub_zero, mul_sub, mul_inv_cancel₀
          (by positivity), hN, hB, ← mul_pow, mul_add, mul_inv_cancel₀ hn.ne']
        ring

namespace LatticeResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The gradient of the torus heat semigroup contracts by `1/2` per time `T = (8 d n)²`**: for
`s ≥ T` and `k : ℕ`, `‖D_μ e^{-(s + k T) Δ_1}‖ ≤ s^{-1/2} 2^{-k}` on `(ι → ZMod n) → E`.
`D_μ` kills the constants, so `D_μ e^{-u Δ} = D_μ e^{-u Δ} (1 - Π)` for the mean `Π`, and
`‖e^{-T Δ} - Π‖ ≤ ∑_z |K_T(z) - n^{-d}| ≤ 1/2` (`sum_abs_torusHeatKernel_sub_inv_le`). -/
theorem norm_latticeDerivCLM_mul_exp_add_le [DecidableEq ι] {s : ℝ}
    (hs : (8 * Fintype.card ι * n : ℝ) ^ 2 ≤ s) (k : ℕ) (μ : ι) :
    ‖latticeDerivCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1 μ *
        exp ((-(s + k * (8 * Fintype.card ι * n : ℝ) ^ 2)) •
          latticeLaplacianCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1)‖ ≤
      (√s)⁻¹ * (1 / 2) ^ k := by
  let +nondep : NormedAlgebra ℚ (((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E)) :=
    .restrictScalars ℚ ℝ _
  set e : ι → ι → ZMod n := fun ν ↦ Pi.single ν 1 with he
  set Δ := latticeLaplacianCLM E e 1 with hΔ
  set D := latticeDerivCLM E e 1 μ with hD
  set T : ℝ := (8 * Fintype.card ι * n : ℝ) ^ 2 with hT
  set N : ℝ := (Fintype.card (ι → ZMod n) : ℝ) with hN
  set M : ((ι → ZMod n) → E) →L[ℝ] ((ι → ZMod n) → E) := ∑ z, N⁻¹ • translateCLM z with hM
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨μ⟩)
  have hT0 : 0 < T := by positivity
  have hs0 : 0 < s := hT0.trans_le hs
  have hTM (v : ι → ZMod n) : translateCLM v * M = M := by
    rw [hM, mul_sum]
    simp_rw [mul_smul_comm, ← translateCLM_add]
    exact Fintype.sum_equiv (Equiv.addLeft v) _ _ fun z ↦ rfl
  have hEM (u : ℝ) : exp ((-u) • Δ) * M = M := by
    rw [hΔ, exp_neg_smul_latticeLaplacianCLM_eq_sum, sum_mul]
    simp_rw [smul_mul_assoc, hTM]
    rw [← sum_smul, sum_torusHeatKernel, one_smul]
  have hDM (u : ℝ) : D * exp ((-u) • Δ) * M = 0 := by
    rw [mul_assoc, hEM, hD, latticeDerivCLM, inv_one, one_smul, sub_mul, hTM, one_mul, sub_self]
  have hq : ‖exp ((-T) • Δ) - M‖ ≤ 1 / 2 := by
    have hK : exp ((-T) • Δ) - M = ∑ z, (torusHeatKernel n T z - N⁻¹) • translateCLM z := by
      rw [hΔ, exp_neg_smul_latticeLaplacianCLM_eq_sum, hM, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [one_pow, inv_one, mul_one]
      exact (sub_smul _ _ _).symm
    have hNn : N = (n : ℝ) ^ Fintype.card ι := by
      rw [hN, Fintype.card_fun, ZMod.card, Nat.cast_pow]
    have h1 : ‖exp ((-T) • Δ) - M‖ ≤
        ∑ z : ι → ZMod n, |torusHeatKernel n T z - ((n : ℝ) ^ Fintype.card ι)⁻¹| := by
      rw [hK, ← hNn]
      refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_translateCLM_le z)
    refine h1.trans ((sum_abs_torusHeatKernel_sub_inv_le hT0.le).trans ?_)
    have hp := latticeHeatKernel_zero_le_inv_sqrt hT0
    have hp0 := latticeHeatKernel_nonneg hT0.le (0 : ℤ)
    have h4T : √(4 * T) = 16 * Fintype.card ι * n := by
      rw [hT, show (4 : ℝ) * (8 * Fintype.card ι * n) ^ 2 = (16 * Fintype.card ι * n) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [h4T] at hp
    have hx : 2 * (n : ℝ) * latticeHeatKernel T 0 ≤ 1 / (8 * (Fintype.card ι : ℝ)) := by
      calc 2 * (n : ℝ) * latticeHeatKernel T 0 ≤
            2 * (n : ℝ) * (16 * (Fintype.card ι : ℝ) * n)⁻¹ := by gcongr
        _ = 1 / (8 * (Fintype.card ι : ℝ)) := by field_simp; ring
    have hpow : (1 + 2 * n * latticeHeatKernel T 0) ^ Fintype.card ι ≤ Real.exp (1 / 8) := by
      calc (1 + 2 * n * latticeHeatKernel T 0) ^ Fintype.card ι ≤
            Real.exp (2 * n * latticeHeatKernel T 0) ^ Fintype.card ι := by
            gcongr
            linarith [Real.add_one_le_exp (2 * n * latticeHeatKernel T 0)]
        _ = Real.exp (Fintype.card ι * (2 * n * latticeHeatKernel T 0)) := by
            rw [Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 8) := by
            refine Real.exp_le_exp.2 ?_
            calc (Fintype.card ι : ℝ) * (2 * n * latticeHeatKernel T 0) ≤
                Fintype.card ι * (1 / (8 * (Fintype.card ι : ℝ))) := by gcongr
              _ = 1 / 8 := by field_simp
    have he := Real.abs_exp_sub_one_le (x := 1 / 8) (by norm_num)
    have he' := le_abs_self (Real.exp (1 / 8) - 1)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at he
    linarith
  have hexp (a b : ℝ) : exp ((-(a + b)) • Δ) = exp ((-a) • Δ) * exp ((-b) • Δ) := by
    rw [neg_add, add_smul, exp_add_of_commute (((Commute.refl Δ).smul_left _).smul_right _)]
  induction k with
  | zero =>
    simpa using norm_latticeDerivCLM_mul_exp_le (E := E) e one_pos hs0 μ
  | succ k ih =>
    have e₁ : D * exp ((-(s + ((k + 1 : ℕ) : ℝ) * T)) • Δ) =
        D * exp ((-(s + k * T)) • Δ) * (exp ((-T) • Δ) - M) := by
      rw [mul_sub, hDM, sub_zero, mul_assoc, ← hexp]
      congr 3
      push_cast
      ring
    rw [e₁, pow_succ, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hq (norm_nonneg _) (by positivity))

/-- **The gradient of the torus heat semigroup decays exponentially after the mixing time**
(rs17 (51.3), the large-time half of (51.2)): on the torus `(ℤ/n)^ι`, `d = card ι`, for
`t ≥ (8 d n)²`, `‖D_μ e^{-t Δ_1}‖ ≤ (2 d n)⁻¹ e^{-(log 2) t / (8 d n)²}` on `(ι → ZMod n) → E`,
uniformly in `n` (`norm_latticeDerivCLM_mul_exp_add_le`). Below the mixing time,
`norm_latticeDerivCLM_mul_exp_le` gives `t^{-1/2}`. -/
theorem norm_latticeDerivCLM_mul_exp_le_exp [DecidableEq ι] {t : ℝ}
    (ht : (8 * Fintype.card ι * n : ℝ) ^ 2 ≤ t) (μ : ι) :
    ‖latticeDerivCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1 μ *
        exp ((-t) • latticeLaplacianCLM E (fun ν ↦ (Pi.single ν (1 : ZMod n) : ι → ZMod n)) 1)‖ ≤
      (2 * Fintype.card ι * n : ℝ)⁻¹ *
        Real.exp (-(Real.log 2 * t / (8 * Fintype.card ι * n : ℝ) ^ 2)) := by
  set T : ℝ := (8 * Fintype.card ι * n : ℝ) ^ 2 with hT
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨μ⟩)
  have hT0 : 0 < T := by positivity
  set m := ⌊t / T⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hT0, one_mul]; exact ht)
  have hmt : (m : ℝ) * T ≤ t :=
    (le_div_iff₀ hT0).1 (Nat.floor_le (div_nonneg (hT0.le.trans ht) hT0.le))
  have htm : t / T < m + 1 := Nat.lt_floor_add_one _
  set k := m - 1 with hk
  have hkm : (k : ℝ) = m - 1 := by rw [hk, Nat.cast_sub hm1, Nat.cast_one]
  set s := t - k * T with hs
  have hsT : T ≤ s := by rw [hs, hkm]; nlinarith
  have hts : t = s + k * T := by rw [hs]; ring
  have h := norm_latticeDerivCLM_mul_exp_add_le (E := E) hsT k μ
  rw [← hts] at h
  refine h.trans ?_
  have hsq : (√s)⁻¹ ≤ (8 * Fintype.card ι * n : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (Real.sqrt_pos.2 (hT0.trans_le hsT)) (by positivity)]
    calc (8 * Fintype.card ι * n : ℝ) = √T := by rw [hT, Real.sqrt_sq (by positivity)]
      _ ≤ √s := Real.sqrt_le_sqrt hsT
  have hpow : ((1 : ℝ) / 2) ^ k ≤ 4 * Real.exp (-(Real.log 2 * t / T)) := by
    have e₁ : ((1 : ℝ) / 2) ^ k = 4 * ((1 : ℝ) / 2) ^ ((m + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, show m + 1 = k + 2 by omega, pow_add]; norm_num; ring
    have e₂ : ((1 : ℝ) / 2) ^ (t / T) = Real.exp (-(Real.log 2 * t / T)) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
      congr 1; ring
    rw [e₁, ← e₂]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      ?_) (by norm_num)
    push_cast
    exact htm.le
  calc (√s)⁻¹ * ((1 : ℝ) / 2) ^ k ≤
        (8 * Fintype.card ι * n : ℝ)⁻¹ * (4 * Real.exp (-(Real.log 2 * t / T))) :=
        mul_le_mul hsq hpow (by positivity) (by positivity)
    _ = (2 * Fintype.card ι * n : ℝ)⁻¹ * Real.exp (-(Real.log 2 * t / T)) := by
        field_simp; ring

end LatticeResolvent
