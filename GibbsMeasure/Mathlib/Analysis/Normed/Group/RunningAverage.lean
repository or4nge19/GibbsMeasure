/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Running averages on an additive group

For `f : M → E` on an additive group with values in a real normed space, a step `h : M` and a
side `b : ℕ`, the **running average** is `(A_h f)(x) = b⁻¹ ∑_{t < b} f (x + t • h)`
(`runningAverage`). It is linear, commutes with the translations and with every forward
difference `Δ_[v]` (`fwdDiff_runningAverage`), and its forward difference along its own step
telescopes (`fwdDiff_runningAverage_self`):

  `Δ_[h] (A_h f) = b⁻¹ • Δ_[b • h] f`.

On a finite group it contracts the `ℓ²` norm (`sum_norm_runningAverage_sq_le`, Jensen), and the
distance of `f` to its running average is the mean square of the differences of steps `t < b`
(`sum_norm_sub_runningAverage_sq_le`).

The composite `A_{h₁} ⋯ A_{h_r}` along a list of steps (`iterRunningAverage`; along the `d` unit
steps of `(ℤ/n)^d` with side `b` it is the average over the box of side `b`) has, for every listed
step `h` (`sum_norm_fwdDiff_iterRunningAverage_sq_le`),

  `∑_x ‖Δ_[h] (A f) x‖² ≤ b⁻² ∑_x ‖Δ_[b • h] f x‖²`,

and stays close to `f` (`sum_norm_sub_iterRunningAverage_sq_le`): if every difference of step
`t • h`, `t < b`, `h` listed, has mean square at most `δ`, then `∑ ‖f - A f‖² ≤ (2^{r+1} - 2) δ`.
This is the smoothing step of the interpolation of block averages (the operators `H` of
T. Bałaban, CMP 96 (1984), 223, (2.129)–(2.130)).

Searched (pin `d13f23b7`): `Mathlib.Algebra.Group.ForwardDiff` (no averages),
`Mathlib/Analysis/Convolution.lean` (measure-theoretic convolution only).
-/

@[expose] public section

open Finset
open scoped fwdDiff

variable {M E : Type*} [AddCommGroup M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The running average** of side `b` along the step `h`: `b⁻¹ ∑_{t < b} f (x + t • h)`. -/
noncomputable def runningAverage (h : M) (b : ℕ) (f : M → E) (x : M) : E :=
  (b : ℝ)⁻¹ • ∑ t ∈ range b, f (x + t • h)

section RunningAverage

variable (h : M) (b : ℕ)

theorem runningAverage_sub (f g : M → E) :
    runningAverage h b (f - g) = runningAverage h b f - runningAverage h b g := by
  funext x
  simp only [runningAverage, Pi.sub_apply, sum_sub_distrib, smul_sub]

/-- The running average commutes with the translations. -/
theorem runningAverage_comp_add_right (f : M → E) (v x : M) :
    runningAverage h b (fun z ↦ f (z + v)) x = runningAverage h b f (x + v) := by
  simp only [runningAverage, add_right_comm x _ v]

/-- The running average commutes with the forward differences. -/
theorem fwdDiff_runningAverage (v : M) (f : M → E) :
    Δ_[v] (runningAverage h b f) = runningAverage h b (Δ_[v] f) := by
  funext x
  have e : Δ_[v] f = (fun z ↦ f (z + v)) - f := rfl
  rw [e, runningAverage_sub, Pi.sub_apply, runningAverage_comp_add_right]
  rfl

/-- **The forward difference of a running average along its own step telescopes**:
`Δ_[h] (A_h f) = b⁻¹ • Δ_[b • h] f`. -/
theorem fwdDiff_runningAverage_self (f : M → E) :
    Δ_[h] (runningAverage h b f) = (b : ℝ)⁻¹ • Δ_[b • h] f := by
  funext x
  simp only [fwdDiff, runningAverage, Pi.smul_apply, ← smul_sub]
  congr 1
  have e : ∀ t : ℕ, x + h + t • h = x + (t + 1) • h := fun t ↦ by
    rw [add_smul, one_smul]; abel
  simp only [e]
  rw [← sum_sub_distrib]
  have hs := sum_range_sub (fun t ↦ f (x + t • h)) b
  simp only [zero_smul, add_zero] at hs
  exact hs

theorem runningAverage_add (f g : M → E) :
    runningAverage h b (f + g) = runningAverage h b f + runningAverage h b g := by
  funext x
  simp only [runningAverage, Pi.add_apply, sum_add_distrib, smul_add]

theorem runningAverage_zero : runningAverage h b (0 : M → E) = 0 := by
  funext x
  simp [runningAverage]

/-- The running average of a constant is the constant (`b > 0`). -/
theorem runningAverage_const {b : ℕ} (hb : 0 < b) (e : E) :
    runningAverage h b (fun _ ↦ e) = fun _ ↦ e := by
  funext x
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [runningAverage, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hb', one_smul]

/-- **A pointwise bound passes to the running average.** -/
theorem norm_runningAverage_le {f : M → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) (x : M) :
    ‖runningAverage h b f x‖ ≤ C := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa [runningAverage] using hC
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [runningAverage, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (b : ℝ)⁻¹ * ‖∑ t ∈ range b, f (x + t • h)‖ ≤ (b : ℝ)⁻¹ * ∑ _t ∈ range b, C := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ hf _)
    _ = C := by rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb'.ne',
          one_mul]

/-- **A real running average of values in `[0, 1]`** has values in `[0, 1]`. -/
theorem runningAverage_mem_Icc {b : ℕ} (hb : 0 < b) {f : M → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    runningAverage h b f x ∈ Set.Icc (0 : ℝ) 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [runningAverage, smul_eq_mul, Set.mem_Icc]
  constructor
  · exact mul_nonneg (by positivity) (sum_nonneg fun t _ ↦ (hf _).1)
  · calc (b : ℝ)⁻¹ * ∑ t ∈ range b, f (x + t • h) ≤ (b : ℝ)⁻¹ * ∑ _t ∈ range b, (1 : ℝ) := by
          gcongr with t
          exact (hf _).2
      _ = 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hb'.ne']

/-- **The support of a running average**: if `A_h f x ≠ 0`, then `f (x + t • h) ≠ 0` for some
`t < b`. -/
theorem exists_ne_zero_of_runningAverage_ne_zero {f : M → E} {x : M}
    (hx : runningAverage h b f x ≠ 0) : ∃ t < b, f (x + t • h) ≠ 0 := by
  by_contra hne
  push Not at hne
  exact hx (by simp [runningAverage, sum_eq_zero fun t ht ↦ hne t (mem_range.1 ht)])

variable [Fintype M]

/-- **Jensen for the running average**: `∑_x ‖A_h f x‖² ≤ ∑_x ‖f x‖²`. -/
theorem sum_norm_runningAverage_sq_le (f : M → E) :
    ∑ x, ‖runningAverage h b f x‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [runningAverage, range_zero, sum_empty, smul_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    exact sum_nonneg fun _ _ ↦ by positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hpt : ∀ x, ‖runningAverage h b f x‖ ^ 2 ≤
      (b : ℝ)⁻¹ * ∑ t ∈ range b, ‖f (x + t • h)‖ ^ 2 := by
    intro x
    rw [runningAverage, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have h1 : ‖∑ t ∈ range b, f (x + t • h)‖ ^ 2 ≤ b * ∑ t ∈ range b, ‖f (x + t • h)‖ ^ 2 := by
      calc ‖∑ t ∈ range b, f (x + t • h)‖ ^ 2 ≤ (∑ t ∈ range b, ‖f (x + t • h)‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ #(range b) * ∑ t ∈ range b, ‖f (x + t • h)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = b * ∑ t ∈ range b, ‖f (x + t • h)‖ ^ 2 := by rw [card_range]
    calc (b : ℝ)⁻¹ ^ 2 * ‖∑ t ∈ range b, f (x + t • h)‖ ^ 2
        ≤ (b : ℝ)⁻¹ ^ 2 * (b * ∑ t ∈ range b, ‖f (x + t • h)‖ ^ 2) := by gcongr
      _ = (b : ℝ)⁻¹ * ∑ t ∈ range b, ‖f (x + t • h)‖ ^ 2 := by
          field_simp
  calc ∑ x, ‖runningAverage h b f x‖ ^ 2
      ≤ ∑ x, (b : ℝ)⁻¹ * ∑ t ∈ range b, ‖f (x + t • h)‖ ^ 2 := sum_le_sum fun x _ ↦ hpt x
    _ = (b : ℝ)⁻¹ * ∑ t ∈ range b, ∑ x, ‖f (x + t • h)‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ = (b : ℝ)⁻¹ * ∑ t ∈ range b, ∑ x, ‖f x‖ ^ 2 := by
        congr 1
        refine sum_congr rfl fun t _ ↦ ?_
        exact Equiv.sum_comp (Equiv.addRight (t • h)) (fun x ↦ ‖f x‖ ^ 2)
    _ = ∑ x, ‖f x‖ ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb'.ne', one_mul]

/-- **The distance to the running average** is the mean square difference of the steps
`t < b`: `∑_x ‖f x - A_h f x‖² ≤ b⁻¹ ∑_{t < b} ∑_x ‖f x - f (x + t • h)‖²`. -/
theorem sum_norm_sub_runningAverage_sq_le {b : ℕ} (hb : 0 < b) (f : M → E) :
    ∑ x, ‖f x - runningAverage h b f x‖ ^ 2 ≤
      (b : ℝ)⁻¹ * ∑ t ∈ range b, ∑ x, ‖f x - f (x + t • h)‖ ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hpt : ∀ x, f x - runningAverage h b f x =
      (b : ℝ)⁻¹ • ∑ t ∈ range b, (f x - f (x + t • h)) := by
    intro x
    rw [runningAverage, sum_sub_distrib, sum_const, card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb'.ne', one_smul]
  calc ∑ x, ‖f x - runningAverage h b f x‖ ^ 2
      = ∑ x, ‖(b : ℝ)⁻¹ • ∑ t ∈ range b, (f x - f (x + t • h))‖ ^ 2 := by simp only [hpt]
    _ ≤ ∑ x, (b : ℝ)⁻¹ * ∑ t ∈ range b, ‖f x - f (x + t • h)‖ ^ 2 := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
        have h1 : ‖∑ t ∈ range b, (f x - f (x + t • h))‖ ^ 2 ≤
            b * ∑ t ∈ range b, ‖f x - f (x + t • h)‖ ^ 2 := by
          calc _ ≤ (∑ t ∈ range b, ‖f x - f (x + t • h)‖) ^ 2 := by
                gcongr
                exact norm_sum_le _ _
            _ ≤ #(range b) * ∑ t ∈ range b, ‖f x - f (x + t • h)‖ ^ 2 :=
                sq_sum_le_card_mul_sum_sq
            _ = _ := by rw [card_range]
        calc (b : ℝ)⁻¹ ^ 2 * ‖∑ t ∈ range b, (f x - f (x + t • h))‖ ^ 2
            ≤ (b : ℝ)⁻¹ ^ 2 * (b * ∑ t ∈ range b, ‖f x - f (x + t • h)‖ ^ 2) := by gcongr
          _ = _ := by field_simp
    _ = _ := by rw [← mul_sum, sum_comm]

end RunningAverage

/-- **The composite running average** `A_{h₁} ⋯ A_{h_r}` of side `b` along a list of steps. -/
noncomputable def iterRunningAverage (hs : List M) (b : ℕ) (f : M → E) : M → E :=
  hs.foldr (fun h g ↦ runningAverage h b g) f

section Iter

variable (b : ℕ)

@[simp]
theorem iterRunningAverage_nil (f : M → E) : iterRunningAverage [] b f = f :=
  rfl

@[simp]
theorem iterRunningAverage_cons (h : M) (hs : List M) (f : M → E) :
    iterRunningAverage (h :: hs) b f = runningAverage h b (iterRunningAverage hs b f) :=
  rfl

theorem iterRunningAverage_sub (hs : List M) (f g : M → E) :
    iterRunningAverage hs b (f - g) = iterRunningAverage hs b f - iterRunningAverage hs b g := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [iterRunningAverage_cons, ih, runningAverage_sub]

/-- The composite running average commutes with the forward differences. -/
theorem fwdDiff_iterRunningAverage (hs : List M) (v : M) (f : M → E) :
    Δ_[v] (iterRunningAverage hs b f) = iterRunningAverage hs b (Δ_[v] f) := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [iterRunningAverage_cons, fwdDiff_runningAverage, ih]

theorem iterRunningAverage_add (hs : List M) (f g : M → E) :
    iterRunningAverage hs b (f + g) = iterRunningAverage hs b f + iterRunningAverage hs b g := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [iterRunningAverage_cons, ih, runningAverage_add]

theorem iterRunningAverage_finsetSum {α : Type*} (s : Finset α) (hs : List M) (f : α → M → E) :
    iterRunningAverage hs b (∑ i ∈ s, f i) = ∑ i ∈ s, iterRunningAverage hs b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    induction hs with
    | nil => rfl
    | cons h hs ih => simp only [iterRunningAverage_cons, ih, runningAverage_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, iterRunningAverage_add, ih]

theorem iterRunningAverage_const {b : ℕ} (hb : 0 < b) (hs : List M) (e : E) :
    iterRunningAverage hs b (fun _ ↦ e) = fun _ ↦ e := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [iterRunningAverage_cons, ih, runningAverage_const h hb]

theorem iterRunningAverage_mem_Icc {b : ℕ} (hb : 0 < b) (hs : List M) {f : M → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    iterRunningAverage hs b f x ∈ Set.Icc (0 : ℝ) 1 := by
  induction hs generalizing x with
  | nil => exact hf x
  | cons h hs ih => exact runningAverage_mem_Icc h hb ih x

theorem norm_iterRunningAverage_le (hs : List M) {f : M → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) (x : M) : ‖iterRunningAverage hs b f x‖ ≤ C := by
  induction hs generalizing x with
  | nil => exact hf x
  | cons h hs ih => exact norm_runningAverage_le h b hC ih x

/-- **The pointwise forward difference of the composite average along a listed step**: if
`‖Δ_[b • h] f‖ ≤ C`, then `‖Δ_[h] (A f)‖ ≤ C / b`. -/
theorem norm_fwdDiff_iterRunningAverage_le {hs : List M} {h : M} (hh : h ∈ hs) {f : M → E}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖Δ_[b • h] f x‖ ≤ C) (x : M) :
    ‖Δ_[h] (iterRunningAverage hs b f) x‖ ≤ C / b := by
  induction hs generalizing x with
  | nil => exact absurd hh List.not_mem_nil
  | cons g hs ih =>
    rw [iterRunningAverage_cons]
    by_cases hgh : g = h
    · subst hgh
      rw [fwdDiff_runningAverage_self, fwdDiff_iterRunningAverage, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_iterRunningAverage_le b hs hC hf x) (by positivity)
    · have hh' : h ∈ hs := (List.mem_cons.1 hh).resolve_left (Ne.symm hgh)
      rw [fwdDiff_runningAverage]
      exact norm_runningAverage_le g b (div_nonneg hC (Nat.cast_nonneg b)) (ih hh') x

/-- **The support of the composite average**: if `A f x ≠ 0`, then `f (x + ∑ tᵢ • hᵢ) ≠ 0` for
some `tᵢ < b`, one for each listed step. -/
theorem exists_ne_zero_of_iterRunningAverage_ne_zero (hs : List M) {f : M → E} {x : M}
    (hx : iterRunningAverage hs b f x ≠ 0) :
    ∃ t : Fin hs.length → ℕ, (∀ i, t i < b) ∧ f (x + ∑ i, t i • hs.get i) ≠ 0 := by
  induction hs generalizing x with
  | nil => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simpa using hx⟩
  | cons h hs ih =>
    rw [iterRunningAverage_cons] at hx
    obtain ⟨t₀, ht₀, h₀⟩ := exists_ne_zero_of_runningAverage_ne_zero h b hx
    obtain ⟨t, ht, hf⟩ := ih h₀
    refine ⟨Fin.cons t₀ t, Fin.cases ht₀ ht, ?_⟩
    have e : ∑ i : Fin (h :: hs).length, (Fin.cons t₀ t : Fin (hs.length + 1) → ℕ) i •
        (h :: hs).get i = t₀ • h + ∑ i : Fin hs.length, t i • hs.get i :=
      Fin.sum_univ_succ (fun i : Fin (hs.length + 1) ↦
        (Fin.cons t₀ t : Fin (hs.length + 1) → ℕ) i • (h :: hs).get i)
    rw [e, ← add_assoc]
    exact hf

variable [Fintype M]

theorem sum_norm_iterRunningAverage_sq_le (hs : List M) (f : M → E) :
    ∑ x, ‖iterRunningAverage hs b f x‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  induction hs with
  | nil => exact le_rfl
  | cons h hs ih => exact (sum_norm_runningAverage_sq_le h b _).trans ih

/-- **The forward difference of the composite average along a listed step**:
`∑_x ‖Δ_[h] (A f) x‖² ≤ b⁻² ∑_x ‖Δ_[b • h] f x‖²` for `h ∈ hs`. -/
theorem sum_norm_fwdDiff_iterRunningAverage_sq_le {hs : List M} {h : M} (hh : h ∈ hs)
    (f : M → E) :
    ∑ x, ‖Δ_[h] (iterRunningAverage hs b f) x‖ ^ 2 ≤
      ((b : ℝ)⁻¹) ^ 2 * ∑ x, ‖Δ_[b • h] f x‖ ^ 2 := by
  induction hs with
  | nil => exact absurd hh List.not_mem_nil
  | cons g hs ih =>
    rw [iterRunningAverage_cons]
    by_cases hgh : g = h
    · subst hgh
      rw [fwdDiff_runningAverage_self, fwdDiff_iterRunningAverage]
      simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, Nat.abs_cast,
        ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_norm_iterRunningAverage_sq_le b hs _)
        (by positivity)
    · have hh' : h ∈ hs := (List.mem_cons.1 hh).resolve_left (Ne.symm hgh)
      rw [fwdDiff_runningAverage]
      exact (sum_norm_runningAverage_sq_le g b _).trans (ih hh')

/-- **The distance to the composite average**: if every difference of step `t • h`, `t < b`,
`h ∈ hs`, has mean square at most `δ`, then `∑_x ‖f x - A f x‖² ≤ (2 ^ (|hs| + 1) - 2) δ`. -/
theorem sum_norm_sub_iterRunningAverage_sq_le {b : ℕ} (hb : 0 < b) (hs : List M) (f : M → E)
    {δ : ℝ} (hδ : ∀ h ∈ hs, ∀ t < b, ∑ x, ‖f x - f (x + t • h)‖ ^ 2 ≤ δ) :
    ∑ x, ‖f x - iterRunningAverage hs b f x‖ ^ 2 ≤ (2 ^ (hs.length + 1) - 2) * δ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have hstep : ∑ x, ‖f x - runningAverage h b f x‖ ^ 2 ≤ δ := by
      refine (sum_norm_sub_runningAverage_sq_le h hb f).trans ?_
      calc (b : ℝ)⁻¹ * ∑ t ∈ range b, ∑ x, ‖f x - f (x + t • h)‖ ^ 2
          ≤ (b : ℝ)⁻¹ * ∑ _t ∈ range b, δ :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun t ht ↦ hδ h List.mem_cons_self t
              (mem_range.1 ht)) (by positivity)
        _ = δ := by
            rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb'.ne',
              one_mul]
    have hrest := ih (fun g hg ↦ hδ g (List.mem_cons_of_mem h hg))
    have hsplit : ∀ x, f x - iterRunningAverage (h :: hs) b f x =
        (f x - runningAverage h b f x) + runningAverage h b (f - iterRunningAverage hs b f) x := by
      intro x
      simp only [iterRunningAverage_cons, runningAverage_sub, Pi.sub_apply]
      abel
    have hJ := sum_norm_runningAverage_sq_le h b (f - iterRunningAverage hs b f)
    simp only [Pi.sub_apply] at hJ
    calc ∑ x, ‖f x - iterRunningAverage (h :: hs) b f x‖ ^ 2
        ≤ ∑ x, (2 * ‖f x - runningAverage h b f x‖ ^ 2 +
            2 * ‖runningAverage h b (f - iterRunningAverage hs b f) x‖ ^ 2) := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [hsplit]
          have := norm_add_le (f x - runningAverage h b f x)
            (runningAverage h b (f - iterRunningAverage hs b f) x)
          nlinarith [norm_nonneg (f x - runningAverage h b f x),
            norm_nonneg (runningAverage h b (f - iterRunningAverage hs b f) x),
            norm_nonneg (f x - runningAverage h b f x +
              runningAverage h b (f - iterRunningAverage hs b f) x),
            sq_nonneg (‖f x - runningAverage h b f x‖ -
              ‖runningAverage h b (f - iterRunningAverage hs b f) x‖)]
      _ = 2 * ∑ x, ‖f x - runningAverage h b f x‖ ^ 2 +
            2 * ∑ x, ‖runningAverage h b (f - iterRunningAverage hs b f) x‖ ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * δ + 2 * ((2 ^ (hs.length + 1) - 2) * δ) := by
          gcongr
          exact hJ.trans hrest
      _ = (2 ^ ((h :: hs).length + 1) - 2) * δ := by
          simp only [List.length_cons]
          ring

end Iter
