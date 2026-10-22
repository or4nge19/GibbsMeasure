/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Pi.Interval
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Periodisation over a lattice of translations

`periodise P F x = ∑' n : ι → ℤ, F (x + P n)` is invariant under the translations by `Pℤ^ι`
(`periodise_add`), commutes with translations (`periodise_comp_add`), and agrees on the closed box
`[0, P]^ι` with a function vanishing off the open box (`periodise_eq_of_mem`). For `P > 0` it is
linear on the compactly supported functions (`periodise_add_of_hasCompactSupport`,
`periodise_smul`), whose translates `F (x + P n)` vanish for all but finitely many `n`
(`finite_support_periodise_of_hasCompactSupport`).
-/

@[expose] public section

noncomputable section

variable {ι : Type*}

/-- **The periodisation** `∑_{n ∈ ℤ^ι} F(x + P n)` of a function on `ℝ^ι`, of period `P` in
every coordinate. -/
def periodise (P : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑' n : ι → ℤ, F fun μ ↦ x μ + P * n μ

theorem periodise_add (P : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (m : ι → ℤ) : periodise P F (fun μ ↦ x μ + P * m μ) = periodise P F x := by
  unfold periodise
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  congr 1
  funext n
  congr 1
  funext μ
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

/-- On the closed fundamental domain the periodisation of a source of the open box is the
source. -/
theorem periodise_eq_of_mem (P : ℝ) {F : (ι → ℝ) → ℝ}
    (hF : ∀ y, F y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < P) {x : ι → ℝ}
    (hx : ∀ μ, 0 ≤ x μ ∧ x μ ≤ P) : periodise P F x = F x := by
  unfold periodise
  rw [tsum_eq_single 0 fun n hn ↦ ?_]
  · simp
  · by_contra h
    obtain ⟨μ, hμ⟩ : ∃ μ, n μ ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hn (funext h')
    have hFy := hF _ h μ
    rcases lt_or_gt_of_ne hμ with h₁ | h₁
    · have hn₁ : (n μ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h₁
      have hP : 0 < P := by linarith [hFy.1, hFy.2]
      nlinarith [(hx μ).2, hFy.1]
    · have hn₁ : (1 : ℝ) ≤ n μ := by exact_mod_cast h₁
      have hP : 0 < P := by linarith [hFy.1, hFy.2]
      nlinarith [(hx μ).1, hFy.2]

theorem periodise_comp_add (P : ℝ) (F : (ι → ℝ) → ℝ) (c : ι → ℝ)
    (x : ι → ℝ) :
    periodise P (fun y ↦ F fun μ ↦ y μ + c μ) x = periodise P F (fun μ ↦ x μ + c μ) := by
  unfold periodise
  congr 1
  funext n
  dsimp only
  congr 1
  funext μ
  ring

/-- **Periodisation commutes with a coordinate reflection** `x ↦ x` with `x_k ↦ -x_k`. -/
theorem periodise_comp_update_neg [DecidableEq ι] (P : ℝ) (F : (ι → ℝ) → ℝ) (k : ι)
    (x : ι → ℝ) :
    periodise P (fun y ↦ F (Function.update y k (-y k))) x =
      periodise P F (Function.update x k (-x k)) := by
  unfold periodise
  let e : (ι → ℤ) ≃ (ι → ℤ) := ⟨fun n ↦ Function.update n k (-n k),
    fun n ↦ Function.update n k (-n k), fun n ↦ by simp, fun n ↦ by simp⟩
  conv_rhs => rw [← e.tsum_eq]
  congr 1
  funext n
  dsimp only
  congr 1
  funext μ
  by_cases hμ : μ = k
  · subst hμ
    simp only [Equiv.coe_fn_mk, e, Function.update_self]
    push_cast
    ring
  · simp [e, hμ]

/-- **Periodisation commutes with a permutation of the coordinates.** -/
theorem periodise_comp_perm (P : ℝ) (F : (ι → ℝ) → ℝ) (σ : Equiv.Perm ι) (x : ι → ℝ) :
    periodise P (fun y ↦ F (y ∘ σ.symm)) x = periodise P F (x ∘ σ.symm) := by
  unfold periodise
  conv_rhs => rw [← (Equiv.arrowCongr σ (Equiv.refl ℤ)).tsum_eq]
  congr 1

theorem periodise_smul (P c : ℝ) (F : (ι → ℝ) → ℝ) : periodise P (c • F) = c • periodise P F := by
  funext x
  simp only [periodise, Pi.smul_apply, smul_eq_mul]
  exact tsum_mul_left

section Finite

variable [Fintype ι] [DecidableEq ι]

/-- For a compactly supported `F` and `P > 0`, all but finitely many translates `F (x + P n)`
vanish. -/
theorem finite_support_periodise_of_hasCompactSupport {P : ℝ} (hP : 0 < P) {F : (ι → ℝ) → ℝ}
    (hF : HasCompactSupport F) (x : ι → ℝ) :
    (Function.support fun n : ι → ℤ ↦ F fun μ ↦ x μ + P * n μ).Finite := by
  obtain ⟨r, hr⟩ := hF.isCompact.isBounded.subset_closedBall 0
  set N : ℤ := ⌈(r + ‖x‖) / P⌉
  refine (Set.finite_Icc (fun _ ↦ -N) (fun _ ↦ N)).subset fun n hn ↦ ?_
  have hmem := hr (subset_tsupport _ hn)
  rw [mem_closedBall_zero_iff] at hmem
  have hb : ∀ μ, |(n μ : ℝ)| ≤ N := fun μ ↦ by
    have h1 : |x μ + P * n μ| ≤ r := (norm_le_pi_norm (fun μ ↦ x μ + P * n μ) μ).trans hmem
    have h2 : |x μ| ≤ ‖x‖ := norm_le_pi_norm x μ
    have h3 : P * |(n μ : ℝ)| ≤ r + ‖x‖ := by
      have := abs_sub_abs_le_abs_sub (P * n μ) (-x μ)
      rw [abs_mul, abs_of_pos hP, abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    have h4 : |(n μ : ℝ)| ≤ (r + ‖x‖) / P := by
      rw [le_div_iff₀ hP]
      linarith
    exact h4.trans (Int.le_ceil _)
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have := (abs_le.1 (hb μ)).1
    exact_mod_cast this
  · have := (abs_le.1 (hb μ)).2
    exact_mod_cast this

theorem summable_periodise_of_hasCompactSupport {P : ℝ} (hP : 0 < P) {F : (ι → ℝ) → ℝ}
    (hF : HasCompactSupport F) (x : ι → ℝ) :
    Summable fun n : ι → ℤ ↦ F fun μ ↦ x μ + P * n μ :=
  summable_of_hasFiniteSupport (finite_support_periodise_of_hasCompactSupport hP hF x)

/-- **Periodisation is additive on the compactly supported functions.** -/
theorem periodise_add_of_hasCompactSupport {P : ℝ} (hP : 0 < P) {F G : (ι → ℝ) → ℝ}
    (hF : HasCompactSupport F) (hG : HasCompactSupport G) :
    periodise P (F + G) = periodise P F + periodise P G := by
  funext x
  simp only [periodise, Pi.add_apply]
  exact (summable_periodise_of_hasCompactSupport hP hF x).tsum_add
    (summable_periodise_of_hasCompactSupport hP hG x)

end Finite
