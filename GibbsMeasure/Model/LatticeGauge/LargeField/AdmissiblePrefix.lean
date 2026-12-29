/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Ring

/-!
# Admitted coupling prefixes of the real progression

YM3_main (ethanwsussman/Yang--Mills-LLM-experiment, `YM3/YM3_main.tex` at `5d883a6`) builds the
real progression on a **prescribed** coupling prefix `x₀, …, x_k` (L43788–43798): the prefix is
admitted when every coupling is at least the floor `T` and the prescribed increments
`b_i = L⁻¹ x_{i-1} - x_i` (`1 ≤ i ≤ k`) are at most `B♯` in modulus. The step at height `h` reads
the prefix through `x_h` and the increments `(b_i)_{i ≤ h}` (eq:real-progression-recursion,
L43795–43798); the canonical run (II-146-28, L43926–43933) then determines the increments from the
quadratic coefficients. A prefix of length `j + 1` is a function `Fin (j + 1) → ℝ`, the prefix type
of `Renormalization.prefixRun` (`FirstPassage.lean`).

* `prefixIncrement L j p`: the prescribed increments `b_{i+1} = L⁻¹ x_i - x_{i+1}`, `i : Fin j`
  (L43789); this is the scalar slot of the earlier array of the step (rs113 §9.1).
* `AdmissiblePrefix L B T j p`: the admission of L43788–43790 at floor `T` and increment bound `B`
  (rs113 (6.9), with `T = γ⁻²`, `B = B♯` in the canonical run, L43909–43915).
* `admissiblePrefix_snoc_iff`, `AdmissiblePrefix.init`, `AdmissiblePrefix.restrict`: admission of
  an extension is admission of the prefix plus the new floor and increment; every initial segment
  of an admitted prefix is admitted (the restriction the recursion uses at its earlier heights,
  L43812–43818: "For every admitted extension of a prefix").
* `admissiblePrefix_geometric`: the witness `x_i = L^{-i} β` (all increments zero).
-/

@[expose] public section

noncomputable section

namespace LatticeGauge.LargeField

/-- **The prescribed increments of a coupling prefix** `b_{i+1} = L⁻¹ x_i - x_{i+1}` for
`i : Fin j` (YM3_main L43789: `b_i = L^{-1} x_{i-1} - x_i`, `1 ≤ i ≤ k`). -/
def prefixIncrement (L : ℝ) (j : ℕ) (p : Fin (j + 1) → ℝ) (i : Fin j) : ℝ :=
  L⁻¹ * p i.castSucc - p i.succ

/-- **An admitted coupling prefix** (YM3_main L43788–43790; rs113 (6.9)): every coupling of the
prefix `x₀, …, x_j` is at least the floor `T`, and every prescribed increment
`b_{i+1} = L⁻¹ x_i - x_{i+1}` has modulus at most `B`. -/
def AdmissiblePrefix (L B T : ℝ) (j : ℕ) (p : Fin (j + 1) → ℝ) : Prop :=
  (∀ i, T ≤ p i) ∧
  ∀ i : Fin j, |L⁻¹ * p i.castSucc - p i.succ| ≤ B

variable {L B T : ℝ}

/-- The recursion of the prefix through its increments: `x_{i+1} = L⁻¹ x_i - b_{i+1}`. -/
theorem succ_eq_sub_prefixIncrement {j : ℕ} (p : Fin (j + 1) → ℝ) (i : Fin j) :
    p i.succ = L⁻¹ * p i.castSucc - prefixIncrement L j p i := by
  rw [prefixIncrement]
  ring

/-- Admission in terms of the prescribed increments. -/
theorem admissiblePrefix_iff {j : ℕ} {p : Fin (j + 1) → ℝ} :
    AdmissiblePrefix L B T j p ↔ (∀ i, T ≤ p i) ∧ ∀ i, |prefixIncrement L j p i| ≤ B :=
  Iff.rfl

/-- A one-term prefix is admitted exactly when it is at least the floor. -/
theorem admissiblePrefix_zero_iff {p : Fin 1 → ℝ} : AdmissiblePrefix L B T 0 p ↔ T ≤ p 0 := by
  refine ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ i.elim0⟩⟩
  rw [Fin.fin_one_eq_zero i]
  exact h

/-- **Admission of an extension**: `(x₀, …, x_j, x)` is admitted exactly when `(x₀, …, x_j)` is,
`x ≥ T`, and the new increment `L⁻¹ x_j - x` has modulus at most `B`. -/
theorem admissiblePrefix_snoc_iff {j : ℕ} {p : Fin (j + 1) → ℝ} {x : ℝ} :
    AdmissiblePrefix L B T (j + 1) (Fin.snoc (α := fun _ ↦ ℝ) p x) ↔
      AdmissiblePrefix L B T j p ∧ T ≤ x ∧ |L⁻¹ * p (Fin.last j) - x| ≤ B := by
  constructor
  · rintro ⟨hT, hB⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
    · simpa using hT i.castSucc
    · have h := hB i.castSucc
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc] at h
      exact h
    · simpa using hT (Fin.last (j + 1))
    · simpa using hB (Fin.last j)
  · rintro ⟨⟨hT, hB⟩, hx, hlast⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa using hT i
    · induction i using Fin.lastCases with
      | last => simpa using hlast
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hB i

/-- **The initial segment of an admitted prefix is admitted.** -/
theorem AdmissiblePrefix.init {j : ℕ} {p : Fin (j + 2) → ℝ}
    (h : AdmissiblePrefix L B T (j + 1) p) : AdmissiblePrefix L B T j (Fin.init p) := by
  rw [← Fin.snoc_init_self p] at h
  exact (admissiblePrefix_snoc_iff.1 h).1

/-- **Every initial segment of an admitted prefix is admitted**: the restriction
`(x₀, …, x_i)` of an admitted `(x₀, …, x_j)`, `i ≤ j`. -/
theorem AdmissiblePrefix.restrict {i j : ℕ} (hij : i ≤ j) {p : Fin (j + 1) → ℝ}
    (h : AdmissiblePrefix L B T j p) :
    AdmissiblePrefix L B T i (p ∘ Fin.castLE (Nat.succ_le_succ hij)) := by
  refine ⟨fun l ↦ h.1 _, fun l ↦ ?_⟩
  have e1 : Fin.castLE (Nat.succ_le_succ hij) l.castSucc = (Fin.castLE hij l).castSucc :=
    Fin.ext rfl
  have e2 : Fin.castLE (Nat.succ_le_succ hij) l.succ = (Fin.castLE hij l).succ := Fin.ext rfl
  simpa only [Function.comp_apply, e1, e2] using h.2 (Fin.castLE hij l)

/-- **Witness**: the geometric prefix `x_i = L^{-i} β` has all increments zero, so it is admitted
whenever `B ≥ 0` and it stays at least the floor. -/
theorem admissiblePrefix_geometric {j : ℕ} {β : ℝ} (hB : 0 ≤ B)
    (hT : ∀ i : Fin (j + 1), T ≤ L⁻¹ ^ (i : ℕ) * β) :
    AdmissiblePrefix L B T j fun i ↦ L⁻¹ ^ (i : ℕ) * β := by
  refine ⟨hT, fun i ↦ ?_⟩
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  have : L⁻¹ * (L⁻¹ ^ (i : ℕ) * β) - L⁻¹ ^ (i : ℕ) * L⁻¹ * β = 0 := by ring
  rw [this, abs_zero]
  exact hB

end LatticeGauge.LargeField
