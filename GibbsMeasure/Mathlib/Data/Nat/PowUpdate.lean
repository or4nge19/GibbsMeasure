/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# From one coordinate to all: iterated per-coordinate power bounds

For a nonnegative function `Z` of sizes `𝔫 : Fin d → ℕ` on a set `A` stable under multiplying one
entry by `k`, the per-coordinate bounds `Z(𝔫^{(μ,k)}) ≤ Z(𝔫)^k` (`𝔫^{(μ,k)}` is `𝔫` with `𝔫_μ`
replaced by `k 𝔫_μ`) give `Z(k 𝔫) ≤ Z(𝔫)^{k^d}`, one coordinate at a time
(`pow_le_pow_pow_of_forall_update_mul`). For partition functions of tori this is [Y] Lemma 6.4
(5), the trace inequality in every direction through rectangular tori.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, Lemma 6.4 (5).
-/

@[expose] public section

/-- **From one direction to all** ([Y] Lemma 6.4 (5)): let `Z ≥ 0` on a set `A` of sizes
`(Fin d → ℕ)` stable under multiplying one entry by `k`, with `Z(𝔫^{(μ,k)}) ≤ Z(𝔫)^k` for every
`𝔫 ∈ A` and direction `μ`, `𝔫^{(μ,k)}` being `𝔫` with `𝔫_μ` replaced by `k 𝔫_μ`. Then
`Z(k 𝔫) ≤ Z(𝔫)^{k^d}`, passing from `𝔫` to `k 𝔫` one direction at a time through rectangular
tori. -/
theorem pow_le_pow_pow_of_forall_update_mul {d k : ℕ} {A : Set (Fin d → ℕ)}
    {Z : (Fin d → ℕ) → ℝ} (hZ : ∀ 𝔫 ∈ A, 0 ≤ Z 𝔫)
    (hA : ∀ 𝔫 ∈ A, ∀ μ, Function.update 𝔫 μ (k * 𝔫 μ) ∈ A)
    (hdir : ∀ 𝔫 ∈ A, ∀ μ, Z (Function.update 𝔫 μ (k * 𝔫 μ)) ≤ Z 𝔫 ^ k) {𝔫 : Fin d → ℕ}
    (h𝔫 : 𝔫 ∈ A) : Z (k • 𝔫) ≤ Z 𝔫 ^ (k ^ d) := by
  set m : ℕ → Fin d → ℕ := fun j i ↦ if i.val < j then k * 𝔫 i else 𝔫 i with hm
  have hstep : ∀ j (hj : j < d), m (j + 1) = Function.update (m j) ⟨j, hj⟩ (k * m j ⟨j, hj⟩) := by
    intro j hj
    funext i
    rcases lt_trichotomy i.val j with h | h | h
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h; exact lt_irrefl _ h
      simp [hm, Function.update_of_ne hi, h, Nat.lt_succ_of_lt h]
    · have hi : i = ⟨j, hj⟩ := Fin.ext h
      subst hi
      simp [hm]
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h; exact lt_irrefl _ h
      have h' : ¬ i.val < j + 1 := by omega
      simp [hm, Function.update_of_ne hi, h', not_lt.2 h.le]
  have hmem : ∀ j ≤ d, m j ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa [hm] using h𝔫
    | succ j ih =>
        intro hj
        rw [hstep j hj]
        exact hA _ (ih (by omega)) _
  have hle : ∀ j ≤ d, Z (m j) ≤ Z 𝔫 ^ (k ^ j) := by
    intro j
    induction j with
    | zero => intro _; simp [hm]
    | succ j ih =>
        intro hj
        rw [hstep j hj, pow_succ, pow_mul]
        exact (hdir _ (hmem j (by omega)) _).trans
          (pow_le_pow_left₀ (hZ _ (hmem j (by omega))) (ih (by omega)) k)
  have hd : m d = k • 𝔫 := by
    funext i
    simp [hm, i.isLt]
  rw [← hd]
  exact hle d le_rfl
