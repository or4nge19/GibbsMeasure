/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The constants of the single Fisher constant at the continuum scaling

[QCM1, Theorem 7.4, proof Step 11] (`QED3/QED3_supplement.tex` L6194–6206) with
[QCM1, Theorem 5.14 (a), (b)] (L3635–3653), as real arithmetic at the continuum scaling
`q = e η^{1/2}` of the chamber laws (spacing `η = L^{-N}`, any scale factor `L`), with
`𝗁₃ = 3 (1 + ρ)` (standard weights, L2261) and `g = e² / (c_μ m̄)`, `g_* = max {1, g}`:

* `charge_sq_le_mul_latticeMass` (L6196–6198): under `c_μ m̄ η ≤ μ_N`,
  `q² ≤ g μ_N`;
* `three_mul_pi_sq_mul_charge_sq_mul_le_half_fisherConst` (L6202–6206), a **reduction of
  Theorem 7.4 Step 11 to Theorem 5.14 (a)**: if `3 μ_N S ≤ C_M = (15/2) π² 𝗁₃² C_♯ g_*³` (the
  conclusion of Theorem 5.14 (a), L3642, taken as a premise; on the carrier it is owed to
  leaf #4), then `3 π² 𝗁₃² q² S ≤ ½ C_F e²/m̄` with `C_F = 15 π⁴ 𝗁₃⁴ C_♯ g_*³ / c_μ`
  (L3648);
* `half_mul_fisherConst_mul_div_eq` (L3648 against the owed leaf
  `AbelianGauge.exists_fisherConst_volumeFirstLimit`): `½ C_F e²/m̄ = c_F / 2` with
  `c_F = 15 π⁴ 𝗁₃⁴ C_♯ g g_*³`;
* `fisherConst_mul_div_eq_of_le` (L3650–3653): if `e² ≥ c_μ m̄`, `C_F e²/m̄ = 15 π⁴ 𝗁₃⁴ C_♯ g⁴`.

No property of the scale factor is used: the statements hold for every spacing `η ≥ 0`.
-/

@[expose] public section

open Real

namespace AbelianGauge

/-- **The lattice charge against the lattice mass** ([QCM1, Theorem 7.4, proof Step 11],
`QED3/QED3_supplement.tex` L6196–6198): if `c_μ m̄ η ≤ μ_N` with `c_μ m̄ > 0` and `η ≥ 0`,
the charge `q = e η^{1/2}` satisfies `q² ≤ (e² / (c_μ m̄)) μ_N`. -/
theorem charge_sq_le_mul_latticeMass {e mbar cμ η μN : ℝ} (hcm : 0 < cμ * mbar) (hη : 0 ≤ η)
    (hμ : cμ * mbar * η ≤ μN) :
    (e * √η) ^ 2 ≤ e ^ 2 / (cμ * mbar) * μN := by
  rw [mul_pow, Real.sq_sqrt hη, div_mul_eq_mul_div, le_div_iff₀ hcm]
  calc e ^ 2 * η * (cμ * mbar) = e ^ 2 * (cμ * mbar * η) := by ring
    _ ≤ e ^ 2 * μN := mul_le_mul_of_nonneg_left hμ (sq_nonneg e)

/-- **Theorem 7.4, Step 11, at the continuum scaling** ([QCM1, Theorem 7.4, proof Step 11],
`QED3/QED3_supplement.tex` L6194–6206). *Reduction of Step 11 to [QCM1, Theorem 5.14 (a)]*: the
premise `3 μ_N S ≤ C_M = (15/2) π² 𝗁₃² C_♯ g_*³` is the conclusion of Theorem 5.14 (a) (L3642)
for `S = 𝖲_n`, owed on the carrier to leaf #4. Under it and `c_μ m̄ η ≤ μ_N`, the summand of
`c_W` (L5972) satisfies `3 π² 𝗁₃² q² S ≤ ½ C_F e²/m̄`, `C_F = 15 π⁴ 𝗁₃⁴ C_♯ g_*³ / c_μ`, written
here as `15 π⁴ 𝗁₃⁴ C_♯ g g_*³ / 2` (`half_mul_fisherConst_mul_div_eq`). -/
theorem three_mul_pi_sq_mul_charge_sq_mul_le_half_fisherConst {ρ Csharp e mbar cμ η μN S : ℝ}
    (hcm : 0 < cμ * mbar) (hη : 0 ≤ η) (hμ : cμ * mbar * η ≤ μN) (hS : 0 ≤ S)
    (hM : 3 * μN * S ≤
      15 / 2 * π ^ 2 * (3 * (1 + ρ)) ^ 2 * Csharp * max 1 (e ^ 2 / (cμ * mbar)) ^ 3) :
    3 * π ^ 2 * (3 * (1 + ρ)) ^ 2 * (e * √η) ^ 2 * S ≤
      15 * π ^ 4 * (3 * (1 + ρ)) ^ 4 * Csharp * (e ^ 2 / (cμ * mbar)) *
        max 1 (e ^ 2 / (cμ * mbar)) ^ 3 / 2 := by
  have hq := charge_sq_le_mul_latticeMass (e := e) hcm hη hμ
  have hg : 0 ≤ e ^ 2 / (cμ * mbar) := div_nonneg (sq_nonneg e) hcm.le
  have hh : 0 ≤ π ^ 2 * (3 * (1 + ρ)) ^ 2 := by positivity
  calc 3 * π ^ 2 * (3 * (1 + ρ)) ^ 2 * (e * √η) ^ 2 * S ≤
      3 * π ^ 2 * (3 * (1 + ρ)) ^ 2 * (e ^ 2 / (cμ * mbar) * μN) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) hS
    _ = π ^ 2 * (3 * (1 + ρ)) ^ 2 * (e ^ 2 / (cμ * mbar)) * (3 * μN * S) := by ring
    _ ≤ π ^ 2 * (3 * (1 + ρ)) ^ 2 * (e ^ 2 / (cμ * mbar)) *
        (15 / 2 * π ^ 2 * (3 * (1 + ρ)) ^ 2 * Csharp * max 1 (e ^ 2 / (cμ * mbar)) ^ 3) :=
        mul_le_mul_of_nonneg_left hM (mul_nonneg hh hg)
    _ = 15 * π ^ 4 * (3 * (1 + ρ)) ^ 4 * Csharp * (e ^ 2 / (cμ * mbar)) *
        max 1 (e ^ 2 / (cμ * mbar)) ^ 3 / 2 := by ring

/-- The premises of `three_mul_pi_sq_mul_charge_sq_mul_le_half_fisherConst` are satisfiable with
`S > 0` (witness: `ρ = 0`, `C_♯ = e = m̄ = c_μ = η = μ_N = S = 1`). -/
theorem exists_premises_three_mul_pi_sq_mul_charge_sq_mul_le_half_fisherConst :
    ∃ ρ Csharp e mbar cμ η μN S : ℝ, 0 < cμ * mbar ∧ 0 ≤ η ∧ cμ * mbar * η ≤ μN ∧ 0 < S ∧
      3 * μN * S ≤
        15 / 2 * π ^ 2 * (3 * (1 + ρ)) ^ 2 * Csharp * max 1 (e ^ 2 / (cμ * mbar)) ^ 3 := by
  refine ⟨0, 1, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := Real.two_le_pi
  norm_num
  nlinarith

/-- **`½ C_F e²/m̄ = c_F / 2`** ([QCM1, Theorem 5.14 (b)], `QED3/QED3_supplement.tex` L3648):
`C_F = 15 π⁴ 𝗁₃⁴ C_♯ g_*³ / c_μ`, and `C_F e²/m̄ = 15 π⁴ 𝗁₃⁴ C_♯ g g_*³` with `g = e² / (c_μ m̄)`,
the constant `c_F` of the owed leaf `AbelianGauge.exists_fisherConst_volumeFirstLimit`. No
hypothesis: at `c_μ = 0` or `m̄ = 0` both sides vanish (Lean's `x / 0 = 0`). -/
theorem half_mul_fisherConst_mul_div_eq {ρ Csharp e mbar cμ : ℝ} :
    1 / 2 * (15 * π ^ 4 * (3 * (1 + ρ)) ^ 4 * Csharp * max 1 (e ^ 2 / (cμ * mbar)) ^ 3 / cμ) *
        e ^ 2 / mbar =
      15 * π ^ 4 * (3 * (1 + ρ)) ^ 4 * Csharp * (e ^ 2 / (cμ * mbar)) *
        max 1 (e ^ 2 / (cμ * mbar)) ^ 3 / 2 := by
  rcases eq_or_ne cμ 0 with hc | hc
  · simp [hc]
  rcases eq_or_ne mbar 0 with hm | hm
  · simp [hm]
  field_simp

/-- **The fourth-order form** ([QCM1, Theorem 5.14 (b)], `QED3/QED3_supplement.tex`
L3650–3653): if `e² ≥ c_μ m̄`, then `C_F e²/m̄ = 15 π⁴ 𝗁₃⁴ C_♯ (e²/(c_μ m̄))⁴`. -/
theorem fisherConst_mul_div_eq_of_le {ρ Csharp e mbar cμ : ℝ} (hcm : 0 < cμ * mbar)
    (he : cμ * mbar ≤ e ^ 2) :
    15 * π ^ 4 * (3 * (1 + ρ)) ^ 4 * Csharp * max 1 (e ^ 2 / (cμ * mbar)) ^ 3 / cμ * e ^ 2 /
        mbar =
      15 * π ^ 4 * (3 * (1 + ρ)) ^ 4 * Csharp * (e ^ 2 / (cμ * mbar)) ^ 4 := by
  have hc : cμ ≠ 0 := fun h ↦ by simp [h] at hcm
  have hm : mbar ≠ 0 := fun h ↦ by simp [h] at hcm
  rw [max_eq_right ((one_le_div hcm).2 he)]
  field_simp

end AbelianGauge
