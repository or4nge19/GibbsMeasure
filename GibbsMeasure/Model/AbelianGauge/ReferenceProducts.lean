/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFluxSplit
public import GibbsMeasure.Model.AbelianGauge.SlabPressure
public import GibbsMeasure.Specification.ReflectionPositivity.VolumeTransfer

/-!
# The pressure of the reference tori and their multiples

The general transfer of [VT] Proposition 3.1 (`abs_le_prod_exp_mul_rpow_of_fold`) consumes the
logarithms `u(s) = log Z_{C(s n)}` of the partition functions of the tori whose sides are
multiples `s_μ n` of the reference side `n`. The pressure of the rectangular tori
(`cubicPressureLog`, [LP] Proposition 4.4) is separately convex with non-increasing side ratios on
the sides `≥ 2` (`isSeparatelyConvexOn_cubicPressureLog`, `hasAntitoneRatioOn_cubicPressureLog`),
hence so is `u` on the side multiples `≥ 1` (`isSeparatelyConvexOn_referencePressure`,
`hasAntitoneRatioOn_referencePressure`), and its cubic defect is the two-volume defect of the
chamber partition functions, `D_L = L³ log Z_n - log Z_{Ln}`
(`cubicDefect_referencePressure`), whose `δ = D_L/((L-1)³ N_*)` is `referenceTransferExponent`.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), Proposition 3.1, L679–705.
* [LP] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.4
  `prop:slab-pressure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Matrix Real

namespace AbelianGauge

variable {w : Fin 4 → ℝ} {ρ : ℝ}

/-- **The pressure of the multiples of the reference torus**: `s ↦ log Z_{C(s n)}`, the chamber
partition function on the torus of sides `s_μ n` (Pauli spins, antiperiodic fermions). -/
def referencePressure (n : ℕ) (w : Fin 4 → ℝ) (ρ M r : ℝ) (s : Fin 3 → ℕ) : ℝ :=
  cubicPressureLog pauli w ρ M r fun i ↦ s i * n

theorem isSeparatelyConvexOn_referencePressure {n : ℕ} (hn : 2 ≤ n) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    IsSeparatelyConvexOn (referencePressure n w ρ M r) 1 :=
  (isSeparatelyConvexOn_cubicPressureLog (σ := pauli) (M := M) isHermitian_pauli
    pauli_mul_add_pauli_mul hw hw0 hw3 hρ hr).comp_mul (by omega)
      fun i ↦ by simp only [Pi.one_apply, one_mul]; exact hn

theorem hasAntitoneRatioOn_referencePressure {n : ℕ} (hn : 2 ≤ n) (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    HasAntitoneRatioOn (referencePressure n w ρ M r) 1 :=
  (hasAntitoneRatioOn_cubicPressureLog (σ := pauli) (M := M) isHermitian_pauli
    pauli_mul_add_pauli_mul hw hw0 hw3 hρ hr).comp_mul (by omega)
      fun i ↦ by simp only [Pi.one_apply, one_mul]; exact hn

/-- The pressure at the side multiple `(j, j, j)` is `log Z_{C(jn)}`. -/
theorem referencePressure_const (n j : ℕ) [NeZero n] [NeZero j] (w : Fin 4 → ℝ) (ρ M : ℝ)
    {q : ℝ} : referencePressure n w ρ M (2 * Real.pi / q) ![j, j, j] =
      Real.log (chamberPartition (j * n) q pauli w ρ M) := by
  have hm : (fun i ↦ (![j, j, j] : Fin 3 → ℕ) i * n) = fun _ ↦ j * n := by
    funext i
    fin_cases i <;> rfl
  rw [referencePressure, hm, cubicPressureLog_eq]
  rfl

/-- **The cubic defect of the reference pressure is the two-volume defect** `D_j` of the chamber
partition functions ([VT] `eq:transfer-reference-data`). -/
theorem cubicDefect_referencePressure (n j : ℕ) [NeZero n] [NeZero j] (w : Fin 4 → ℝ)
    (ρ M : ℝ) {q : ℝ} :
    cubicDefect (referencePressure n w ρ M (2 * Real.pi / q)) j =
      partitionDefect j (chamberPartition n q pauli w ρ M)
        (chamberPartition (j * n) q pauli w ρ M) := by
  have h1 : referencePressure n w ρ M (2 * Real.pi / q) ![1, 1, 1] =
      Real.log (chamberPartition n q pauli w ρ M) := by
    have hm : (fun i ↦ (![1, 1, 1] : Fin 3 → ℕ) i * n) = fun _ ↦ n := by
      funext i
      fin_cases i <;> simp
    rw [referencePressure, hm, cubicPressureLog_eq]
    rfl
  rw [cubicDefect, partitionDefect, referencePressure_const n j w ρ M, h1]

end AbelianGauge
