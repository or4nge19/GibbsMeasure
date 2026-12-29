/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage

/-!
# Contour averages of abelian connections

`contourSumₗ` averages the oriented bond sums over the coordinate-order contours between two
sites. `nestedContourSumₗ` sums these averages along the centres of the nested blocks. Both are
linear maps on the existing link fields. Gradients telescope to the endpoints, as do constant
connections, with the displacement read on the integer lattice even when the sites lie on a
torus. Thus winding is retained rather than discarded by reduction modulo the torus side.

The accumulated path length is at most `card ι * (L^k - 1) / 2` for odd `L`. A link field
bounded by `ε / L^k` therefore gives a nested contour sum bounded by `card ι * ε / 2`,
uniformly in the number of scales (`norm_nestedContourSumₗ_le_of_le_div_pow`).
-/

@[expose] public section

noncomputable section

open Finset Function

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X]

/-- A constant connection reads the signed displacement of a word, independently of its start. -/
theorem pathSum_const (e : ι → X) (a : ι → ℝ) (x : X) (w : List (ι × Bool)) :
    pathSum e (fun l ↦ a l.dir) x w = pathEnd a 0 w := by
  rw [pathEnd_eq_add_sum, zero_add]
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [pathSum_cons, List.map_cons, List.sum_cons, ih]

variable [Fintype ι] [DecidableEq ι]

/-- The mean oriented bond sum over all coordinate-order contours with offset `m`. -/
def contourSumₗ (e : ι → X) (x : X) (m : ι → ℤ) : (LatticeLink X ι → ℝ) →ₗ[ℝ] ℝ :=
  (#(contourFamily m) : ℝ)⁻¹ • ∑ w ∈ contourFamily m, pathSumₗ ℝ e x w

theorem contourSumₗ_apply (e : ι → X) (x : X) (m : ι → ℤ) (A : LatticeLink X ι → ℝ) :
    contourSumₗ e x m A =
      (#(contourFamily m) : ℝ)⁻¹ * ∑ w ∈ contourFamily m, pathSum e A x w := by
  simp [contourSumₗ, pathSumₗ]

/-- Averaging the coordinate orders preserves the common path-length bound. -/
theorem norm_contourSumₗ_le (e : ι → X) (x : X) (m : ι → ℤ)
    {A : LatticeLink X ι → ℝ} {ε : ℝ} (hA : ∀ l, ‖A l‖ ≤ ε) :
    ‖contourSumₗ e x m A‖ ≤ (∑ ν, (m ν).natAbs : ℕ) * ε := by
  rw [contourSumₗ_apply, norm_mul, norm_inv, Real.norm_natCast]
  calc
    (#(contourFamily m) : ℝ)⁻¹ * ‖∑ w ∈ contourFamily m, pathSum e A x w‖
        ≤ (#(contourFamily m) : ℝ)⁻¹ *
          ∑ w ∈ contourFamily m, ((∑ ν, (m ν).natAbs : ℕ) : ℝ) * ε := by
      gcongr
      exact (norm_sum_le _ _).trans (sum_le_sum fun w hw ↦ by
        simpa only [length_of_mem_contourFamily hw] using
          (norm_pathSum_le (e := e) (x := x) (w := w) fun l _ ↦ hA l))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast (card_contourFamily_pos m).ne'), one_mul]

/-- Every coordinate order gives the same sum at a constant connection. -/
theorem contourSumₗ_const (e : ι → X) (x : X) (m : ι → ℤ) (a : ι → ℝ) :
    contourSumₗ e x m (fun l ↦ a l.dir) = ∑ ν, a ν * (m ν : ℝ) := by
  rw [contourSumₗ_apply]
  have h (w) (hw : w ∈ contourFamily m) :
      pathSum e (fun l ↦ a l.dir) x w = ∑ ν, a ν * (m ν : ℝ) := by
    rw [pathSum_const, pathEnd_of_mem_contourFamily hw, zero_add]
    exact sum_congr rfl fun ν _ ↦ by simp [zsmul_eq_mul, mul_comm]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (card_contourFamily_pos m).ne'), one_mul]

/-- Contour averaging preserves the endpoint formula for a gradient. -/
theorem contourSumₗ_gradient (e : ι → X) (x : X) (m : ι → ℤ) (χ : X → ℝ) :
    contourSumₗ e x m (gradient e χ) = χ (x + ∑ ν, m ν • e ν) - χ x := by
  rw [contourSumₗ_apply]
  rw [sum_congr rfl (fun w hw ↦ by
    rw [pathSum_gradient, pathEnd_of_mem_contourFamily hw]), sum_const, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (card_contourFamily_pos m).ne'), one_mul]

/-- The sum of contour averages from each block centre to the next finer centre. The quotient
map `p` sends the integer paths to the lattice, so this also defines the phases on a torus. -/
def nestedContourSumₗ (p : (ι → ℤ) →+ X) (L k : ℕ) (x : ι → ℤ) :
    (LatticeLink X ι → ℝ) →ₗ[ℝ] ℝ :=
  let c := fun j ↦ blockCenter (L ^ j) (blockIndex (L ^ j) x)
  ∑ j ∈ range k, contourSumₗ (fun ν ↦ p (Pi.single ν 1))
    (p (c (j + 1))) (c j - c (j + 1))

/-- The total contour length through nested block centres is at most
`card ι * (L^k - 1) / 2`, for any link field bounded by `ε`. -/
theorem norm_nestedContourSumₗ_le (p : (ι → ℤ) →+ X) {L : ℕ} (hL : Odd L)
    (k : ℕ) (x : ι → ℤ) {A : LatticeLink X ι → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hA : ∀ l, ‖A l‖ ≤ ε) :
    ‖nestedContourSumₗ p L k x A‖ ≤ Fintype.card ι * ((L : ℝ) ^ k - 1) / 2 * ε := by
  let c := fun j ↦ blockCenter (L ^ j) (blockIndex (L ^ j) x)
  have hlen (ν : ι) : ∑ j ∈ range k, |((c j ν - c (j + 1) ν : ℤ) : ℝ)| ≤
      ((L : ℝ) ^ k - 1) / 2 := by
    have h := two_mul_sum_abs_blockCenter_sub_le hL k x ν
    have h' : 2 * ∑ j ∈ range k, |((c j ν - c (j + 1) ν : ℤ) : ℝ)| ≤
        (L : ℝ) ^ k - 1 := by exact_mod_cast h
    linarith
  simp only [nestedContourSumₗ, LinearMap.sum_apply]
  calc
    ‖∑ j ∈ range k, contourSumₗ (fun ν ↦ p (Pi.single ν 1))
        (p (c (j + 1))) (c j - c (j + 1)) A‖
        ≤ ∑ j ∈ range k, ((∑ ν, ((c j - c (j + 1)) ν).natAbs : ℕ) : ℝ) * ε :=
      (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_contourSumₗ_le _ _ _ hA)
    _ = (∑ ν, ∑ j ∈ range k, |((c j ν - c (j + 1) ν : ℤ) : ℝ)|) * ε := by
      rw [← sum_mul, sum_comm]
      simp only [Nat.cast_sum, Pi.sub_apply, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ (∑ _ν : ι, ((L : ℝ) ^ k - 1) / 2) * ε :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun ν _ ↦ hlen ν) hε
    _ = _ := by simp [mul_div_assoc]

/-- Link directions of size `ε / L^k` give a nested phase direction of size
`card ι * ε / 2`, independently of the number of blocking steps. -/
theorem norm_nestedContourSumₗ_le_of_le_div_pow (p : (ι → ℤ) →+ X)
    {L : ℕ} (hL : Odd L) (k : ℕ) (x : ι → ℤ) {A : LatticeLink X ι → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hA : ∀ l, ‖A l‖ ≤ ε / (L : ℝ) ^ k) :
    ‖nestedContourSumₗ p L k x A‖ ≤ Fintype.card ι / 2 * ε := by
  have hpos : 0 < (L : ℝ) ^ k := pow_pos (by exact_mod_cast hL.pos) _
  calc
    ‖nestedContourSumₗ p L k x A‖
        ≤ Fintype.card ι * ((L : ℝ) ^ k - 1) / 2 * (ε / (L : ℝ) ^ k) :=
      norm_nestedContourSumₗ_le p hL k x (div_nonneg hε hpos.le) hA
    _ ≤ Fintype.card ι * (L : ℝ) ^ k / 2 * (ε / (L : ℝ) ^ k) := by gcongr; linarith
    _ = _ := by field_simp

/-- At a constant connection, the intermediate centres cancel exactly. -/
theorem nestedContourSumₗ_const (p : (ι → ℤ) →+ X) (L k : ℕ) (x : ι → ℤ) (a : ι → ℝ) :
    nestedContourSumₗ p L k x (fun l ↦ a l.dir) =
      ∑ ν, a ν * (blockOffset (L ^ k) x ν : ℝ) := by
  let c := fun j ↦ blockCenter (L ^ j) (blockIndex (L ^ j) x)
  have h0 : c 0 = x := by
    funext ν
    simp [c, LatticeGauge.blockCenter, LatticeGauge.blockIndex]
  have hdiff (j) :
      (∑ ν, a ν * ((c j - c (j + 1)) ν : ℝ)) =
        (∑ ν, a ν * (c j ν : ℝ)) - ∑ ν, a ν * (c (j + 1) ν : ℝ) := by
    simp [Pi.sub_apply, mul_sub, sum_sub_distrib]
  simp only [nestedContourSumₗ, LinearMap.sum_apply, contourSumₗ_const]
  change (∑ j ∈ range k, ∑ ν, a ν * ((c j - c (j + 1)) ν : ℝ)) = _
  simp_rw [hdiff]
  rw [sum_range_sub', h0, ← sum_sub_distrib]
  apply sum_congr rfl
  intro ν _
  have h := congrFun (blockCenter_blockIndex_add_blockOffset (L ^ k) x) ν
  dsimp only [Pi.add_apply] at h
  have heq : x ν - c k ν = blockOffset (L ^ k) x ν := by dsimp [c]; omega
  rw [← mul_sub, ← Int.cast_sub, heq]

/-- The nested contour sum has exactly the gauge transformation of its endpoints. -/
theorem nestedContourSumₗ_gradient (p : (ι → ℤ) →+ X) (L k : ℕ) (x : ι → ℤ) (χ : X → ℝ) :
    nestedContourSumₗ p L k x (gradient (fun ν ↦ p (Pi.single ν 1)) χ) =
      χ (p x) - χ (p (blockCenter (L ^ k) (blockIndex (L ^ k) x))) := by
  let c := fun j ↦ blockCenter (L ^ j) (blockIndex (L ^ j) x)
  have h0 : c 0 = x := by
    funext ν
    simp [c, LatticeGauge.blockCenter, LatticeGauge.blockIndex]
  have hend (j) : p (c (j + 1)) + ∑ ν, (c j - c (j + 1)) ν • p (Pi.single ν 1) =
      p (c j) := by
    simp only [← map_zsmul]
    rw [← map_sum, sum_zsmul_single_one, ← map_add]
    congr 1
    funext ν
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_id]
    abel
  simp only [nestedContourSumₗ, LinearMap.sum_apply, contourSumₗ_gradient]
  change (∑ j ∈ range k, (χ (p (c (j + 1)) +
    ∑ ν, (c j - c (j + 1)) ν • p (Pi.single ν 1)) - χ (p (c (j + 1))))) = _
  simp_rw [hend]
  rw [sum_range_sub', h0]

end LatticeGauge.Abelian
