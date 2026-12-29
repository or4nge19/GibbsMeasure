/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusChessboard
public import GibbsMeasure.Model.AbelianGauge.CoverTrivialization

/-!
# The diagonal chessboard estimate at the source's objects

The source's tori `C(n, n, n)` (periods `n e_μ`) and `D(n/2, n, n)` (periods `(n/2) e₋`, `n e₊`,
`n e₃`), all periods with character `-1` (QED3.tex 31a47c5 L2060–2064), are realized in the
carrier by the translated seam backgrounds `τ_{-u}^*(R₋ R₃)` and `τ_{-v}^* τ_D`
(`norm_chamberFunctional_cubicTorus_translate_le_prod_wallCopy`). This file gives their covering
trivializations (`CoverTrivialization`):

* `cubicDiagTrivialization m u`, `(-1)^{⌊((y - u)₀ - (y - u)₁)/n⌋ + ⌊(y - u)₂/n⌋}`, and
  `diagTorusTrivialization a b m v`,
  `(-1)^{⌊((y - v)₀ - (y - v)₁)/2a⌋ + ⌊((y - v)₀ + (y - v)₁)/2b⌋ + ⌊(y - v)₂/2m⌋}` on
  `D(a, b, 2m)`, here at `a = m`, `b = n = 2m`;
* **the edge identities** (`pullbackLinkField_translate_cubicDiag_linkEquiv`,
  `pullbackLinkField_translate_diagTorusBackground_linkEquiv`): each background reads on the
  cover as the gauge link field of its trivialization;
* **the boundary characters** (`cubicDiagTrivialization_add_smul_single`,
  `diagTorusTrivialization_add_diag`, `…_add_antidiag`, `…_add_axis`): each period flips the
  sign, the source's `χ = -1`;
* **the trivializations are `1` on the cells** (`cubicDiagTrivialization_eq_one`,
  `diagTorusTrivialization_eq_one`): on the fermion sites of every cell `Q_κ` of the brick of
  [QED3] L2066–2067 at the offsets `O`, so the source's evaluation in these presentations is the
  unsigned `quotRead` (`coverTwist_liftRead_eq_quotRead`);
* **the left side** (`chamberFunctional_cubicTorus_coverTwist_eq`): the source's `Z_C[∏ G_κ]` in
  any presentation with the source's characters is the carrier's `quotRead` functional on
  `τ_{-u}^*(R₋ R₃)`;
* **the copies** (`diagTorusCellMove`, `diagTorusCellCopy`, L2025–2030): the moves of the three
  directions of the frame on the cover, words in the Grassmann reflections `Θ` of the walls `0`
  (`diagFrameCoverReflect`, the mirror reflections in the frame normals:
  `right_diagFrameCoverReflect`, `diagFrameCoverReflect_eq_ofIsometry`) and translations;
  the frame's wall copies read them (`diagTorusFrame_wallCopy_eq`,
  `diagTorusFrameReflectOf_apply_eq_quotRead`, `diagTorusCellMove_spec`,
  `cellMove_diagTorusFrame_spec`, stated on every `D(a, b, 2m)` and used
  by `DiagonalRectangularSource`) and they carry `𝒜(Q_κ)` into
  `𝒜(Q_{κ'})` (`diagTorusCellCopy_mem_admissible`, through `IsWallElement`);
* **the right side** (`chamberFunctional_diagTorus_coverTwist_fold_eq`): the source's
  `Z_D[Fold_D G_κ]` in any presentation is the carrier's fold of the frame on `τ_{-v}^* τ_D`;
* **the source statement** (`norm_chamberFunctional_cubicTorus_source_le_prod_fold`,
  `norm_chamberFunctional_cubicTorus_source_le_prod_fold_of_offset`): [QED3]
  `eq:slab-chessboard-diagonal` (L2068–2072) at `𝕋 = C(n, n, n)`, every admissible offset and
  width, the full admissible class, the source's evaluations, copies and exponent; the
  presentations exist (`exists_cubicTorus_presentation`, `exists_diagTorus_presentation`);
* **the same at `𝕋 = D'(n/2, n, n)`** (`chamberFunctional_diagTorusPrime_coverTwist_eq`,
  `norm_chamberFunctional_diagTorusPrime_source_le_prod_fold(_of_offset)`,
  `exists_diagTorusPrime_presentation`): the trivialization of `τ_{-u}^* τ_{D'}` is
  `cubicDiagTrivialization m u`, with the characters `-1`, `+1`, `-1`.

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L776–797,
  L1506–1507, L2015–2072.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

open MeasureTheory.GibbsMeasure (cellMove)

namespace AbelianGauge

/-! ### The fermion sites of a diagonal cell -/

/-- **The fermion sites of a cell of the diagonal frame**: if `y + [-½, ½]³` lies in the open cell
`κ` of the diagonal frame with doubled offsets `O` and doubled width `W`, then
`O₀ + W κ₀ + 2 < 2(y₀ - y₁) < O₀ + W(κ₀ + 1) - 2`, the same for `y₀ + y₁`, and
`O₂ + W κ₂ + 1 < 2 y₂ < O₂ + W(κ₂ + 1) - 1`. -/
theorem lt_of_cube_subset_realCell_diagFrame {O : Fin 3 → ℤ} {W : ℤ} {κ : Fin 3 → ℤ}
    {y : Fin 3 → ℤ} (hy : cube (intVec y) (1 / 2) ⊆ realCell diagFrame O W κ) :
    O 0 + W * κ 0 + 2 < 2 * (y 0 - y 1) ∧ 2 * (y 0 - y 1) + 2 < O 0 + W * (κ 0 + 1) ∧
      O 1 + W * κ 1 + 2 < 2 * (y 0 + y 1) ∧ 2 * (y 0 + y 1) + 2 < O 1 + W * (κ 1 + 1) ∧
      O 2 + W * κ 2 + 1 < 2 * y 2 ∧ 2 * y 2 + 1 < O 2 + W * (κ 2 + 1) := by
  have hd : ∀ x : Fin 3 → ℝ, realDot (diagFrame 0) x = x 0 - x 1 ∧
      realDot (diagFrame 1) x = x 0 + x 1 ∧ realDot (diagFrame 2) x = x 2 := fun x ↦ by
    refine ⟨?_, ?_, ?_⟩
    · simp [realDot, diagFrame, diagonalNormal, Fin.sum_univ_three, Pi.single_apply]; ring
    · simp [realDot, diagFrame, antidiagonalNormal, Fin.sum_univ_three, Pi.single_apply]
    · simp [realDot, diagFrame, Pi.single_apply]
  have hpt : ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ 1 / 2) → ∀ a,
      (((O a + W * κ a : ℤ) : ℝ) < 2 * realDot (diagFrame a) (intVec y + δ) ∧
        2 * realDot (diagFrame a) (intVec y + δ) < ((O a + W * (κ a + 1) : ℤ) : ℝ)) :=
    fun δ hδ ↦ hy fun i ↦ by simpa [intVec] using hδ i
  have hv : ∀ x : Fin 3 → ℝ, |x 0| ≤ 1 / 2 → |x 1| ≤ 1 / 2 → |x 2| ≤ 1 / 2 →
      ∀ i, |x i| ≤ 1 / 2 := fun x h0 h1 h2 i ↦ by fin_cases i <;> assumption
  have hhalf : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_of_pos]
  have hmhalf : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by norm_num [abs_of_pos]
  have hzero : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  have h1 := hpt ![1 / 2, -(1 / 2), 0] (hv _ hhalf hmhalf hzero) 0
  have h2 := hpt ![-(1 / 2), 1 / 2, 0] (hv _ hmhalf hhalf hzero) 0
  have h3 := hpt ![1 / 2, 1 / 2, 0] (hv _ hhalf hhalf hzero) 1
  have h4 := hpt ![-(1 / 2), -(1 / 2), 0] (hv _ hmhalf hmhalf hzero) 1
  have h5 := hpt ![0, 0, 1 / 2] (hv _ hzero hzero hhalf) 2
  have h6 := hpt ![0, 0, -(1 / 2)] (hv _ hzero hzero hmhalf) 2
  simp only [(hd _).1, (hd _).2.1, (hd _).2.2, intVec, Pi.add_apply] at h1 h2 h3 h4 h5 h6
  simp only [Fin.isValue, Int.cast_add, Int.cast_mul, one_div, cons_val_zero, cons_val_one,
    Int.cast_one, Matrix.cons_val] at h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((O 0 + W * κ 0 + 2 : ℤ) : ℝ) < ((2 * (y 0 - y 1) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((2 * (y 0 - y 1) + 2 : ℤ) : ℝ) < ((O 0 + W * (κ 0 + 1) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((O 1 + W * κ 1 + 2 : ℤ) : ℝ) < ((2 * (y 0 + y 1) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((2 * (y 0 + y 1) + 2 : ℤ) : ℝ) < ((O 1 + W * (κ 1 + 1) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((O 2 + W * κ 2 + 1 : ℤ) : ℝ) < ((2 * y 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((2 * y 2 + 1 : ℤ) : ℝ) < ((O 2 + W * (κ 2 + 1) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-! ### The cubic torus `C(2m, 2m, 2m)` -/

/-- **The covering trivialization of the translated seam background of `C(n, n, n)`**, `n = 2m`:
`(-1)^{⌊((y - u)₀ - (y - u)₁)/n⌋ + ⌊(y - u)₂/n⌋}` (RV37 `E_{C,u}`). -/
def cubicDiagTrivialization (m : ℕ) (u y : Fin 3 → ℤ) : Circle :=
  (-1) ^ (((y - u) 0 - (y - u) 1) / ((2 * m : ℕ) : ℤ) + (y - u) 2 / ((2 * m : ℕ) : ℤ))

/-- **The edge identity of `C(n, n, n)`**: on the link `y → y + e_ν`,
`τ_{-u}^*(R₋ R₃) = b(y)⁻¹ b(y + e_ν)`, `b = cubicDiagTrivialization m u`. -/
theorem pullbackLinkField_translate_cubicDiag_linkEquiv (m : ℕ) [NeZero m] (u y : Fin 3 → ℤ)
    (ν : Fin 3) :
    pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u)))
      (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
        axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))
      (linkEquiv (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y, ν)) =
    (cubicDiagTrivialization m u y)⁻¹ * cubicDiagTrivialization m u (y + Pi.single ν 1) := by
  have hx : QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y +
      QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u) =
      ((y - u : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) := by
    rw [← map_add, ← sub_eq_add_neg]
    rfl
  rw [pullbackLinkField, cellMap_translate, orientation_translate, _root_.zpow_one]
  change (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
      axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))
    (linkEquiv (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y +
      QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u), ν)) = _
  rw [hx, Pi.mul_apply, diagCoordSeam_mk_eq_zpow (by decide), axisCoordSeam_mk_eq_zpow,
    cubicDiagTrivialization, cubicDiagTrivialization, ← _root_.zpow_neg, ← _root_.zpow_add,
    ← _root_.zpow_add,
    show y + Pi.single ν 1 - u = (y - u) + Pi.single ν 1 by abel]
  congr 1
  ring

/-- **The exponent of `C(n, n, n)` along a period**: `n e_i` raises the exponent by `1`, `-1`,
`1` for `i = 0, 1, 2`. -/
theorem cubicDiagTrivialization_add_smul_single (m : ℕ) [NeZero m] (u y : Fin 3 → ℤ)
    (i : Fin 3) :
    cubicDiagTrivialization m u (y + ((2 * m : ℕ) : ℤ) • Pi.single i 1) =
      -cubicDiagTrivialization m u y := by
  have hN : ((2 * m : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne m; omega
  unfold cubicDiagTrivialization
  rw [show y + ((2 * m : ℕ) : ℤ) • Pi.single i 1 - u =
    (y - u) + ((2 * m : ℕ) : ℤ) • Pi.single i 1 by abel]
  generalize y - u = z
  have key : ∀ (a b : ℤ) (s : ℤ), s = 1 ∨ s = -1 →
      ((a + s * ((2 * m : ℕ) : ℤ)) / ((2 * m : ℕ) : ℤ) + b / ((2 * m : ℕ) : ℤ) =
        a / ((2 * m : ℕ) : ℤ) + b / ((2 * m : ℕ) : ℤ) + s) := fun a b s _ ↦ by
    rw [Int.add_mul_ediv_right _ _ hN]; ring
  have key' : ∀ (a b : ℤ), a / ((2 * m : ℕ) : ℤ) + (b + 1 * ((2 * m : ℕ) : ℤ)) /
      ((2 * m : ℕ) : ℤ) = a / ((2 * m : ℕ) : ℤ) + b / ((2 * m : ℕ) : ℤ) + 1 := fun a b ↦ by
    rw [Int.add_mul_ediv_right _ _ hN]; ring
  have hneg : ∀ e : ℤ, (-1 : Circle) ^ (e + 1) = -(-1) ^ e := fun e ↦ by
    rw [_root_.zpow_add, _root_.zpow_one, mul_neg_one]
  have hneg' : ∀ e : ℤ, (-1 : Circle) ^ (e + -1) = -(-1) ^ e := fun e ↦ by
    rw [_root_.zpow_add, _root_.zpow_neg, _root_.zpow_one, inv_neg_one, mul_neg_one]
  fin_cases i
  · have h1 : ((z + ((2 * m : ℕ) : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) 0 -
        (z + ((2 * m : ℕ) : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) 1) =
        (z 0 - z 1) + 1 * ((2 * m : ℕ) : ℤ) := by simp; ring
    have h2 : (z + ((2 * m : ℕ) : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) 2 = z 2 := by simp
    change (-1 : Circle) ^ (((z + ((2 * m : ℕ) : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) 0 -
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) 1) / ((2 * m : ℕ) : ℤ) +
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) 2 / ((2 * m : ℕ) : ℤ)) = _
    rw [h1, h2, key _ _ 1 (Or.inl rfl), hneg]
  · have h1 : ((z + ((2 * m : ℕ) : ℤ) • Pi.single 1 1 : Fin 3 → ℤ) 0 -
        (z + ((2 * m : ℕ) : ℤ) • Pi.single 1 1 : Fin 3 → ℤ) 1) =
        (z 0 - z 1) + (-1) * ((2 * m : ℕ) : ℤ) := by simp; ring
    have h2 : (z + ((2 * m : ℕ) : ℤ) • Pi.single 1 1 : Fin 3 → ℤ) 2 = z 2 := by simp
    change (-1 : Circle) ^ (((z + ((2 * m : ℕ) : ℤ) • Pi.single 1 1 : Fin 3 → ℤ) 0 -
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 1 1 : Fin 3 → ℤ) 1) / ((2 * m : ℕ) : ℤ) +
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 1 1 : Fin 3 → ℤ) 2 / ((2 * m : ℕ) : ℤ)) = _
    rw [h1, h2, key _ _ (-1) (Or.inr rfl), hneg']
  · have h1 : ((z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 0 -
        (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 1) = z 0 - z 1 := by simp
    have h2 : (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 2 =
        z 2 + 1 * ((2 * m : ℕ) : ℤ) := by simp
    change (-1 : Circle) ^ (((z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 0 -
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 1) / ((2 * m : ℕ) : ℤ) +
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 2 / ((2 * m : ℕ) : ℤ)) = _
    rw [h1, h2, key' _ _, hneg]

/-- **The trivialization of `C(n, n, n)` is `1` on the cells**: on the fermion sites of every
cell of the brick (`0 ≤ κ₀, κ₂ < n/h`, `0 ≤ κ₁ < 2n/h`) at the offsets `O` of the kinds
`(site, oddMinus)` translated by `u`. -/
theorem cubicDiagTrivialization_eq_one {m H k : ℕ} (hm : m = (k + 1) * H) {site oddMinus : Bool}
    {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) {y : Fin 3 → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆
      realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) :
    cubicDiagTrivialization m u y = 1 := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := lt_of_cube_subset_realCell_diagFrame hy
  have hO0 : O 0 = (bif oddMinus then 0 else -2) + 2 * (u 0 - u 1) := by
    simpa [dotInt_diagFrame_zero] using hO 0
  have hO2 : O 2 = (bif site then 0 else -1) + 2 * u 2 := by
    simpa [dotInt_diagFrame_two] using hO 2
  have hk0 : ((κ 0 : ℕ) : ℤ) + 1 ≤ 2 * k + 2 := by
    have := (κ 0).isLt; simp at this; omega
  have hk2 : ((κ 2 : ℕ) : ℤ) + 1 ≤ 2 * k + 2 := by
    have := (κ 2).isLt; simp at this; omega
  have hH : (0 : ℤ) ≤ H := by positivity
  have hB0 : (2 * (H : ℤ)) * (((κ 0 : ℕ) : ℤ) + 1) ≤ 2 * (2 * m) := by
    rw [hm]; push_cast; nlinarith
  have hB2 : (2 * (H : ℤ)) * (((κ 2 : ℕ) : ℤ) + 1) ≤ 2 * (2 * m) := by
    rw [hm]; push_cast; nlinarith
  have hP0 : 0 ≤ (2 * (H : ℤ)) * ((κ 0 : ℕ) : ℤ) := by positivity
  have hP2 : 0 ≤ (2 * (H : ℤ)) * ((κ 2 : ℕ) : ℤ) := by positivity
  have hc0 : (bif oddMinus then (0 : ℤ) else -2) = 0 ∨
      (bif oddMinus then (0 : ℤ) else -2) = -2 := by
    cases oddMinus <;> simp
  have hc2 : (bif site then (0 : ℤ) else -1) = 0 ∨ (bif site then (0 : ℤ) else -1) = -1 := by
    cases site <;> simp
  have e0 : ((y - u) 0 - (y - u) 1) / ((2 * m : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply] <;> push_cast <;>
      rcases hc0 with h | h <;> linarith
  have e2 : (y - u) 2 / ((2 * m : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply] <;> push_cast <;>
      rcases hc2 with h | h <;> linarith
  rw [cubicDiagTrivialization, e0, e2, add_zero, _root_.zpow_zero]

/-! ### The diagonal torus `D(a, b, 2m)` -/

/-- **The covering trivialization of the translated seam background of `D(a, b, 2m)`**:
`(-1)^{⌊((y - v)₀ - (y - v)₁)/2a⌋ + ⌊((y - v)₀ + (y - v)₁)/2b⌋ + ⌊(y - v)₂/2m⌋}`
(RV37 `E_{D,v}` at `a = n/2`, `b = n`, `2m = n`). -/
def diagTorusTrivialization (a b m : ℕ) (v y : Fin 3 → ℤ) : Circle :=
  (-1) ^ (((y - v) 0 - (y - v) 1) / ((2 * a : ℕ) : ℤ) +
    ((y - v) 0 + (y - v) 1) / ((2 * b : ℕ) : ℤ) + (y - v) 2 / ((2 * m : ℕ) : ℤ))

/-- **The edge identity of `D(a, b, 2m)`**: on the link `y → y + e_ν`,
`τ_{-v}^* τ_D = b(y)⁻¹ b(y + e_ν)`, `b = diagTorusTrivialization a b m v`. -/
theorem pullbackLinkField_translate_diagTorusBackground_linkEquiv (a b m : ℕ) [NeZero a]
    [NeZero b] [NeZero m] (v y : Fin 3 → ℤ) (ν : Fin 3) :
    pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
          (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (-v)))
      (diagTorusBackground a b (2 * m) 1 1 1)
      (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) y, ν)) =
    (diagTorusTrivialization a b m v y)⁻¹ *
      diagTorusTrivialization a b m v (y + Pi.single ν 1) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hx : QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) y +
      QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (-v) =
      ((y - v : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) := by
    rw [← map_add, ← sub_eq_add_neg]
    rfl
  rw [pullbackLinkField, cellMap_translate, orientation_translate, _root_.zpow_one]
  change diagTorusBackground a b (2 * m) 1 1 1
    (linkEquiv (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) y +
      QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) (-v), ν)) = _
  rw [hx, diagTorusBackground, _root_.zpow_one, _root_.zpow_one, _root_.zpow_one, Pi.mul_apply,
    Pi.mul_apply,
    diagCoordSeam_mk_eq_zpow (by decide), antidiagCoordSeam_mk_eq_zpow (by decide),
    axisCoordSeam_mk_eq_zpow, diagTorusTrivialization, diagTorusTrivialization, ← _root_.zpow_neg,
    ← _root_.zpow_add, ← _root_.zpow_add, ← _root_.zpow_add,
    show y + Pi.single ν 1 - v = (y - v) + Pi.single ν 1 by abel]
  congr 1
  ring

/-- **The boundary character of `D(a, b, 2m)` along `a e₋`**: the period flips the sign. -/
theorem diagTorusTrivialization_add_diag (a b m : ℕ) [NeZero a] (v y : Fin 3 → ℤ) :
    diagTorusTrivialization a b m v (y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) =
      -diagTorusTrivialization a b m v y := by
  have hN : ((2 * a : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne a; omega
  unfold diagTorusTrivialization
  rw [show y + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) - v =
    (y - v) + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) by abel]
  generalize y - v = z
  have h1 : (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 0 -
      (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 1 =
        (z 0 - z 1) + 1 * ((2 * a : ℕ) : ℤ) := by simp; ring
  have h2 : (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 0 +
      (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 1 = z 0 + z 1 := by
    simp; ring
  have h3 : (z + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 2 = z 2 := by simp
  rw [h1, h2, h3, Int.add_mul_ediv_right _ _ hN,
    show ∀ a b c : ℤ, a + 1 + b + c = (a + b + c) + 1 by intros; ring, _root_.zpow_add,
    _root_.zpow_one, mul_neg_one]

/-- **The boundary character of `D(a, b, 2m)` along `b e₊`**: the period flips the sign. -/
theorem diagTorusTrivialization_add_antidiag (a b m : ℕ) [NeZero b] (v y : Fin 3 → ℤ) :
    diagTorusTrivialization a b m v (y + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) =
      -diagTorusTrivialization a b m v y := by
  have hN : ((2 * b : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne b; omega
  unfold diagTorusTrivialization
  rw [show y + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) - v =
    (y - v) + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) by abel]
  generalize y - v = z
  have h1 : (z + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 0 -
      (z + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 1 = z 0 - z 1 := by simp
  have h2 : (z + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 0 +
      (z + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 1 =
        (z 0 + z 1) + 1 * ((2 * b : ℕ) : ℤ) := by simp; ring
  have h3 : (z + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 2 = z 2 := by simp
  rw [h1, h2, h3, Int.add_mul_ediv_right _ _ hN,
    show ∀ a b c : ℤ, a + (b + 1) + c = (a + b + c) + 1 by intros; ring, _root_.zpow_add,
    _root_.zpow_one, mul_neg_one]

/-- **The boundary character of `D(a, b, 2m)` along `2m e₃`**: the period flips the sign. -/
theorem diagTorusTrivialization_add_axis (a b m : ℕ) [NeZero m] (v y : Fin 3 → ℤ) :
    diagTorusTrivialization a b m v (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) =
      -diagTorusTrivialization a b m v y := by
  have hN : ((2 * m : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne m; omega
  unfold diagTorusTrivialization
  rw [show y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 - v =
    (y - v) + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 by abel]
  generalize y - v = z
  have h1 : (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 0 -
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 1 = z 0 - z 1 := by simp
  have h2 : (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 0 +
      (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 1 = z 0 + z 1 := by simp
  have h3 : (z + ((2 * m : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 2 =
      z 2 + 1 * ((2 * m : ℕ) : ℤ) := by simp
  rw [h1, h2, h3, Int.add_mul_ediv_right _ _ hN, ← add_assoc, _root_.zpow_add, _root_.zpow_one,
    mul_neg_one]

/-- **The trivialization of `D(n/2, n, n)` is `1` on the cells**: on the fermion sites of every
cell of the brick at the offsets `O` of the kinds `(site, oddMinus)` translated by `u`, with
`v = u + e`, `e = e₀` (`oddMinus`) or `e₁`. -/
theorem diagTorusTrivialization_eq_one {m H k : ℕ} (hm : m = (k + 1) * H)
    {site oddMinus : Bool} {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) {y : Fin 3 → ℤ}
    (hy : cube (intVec y) (1 / 2) ⊆
      realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) :
    diagTorusTrivialization m (2 * m) m
      (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)) y = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lt_of_cube_subset_realCell_diagFrame hy
  have hO0 : O 0 = (bif oddMinus then 0 else -2) + 2 * (u 0 - u 1) := by
    simpa [dotInt_diagFrame_zero] using hO 0
  have hO1 : O 1 = 2 + 2 * (u 0 + u 1) := by
    simpa [dotInt_diagFrame_one] using hO 1
  have hO2 : O 2 = (bif site then 0 else -1) + 2 * u 2 := by
    simpa [dotInt_diagFrame_two] using hO 2
  have hk0 : ((κ 0 : ℕ) : ℤ) + 1 ≤ 2 * k + 2 := by
    have := (κ 0).isLt; simp at this; omega
  have hk1 : ((κ 1 : ℕ) : ℤ) + 1 ≤ 4 * k + 4 := by
    have := (κ 1).isLt; simp at this; omega
  have hk2 : ((κ 2 : ℕ) : ℤ) + 1 ≤ 2 * k + 2 := by
    have := (κ 2).isLt; simp at this; omega
  have hH : (0 : ℤ) ≤ H := by positivity
  have hB0 : (2 * (H : ℤ)) * (((κ 0 : ℕ) : ℤ) + 1) ≤ 2 * (2 * m) := by
    rw [hm]; push_cast; nlinarith
  have hB1 : (2 * (H : ℤ)) * (((κ 1 : ℕ) : ℤ) + 1) ≤ 2 * (2 * (2 * m)) := by
    rw [hm]; push_cast; nlinarith
  have hB2 : (2 * (H : ℤ)) * (((κ 2 : ℕ) : ℤ) + 1) ≤ 2 * (2 * m) := by
    rw [hm]; push_cast; nlinarith
  have hP0 : 0 ≤ (2 * (H : ℤ)) * ((κ 0 : ℕ) : ℤ) := by positivity
  have hP1 : 0 ≤ (2 * (H : ℤ)) * ((κ 1 : ℕ) : ℤ) := by positivity
  have hP2 : 0 ≤ (2 * (H : ℤ)) * ((κ 2 : ℕ) : ℤ) := by positivity
  have hc2 : (bif site then (0 : ℤ) else -1) = 0 ∨ (bif site then (0 : ℤ) else -1) = -1 := by
    cases site <;> simp
  set d : Fin 3 → ℤ := (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ) with hd
  have hd01 : d 0 - d 1 = bif oddMinus then 1 else -1 := by cases oddMinus <;> simp [hd]
  have hd0p1 : d 0 + d 1 = 1 := by cases oddMinus <;> simp [hd]
  have hd2 : d 2 = 0 := by cases oddMinus <;> simp [hd]
  have hcO : (bif oddMinus then (0 : ℤ) else -2) = (bif oddMinus then (1 : ℤ) else -1) - 1 := by
    cases oddMinus <;> rfl
  have ht : (bif oddMinus then (1 : ℤ) else -1) ≤ 1 ∧ -1 ≤ (bif oddMinus then (1 : ℤ) else -1) := by
    cases oddMinus <;> simp
  obtain ⟨ht1, ht2⟩ := ht
  have e0 : ((y - (u + d)) 0 - (y - (u + d)) 1) / ((2 * m : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply, Pi.add_apply] <;>
      push_cast <;> linarith
  have e1 : ((y - (u + d)) 0 + (y - (u + d)) 1) / ((2 * (2 * m) : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply, Pi.add_apply] <;>
      push_cast <;> linarith
  have e2 : (y - (u + d)) 2 / ((2 * m : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;> simp only [Pi.sub_apply, Pi.add_apply] <;>
      push_cast <;> rcases hc2 with h | h <;> linarith
  rw [diagTorusTrivialization, e0, e1, e2, add_zero, add_zero, _root_.zpow_zero]

/-! ### Changes of presentation -/

/-- **Two trivializations with the characters `-1` of `C(n, n, n)` have a periodic ratio.** -/
theorem inv_mul_add_cubicTorus {N : ℕ} {b b' : (Fin 3 → ℤ) → Circle}
    (h : ∀ y i, b (y + (N : ℤ) • Pi.single i 1) = -b y)
    (h' : ∀ y i, b' (y + (N : ℤ) • Pi.single i 1) = -b' y) (y : Fin 3 → ℤ) :
    ∀ g ∈ cubicTorus (N : ℤ), (b (y + g))⁻¹ * b' (y + g) = (b y)⁻¹ * b' y := by
  intro g hg
  obtain ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := mem_cubicTorus_iff.1 hg
  have hgdec : g = c0 • ((N : ℤ) • Pi.single 0 1) + c1 • ((N : ℤ) • Pi.single 1 1) +
      c2 • ((N : ℤ) • Pi.single 2 1) := by
    funext i; fin_cases i <;> simp [hc0, hc1, hc2] <;> ring
  rw [hgdec, ← add_assoc, ← add_assoc, inv_mul_add_zsmul_eq_of_neg (h · 2) (h' · 2),
    inv_mul_add_zsmul_eq_of_neg (h · 1) (h' · 1), inv_mul_add_zsmul_eq_of_neg (h · 0) (h' · 0)]

/-! ### The cubic side at the source's objects -/

section CubicSource

open scoped ComplexOrder

open Matrix (fromBlocks pauli)

variable {m H k : ℕ} [NeZero m]
  [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- **The source's functional of `C(n, n, n)` is the carrier's on the translated background**
([QED3] eq:reg-functional, QED3.tex 31a47c5 L795–797, at `𝕋 = C(n, n, n)`, L2060–2061): for any
covering trivialization `b` of a background `τ` of `C(n, n, n)` with the source's characters
(`b(y + n e_i) = -b(y)`), the functional of the source's evaluations `coverTwist p b (F κ)`
of the cell observables `F κ ∈ 𝒜(Q_κ)` equals the carrier's functional of the unsigned
`quotRead p r (F κ)` on `τ_{-u}^*(R₋ R₃)`. Proof: the trivializations `b` and
`cubicDiagTrivialization m u` differ by a gauge of the torus (`inv_mul_add_cubicTorus`,
`exists_eq_mul_comp_of_ker`, `chamberFunctional_coverTwist_mul_gauge`), and the latter is
`1` on the cells (`cubicDiagTrivialization_eq_one`, `coverTwist_liftRead_eq_quotRead`). -/
theorem chamberFunctional_cubicTorus_coverTwist_eq (hm : m = (k + 1) * H) (r : ℝ) [Fact (0 < r)]
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {site oddMinus : Bool} {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle}
    {b : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y, ν)) =
      (b y)⁻¹ * b (y + Pi.single ν 1))
    (hb : ∀ y i, b (y + ((2 * m : ℕ) : ℤ) • Pi.single i 1) = -b y) :
    chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) γ w ρ M τ r
        (fun c ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) b
          (liftRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) (F κ) c),
          coverTwist_mem_even _ b (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u)))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
            axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2))) r
        (fun c ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) r (F κ) c,
          quotRead_mem_even (hF κ) _ c⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _)) :
            ExteriorAlgebra ℂ _)) := by
  obtain ⟨g, hg⟩ := exists_eq_mul_comp_of_ker (QuotientAddGroup.mk'_surjective _) b
    (cubicDiagTrivialization m u) (fun y g hg ↦ inv_mul_add_cubicTorus hb
      (cubicDiagTrivialization_add_smul_single m u) y g ((QuotientAddGroup.eq_zero_iff g).1 hg))
  have hbg : cubicDiagTrivialization m u =
      fun y ↦ b y * g (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y) := funext hg
  have hτg : pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
      (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) (-u)))
      (diagCoordSeam 0 1 (cubicTorus_dvd_sub (rfl : 2 * m = 2 * m)) *
        axisCoordSeam 2 (cubicTorus_dvd (2 * m) 2)) =
      τ * gaugeLinkField (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) g := by
    funext l
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (cubicTorus ((2 * m : ℕ) : ℤ)) x
    rw [pullbackLinkField_translate_cubicDiag_linkEquiv, Pi.mul_apply, hτ,
      gaugeLinkField_linkEquiv, ← map_add, hg y, hg (y + Pi.single ν 1), mul_inv]
    ac_rfl
  set p := QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))
  let G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) := fun c ↦
    ((∏ κ, ⟨liftRead p (F κ) c, apply_mem_even_of_mem_admissible (hF κ) _⟩ :
      CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))) :
        ExteriorAlgebra ℂ _)
  have hG : ∀ (b₀ : (Fin 3 → ℤ) → Circle) c, coverTwist p b₀ (G c) =
      ((∏ κ, ⟨coverTwist p b₀ (liftRead p (F κ) c),
        coverTwist_mem_even _ b₀ (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _) := fun b₀ c ↦
    algHom_coe_prod_even (coverTwist p b₀) _ _ _
  have hL := chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ b g r G
  rw [← hbg, ← hτg] at hL
  simp only [hG] at hL
  rw [← hL]
  congr 1
  funext c
  congr 1
  refine Finset.prod_congr rfl fun κ _ ↦ Subtype.ext ?_
  exact coverTwist_liftRead_eq_quotRead p
    (fun y hy ↦ cubicDiagTrivialization_eq_one hm hO κ hy) (hF κ) c

open Classical in
/-- **Reduction of [QED3, eq:slab-chessboard-diagonal] on `C(n, n, n)` with the source's left
side** (QED3.tex 31a47c5 L2068–2072; NOT the source statement: the right side folds the
carrier's wall copies of the unsigned `quotRead` on `τ_{-u-e}^* τ_D`; their identification with
the source's `Fold_D` of L2025–2040 is `chamberFunctional_diagTorus_coverTwist_fold_eq`, and the
source statement is `norm_chamberFunctional_cubicTorus_source_le_prod_fold`): for every covering
trivialization `b` of a
background `τ` of `C(n, n, n)` with the source's characters, the left side is the source's
`|Z_{C(n,n,n)}[∏_κ G_κ]|`, `G_κ` the source's evaluation of `F κ ∈ 𝒜(Q_κ)` in `Gr_𝕋`
(`coverTwist`, `chamberFunctional_cubicTorus_coverTwist_eq`). -/
theorem norm_chamberFunctional_cubicTorus_coverTwist_le_prod_wallCopy (hH : 0 < H)
    (hm : m = (k + 1) * H) (hm4 : 4 ≤ m)
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (site oddMinus : Bool) (u : Fin 3 → ℤ)
    {O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle}
    {b : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y, ν)) =
      (b y)⁻¹ * b (y + Pi.single ν 1))
    (hb : ∀ y i, b (y + ((2 * m : ℕ) : ℤ) • Pi.single i 1) = -b y) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun c ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) b
          (liftRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) (F κ) c),
          coverTwist_mem_even _ b (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(u +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  classical
  rw [chamberFunctional_cubicTorus_coverTwist_eq hm r _ w ρ M hO hF hτ hb]
  have key := norm_chamberFunctional_cubicTorus_translate_le_prod_wallCopy hH hm hm4 r hw hρ M
    site oddMinus u hO hF (fun κ q ↦ ⟨quotRead _ r (F κ) q, quotRead_mem_even (hF κ) _ q⟩)
    (fun _ _ ↦ rfl)
  convert key using 4
  funext q
  simp only [Finset.prod_apply]

end CubicSource

/-! ### The translations of the insertions read the translations of the cover observables -/

section ShiftRead

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] {s : Type*} [Fintype s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The translations of the insertions are the translations of the cover observables**: if `G`
reads `F ∈ 𝒜_Λ(U)` on `p : ℤⁿ⁺¹ → X`, then `T_{p x} G` reads `τ_x F` (`quotRead_obsTranslate`). -/
theorem shiftAut_apply_eq_quotRead {r : ℝ} (hr : r ≠ 0) (p : (Fin (n + 1) → ℤ) →+ X)
    {Λ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Λ U)
    {G : ConfigEven s p r} (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead p r F q)
    (x : Fin (n + 1) → ℤ) (q : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (shiftAut (p x) G q : ExteriorAlgebra ℂ _) = quotRead p r (obsTranslate x F) q := by
  rw [quotRead_obsTranslate hr hF p x q, ← hG]
  rfl

end ShiftRead

/-! ### The wall copies of the frame of `D(a, b, 2m)` in normal form -/

section FrameCopy

/-- **The wall copies in normal form**: if `Θ₁ = T Θ₀` and `Θ₀ T Θ₀ = T⁻¹`, the copy from the slab
`j` to the slab `i` is the translation `T^{-(j - i)/2}` (`j + i` even) or the reflection
`T^{(j + i + 1)/2} Θ₀` (`j + i` odd). -/
theorem wallCopy_eq_of_mul {G : Type*} [Group G] {Θ₀ Θ₁ T : G} (h1 : Θ₁ = T * Θ₀)
    (hc : Θ₀ * T * Θ₀ = T⁻¹) (j i : ℤ) :
    MeasureTheory.GibbsMeasure.wallCopy Θ₀ Θ₁ j i =
      if Even (j + i) then T ^ (-((j - i) / 2)) else T ^ ((j + i + 1) / 2) * Θ₀ := by
  have hp : Θ₀ * Θ₁ = T⁻¹ := by rw [h1, ← mul_assoc, hc]
  unfold MeasureTheory.GibbsMeasure.wallCopy
  rw [hp, _root_.inv_zpow', _root_.inv_zpow', neg_neg]

/-- **The translations of the insertions are a homomorphism**: `T_a^k = T_{k a}`. -/
theorem shiftAut_zpow {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] {s : Type*}
    {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ} (a : X) (k : ℤ) :
    shiftAut (s := s) (p := p) (r := r) a ^ k = shiftAut (k • a) := by
  let φ : Multiplicative X →* MulAut (ConfigEven s p r) :=
    { toFun := fun x ↦ shiftAut (Multiplicative.toAdd x)
      map_one' := shiftAut_zero
      map_mul' := fun x y ↦ (shiftAut_mul _ _).symm }
  have h := map_zpow φ (Multiplicative.ofAdd a) k
  simpa [φ, ← ofAdd_zsmul] using h.symm

/-- The translation of the frame of the cells of width `H`: one slab of each direction. -/
def diagFrameStep (H : ℕ) : Fin 3 → Fin 3 → ℤ :=
  ![![(H : ℤ), -H, 0], ![(H : ℤ), H, 0], ![0, 0, 2 * H]]

variable {a b m H : ℕ} [NeZero a] [NeZero b] [NeZero m] {site oddMinus : Bool} (r : ℝ)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))]

open Matrix (fromBlocks pauli) in
open Classical in
/-- **The wall copies of the final chessboard frame of `D(a, b, 2m)` in normal form**: with
`Θ₁ = T_{w} Θ₀` (`diagTorusFrameReflectOne_eq_shiftAut_mul`) and `Θ₀ T_w Θ₀ = T_{-w}`
(`diagTorusFrameReflect_mul_shiftAut_mul_self`), `w = diagFrameStep H c`. -/
theorem diagTorusFrame_wallCopy_eq (c : Fin 3) (j i : ℤ) :
    MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
        (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
          ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c) j i =
      if Even (j + i) then shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          ((2 * m : ℕ) : ℤ)) ((-((j - i) / 2)) • diagFrameStep H c))
      else shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          ((2 * m : ℕ) : ℤ)) (((j + i + 1) / 2) • diagFrameStep H c)) *
        diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c := by
  have hW : (![![(![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ)
      c 0 - (![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ) c 1,
      (![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ) c 1 -
        (![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ) c 0, 0],
      ![(![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ) c 0 +
        (![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ) c 1,
      (![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ) c 0 +
        (![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] : Fin 3 → Fin 3 → ℤ) c 1, 0],
      ![0, 0, 2 * (![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] :
        Fin 3 → Fin 3 → ℤ) c 2]] : Fin 3 → Fin 3 → ℤ) c = diagFrameStep H c := by
    fin_cases c <;> simp [diagFrameStep]
  have hR : (![![diagFrameStep H c 1, diagFrameStep H c 0, diagFrameStep H c 2],
      ![-diagFrameStep H c 1, -diagFrameStep H c 0, diagFrameStep H c 2],
      ![diagFrameStep H c 0, diagFrameStep H c 1, -diagFrameStep H c 2]] : Fin 3 → Fin 3 → ℤ) c =
      -diagFrameStep H c := by
    fin_cases c <;> funext t <;> fin_cases t <;> simp [diagFrameStep]
  have h1 := (diagTorusFrameReflectOne_eq_shiftAut_mul a b m r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (site := site) (oddMinus := oddMinus)
    ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
  rw [hW] at h1
  have hc := diagTorusFrameReflect_mul_shiftAut_mul_self a b m r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (site := site) (oddMinus := oddMinus)
    (s := Fin 2 ⊕ Fin 2) c (diagFrameStep H c)
  rw [hR, ← shiftAut_inv_mk] at hc
  have key := wallCopy_eq_of_mul h1 hc j i
  refine key.trans ?_
  simp only [shiftAut_zpow, ← map_zsmul]

/-- **The cover reflections in the walls `0` of the frame of `D(a, b, 2m)`**: the mirror
reflections in the frame normals `diagFrame c` at the heights `m_c`, i.e. in the walls
`x₀ - x₁ = m₀` with `m₀ = -1` (`oddMinus`) or `0`, `x₀ + x₁ = 0`, and `2 x₂ = m₂` with `m₂ = 0`
(`site`) or `-1` (`diagFrameCoverReflect_eq_ofIsometry`). -/
def diagFrameCoverReflect (site oddMinus : Bool) (c : Fin 3) : AffineSignedPerm (Fin 3) :=
  mirrorReflection (diagFrame c) (diagFrame_dotProduct_self_dvd c)
    (![bif oddMinus then -1 else 0, 0, bif site then 0 else -1] c)

/-- **The linear part of the cover reflection of the frame** in the direction `c` is the
reflection in the frame normal `diagFrame c`. -/
theorem right_diagFrameCoverReflect (site oddMinus : Bool) (c : Fin 3) :
    (diagFrameCoverReflect site oddMinus c).right =
      SignedPerm.reflection (diagFrame c) (diagFrame_dotProduct_self_dvd c) :=
  rfl

/-- **The cover reflections as lattice isometries** (`mirrorReflection_smul`): the swap of
`x₀, x₁` (`c = 0`), the swap with the signs `-1` on `x₀, x₁` (`c = 1`), the sign `-1` on `x₂`
(`c = 2`), with the translations `m_c • diagFrame c`. -/
theorem diagFrameCoverReflect_eq_ofIsometry (site oddMinus : Bool) (c : Fin 3) :
    diagFrameCoverReflect site oddMinus c =
      ![ofIsometry (Equiv.swap 0 1) 1
          ((bif oddMinus then (-1 : ℤ) else 0) • (Pi.single 0 1 - Pi.single 1 1)),
        ofIsometry (Equiv.swap 0 1) (fun i ↦ if i = 0 ∨ i = 1 then -1 else 1) 0,
        ofIsometry (Equiv.refl _) (fun i ↦ if i = 2 then -1 else 1)
          (bif site then 0 else -Pi.single 2 1)] c := by
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  rw [diagFrameCoverReflect, mirrorReflection_smul]
  fin_cases c <;> cases site <;> cases oddMinus <;> fin_cases i <;>
    simp [ofIsometry_smul, isometry_apply, signedPerm_apply, diagFrame, diagonalNormal,
      antidiagonalNormal, dotProduct, Fin.sum_univ_three, Pi.single_apply,
      Equiv.swap_apply_def] <;> ring

variable [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
open Matrix (fromBlocks pauli) in
open Classical in
/-- **The frame reflections in the walls `0` are the source's Grassmann reflections**
(`eq:reg-grassmann-reflection`, QED3.tex 31a47c5 L1136–1141, on the cover): if `G` reads
`F ∈ 𝒜(U)` on `D(a, b, 2m)`, the reflected `Θ₀ᶜ G` reads `Θ_g F`, `g` the cover reflection
`diagFrameCoverReflect site oddMinus c`, `J = γ_{n_c}` (`coe_reflectAut_eq_quotRead_obsReflect`). -/
theorem diagTorusFrameReflectOf_apply_eq_quotRead (hr : r ≠ 0) (c : Fin 3)
    {U : Set (Fin 3 → ℝ)} {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ U)
    {G : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r F q) (q) :
    (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
        (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c G q :
          ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) r
        (obsReflect (diagFrameCoverReflect site oddMinus c)
          (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal (diagFrame c)))
          F) q := by
  fin_cases c
  · have hn : (Pi.single 0 1 + Pi.single 1 (-1) : Fin 3 → ℤ) = diagFrame 0 := by
      funext t; fin_cases t <;> simp [diagFrame, diagonalNormal]
    have hp : ∀ v, QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
        (diagFrameCoverReflect site oddMinus 0 • v) =
        (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
            (bif oddMinus then -1 else 0)).toChamberSplit.refl.toFun
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) v) := fun v ↦ by
      rw [diagFrameCoverReflect_eq_ofIsometry]
      exact mk'_smul_ofIsometry_swap_eq_diagonalOf (by decide) a _ _ _ v
    have hR : (diagFrameCoverReflect site oddMinus 0).right =
        (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
            (bif oddMinus then -1 else 0)).toChamberSplit.refl.signedPerm := by
      rw [diagFrameCoverReflect_eq_ofIsometry]
      rfl
    have h := coe_reflectAut_eq_quotRead_obsReflect _ _ hp hR hr hF
      (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
        (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
          (bif oddMinus then -1 else 0)).toChamberSplit.normal_dvd
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hG q
    exact h.trans (congrArg (fun v ↦ quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r (obsReflect (diagFrameCoverReflect site oddMinus 0)
        (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal v)) F) q) hn)
  · have hp : ∀ v, QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
        (diagFrameCoverReflect site oddMinus 1 • v) =
        (antidiagRefl a b (2 * m)).toFun
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) v) := by
      intro v
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, antidiagRefl_mk]
      congr 1
      funext t
      fin_cases t <;> simp [diagFrameCoverReflect_eq_ofIsometry, ofIsometry_smul,
        isometry_apply, signedPerm_apply, Equiv.swap_apply_def]
    have hR : (diagFrameCoverReflect site oddMinus 1).right =
        (antidiagRefl a b (2 * m)).signedPerm := by
      rw [diagFrameCoverReflect_eq_ofIsometry]
      refine SemidirectProduct.ext (funext fun t ↦ ?_) rfl
      fin_cases t <;> rfl
    exact coe_reflectAut_eq_quotRead_obsReflect _ _ hp hR hr hF antidiagNormal_dvd
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hG q
  · cases site
    · have hp : ∀ v, QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
          (diagFrameCoverReflect false oddMinus 2 • v) =
          (MirrorHeight.axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
            (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.toFun
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) v) := by
        intro v
        change _ = axisLinkRefl 2 (map_diagTorus_axisNeg a b (2 * m)) (v : (Fin 3 → ℤ) ⧸ _)
        rw [QuotientAddGroup.mk'_apply, axisLinkRefl_mk]
        congr 1
        funext t
        fin_cases t <;> simp [diagFrameCoverReflect_eq_ofIsometry, ofIsometry_smul,
          isometry_apply, signedPerm_apply, sub_eq_add_neg]
      have hR : (diagFrameCoverReflect false oddMinus 2).right =
          (MirrorHeight.axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
            (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.signedPerm := by
        rw [diagFrameCoverReflect_eq_ofIsometry]
        refine SemidirectProduct.ext (funext fun t ↦ ?_) rfl
        fin_cases t <;> rfl
      exact coe_reflectAut_eq_quotRead_obsReflect _ _ hp hR hr hF
        (MirrorHeight.axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
          (dvd_two_of_mem_diagTorus a b (2 * m))
          (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hG q
    · have hp : ∀ v, QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))
          (diagFrameCoverReflect true oddMinus 2 • v) =
          (MirrorHeight.axisOf 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
            (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.toFun
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) v) := by
        intro v
        change _ = axisRefl 2 (map_diagTorus_axisNeg a b (2 * m)) (v : (Fin 3 → ℤ) ⧸ _)
        rw [QuotientAddGroup.mk'_apply, axisRefl_mk]
        congr 1
        funext t
        fin_cases t <;> simp [diagFrameCoverReflect_eq_ofIsometry, ofIsometry_smul,
          isometry_apply, signedPerm_apply]
      have hR : (diagFrameCoverReflect true oddMinus 2).right =
          (MirrorHeight.axisOf 2 (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m))
            (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl.signedPerm := by
        rw [diagFrameCoverReflect_eq_ofIsometry]
        refine SemidirectProduct.ext (funext fun t ↦ ?_) rfl
        fin_cases t <;> rfl
      exact coe_reflectAut_eq_quotRead_obsReflect _ _ hp hR hr hF
        (MirrorHeight.axisOf 2 (map_diagTorus_axisNeg a b (2 * m))
          (dvd_two_of_mem_diagTorus a b (2 * m))
          (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd
        isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hG q

/-! ### The cells of the frame under the cover moves -/

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **A translation by `t` slabs of the direction `c`** moves the open cell `κ` of the diagonal
frame of width `2H` to the cell `κ + 2t e_c`. -/
theorem image_add_realCell_diagFrameStep (B : Fin 3 → ℤ) (H : ℕ) (κ : Fin 3 → ℤ) (c : Fin 3)
    (t : ℤ) :
    (· + intVec (t • diagFrameStep H c)) '' realCell diagFrame B (2 * (H : ℤ)) κ =
      realCell diagFrame B (2 * (H : ℤ)) (Function.update κ c (κ c + 2 * t)) := by
  rw [image_add_realCell_offset diagFrame (2 * (H : ℤ)) κ (A' := fun a ↦ B a + 2 * dotInt
    (diagFrame a) (t • diagFrameStep H c)) fun _ ↦ rfl]
  have key : ∀ a, B a + 2 * dotInt (diagFrame a) (t • diagFrameStep H c) + 2 * H * κ a =
      B a + 2 * H * Function.update κ c (κ c + 2 * t) a := by
    intro a
    fin_cases a <;> fin_cases c <;>
      simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two,
        diagFrameStep] <;> ring
  ext x
  refine forall_congr' fun a ↦ ?_
  have k1 := key a
  have k2 : B a + 2 * dotInt (diagFrame a) (t • diagFrameStep H c) + 2 * H * (κ a + 1) =
      B a + 2 * H * (Function.update κ c (κ c + 2 * t) a + 1) := by linarith
  rw [k1, k2]

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **The cover reflection in the wall `0` of the direction `c`** moves the open cell `κ` of the
frame with the base offsets `B` to the cell with `κ_c ↦ -1 - κ_c`
(`isWallElement_diagonalPlane`, `isWallElement_antidiagonalPlane`,
`isWallElement_coordinatePlane_diagFrame`, `IsWallElement.mapsTo_realCell`). -/
theorem mapsTo_diagFrameCoverReflect (site oddMinus : Bool) (H : ℕ) (κ : Fin 3 → ℤ)
    (c : Fin 3) :
    Set.MapsTo (diagFrameCoverReflect site oddMinus c • ·)
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1]
        (2 * (H : ℤ)) κ)
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1]
        (2 * (H : ℤ)) (Function.update κ c (-1 - κ c))) := by
  fin_cases c
  · have h := isWallElement_diagonalPlane
      (A := ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1]) (W := 2 * (H : ℤ))
      (a := bif oddMinus then -1 else 0) (j := 0) (by cases oddMinus <;> simp)
    have hv : (Pi.single 0 (bif oddMinus then (-1 : ℤ) else 0) -
        Pi.single 1 (bif oddMinus then (-1 : ℤ) else 0) : Fin 3 → ℤ) =
        (bif oddMinus then (-1 : ℤ) else 0) • (Pi.single 0 1 - Pi.single 1 1) := by
      funext t; fin_cases t <;> simp
    rw [hv] at h
    have key := IsWallElement.mapsTo_realCell
      (g := diagFrameCoverReflect site oddMinus 0)
      (by rw [diagFrameCoverReflect_eq_ofIsometry]
          simp only [Matrix.cons_val_zero]
          rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]; exact h) κ
    have he : Function.update κ 0 (-1 - κ 0) =
        fun a ↦ layerImage (![-1, 1, 1] a) (![2 * 0, 0, 0] a) (κ a) := by
      funext a; fin_cases a <;> simp [layerImage_one, layerImage_neg_one]
    change Set.MapsTo _ _ (realCell _ _ _ (Function.update κ 0 (-1 - κ 0)))
    rw [he]
    exact key
  · have h := isWallElement_antidiagonalPlane
      (A := ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1]) (W := 2 * (H : ℤ))
      (a := 0) (j := 0) (by simp)
    have hv : (Pi.single 0 (0 : ℤ) + Pi.single 1 0 : Fin 3 → ℤ) = 0 := by simp
    rw [hv] at h
    have key := IsWallElement.mapsTo_realCell
      (g := diagFrameCoverReflect site oddMinus 1)
      (by rw [diagFrameCoverReflect_eq_ofIsometry]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]; exact h) κ
    have he : Function.update κ 1 (-1 - κ 1) =
        fun a ↦ layerImage (![1, -1, 1] a) (![0, 2 * 0, 0] a) (κ a) := by
      funext a; fin_cases a <;> simp [layerImage_one, layerImage_neg_one]
    change Set.MapsTo _ _ (realCell _ _ _ (Function.update κ 1 (-1 - κ 1)))
    rw [he]
    exact key
  · have h := isWallElement_coordinatePlane_diagFrame
      (A := ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1]) (W := 2 * (H : ℤ))
      (a := bif site then 0 else -1) (j := 0) (by simp)
    have hv : (Pi.single 2 (bif site then (0 : ℤ) else -1) : Fin 3 → ℤ) =
        bif site then 0 else -Pi.single 2 1 := by
      cases site
      · funext t; fin_cases t <;> simp
      · simp
    rw [hv] at h
    have key := IsWallElement.mapsTo_realCell
      (g := diagFrameCoverReflect site oddMinus 2)
      (by rw [diagFrameCoverReflect_eq_ofIsometry]
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]; exact h) κ
    have he : Function.update κ 2 (-1 - κ 2) =
        fun a ↦ layerImage (![1, 1, -1] a) (![0, 0, 2 * 0] a) (κ a) := by
      funext a; fin_cases a <;> simp [layerImage_one, layerImage_neg_one]
    change Set.MapsTo _ _ (realCell _ _ _ (Function.update κ 2 (-1 - κ 2)))
    rw [he]
    exact key

/-! ### The source's copies between the cells of `D(a, b, 2m)` -/

open Matrix (fromBlocks pauli) in
/-- **The source's move of the direction `c` from the slab `j` to the slab `i`** on the cover
(QED3.tex 31a47c5 L2025–2030): in the frame translated by `v`, the translation by `(i - j)`
slabs (`j + i` even) or the reflection in the wall between the slabs `(j + i - 1)/2` and
`(j + i + 1)/2` (`j + i` odd); as words: `τ_v τ_{-((j-i)/2) w} τ_{-v}` and
`τ_v τ_{((j+i+1)/2) w} Θ τ_{-v}`, `Θ` the Grassmann reflection in the wall `0` of the frame
(`diagFrameCoverReflect`, `J = γ_{n_c}`), `w = diagFrameStep H c`. These are the words of the
wall copies of the frame (`diagTorusFrame_wallCopy_eq`). -/
def diagTorusCellMove (H : ℕ) (site oddMinus : Bool) (v : Fin 3 → ℤ) (c : Fin 3) (j i : ℤ)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) :
    (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) :=
  if Even (j + i) then
    obsTranslate v (obsTranslate ((-((j - i) / 2)) • diagFrameStep H c) (obsTranslate (-v) F))
  else obsTranslate v (obsTranslate (((j + i + 1) / 2) • diagFrameStep H c)
    (obsReflect (diagFrameCoverReflect site oddMinus c)
      (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal (diagFrame c)))
      (obsTranslate (-v) F)))

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
open Matrix (fromBlocks pauli) in
open Classical in
/-- **The wall copies of the frame of `D(a, b, 2m)` are the source's moves** (QED3.tex 31a47c5
L2025–2030): if `G` reads `F ∈ 𝒜(Q_κ)` (cells of width `2H` at the offsets `O` of the frame
translated by `v`), then the frame's copy of `G` from the slab `κ_c` to the slab `i` of the
direction `c` reads `diagTorusCellMove … c κ_c i F`, which lies in `𝒜(Q_{κ'})`,
`κ' = κ` with `κ'_c = i`. -/
theorem diagTorusCellMove_spec (hr : r ≠ 0) (v : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ a, O a = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] a +
      2 * dotInt (diagFrame a) v) (c : Fin 3) (κ : Fin 3 → ℤ) {j : ℤ} (hj : κ c = j) (i : ℤ)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell diagFrame O (2 * (H : ℤ)) κ))
    {G : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r F q) :
    diagTorusCellMove H site oddMinus v c j i F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
        (realCell diagFrame O (2 * (H : ℤ)) (Function.update κ c i)) ∧
      ∀ q, ((shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          ((2 * m : ℕ) : ℤ)) (-v))).symm (MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
          (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
            ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c) j i
          (shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
            ((2 * m : ℕ) : ℤ)) (-v)) G)) q : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) r
          (diagTorusCellMove H site oddMinus v c j i F) q := by
  subst hj
  set B : Fin 3 → ℤ := ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] with hB
  have hneg : ∀ a, B a = O a + 2 * dotInt (diagFrame a) (-v) := fun a ↦ by
    rw [hO a]; simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  have hF₁ : obsTranslate (-v) F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame B (2 * (H : ℤ)) κ) := by
    rw [← image_add_realCell_offset diagFrame (2 * (H : ℤ)) κ hneg]
    exact obsTranslate_mem_admissible hF (-v)
  have hG₁ := shiftAut_apply_eq_quotRead hr (QuotientAddGroup.mk' _) hF hG (-v)
  have hsymm : ∀ X : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r,
      (shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        ((2 * m : ℕ) : ℤ)) (-v))).symm X =
      shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        ((2 * m : ℕ) : ℤ)) v) X := fun X ↦ by
    rw [map_neg]
    exact congrArg (fun a ↦ shiftFun a X) (neg_neg _)
  rw [diagTorusFrame_wallCopy_eq r c (κ c) i]
  unfold diagTorusCellMove
  split_ifs with he
  · obtain ⟨t, ht⟩ := he
    have hk : κ c + 2 * (-((κ c - i) / 2)) = i := by omega
    have hF₂ := obsTranslate_mem_admissible hF₁ ((-((κ c - i) / 2)) • diagFrameStep H c)
    rw [image_add_realCell_diagFrameStep, hk] at hF₂
    have hF₃ := obsTranslate_mem_admissible hF₂ v
    rw [image_add_realCell_offset diagFrame (2 * (H : ℤ)) _ (A' := O) (fun a ↦ hO a)] at hF₃
    refine ⟨hF₃, fun q ↦ ?_⟩
    rw [hsymm]
    exact shiftAut_apply_eq_quotRead hr (QuotientAddGroup.mk' _) hF₂
      (shiftAut_apply_eq_quotRead hr (QuotientAddGroup.mk' _) hF₁ hG₁ _) v q
  · have hF₂ := obsReflect_mem_admissible_of_mapsTo hF₁
      (mapsTo_diagFrameCoverReflect site oddMinus H κ c)
      (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal (diagFrame c)))
    have hk : -1 - κ c + 2 * ((κ c + i + 1) / 2) = i := by
      rcases Int.not_even_iff_odd.1 he with ⟨t, ht⟩
      omega
    have hF₃ := obsTranslate_mem_admissible hF₂ (((κ c + i + 1) / 2) • diagFrameStep H c)
    rw [image_add_realCell_diagFrameStep, Function.update_self, hk,
      Function.update_idem] at hF₃
    have hF₄ := obsTranslate_mem_admissible hF₃ v
    rw [image_add_realCell_offset diagFrame (2 * (H : ℤ)) _ (A' := O) (fun a ↦ hO a)] at hF₄
    refine ⟨hF₄, fun q ↦ ?_⟩
    rw [hsymm, MulAut.mul_apply]
    exact shiftAut_apply_eq_quotRead hr (QuotientAddGroup.mk' _) hF₃
      (shiftAut_apply_eq_quotRead hr (QuotientAddGroup.mk' _) hF₂
        (diagTorusFrameReflectOf_apply_eq_quotRead r hr c hF₁ hG₁) _) v q

/-- **The source's copy `G^{[κ']}` of a cover observable of the cell `κ`** (QED3.tex 31a47c5
L2025–2030): the moves of the three directions of the frame (`diagTorusCellMove`) composed in the
order of the fold (`cellMove`). -/
def diagTorusCellCopy (H : ℕ) (site oddMinus : Bool) (v : Fin 3 → ℤ) (κ κ' : Fin 3 → ℤ)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) :
    (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) :=
  diagTorusCellMove H site oddMinus v 2 (κ 2) (κ' 2)
    (diagTorusCellMove H site oddMinus v 1 (κ 1) (κ' 1)
      (diagTorusCellMove H site oddMinus v 0 (κ 0) (κ' 0) F))

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
open Matrix (fromBlocks pauli) in
open Classical in
/-- **The folds of the frame of `D(a, b, 2m)` are the source's copies** (QED3.tex 31a47c5
L2025–2040): if `G` reads `F ∈ 𝒜(Q_κ)`, then the cell move of `G` to the cell `κ'` (the copies
of the three directions, `cellMove`) reads the source's copy `diagTorusCellCopy … κ κ' F`, which
lies in `𝒜(Q_{κ'})`. -/
theorem cellMove_diagTorusFrame_spec (hr : r ≠ 0) (v : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ a, O a = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] a +
      2 * dotInt (diagFrame a) v) {N : Fin 3 → ℕ} (κ κ' : ∀ c, Fin (N c))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun c ↦ ((κ c : ℕ) : ℤ)))
    {G : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r}
    (hG : ∀ q, (G q : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ)
      (b : ℤ) ((2 * m : ℕ) : ℤ))) r F q) :
    diagTorusCellCopy H site oddMinus v (fun c ↦ ((κ c : ℕ) : ℤ)) (fun c ↦ ((κ' c : ℕ) : ℤ)) F ∈
        admissible (Fin 2 ⊕ Fin 2) r ⊥
          (realCell diagFrame O (2 * (H : ℤ)) fun c ↦ ((κ' c : ℕ) : ℤ)) ∧
      ∀ q, (cellMove (fun c j i x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
            ((2 * m : ℕ) : ℤ)) (-v))).symm (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
              (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
            (diagTorusFrameReflectOne a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
              (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
              ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
            ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
              ((2 * m : ℕ) : ℤ)) (-v)) x))) κ G κ' q : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) r
          (diagTorusCellCopy H site oddMinus v (fun c ↦ ((κ c : ℕ) : ℤ))
            (fun c ↦ ((κ' c : ℕ) : ℤ)) F) q := by
  have h0 := diagTorusCellMove_spec r hr v hO 0 _ rfl ((κ' 0 : ℕ) : ℤ) hF hG
  have h1 := diagTorusCellMove_spec r hr v hO 1 _
    (by rw [Function.update_of_ne (by decide)]) ((κ' 1 : ℕ) : ℤ) h0.1 h0.2
  have h2 := diagTorusCellMove_spec r hr v hO 2 _
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)])
    ((κ' 2 : ℕ) : ℤ) h1.1 h1.2
  have hκ : Function.update (Function.update (Function.update (fun c ↦ ((κ c : ℕ) : ℤ)) 0
      ((κ' 0 : ℕ) : ℤ)) 1 ((κ' 1 : ℕ) : ℤ)) 2 ((κ' 2 : ℕ) : ℤ) = fun c ↦ ((κ' c : ℕ) : ℤ) := by
    funext c; fin_cases c <;> simp
  refine ⟨hκ ▸ h2.1, fun q ↦ ?_⟩
  simp only [MeasureTheory.GibbsMeasure.cellMove, Fin.foldl_succ, Fin.foldl_zero]
  exact h2.2 q

omit [NeZero a] [NeZero b] [NeZero m]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
open Matrix (fromBlocks pauli) in
/-- **A move of the direction `c` carries `𝒜(Q_κ)` into `𝒜(Q_{κ'})`**, `κ'_c = i`. -/
theorem diagTorusCellMove_mem_admissible (v : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ a, O a = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] a +
      2 * dotInt (diagFrame a) v) (c : Fin 3) (κ : Fin 3 → ℤ) {j : ℤ} (hj : κ c = j) (i : ℤ)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell diagFrame O (2 * (H : ℤ)) κ)) :
    diagTorusCellMove H site oddMinus v c j i F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) (Function.update κ c i)) := by
  subst hj
  have hneg : ∀ a, (![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] : Fin 3 → ℤ) a =
      O a + 2 * dotInt (diagFrame a) (-v) := fun a ↦ by
    rw [hO a]; simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  have hF₁ : obsTranslate (-v) F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1]
        (2 * (H : ℤ)) κ) := by
    rw [← image_add_realCell_offset diagFrame (2 * (H : ℤ)) κ hneg]
    exact obsTranslate_mem_admissible hF (-v)
  unfold diagTorusCellMove
  split_ifs with he
  · obtain ⟨t, ht⟩ := he
    have hk : κ c + 2 * (-((κ c - i) / 2)) = i := by omega
    have hF₂ := obsTranslate_mem_admissible hF₁ ((-((κ c - i) / 2)) • diagFrameStep H c)
    rw [image_add_realCell_diagFrameStep, hk] at hF₂
    have hF₃ := obsTranslate_mem_admissible hF₂ v
    rwa [image_add_realCell_offset diagFrame (2 * (H : ℤ)) _ (A' := O) (fun a ↦ hO a)] at hF₃
  · have hF₂ := obsReflect_mem_admissible_of_mapsTo hF₁
      (mapsTo_diagFrameCoverReflect site oddMinus H κ c)
      (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal (diagFrame c)))
    have hk : -1 - κ c + 2 * ((κ c + i + 1) / 2) = i := by
      rcases Int.not_even_iff_odd.1 he with ⟨t, ht⟩
      omega
    have hF₃ := obsTranslate_mem_admissible hF₂ (((κ c + i + 1) / 2) • diagFrameStep H c)
    rw [image_add_realCell_diagFrameStep, Function.update_self, hk,
      Function.update_idem] at hF₃
    have hF₄ := obsTranslate_mem_admissible hF₃ v
    rwa [image_add_realCell_offset diagFrame (2 * (H : ℤ)) _ (A' := O) (fun a ↦ hO a)] at hF₄

omit [NeZero a] [NeZero b] [NeZero m]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **The source's copies of an admissible cell observable are admissible in the target cell.** -/
theorem diagTorusCellCopy_mem_admissible (v : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ a, O a = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] a +
      2 * dotInt (diagFrame a) v) (κ κ' : Fin 3 → ℤ)
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (realCell diagFrame O (2 * (H : ℤ)) κ)) :
    diagTorusCellCopy H site oddMinus v κ κ' F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) κ') := by
  have h0 := diagTorusCellMove_mem_admissible r v hO 0 κ rfl (κ' 0) hF
  have h1 := diagTorusCellMove_mem_admissible r v hO 1 _
    (by rw [Function.update_of_ne (by decide)]) (κ' 1) h0
  have h2 := diagTorusCellMove_mem_admissible r v hO 2 _
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]) (κ' 2) h1
  have hκ : Function.update (Function.update (Function.update κ 0 (κ' 0)) 1 (κ' 1)) 2 (κ' 2) =
      κ' := by
    funext c; fin_cases c <;> simp
  exact hκ ▸ h2

omit [NeZero a] [NeZero b] [NeZero m]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **The offsets of the kinds `(site, oddMinus)` translated by `u` are the base offsets of the
frame translated by `v = u + e`**, `e = e₀` (`oddMinus`) or `e₁`. -/
theorem diagFrame_offset_eq_base_add (site oddMinus : Bool) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ i, O i = ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
      2 * dotInt (diagFrame i) u) (a : Fin 3) :
    O a = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] a +
      2 * dotInt (diagFrame a)
        (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)) := by
  rw [hO a]
  cases oddMinus <;> fin_cases a <;>
    simp [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two] <;> ring

end FrameCopy

section FrameFold

variable {m H : ℕ} [NeZero m] {site oddMinus : Bool} (r : ℝ)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

open Matrix (fromBlocks pauli) in
open Classical in
/-- **The source's `Z_D[Fold_D G_κ]` is the carrier's fold of the frame on the translated
background** ([QED3] `eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2036–2041, at
`𝕋 = D(n/2, n, n)`): for any covering trivialization `b` of a background `τ` of `D(n/2, n, n)`
with the source's characters, the functional of the product over the cells `κ'` of the source's
evaluations of the source's copies `G^{[κ']}` of `F κ ∈ 𝒜(Q_κ)` (`diagTorusCellCopy`, the frame
translated by `v = u + e`) equals the carrier's functional of the fold of the frame's wall copies
on `τ_{-v}^* τ_D` (`cellMove_diagTorusFrame_spec`, `diagTorusTrivialization_eq_one`,
`chamberFunctional_coverTwist_mul_gauge`). -/
theorem chamberFunctional_diagTorus_coverTwist_fold_eq {k : ℕ} (hm : m = (k + 1) * H)
    [Fact (0 < r)] (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ)
    (ρ M : ℝ) {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {b : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (b y)⁻¹ * b (y + Pi.single ν 1))
    (hb : ∀ y, b (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -b y)
    (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) γ w ρ M τ r (fun c ↦ ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] :
          Fin 3 → ℕ) μ + 2), ⟨coverTwist (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) b
          (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
            (diagTorusCellCopy H site oddMinus
              (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))
              (fun c ↦ ((κ c : ℕ) : ℤ)) (fun c ↦ ((κ' c : ℕ) : ℤ)) (F κ)) c),
          coverTwist_mem_even _ b (apply_mem_even_of_mem_admissible
            (diagTorusCellCopy_mem_admissible r _
              (diagFrame_offset_eq_base_add site oddMinus u hO) _ _ (hF κ)) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) γ w ρ M (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
            (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
          (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(u +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
              (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                isHermitian_fromBlocks_pauli
                    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
            (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF κ) _ q⟩) κ') q : _)) := by
  have hr : r ≠ 0 := (Fact.out : 0 < r).ne'
  set e : Fin 3 → ℤ := (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ) with he
  have hO' := diagFrame_offset_eq_base_add site oddMinus u hO
  obtain ⟨g, hg⟩ := exists_eq_mul_comp_of_ker (QuotientAddGroup.mk'_surjective _) b
    (diagTorusTrivialization m (2 * m) m (u + e))
    (fun y g' hg' ↦ inv_mul_add_diagTorus hb (fun z ↦ ⟨diagTorusTrivialization_add_diag m _ m _ z,
      diagTorusTrivialization_add_antidiag m (2 * m) m _ z,
      diagTorusTrivialization_add_axis m _ m _ z⟩) y g' ((QuotientAddGroup.eq_zero_iff g').1 hg'))
  have hbg : diagTorusTrivialization m (2 * m) m (u + e) = fun y ↦ b y * g (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) y) := funext hg
  have hτg : pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-(u + e))))
      (diagTorusBackground m (2 * m) (2 * m) 1 1 1) =
      τ * gaugeLinkField (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) g := by
    funext l
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) x
    rw [pullbackLinkField_translate_diagTorusBackground_linkEquiv m (2 * m) m, Pi.mul_apply, hτ,
      gaugeLinkField_linkEquiv, ← map_add, hg y, hg (y + Pi.single ν 1), mul_inv]
    ac_rfl
  set p := QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
  let G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) := fun c ↦
    ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
      ⟨liftRead p (diagTorusCellCopy H site oddMinus (u + e) (fun c ↦ ((κ c : ℕ) : ℤ))
        (fun c ↦ ((κ' c : ℕ) : ℤ)) (F κ)) c, apply_mem_even_of_mem_admissible
          (diagTorusCellCopy_mem_admissible r _ hO' _ _ (hF κ)) _⟩ :
      CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))) :
        ExteriorAlgebra ℂ _)
  have hG : ∀ (b₀ : (Fin 3 → ℤ) → Circle) c, coverTwist p b₀ (G c) =
      ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
        ⟨coverTwist p b₀ (liftRead p (diagTorusCellCopy H site oddMinus (u + e)
        (fun c ↦ ((κ c : ℕ) : ℤ)) (fun c ↦ ((κ' c : ℕ) : ℤ)) (F κ)) c),
        coverTwist_mem_even _ b₀ (apply_mem_even_of_mem_admissible
          (diagTorusCellCopy_mem_admissible r _ hO' _ _ (hF κ)) _)⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _) := fun b₀ c ↦
    algHom_coe_prod_even (coverTwist p b₀) _ _ _
  have hL := chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ b g r G
  rw [← hbg, ← hτg] at hL
  simp only [hG] at hL
  rw [← hL]
  congr 1
  funext c
  rw [Finset.prod_apply]
  congr 1
  refine Finset.prod_congr rfl fun κ' _ ↦ Subtype.ext ?_
  exact (coverTwist_liftRead_eq_quotRead p
    (fun y hy ↦ diagTorusTrivialization_eq_one hm hO κ' hy)
    (diagTorusCellCopy_mem_admissible r _ hO' _ _ (hF κ)) c).trans
    ((cellMove_diagTorusFrame_spec r hr (u + e) hO' κ κ' (hF κ) (fun _ ↦ rfl)).2 c).symm



open Matrix (fromBlocks pauli) in
open scoped ComplexOrder in
open Classical in
/-- **The source's folded partition function of `D(n/2, n, n)` is nonnegative** ([QED3]
`eq:slab-chessboard-norm`, QED3.tex 31a47c5 L2042–2044, at `𝕋 = D(n/2, n, n)`, the source's
`γ_μ = diag(σ_μ, -σ_μ)`): for any covering trivialization `b` of a background `τ` with the source's
characters, `0 ≤ Z_D[Fold_D G_κ]`, `Fold_D G_κ` the product over the cells `κ'` of the source's
evaluations of the source's copies of `F κ ∈ 𝒜(Q_κ)`; it is the carrier's fold
(`chamberFunctional_diagTorus_coverTwist_fold_eq`), nonnegative by
`chamberFunctional_diagTorus_translate_chessboard_of_admissible`. -/
theorem chamberFunctional_diagTorus_source_fold_nonneg {k : ℕ} (hm : m = (k + 1) * H)
    [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {b : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (b y)⁻¹ * b (y + Pi.single ν 1))
    (hb : ∀ y, b (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -b y)
    (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
          (fun c ↦ ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
            ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) b (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
                ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (diagTorusCellCopy H site oddMinus
                  (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))
                  (fun μ ↦ ((κ μ : ℕ) : ℤ)) (fun μ ↦ ((κ' μ : ℕ) : ℤ)) (F κ)) c),
            coverTwist_mem_even _ b (apply_mem_even_of_mem_admissible
              (diagTorusCellCopy_mem_admissible r _
                (diagFrame_offset_eq_base_add site oddMinus u hO) _ _ (hF κ)) _)⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) := by
  have hr : 0 < r := Fact.out
  rw [chamberFunctional_diagTorus_coverTwist_fold_eq r hm _ w ρ M hO hF hτ hb κ]
  let N := fun i ↦ (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 1
  let _ (i : Fin 3) : NeZero (N i) := ⟨by dsimp [N]; omega⟩
  have ha : m = N 0 * H := hm
  have hb' : 2 * m = N 1 * H := by dsimp [N]; rw [hm]; ring
  have hc : m = N 2 * H := hm
  exact (chamberFunctional_diagTorus_translate_chessboard_of_admissible m (2 * m) m N r
    isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
    (site := site) (oddMinus := oddMinus) ha hb' hc hw hρ M hr
    (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))
    (diagFrame_offset_eq_base_add site oddMinus u hO) hF
    (fun κ q ↦ ⟨quotRead _ r (F κ) q, quotRead_mem_even (hF κ) _ q⟩) (fun _ _ ↦ rfl)).2 κ

end FrameFold

/-! ### The source statement on `C(n, n, n)` -/

section CubicSourceChessboard

open scoped ComplexOrder

open Matrix (fromBlocks pauli)

variable {m H k : ℕ} [NeZero m]

/-- **The covering presentations of `C(n, n, n)` exist** (witness of the hypotheses `hτC`, `hbC`
of `norm_chamberFunctional_cubicTorus_source_le_prod_fold`): `τ_{-u}^*(R₋ R₃)` with
`cubicDiagTrivialization m u`. -/
theorem exists_cubicTorus_presentation (u : Fin 3 → ℤ) :
    ∃ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle)
      (b : (Fin 3 → ℤ) → Circle),
      (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y, ν)) =
        (b y)⁻¹ * b (y + Pi.single ν 1)) ∧
      ∀ y i, b (y + ((2 * m : ℕ) : ℤ) • Pi.single i 1) = -b y :=
  ⟨_, _, pullbackLinkField_translate_cubicDiag_linkEquiv m u,
    cubicDiagTrivialization_add_smul_single m u⟩

/-- **The covering presentations of `D(n/2, n, n)` exist** (witness of the hypotheses `hτD`,
`hbD` of `norm_chamberFunctional_cubicTorus_source_le_prod_fold`): `τ_{-v}^* τ_D` with
`diagTorusTrivialization m (2m) m v`. -/
theorem exists_diagTorus_presentation (v : Fin 3 → ℤ) :
    ∃ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (Fin 3) 1 → Circle) (b : (Fin 3 → ℤ) → Circle),
      (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ)) y, ν)) = (b y)⁻¹ * b (y + Pi.single ν 1)) ∧
      ∀ y, b (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b y ∧
        b (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -b y ∧
        b (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -b y :=
  ⟨_, _, pullbackLinkField_translate_diagTorusBackground_linkEquiv m (2 * m) m v, fun y ↦
    ⟨diagTorusTrivialization_add_diag m (2 * m) m v y,
      diagTorusTrivialization_add_antidiag m (2 * m) m v y,
      diagTorusTrivialization_add_axis m (2 * m) m v y⟩⟩

variable [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- **[QED3, eq:slab-chessboard-diagonal] on `𝕋 = C(n, n, n)`** (QED3.tex 31a47c5 L2060–2072,
the cells `eq:slab-cells` L2018–2023, the copies and `Fold_𝕋` of L2025–2041, the functional
`eq:reg-functional` L776–797), for the cells of the kinds `(site, oddMinus)` translated by `u`
(every admissible offset, `norm_chamberFunctional_cubicTorus_source_le_prod_fold_of_offset`):
`n = 2m ≥ 8`, `m = (k + 1)h`, the brick `0 ≤ κ₁ < n/h`, `0 ≤ κ₂ < 2n/h`, `0 ≤ κ₃ < n/h`,
`F κ ∈ 𝒜(Q_κ)`, and

  `|Z_{C(n,n,n)}[∏_κ G_κ]| ≤ ∏_κ Z_{D(n/2,n,n)}[Fold_D G_κ]^{1/N}`,  `N = (2k+2)(4k+4)(2k+2)`.

Both functionals are the source's (`chamberFunctional_coverTwist_eq_integral`): for ANY covering
trivializations `b_C` of `C(n, n, n)` and `b_D` of `D(n/2, n, n)` with the source's boundary
characters `-1` (`hbC`, `hbD`; they exist, `exists_cubicTorus_presentation`,
`exists_diagTorus_presentation`), `G_κ` is the source's evaluation of `F κ` in `Gr_C` and
`Fold_D G_κ = ∏_{κ'} G_κ^{[κ']}` the product of the source's evaluations in `Gr_D` of the source's
copies (`diagTorusCellCopy`: the words of the reflections `Θ` and the translations of the frame
translated by `v = u + e`, L2026–2030). `γ_μ = diag(σ_μ, -σ_μ)` (L744); `r > 0`, `w ≥ 0`,
`|ρ| ≤ 1`, `M` arbitrary (⊇ the source's `q > 0`, `w > 0`, `0 < ρ < 1`, `r = 2π/q`). -/
theorem norm_chamberFunctional_cubicTorus_source_le_prod_fold (hH : 0 < H)
    (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (site oddMinus : Bool) (u : Fin 3 → ℤ)
    {O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τC : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle}
    {bC : (Fin 3 → ℤ) → Circle}
    (hτC : ∀ y ν, τC (linkEquiv (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y, ν)) =
      (bC y)⁻¹ * bC (y + Pi.single ν 1))
    (hbC : ∀ y i, bC (y + ((2 * m : ℕ) : ℤ) • Pi.single i 1) = -bC y)
    {τD : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {bD : (Fin 3 → ℤ) → Circle}
    (hτD : ∀ y ν, τD (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1))
    (hbD : ∀ y, bD (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -bD y) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τC r
        (fun c ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) bC
          (liftRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) (F κ) c),
          coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τD r
          (fun c ↦ ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
            ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
                ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (diagTorusCellCopy H site oddMinus
                  (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))
                  (fun μ ↦ ((κ μ : ℕ) : ℤ)) (fun μ ↦ ((κ' μ : ℕ) : ℤ)) (F κ)) c),
            coverTwist_mem_even _ bD (apply_mem_even_of_mem_admissible
              (diagTorusCellCopy_mem_admissible r _
                (diagFrame_offset_eq_base_add site oddMinus u hO) _ _ (hF κ)) _)⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  have key := norm_chamberFunctional_cubicTorus_coverTwist_le_prod_wallCopy hH hm hm4 r hw hρ M
    site oddMinus u hO hF hτC hbC
  refine key.trans_eq (Finset.prod_congr rfl fun κ _ ↦ congrArg (· ^ _) ?_)
  exact (chamberFunctional_diagTorus_coverTwist_fold_eq r hm _ w ρ M hO hF hτD hbD κ).symm

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **The frame data of a diagonal offset are determined by it**: the kind `(site, oddMinus)` and
the translation `u` of `O = (base offsets of the kind) + 2 (dotInt (diagFrame i) u)ᵢ` are unique
(`exists_diagFrame_prime_offset_eq` gives existence). -/
theorem diagFrame_offset_kind_unique {site oddMinus site' oddMinus' : Bool}
    {u u' O : Fin 3 → ℤ}
    (h : ∀ i, O i = ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
      2 * dotInt (diagFrame i) u)
    (h' : ∀ i, O i = ![bif oddMinus' then 0 else -2, 2, bif site' then 0 else -1] i +
      2 * dotInt (diagFrame i) u') :
    site = site' ∧ oddMinus = oddMinus' ∧ u = u' := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h0' := h' 0
  have h1' := h' 1
  have h2' := h' 2
  simp only [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two] at h0 h1 h2
  simp only [dotInt_diagFrame_zero, dotInt_diagFrame_one, dotInt_diagFrame_two] at h0' h1' h2'
  have hu : ∀ (_ : site = site') (_ : oddMinus = oddMinus'), u = u' := by
    rintro rfl rfl
    funext i
    fin_cases i <;> cases oddMinus <;> cases site <;> simp at h0 h1 h2 h0' h1' h2' ⊢ <;> omega
  cases site <;> cases site' <;> cases oddMinus <;> cases oddMinus' <;>
    simp at h0 h1 h2 h0' h1' h2' <;>
    first
    | exact ⟨rfl, rfl, hu rfl rfl⟩
    | omega

open Classical in
/-- **[QED3, eq:slab-chessboard-diagonal] on `𝕋 = C(n, n, n)` at every admissible diagonal
offset** (QED3.tex 31a47c5 L2060–2072): the doubled offsets `O` with `O₀ = 2o₋`, `O₁ = 2o₊` even
and any `O₂ = 2o₃` (`o₋, o₊ ∈ ℤ`, `o₃ ∈ ½ℤ`) are those of the kinds `(site, oddMinus)` translated
by `u` (`exists_diagFrame_prime_offset_eq`; the data are determined by `O`,
`diagFrame_offset_kind_unique`), and for them
`norm_chamberFunctional_cubicTorus_source_le_prod_fold` holds: the source's functionals of
`C(n, n, n)` and `D(n/2, n, n)` in any covering presentations with the source's characters, the
source's evaluations and copies, and the exponent `1/N`, `N = (2k+2)(4k+4)(2k+2)`. -/
theorem norm_chamberFunctional_cubicTorus_source_le_prod_fold_of_offset (hH : 0 < H)
    (hm : m = (k + 1) * H) (hm4 : 4 ≤ m) (r : ℝ) [Fact (0 < r)] {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) {O : Fin 3 → ℤ} (hO₀ : Even (O 0))
    (hO₁ : Even (O 1))
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τC : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle}
    {bC : (Fin 3 → ℤ) → Circle}
    (hτC : ∀ y ν, τC (linkEquiv (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)) y, ν)) =
      (bC y)⁻¹ * bC (y + Pi.single ν 1))
    (hbC : ∀ y i, bC (y + ((2 * m : ℕ) : ℤ) • Pi.single i 1) = -bC y)
    {τD : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {bD : (Fin 3 → ℤ) → Circle}
    (hτD : ∀ y ν, τD (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1))
    (hbD : ∀ y, bD (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -bD y) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ) (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u),
    ((‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τC r
        (fun c ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) bC
          (liftRead (QuotientAddGroup.mk' (cubicTorus ((2 * m : ℕ) : ℤ))) (F κ) c),
          coverTwist_mem_even _ bC (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τD r
          (fun c ↦ ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
            ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
                ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (diagTorusCellCopy H site oddMinus
                  (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))
                  (fun μ ↦ ((κ μ : ℕ) : ℤ)) (fun μ ↦ ((κ' μ : ℕ) : ℤ)) (F κ)) c),
            coverTwist_mem_even _ bD (apply_mem_even_of_mem_admissible
              (diagTorusCellCopy_mem_admissible r _
                (diagFrame_offset_eq_base_add site oddMinus u hO) _ _ (hF κ)) _)⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  obtain ⟨site, oddMinus, u, hO⟩ := exists_diagFrame_prime_offset_eq hO₀ hO₁
  exact ⟨site, oddMinus, u, hO, norm_chamberFunctional_cubicTorus_source_le_prod_fold hH hm hm4
    r hw hρ M site oddMinus u hO hF hτC hbC hτD hbD⟩


end CubicSourceChessboard

/-! ### The source statement on `D'(n/2, n, n)` -/

section PrimeSourceChessboard

open scoped ComplexOrder

open Matrix (fromBlocks pauli)

/-- **The edge identity of `D'(n/2, n, n)`**: on the link `y → y + e_ν`,
`τ_{-u}^* τ_{D'} = b(y)⁻¹ b(y + e_ν)`, `b = cubicDiagTrivialization m u` (RV37 `E_{D',u} = E_{C,u}`;
`τ_{D'}` has no `x₀ + x₁` seam). -/
theorem pullbackLinkField_translate_diagTorusPrime_linkEquiv (m : ℕ) [NeZero m]
    (u y : Fin 3 → ℤ) (ν : Fin 3) :
    pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
          (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
      (diagTorusBackground m (2 * m) (2 * m) 1 0 1)
      (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ)) y, ν)) =
    (cubicDiagTrivialization m u y)⁻¹ * cubicDiagTrivialization m u (y + Pi.single ν 1) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hx : QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) y +
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u) =
      ((y - u : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ)) := by
    rw [← map_add, ← sub_eq_add_neg]
    rfl
  rw [pullbackLinkField, cellMap_translate, orientation_translate, _root_.zpow_one]
  change diagTorusBackground m (2 * m) (2 * m) 1 0 1
    (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) y +
      QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u), ν)) = _
  rw [hx, diagTorusBackground, _root_.zpow_one, _root_.zpow_zero, _root_.zpow_one, mul_one,
    Pi.mul_apply, diagCoordSeam_mk_eq_zpow (by decide), axisCoordSeam_mk_eq_zpow,
    cubicDiagTrivialization, cubicDiagTrivialization, ← _root_.zpow_neg, ← _root_.zpow_add,
    ← _root_.zpow_add, show y + Pi.single ν 1 - u = (y - u) + Pi.single ν 1 by abel]
  congr 1
  ring

/-- **The boundary characters of `D'(n/2, n, n)`**: `(n/2) e₋` and `n e₃` flip the
trivialization, `n e₊` fixes it (`χ(n e₊) = +1`). -/
theorem cubicDiagTrivialization_diagTorusPrime (m : ℕ) [NeZero m] (u y : Fin 3 → ℤ) :
    cubicDiagTrivialization m u (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) =
        -cubicDiagTrivialization m u y ∧
      cubicDiagTrivialization m u (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) =
        cubicDiagTrivialization m u y ∧
      cubicDiagTrivialization m u (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) =
        -cubicDiagTrivialization m u y := by
  have hN : ((2 * m : ℕ) : ℤ) ≠ 0 := by have := NeZero.ne m; omega
  refine ⟨?_, ?_, cubicDiagTrivialization_add_smul_single m u y 2⟩
  · unfold cubicDiagTrivialization
    rw [show y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1) - u =
      (y - u) + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1) by abel]
    generalize y - u = z
    have h1 : (z + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 0 -
        (z + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 1 =
          (z 0 - z 1) + 1 * ((2 * m : ℕ) : ℤ) := by simp; ring
    have h3 : (z + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 2 = z 2 := by simp
    rw [h1, h3, Int.add_mul_ediv_right _ _ hN, add_right_comm, _root_.zpow_add,
      _root_.zpow_one, mul_neg_one]
  · unfold cubicDiagTrivialization
    rw [show y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) - u =
      (y - u) + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) by abel]
    generalize y - u = z
    have h1 : (z + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 0 -
        (z + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 1 =
          z 0 - z 1 := by simp
    have h3 : (z + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 2 = z 2 := by
      simp
    rw [h1, h3]

/-- **Two trivializations with the characters of `D'(n/2, n, n)` have a periodic ratio.** -/
theorem inv_mul_add_diagTorusPrime {m : ℕ} {b b' : (Fin 3 → ℤ) → Circle}
    (h : ∀ y, b (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -b y)
    (h' : ∀ y, b' (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b' y ∧
      b' (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = b' y ∧
      b' (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -b' y) (y : Fin 3 → ℤ) :
    ∀ g ∈ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ),
      (b (y + g))⁻¹ * b' (y + g) = (b y)⁻¹ * b' y := by
  intro g hg
  obtain ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := mem_diagTorus.1 hg
  push_cast at hc0 hc1 hc2
  have hgdec : g = c0 • ((m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) +
      c1 • (((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) +
      c2 • (((2 * m : ℕ) : ℤ) • Pi.single 2 1) := by
    funext i; fin_cases i <;> simp <;> linarith
  have hneg : ∀ (c : (Fin 3 → ℤ) → Circle) z, -c z = (-1 : Circle) * c z := fun c z ↦ by
    rw [neg_one_mul]
  rw [hgdec, ← add_assoc, ← add_assoc,
    inv_mul_add_zsmul_eq_of_mul (fun z ↦ ((h z).2.2).trans (hneg b z))
      (fun z ↦ ((h' z).2.2).trans (hneg b' z)),
    inv_mul_add_zsmul_eq_of_mul (ε := 1) (fun z ↦ ((h z).2.1).trans (one_mul _).symm)
      (fun z ↦ ((h' z).2.1).trans (one_mul _).symm),
    inv_mul_add_zsmul_eq_of_mul (fun z ↦ ((h z).1).trans (hneg b z))
      (fun z ↦ ((h' z).1).trans (hneg b' z))]

/-- **The covering presentations of `D'(n/2, n, n)` exist** (witness of the hypotheses `hτP`,
`hbP` of `norm_chamberFunctional_diagTorusPrime_source_le_prod_fold`): `τ_{-u}^* τ_{D'}` with
`cubicDiagTrivialization m u`. -/
theorem exists_diagTorusPrime_presentation (m : ℕ) [NeZero m] (u : Fin 3 → ℤ) :
    ∃ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (Fin 3) 1 → Circle) (b : (Fin 3 → ℤ) → Circle),
      (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ)) y, ν)) = (b y)⁻¹ * b (y + Pi.single ν 1)) ∧
      ∀ y, b (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b y ∧
        b (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = b y ∧
        b (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -b y :=
  ⟨_, _, pullbackLinkField_translate_diagTorusPrime_linkEquiv m u,
    cubicDiagTrivialization_diagTorusPrime m u⟩

variable {m H k : ℕ} [NeZero m]
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
    ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- **The source's functional of `D'(n/2, n, n)` is the carrier's on the translated background**
([QED3] eq:reg-functional, QED3.tex 31a47c5 L795–797, at `𝕋 = D'(n/2, n, n)`, L2062–2064): for any
covering trivialization `b` of a background `τ` of `D'(n/2, n, n)` with the source's characters
(`-1` on `(n/2) e₋`, `n e₃`; `+1` on `n e₊`), the functional of the source's evaluations of
`F κ ∈ 𝒜(Q_κ)` equals the carrier's `quotRead` functional on `τ_{-u}^* τ_{D'}`. -/
theorem chamberFunctional_diagTorusPrime_coverTwist_eq (hm : m = (k + 1) * H) (r : ℝ)
    [Fact (0 < r)] (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ)
    (ρ M : ℝ) {site oddMinus : Bool} {u O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {b : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (b y)⁻¹ * b (y + Pi.single ν 1))
    (hb : ∀ y, b (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = b y ∧
      b (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -b y) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) γ w ρ M τ r
        (fun c ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) b (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
            ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (F κ) c),
          coverTwist_mem_even _ b (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
        (fun c ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) r (F κ) c, quotRead_mem_even (hF κ) _ c⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) := by
  obtain ⟨g, hg⟩ := exists_eq_mul_comp_of_ker (QuotientAddGroup.mk'_surjective _) b
    (cubicDiagTrivialization m u) (fun y g hg ↦ inv_mul_add_diagTorusPrime hb
      (cubicDiagTrivialization_diagTorusPrime m u) y g ((QuotientAddGroup.eq_zero_iff g).1 hg))
  have hbg : cubicDiagTrivialization m u = fun y ↦ b y * g (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) y) := funext hg
  have hτg : pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
      (diagTorusBackground m (2 * m) (2 * m) 1 0 1) =
      τ * gaugeLinkField (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) g := by
    funext l
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) x
    rw [pullbackLinkField_translate_diagTorusPrime_linkEquiv, Pi.mul_apply, hτ,
      gaugeLinkField_linkEquiv, ← map_add, hg y, hg (y + Pi.single ν 1), mul_inv]
    ac_rfl
  set p := QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
  let G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) := fun c ↦
    ((∏ κ, ⟨liftRead p (F κ) c, apply_mem_even_of_mem_admissible (hF κ) _⟩ :
      CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))) :
        ExteriorAlgebra ℂ _)
  have hG : ∀ (b₀ : (Fin 3 → ℤ) → Circle) c, coverTwist p b₀ (G c) =
      ((∏ κ, ⟨coverTwist p b₀ (liftRead p (F κ) c),
        coverTwist_mem_even _ b₀ (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _) := fun b₀ c ↦
    algHom_coe_prod_even (coverTwist p b₀) _ _ _
  have hL := chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ b g r G
  rw [← hbg, ← hτg] at hL
  simp only [hG] at hL
  rw [← hL]
  congr 1
  funext c
  congr 1
  refine Finset.prod_congr rfl fun κ _ ↦ Subtype.ext ?_
  exact coverTwist_liftRead_eq_quotRead p
    (fun y hy ↦ cubicDiagTrivialization_eq_one hm hO κ hy) (hF κ) c

open Classical in
/-- **[QED3, eq:slab-chessboard-diagonal] on `𝕋 = D'(n/2, n, n)`** (QED3.tex 31a47c5 L2060–2072),
for the cells of the kinds `(site, oddMinus)` translated by `u` (every admissible offset,
`norm_chamberFunctional_diagTorusPrime_source_le_prod_fold_of_offset`), `n = 2m`, `m = (k+1)h`,
`1 < m` (the source has `n ≥ 8`), the brick of L2066–2067, `F κ ∈ 𝒜(Q_κ)`:

  `|Z_{D'(n/2,n,n)}[∏_κ G_κ]| ≤ ∏_κ Z_{D(n/2,n,n)}[Fold_D G_κ]^{1/N}`,  `N = (2k+2)(4k+4)(2k+2)`,

the source's functionals in ANY covering presentations of `D'(n/2, n, n)` (characters `-1`,
`+1`, `-1` on `(n/2) e₋`, `n e₊`, `n e₃`) and of `D(n/2, n, n)` (all `-1`), the source's
evaluations and copies (`diagTorusCellCopy`), `γ_μ = diag(σ_μ, -σ_μ)`, `r > 0`, `w ≥ 0`,
`|ρ| ≤ 1`, `M` arbitrary. -/
theorem norm_chamberFunctional_diagTorusPrime_source_le_prod_fold (hH : 0 < H)
    (hm : m = (k + 1) * H) (hm1 : 1 < m) (r : ℝ) [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (site oddMinus : Bool)
    (u : Fin 3 → ℤ) {O : Fin 3 → ℤ} (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τP : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {bP : (Fin 3 → ℤ) → Circle}
    (hτP : ∀ y ν, τP (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (bP y)⁻¹ * bP (y + Pi.single ν 1))
    (hbP : ∀ y, bP (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bP y ∧
      bP (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = bP y ∧
      bP (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -bP y)
    {τD : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {bD : (Fin 3 → ℤ) → Circle}
    (hτD : ∀ y ν, τD (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1))
    (hbD : ∀ y, bD (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -bD y) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τP r
        (fun c ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) bP (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
            ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (F κ) c),
          coverTwist_mem_even _ bP (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τD r
          (fun c ↦ ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
            ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
                ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (diagTorusCellCopy H site oddMinus
                  (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))
                  (fun μ ↦ ((κ μ : ℕ) : ℤ)) (fun μ ↦ ((κ' μ : ℕ) : ℤ)) (F κ)) c),
            coverTwist_mem_even _ bD (apply_mem_even_of_mem_admissible
              (diagTorusCellCopy_mem_admissible r _
                (diagFrame_offset_eq_base_add site oddMinus u hO) _ _ (hF κ)) _)⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  rw [chamberFunctional_diagTorusPrime_coverTwist_eq hm r _ w ρ M hO hF hτP hbP]
  have key := norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy (site := site)
    (oddMinus := oddMinus) hH hm hm1 r hw hρ M u hO hF
    (fun κ q ↦ ⟨quotRead _ r (F κ) q, quotRead_mem_even (hF κ) _ q⟩) (fun _ _ ↦ rfl)
  refine (le_of_eq ?_).trans (key.trans_eq (Finset.prod_congr rfl fun κ _ ↦
    congrArg (· ^ _)
      (chamberFunctional_diagTorus_coverTwist_fold_eq r hm _ w ρ M hO hF hτD hbD κ).symm))
  congr 4
  funext q
  simp only [Finset.prod_apply]

open Classical in
/-- **[QED3, eq:slab-chessboard-diagonal] on `𝕋 = D'(n/2, n, n)` at every admissible diagonal
offset** (QED3.tex 31a47c5 L2060–2072): the offsets `O`, `O₀`, `O₁` even, are those of the kinds
`(site, oddMinus)` translated by `u` (`exists_diagFrame_prime_offset_eq`), and for them
`norm_chamberFunctional_diagTorusPrime_source_le_prod_fold` holds. -/
theorem norm_chamberFunctional_diagTorusPrime_source_le_prod_fold_of_offset (hH : 0 < H)
    (hm : m = (k + 1) * H) (hm1 : 1 < m) (r : ℝ) [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) {O : Fin 3 → ℤ}
    (hO₀ : Even (O 0)) (hO₁ : Even (O 1))
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    {τP : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {bP : (Fin 3 → ℤ) → Circle}
    (hτP : ∀ y ν, τP (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (bP y)⁻¹ * bP (y + Pi.single ν 1))
    (hbP : ∀ y, bP (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bP y ∧
      bP (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = bP y ∧
      bP (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -bP y)
    {τD : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      (Fin 3) 1 → Circle} {bD : (Fin 3 → ℤ) → Circle}
    (hτD : ∀ y ν, τD (linkEquiv (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1))
    (hbD : ∀ y, bD (y + (m : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
      bD (y + ((2 * m : ℕ) : ℤ) • Pi.single 2 1) = -bD y) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ) (hO : ∀ i, O i =
      ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u),
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τP r
        (fun c ↦ ((∏ κ, ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) bP (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
            ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (F κ) c),
          coverTwist_mem_even _ bP (apply_mem_even_of_mem_admissible (hF κ) _)⟩ :
            CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τD r
          (fun c ↦ ((∏ κ' : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2),
            ⟨coverTwist (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk' (diagTorus (m : ℤ)
                ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) (diagTorusCellCopy H site oddMinus
                  (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))
                  (fun μ ↦ ((κ μ : ℕ) : ℤ)) (fun μ ↦ ((κ' μ : ℕ) : ℤ)) (F κ)) c),
            coverTwist_mem_even _ bD (apply_mem_even_of_mem_admissible
              (diagTorusCellCopy_mem_admissible r _
                (diagFrame_offset_eq_base_add site oddMinus u hO) _ _ (hF κ)) _)⟩ :
              CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  obtain ⟨site, oddMinus, u, hO⟩ := exists_diagFrame_prime_offset_eq hO₀ hO₁
  exact ⟨site, oddMinus, u, hO, norm_chamberFunctional_diagTorusPrime_source_le_prod_fold hH hm
    hm1 r hw hρ M site oddMinus u hO hF hτP hbP hτD hbD⟩

end PrimeSourceChessboard

end AbelianGauge
