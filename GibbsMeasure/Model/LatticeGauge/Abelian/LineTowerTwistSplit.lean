/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerShift

/-!
# The fine field of the tower at a twisted terminal field, in four parts

The fine field of the tower above a terminal field `A + c`, `c` constant along each direction,
with fluctuations `ζ`, is the sum of the constant field `L^{-k} c`, the fine field of `A` with no
fluctuation, the fine field of the fluctuations above the zero terminal field, and a gradient.
The tower is additive, and a closed terminal shift moves the fine field by its scaled mean and a
gradient (`exists_towerField_add_dirConst_eq`).

* `LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_add_add`
* `LatticeGauge.Abelian.exists_towerField_zero_eq_lineLandauMinimizer_add_gradient`: the fine
  field of `A` with no fluctuation is `H_k A` up to a gradient (equal curvatures and equal
  `Q_k`-averages);
* `LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_lineLandauMinimizer`: the fine
  field above `A + c` is `L^{-k} c + H_k A + A_0(0, ζ) + ∇χ`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The fine field at a twisted terminal field**: for odd `L`,
`A_0(A + c, ζ) = L^{-k} c + A_0(A, 0) + A_0(0, ζ) + ∇χ` for a potential `χ`, at every depth,
terminal field `A`, constant `c` along the directions and fluctuations `ζ`. -/
theorem exists_towerField_add_dirConst_eq_add_add_add (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (c : ι → ℝ) (ζ : TowerFluct ι L N k) :
    ∃ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      towerField ι L k N (A + fun l ↦ c l.dir) ζ =
        (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir) +
          towerField ι L k N A 0 + towerField ι L k N 0 ζ + gradient (Pi.single · 1) χ := by
  obtain ⟨χ, hχ⟩ := exists_towerField_add_dirConst_eq hL k N A c ζ
  have h := towerField_add (L := L) k N A 0 0 ζ
  rw [add_zero, zero_add] at h
  refine ⟨χ, ?_⟩
  rw [hχ, h]
  abel

/-- **The tower without fluctuations is `H_k` up to a gradient**: for odd `L`,
`A_0(A, 0) = H_k A + ∇χ` for a potential `χ`, at every depth and terminal field. The two fields
have the same curvature (`curl_towerField_zero`) and the same `Q_k`-average `A`. -/
theorem exists_towerField_zero_eq_lineLandauMinimizer_add_gradient (hL : Odd L) (k N : ℕ)
    [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∃ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      towerField ι L k N A 0 = lineLandauMinimizer L N k A + gradient (Pi.single · 1) χ := by
  have hZ : curl (Pi.single · 1) (towerField ι L k N A 0 - lineLandauMinimizer L N k A) = 0 := by
    rw [map_sub, curl_towerField_zero hL, sub_self]
  have hQZ : iterLineAverage L N k (towerField ι L k N A 0 - lineLandauMinimizer L N k A) =
      0 := by
    rw [map_sub, iterLineAverage_towerField hL, iterLineAverage_lineLandauMinimizer, sub_self]
  obtain ⟨χ, -, hχ⟩ := exists_eq_gradient_of_curl_eq_zero_of_iterLineAverage_eq_zero k hZ hQZ
  exact ⟨χ, by rw [← hχ]; abel⟩

/-- **The fine field at a twisted terminal field, with the minimizer `H_k`**: for odd `L`,
`A_0(A + c, ζ) = L^{-k} c + H_k A + A_0(0, ζ) + ∇χ` for a potential `χ`, at every depth,
terminal field `A`, constant `c` along the directions and fluctuations `ζ`. -/
theorem exists_towerField_add_dirConst_eq_add_lineLandauMinimizer (hL : Odd L) (k N : ℕ)
    [NeZero N] (A : LatticeLink (ι → ZMod N) ι → ℝ) (c : ι → ℝ) (ζ : TowerFluct ι L N k) :
    ∃ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      towerField ι L k N (A + fun l ↦ c l.dir) ζ =
        (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir) +
          lineLandauMinimizer L N k A + towerField ι L k N 0 ζ + gradient (Pi.single · 1) χ := by
  obtain ⟨χ₁, h₁⟩ := exists_towerField_add_dirConst_eq_add_add_add hL k N A c ζ
  obtain ⟨χ₂, h₂⟩ := exists_towerField_zero_eq_lineLandauMinimizer_add_gradient hL k N A
  refine ⟨χ₁ + χ₂, ?_⟩
  rw [h₁, h₂, map_add]
  abel

end LatticeGauge.Abelian

/-- info:
'LatticeGauge.Abelian.exists_towerField_zero_eq_lineLandauMinimizer_add_gradient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_towerField_zero_eq_lineLandauMinimizer_add_gradient

/-- info:
'LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_lineLandauMinimizer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_lineLandauMinimizer

/-- info:
'LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_add_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_towerField_add_dirConst_eq_add_add_add
