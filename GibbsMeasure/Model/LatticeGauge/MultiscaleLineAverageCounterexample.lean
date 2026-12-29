/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverage

/-!
# A non-source reading of the bond set of CMP 99 (3.16) is not gauge invariant

T. Bałaban, CMP 99 (1985), 389, (3.16) sums the averaging term over the bonds `b ∈ Λ_j`;
CMP 96 (1984), 223, p. 224, (2.3) defines `Λ_j` for sets of sites and of bonds, and the source set
is the carrier's `IsLevelBond`. An earlier reading of ours took instead the bonds of the lattice of
blocks of side `L ^ j` with an end block of layer `j` (`IsPrintedLevelBond`, not the source set).
This file refutes only that non-source reading; it is not a defect of Bałaban's papers. At an
interface this set contains
bonds into blocks lying inside a cell of layer `j + 1`, and the averaging energy over it
(`printedLineAverageEnergy`) is **not** invariant under the gauge transformations `N(Q')` of
CMP 96 (2.7), which the variational problem (2.5)–(2.7) requires.

**Counterexample** (`printedLineAverageEnergy_circle_ne`). On the circle `ℤ/4` (`ι = Fin 1`)
with `L = 2`, `k = 1` and `Ω 1 = {2, 3}` (`circleDomains`, a multiscale geometry by
`isMultiscaleGeometry_circleDomains`), the gauge function `w = δ₂ - δ₃` (`circleGauge`) has
vanishing cell sums (`sum_euclideanField_circleGauge`), but at `U = 1` the energy over that set of
its gradient is positive, while that of `0` vanishes: the level-`0` bond from the site `1` (layer
`0`) to the site `2`, inside the block `{2, 3}` of layer `1`, is in that set, and the line sum of
`D w` on it is `w(2) - w(1) = 1`.

The source's and the carrier's energy `lineAverageEnergy` keeps the bonds between blocks of
layers `≤ j` (`isLevelBond_iff`) and is invariant (`lineAverageEnergy_one_add_gradient`); the two
agree off the interfaces (`lineAverageEnergy_eq_printedLineAverageEnergy`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-- The sites of the circle `ℤ/4`, as fields on `Fin 1`. -/
def circleSite (t : ZMod 4) : Fin 1 → ZMod 4 := fun _ ↦ t

/-- **Two layers on the circle `ℤ/4`** with `L = 2`, `k = 1`: `Ω 1 = {2, 3}` (one block of side
`2`), the sites `0, 1` of layer `0`. -/
def circleDomains (j : ℕ) : Finset (Fin 1 → ZMod 4) :=
  if j = 1 then {circleSite 2, circleSite 3} else univ

theorem isMultiscaleGeometry_circleDomains : IsMultiscaleGeometry 2 1 circleDomains := by
  refine ⟨by norm_num, by norm_num, fun j h1 h2 ↦ absurd h2 (by omega), ?_⟩
  intro j hj1 hj2
  obtain rfl : j = 1 := by omega
  decide

theorem layer_circleSite_one : layer 1 circleDomains (circleSite 1) = 0 := by
  decide

theorem layer_circleSite_two : layer 1 circleDomains (circleSite 2) = 1 := by
  decide

/-- The gauge function `w = δ₂ - δ₃` on the circle: its cell sums vanish. -/
noncomputable def circleGauge : (Fin 1 → ZMod 4) × Fin 1 → ℂ :=
  fun x ↦ if x.1 = circleSite 2 then 1 else if x.1 = circleSite 3 then -1 else 0

theorem layerCorner_circleSite_three :
    layerCorner 2 1 circleDomains (circleSite 3) = circleSite 2 := by
  decide

theorem layerCorner_circleSite_two :
    layerCorner 2 1 circleDomains (circleSite 2) = circleSite 2 := by
  decide

/-- **`w = δ₂ - δ₃` lies in `N(Q')`**: every cell sum vanishes. -/
theorem sum_euclideanField_circleGauge (c : Fin 1 → ZMod 4) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner 2 1 circleDomains x = c),
      euclideanField circleGauge x = 0 := by
  have h23 : circleSite 2 ≠ circleSite 3 := by decide
  by_cases hc : c = circleSite 2
  · subst hc
    have hs : univ.filter (fun x ↦ layerCorner 2 1 circleDomains x = circleSite 2) =
        {circleSite 2, circleSite 3} := by decide
    rw [hs, sum_pair h23]
    ext i
    simp [euclideanField, circleGauge, h23.symm]
  · refine sum_eq_zero fun x hx ↦ ?_
    have hx' := (mem_filter.1 hx).2
    have h2 : x ≠ circleSite 2 := fun h ↦ hc (by rw [← hx', h, layerCorner_circleSite_two])
    have h3 : x ≠ circleSite 3 := fun h ↦ hc (by rw [← hx', h, layerCorner_circleSite_three])
    ext i
    simp [euclideanField, circleGauge, h2, h3]

omit [Fintype ι] [DecidableEq ι] in
/-- The blocks of side `1` are the sites. -/
theorem blockCorner_zero {n : ℕ} [NeZero n] (L : ℕ) (x : ι → ZMod n) : blockCorner L 0 x = x := by
  funext μ
  simp [blockCorner]

theorem filter_blockCorner_zero_eq {n : ℕ} [NeZero n] (L : ℕ) (y : ι → ZMod n) :
    univ.filter (fun x ↦ blockCorner L 0 x = y) = {y} := by
  ext x
  simp [blockCorner_zero]

/-- The step `1 → 2` of the circle. -/
theorem circleSite_one_add :
    circleSite 1 + (2 ^ 0) • (Pi.single (0 : Fin 1) 1 : Fin 1 → ZMod 4) = circleSite 2 := by
  funext i
  rw [Subsingleton.elim i 0]
  simp only [circleSite, Pi.add_apply, Pi.single_eq_same, pow_zero, one_smul]
  decide

theorem printedLineAverageEnergy_zero {a : ℝ} :
    printedLineAverageEnergy (κ := Fin 1) univ [0] 2 1 circleDomains 1 a 0 = 0 := by
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun y _ ↦ sum_eq_zero fun μ _ ↦ ?_
  have : levelLineSum [0] 2 j 1 (0 : ((Fin 1 → ZMod 4) × Fin 1) × Fin 1 → ℂ) y μ = 0 := by
    simp only [levelLineSum]
    refine sum_eq_zero fun x _ ↦ sum_eq_zero fun t _ ↦ ?_
    have : euclideanField (0 : ((Fin 1 → ZMod 4) × Fin 1) × Fin 1 → ℂ)
        (x + t • (Pi.single μ 1 : Fin 1 → ZMod 4), μ) = 0 := by ext; rfl
    rw [this, map_zero]
  split_ifs <;> simp [this]

/-- The level-`0` bond from the site `1` to the site `2` is printed. -/
theorem isPrintedLevelBond_circle :
    IsPrintedLevelBond univ 2 1 circleDomains 0 (circleSite 1) (0 : Fin 1) :=
  ⟨blockCorner_zero _ _, Or.inl layer_circleSite_one, Or.inl (mem_univ _)⟩

/-- The line sum of `D w` on the bond `1 → 2` is `w(2) - w(1)`. -/
theorem levelLineSum_circle :
    levelLineSum [0] 2 0 1 (torusDiffMatrix 1 *ᵥ circleGauge) (circleSite 1) 0 =
      euclideanField circleGauge (circleSite 2) - euclideanField circleGauge (circleSite 1) := by
  rw [levelLineSum_one_torusDiffMatrix_mulVec [0] (by norm_num) (by norm_num), levelBlockSum_one,
    levelBlockSum_one, circleSite_one_add, filter_blockCorner_zero_eq,
    filter_blockCorner_zero_eq, sum_singleton, sum_singleton]

theorem norm_levelLineSum_circle :
    ‖levelLineSum [0] 2 0 1 (torusDiffMatrix 1 *ᵥ circleGauge) (circleSite 1) 0‖ = 1 := by
  rw [levelLineSum_circle]
  have h12 : circleSite 1 ≠ circleSite 2 := fun h ↦ absurd (congrFun h 0) (by decide)
  have h13 : circleSite 1 ≠ circleSite 3 := fun h ↦ absurd (congrFun h 0) (by decide)
  have hv : euclideanField circleGauge (circleSite 2) -
      euclideanField circleGauge (circleSite 1) = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    simp [euclideanField, circleGauge, h12, h13]
  rw [hv]
  simp

/-- **The printed energy of `D w` is positive**: the term of the bond `1 → 2` alone is `a`. -/
theorem printedLineAverageEnergy_circle_pos {a : ℝ} (ha : 0 < a) :
    0 < printedLineAverageEnergy (κ := Fin 1) univ [0] 2 1 circleDomains 1 a
      (torusDiffMatrix 1 *ᵥ circleGauge) := by
  set F : ℕ → (Fin 1 → ZMod 4) → Fin 1 → ℝ := fun j y μ ↦
    if IsPrintedLevelBond univ 2 1 circleDomains j y μ then
      levelBondWeight (Fintype.card (Fin 1)) 2 j a *
        ‖levelLineSum [0] 2 j 1 (torusDiffMatrix 1 *ᵥ circleGauge) y μ‖ ^ 2 else 0 with hF
  have hnn : ∀ j y μ, 0 ≤ F j y μ := by
    intro j y μ
    simp only [hF]
    split_ifs
    · exact mul_nonneg (div_nonneg ha.le (by positivity)) (by positivity)
    · exact le_rfl
  have hpos : 0 < F 0 (circleSite 1) 0 := by
    simp only [hF, ite_eq_left isPrintedLevelBond_circle, norm_levelLineSum_circle]
    simp [levelBondWeight, ha]
  have hsum : printedLineAverageEnergy (κ := Fin 1) univ [0] 2 1 circleDomains 1 a
      (torusDiffMatrix 1 *ᵥ circleGauge) = ∑ j ∈ range (1 + 1), ∑ y, ∑ μ, F j y μ := rfl
  rw [hsum]
  refine lt_of_lt_of_le hpos ?_
  refine (single_le_sum (fun μ _ ↦ hnn 0 (circleSite 1) μ) (mem_univ (0 : Fin 1))).trans ?_
  refine (single_le_sum (f := fun y ↦ ∑ μ, F 0 y μ) (fun y _ ↦ sum_nonneg fun μ _ ↦ hnn 0 y μ)
    (mem_univ (circleSite 1))).trans ?_
  exact single_le_sum (f := fun j ↦ ∑ y, ∑ μ, F j y μ)
    (fun j _ ↦ sum_nonneg fun y _ ↦ sum_nonneg fun μ _ ↦ hnn j y μ) (by simp)

/-- **The printed bond set of CMP 99 (3.16) breaks the gauge invariance of CMP 96 (2.7)**: on the
circle `ℤ/4` with two layers (`circleDomains`), the gauge function `w = δ₂ - δ₃` has vanishing cell
sums (`sum_euclideanField_circleGauge`), but the printed energy of its gradient is positive, while
that of `0` vanishes. `lineAverageEnergy` is invariant (`lineAverageEnergy_one_add_gradient`). -/
theorem printedLineAverageEnergy_circle_ne {a : ℝ} (ha : 0 < a) :
    printedLineAverageEnergy (κ := Fin 1) univ [0] 2 1 circleDomains 1 a
        (0 + torusDiffMatrix 1 *ᵥ circleGauge) ≠
      printedLineAverageEnergy (κ := Fin 1) univ [0] 2 1 circleDomains 1 a 0 := by
  rw [printedLineAverageEnergy_zero, zero_add]
  exact (printedLineAverageEnergy_circle_pos ha).ne'

end LatticeGauge.Multiscale
