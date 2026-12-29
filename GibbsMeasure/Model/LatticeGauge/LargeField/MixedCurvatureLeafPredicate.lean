/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOnDefined

/-!
# The finding on (7) at the predicate of the leaf

T. Bałaban, CMP 102 (1985), 277–309, (7) on p. 278, read at the predicate
`MixedCurvatureSmall` and the data `mixedData` (default maps: the double-contour average (0.4) of
CMP 109) of the lgt leaf `exists_minimalOrbit_and_unique_criticalOrbit` (CMP 102b Theorem 1),
whose premise is `MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ`. The bridge from the objects
of the counterexample (`mixedHolonomyOf`, `MixedCurvatureSmallOf` at the maps `A`) to the leaf's
is `mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap` (`rfl` at the (0.4) maps).

* `exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall`: at every cube side, every
  separation, every depth and every truncation, a domain sequence whose first domain is a cube
  (not the torus) carries flat data (of a pure gauge field) that satisfy the reading
  `MixedCurvatureSmallOnDefinedOf` of (7) at the (0.4) maps at every `ε₁ > 0` and violate the
  leaf's premise at every `ε₁ ≤ ‖w - 1‖`. At a proper first domain the leaf's premise is (7) for
  the data extended by the unit field off `Ω₀` (not gauge invariant outside `Ω₀`); the leaf is
  proved there too (`exists_minimal_and_unique_critical_of_mixedCurvatureSmall`,
  `…LargeField.VariationalTheorem`).
* `exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall_two` (`SU(2)`, every
  `ε₁ ≤ 2`) and `not_forall_mixedCurvatureSmall_mixedData_of_flat` (the `¬ ∀` form).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero L] [NeZero N] in
/-- **A sequence empty beyond its first domain is its own truncation.** -/
theorem truncatedDomains_eq_self_of_forall_eq_empty
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : ∀ j, 1 ≤ j → Ω j = ∅) (k : ℕ) :
    truncatedDomains Ω k = Ω := by
  funext j
  unfold truncatedDomains
  split_ifs with h
  · rfl
  · exact (hΩ j (by omega)).symm

/-- **The leaf's premise is not the print's (7) at a proper first domain** (CMP 102b (1985) (7)
with its explanation, Introduction p. 278; the premise `MixedCurvatureSmall` of the lgt leaf
`exists_minimalOrbit_and_unique_criticalOrbit`, read at the data `mixedData` with their default
maps, the double-contour average (0.4) of CMP 109). At every depth `K`, block factor `L`, cube
side `1 ≤ Mc` below the side of the finest torus, separation `ϱ` and truncation `k`, the sequence
with `Ω₀` the cube of side `Mc` at the origin and `Ω_j = ∅` for `j ≥ 1` is a domain sequence whose
first domain is not the torus, and for every `w ∈ SU(n)` there is a flat field `V` (a pure gauge:
every plaquette holonomy is `1`) whose data after `k` steps satisfy the reading
`MixedCurvatureSmallOnDefinedOf` of (7) (at the (0.4) maps) at every `ε₁ > 0` and violate
`MixedCurvatureSmall` at every `ε₁ ≤ ‖w - 1‖`. The leaf's domain sequences are those of big-block
side `Mc = L ^ m₁` and separation `L ^ r L ^ m₁`: this applies there whenever
`L ^ m₁ < towerSize L N K`. Proof: r34's value lemma `exists_mixedHolonomyOf_mixedData_eq_of_flat`
at the (0.4) maps on the truncated sequence, read through the bridge
`mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap` (`rfl`). -/
theorem exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall {Mc : ℕ} {μ ν : ι}
    (hμν : μ < ν) (hMc : 1 ≤ Mc) (hMcT : Mc < towerSize L N K) (ϱ : ℝ) (k : ℕ)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ∃ V : LevelField ι n L N K,
        (∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1) ∧
        (∀ ε₁ : ℝ, 0 < ε₁ → MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω k) ε₁
          (fun i b ↦ mixedData (truncatedDomains Ω k) V i b)
          (fun j (W : LevelField ι n L N (j + 1)) ↦
            torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W)) ∧
        ∀ ε₁ : ℝ, ε₁ ≤ ‖(w : Matrix n n ℂ) - 1‖ →
          ¬ MixedCurvatureSmall (truncatedDomains Ω k) ε₁
            (fun i b ↦ mixedData (truncatedDomains Ω k) V i b) := by
  obtain ⟨Ω, hΩe, hΩ0⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)),
      (∀ j, 1 ≤ j → Ω j = ∅) ∧ Ω 0 = univ.filter fun x ↦ ∀ κ, (x κ).val / Mc = 0 :=
    ⟨fun j ↦ if j = 0 then univ.filter fun x ↦ ∀ κ, (x κ).val / Mc = 0 else ∅,
      fun j hj ↦ by simp [show j ≠ 0 by omega], by simp⟩
  have htr := truncatedDomains_eq_self_of_forall_eq_empty hΩe k
  have hΩk : ∀ j, 1 ≤ j → truncatedDomains Ω k j = ∅ := fun j hj ↦ by
    rw [htr]
    exact hΩe j hj
  have hΩk0 : truncatedDomains Ω k 0 = univ.filter fun x ↦ ∀ κ, (x κ).val / Mc = 0 := by
    rw [htr]
    exact hΩ0
  obtain ⟨hseq, hne, -⟩ := not_forall_mixedCurvatureSmallOf_mixedData_of_flat hμν hMc hMcT ϱ hΩe
    hΩ0 (fun j (W : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W) w le_rfl
  obtain ⟨V, hflat, p, hp, hval, hdef⟩ := exists_mixedHolonomyOf_mixedData_eq_of_flat hμν hMc
    hMcT hΩk hΩk0 (fun j (W : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W) w
  refine ⟨Ω, hseq, hne, V, hflat, hdef, fun ε₁ hε₁ h ↦ ?_⟩
  have key : mixedHolonomy (truncatedDomains Ω k)
      (fun i b ↦ mixedData (truncatedDomains Ω k) V i b) (Fin.last K) p = w := hval
  have h' := h (Fin.last K) p hp
  rw [key] at h'
  linarith

/-- **The finding at the leaf's predicate in `SU(2)`** (`w = -1`, the leaf's `n = Fin 2` in the
lgt consumer): the flat data of `exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall`
satisfy the reading `MixedCurvatureSmallOnDefinedOf` of (7) at every `ε₁ > 0` and violate
`MixedCurvatureSmall` at every
`ε₁ ≤ 2`. -/
theorem exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall_two {Mc : ℕ}
    {μ ν : ι} (hμν : μ < ν) (hMc : 1 ≤ Mc) (hMcT : Mc < towerSize L N K) (ϱ : ℝ) (k : ℕ) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ∃ V : LevelField ι (Fin 2) L N K,
        (∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1) ∧
        (∀ ε₁ : ℝ, 0 < ε₁ → MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω k) ε₁
          (fun i b ↦ mixedData (truncatedDomains Ω k) V i b)
          (fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦
            torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W)) ∧
        ∀ ε₁ : ℝ, ε₁ ≤ 2 →
          ¬ MixedCurvatureSmall (truncatedDomains Ω k) ε₁
            (fun i b ↦ mixedData (truncatedDomains Ω k) V i b) := by
  obtain ⟨w, hw⟩ := Matrix.specialUnitaryGroup.exists_two_le_norm_sub_one
  obtain ⟨Ω, h1, h2, V, h3, h4, h5⟩ :=
    exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall hμν hMc hMcT ϱ k w
  exact ⟨Ω, h1, h2, V, h3, h4, fun ε₁ hε₁ ↦ h5 ε₁ (hε₁.trans hw)⟩

/-- **The `¬ ∀` form at the leaf's predicate**: on the cube domain sequence of
`exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall`, it is false that every flat
field has data with `MixedCurvatureSmall` after `k` steps at `ε₁ ≤ ‖w - 1‖`. -/
theorem not_forall_mixedCurvatureSmall_mixedData_of_flat {Mc : ℕ} {μ ν : ι} (hμν : μ < ν)
    (hMc : 1 ≤ Mc) (hMcT : Mc < towerSize L N K) (ϱ : ℝ) (k : ℕ)
    (w : Matrix.specialUnitaryGroup n ℂ) {ε₁ : ℝ} (hε₁ : ε₁ ≤ ‖(w : Matrix n n ℂ) - 1‖) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ¬ ∀ V : LevelField ι n L N K,
        (∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1) →
          MixedCurvatureSmall (truncatedDomains Ω k) ε₁
            (fun i b ↦ mixedData (truncatedDomains Ω k) V i b) := by
  obtain ⟨Ω, h1, h2, V, h3, -, h5⟩ :=
    exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall hμν hMc hMcT ϱ k w
  exact ⟨Ω, h1, h2, fun H ↦ h5 ε₁ hε₁ (H V h3)⟩

end LatticeGauge.LargeField
