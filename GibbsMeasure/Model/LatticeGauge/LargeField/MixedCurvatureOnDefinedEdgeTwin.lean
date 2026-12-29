/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOnDefinedEdge

/-!
# Example X and the twin of record of leaf #9

The twin of record of the leaf `exists_minimalOrbit_and_unique_criticalOrbit` (review RV111
A4, coordinator ruling 28 (2)) adds to the bond-form premise `MixedCurvatureSmallOnDefinedOf` the
existence of a configuration `W` on the torus carrying the data, with its mixed plaquettes of the
finest level within `ε₁` of `1` (CMP 99a p. 77: the class is a set of configurations on the
torus). On the data of Example X that premise FAILS once `2 ε₁ ≤ ‖w - 1‖`: Example X does not
refute the twin, it makes it vacuous exactly where the premise-only swap is false.

* `exists_edge_not_exists_mixedPlaquette_lt`: on the two-column domain of Example X, no `W` with
  the data of `V` on the bonds of `Λ_0` has every mixed plaquette of the finest level within `ε₁`
  of `1`, for `2 ε₁ ≤ ‖w - 1‖` (such a `W` would lie in `domainRegularSet` at the zero link
  observable, whose plaquettes are those meeting `Ω₀`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The added premise of the twin of record fails at Example X** (RV111 A4; coordinator ruling
28 (2)). At depth `0`, on the two-column domain sequence of Example X and its field `V`: for every
`ε₁` with `2 ε₁ ≤ ‖w - 1‖` there is NO field `W` equal to the data of `V` on the bonds of `Λ_0`
(`retainedBonds` at the finest level) whose mixed plaquettes of the finest level are all within
`ε₁` of `1`. -/
theorem exists_edge_not_exists_mixedPlaquette_lt {μ ν κ : ι} (hμν : μ < ν) (hνκ : ν < κ)
    {Mc : ℕ} (hMc : 1 ≤ Mc) (hN : 3 * Mc + 1 ≤ N) (ϱ : ℝ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)), IsDomainSequence L N 0 Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ∃ V : LevelField ι n L N 0,
        (∀ ε₁ : ℝ, 0 < ε₁ →
          MixedCurvatureSmallOnDefinedOf Ω ε₁ (fun i b ↦ mixedData Ω V i b A) A) ∧
        ∀ ε₁ : ℝ, 2 * ε₁ ≤ ‖(w : Matrix n n ℂ) - 1‖ → ¬ ∃ W : LevelField ι n L N 0,
          (∀ (b : LatticeLink (ι → ZMod (towerSize L N 0)) ι)
              (hb : b ∈ retainedBonds L N 0 Ω (Fin.last 0)),
            W b = mixedData Ω V (Fin.last 0) ⟨b, hb⟩ A) ∧
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
            IsMixedPlaquette Ω (Fin.last 0) p →
              ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
                Matrix n n ℂ) - 1‖ < ε₁ := by
  obtain ⟨Ω, hseq, -, hne, V, hdef, hemp⟩ :=
    exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet (L := L) hμν hνκ hMc hN ϱ
      A w
  refine ⟨Ω, hseq, hne, V, hdef, fun ε₁ hε ⟨W, hWd, hWp⟩ ↦ ?_⟩
  have hdata : (fun i b ↦ mixedData Ω W i b A) = (fun i b ↦ mixedData Ω V i b A) := by
    funext i b
    obtain rfl : i = Fin.last 0 := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    exact (finestAverage_self_apply_of_map W b.1 A).trans (hWd b.1 b.2)
  refine hemp (fun _ _ ↦ 0) (fun _ ↦ ε₁) (fun _ ↦ 1) hε W hdata ⟨fun p hp ↦ ?_, fun l _ ↦ ?_⟩
  · have hm : IsMixedPlaquette Ω (Fin.last 0) p := by
      unfold IsMixedPlaquette
      refine ⟨?_, Or.inl rfl⟩
      have himg : ∀ x : ι → ZMod (towerSize L N 0),
          x ∈ (Ω 0 : Set (ι → ZMod (towerSize L N 0))) →
          x ∈ (Ω (0 - 0)).image (towerIndex L N 0 0) := fun x hx ↦
        Finset.mem_image.2 ⟨x, hx, towerIndex_self x⟩
      rcases hp with h | h | h | h
      · exact Or.inl (himg _ h)
      · exact Or.inr (Or.inl (himg _ h))
      · exact Or.inr (Or.inr (Or.inl (himg _ h)))
      · exact Or.inr (Or.inr (Or.inr (himg _ h)))
    have hlay : plaquetteLayer (Pi.single · 1) 0 Ω p = 0 := by
      unfold plaquetteLayer Multiscale.layer
      simp only [Nat.findGreatest_zero, max_self]
    have hmap : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) W p) := by
      simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [hlay, hmap, Matrix.specialUnitaryGroup.coe_toUnitary,
      show levelSpacing L 0 = 1 by simp [levelSpacing], one_pow, mul_one]
    exact hWp p hm
  · rw [norm_zero]
    exact mul_pos one_pos (pow_pos (levelSpacing_pos (NeZero.pos L) _) 3)

end LatticeGauge.LargeField
