/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Torus
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Extraction

/-!
# Polymer geometry with the constants of the extraction step

The polymers of [RN1, App. B] are wall-connected sets of the cubes of the torus `(ℤ/N)³`, and
their linear size `d_M(X)` is the torus tree length `EuclideanSpace.torusTreeLength`
(`AbelianGauge.Polymer.size`). With the constants `c_X = 54`, `κ₀ = 54 log 72`,
`K₀ = e^{κ₀}/36` of [RN1]:

* `size_le_card_sub_one`, `card_le_sizeConst_mul` ([RN1, eq:polymer-size-tree]).
-/

@[expose] public section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge.Polymer

/-- The size constant `c_X = 54` of [RN1, App. B]. -/
def sizeConst : ℝ := 54

/-- The decay threshold `κ₀ = 54 log 72` of [RN1, App. B]. -/
noncomputable def decay₀ : ℝ := 54 * Real.log 72

/-- The polymer-count constant `K₀ = e^{κ₀} / 36` of [RN1, App. B]. -/
noncomputable def count₀ : ℝ := Real.exp decay₀ / 36

variable {N : ℕ}

/-- The wall graph of the cubes of the torus `(ℤ/N)³`. -/
abbrev wallGraph (N : ℕ) : SimpleGraph (Fin 3 → ZMod N) :=
  addCayley (Set.range fun i : Fin 3 => Pi.single i (1 : ZMod N))

/-- **The linear size** `d_M(X)` of a set of cubes of the torus, in units of the cube side: the
torus tree length (`EuclideanSpace.torusTreeLength`). -/
noncomputable def size (N : ℕ) (X : Finset (Fin 3 → ZMod N)) : ℝ :=
  (torusTreeLength N X).toReal

theorem size_nonneg (X : Finset (Fin 3 → ZMod N)) : 0 ≤ size N X :=
  ENNReal.toReal_nonneg

/-- **`d_M(X) ≤ |X|_M - 1`** for a wall-connected polymer ([RN1, eq:polymer-size-tree]). -/
theorem size_le_card_sub_one {X : Finset (Fin 3 → ZMod N)}
    (hX : ((wallGraph N).induce (X : Set (Fin 3 → ZMod N))).Connected) :
    size N X ≤ X.card - 1 := by
  have h := torusTreeLength_add_one_le_card hX
  have htop : torusTreeLength N X ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card) (le_self_add.trans h)
  have h' := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rw [ENNReal.toReal_add htop ENNReal.one_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_one] at h'
  rw [size]
  linarith

/-- **`|X|_M ≤ c_X (d_M(X) + 1)`** for a wall-connected polymer ([RN1, eq:polymer-size-tree]),
from `|X|_M ≤ 3³ (d_M(X) + 1)`. -/
theorem card_le_sizeConst_mul {X : Finset (Fin 3 → ZMod N)}
    (hX : ((wallGraph N).induce (X : Set (Fin 3 → ZMod N))).Connected) :
    (X.card : ℝ) ≤ sizeConst * (size N X + 1) := by
  have h := card_le_three_pow_mul_toReal_torusTreeLength_add_one hX
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [sizeConst, size]
  have := ENNReal.toReal_nonneg (a := torusTreeLength N X)
  nlinarith

end AbelianGauge.Polymer
