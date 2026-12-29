/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.Inverse

/-!
# Continuity of the intrinsic logarithm of `SU(2)` away from `-1`

On `SU(2) ∖ {-1}` the intrinsic logarithm (`Matrix.intrinsicLog`) is the principal argument
`Unitary.argSelfAdjoint` (`Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`), and such a matrix is
within `2` of `1` (`Matrix.specialUnitaryGroup.norm_sub_one_lt_two_fin_two`), where the principal
argument is continuous (`Unitary.continuousOn_argSelfAdjoint`). Hence:

* `Matrix.specialUnitaryGroup.continuousOn_intrinsicLog_fin_two`: the intrinsic logarithm of
  `SU(2)` is continuous on `SU(2) ∖ {-1}`, an open set
  (`Matrix.specialUnitaryGroup.isOpen_setOf_ne_neg_one`).

This is the continuity of the logarithm used in YM3_main.tex @5d883a6, proof of Proposition
I-3-55 (L1147–1149: "On the second, continuity follows from continuity of the intrinsic logarithm
away from `-1`").
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

/-- **`SU(n) ∖ {-1}` is open** (the complement of a closed point). -/
theorem isOpen_setOf_ne_neg_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {g : specialUnitaryGroup n ℂ | (g : Matrix n n ℂ) ≠ -1} :=
  (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl

/-- **The intrinsic logarithm of `SU(2)` is continuous away from `-1`** (YM3_main proof of I-3-55,
L1147–1149): there it is the principal argument (`intrinsicLog_eq_argSelfAdjoint_fin_two`), which
is continuous within `2` of `1` (`Unitary.continuousOn_argSelfAdjoint`), and every such matrix is
within `2` of `1` (`norm_sub_one_lt_two_fin_two`). -/
theorem continuousOn_intrinsicLog_fin_two :
    ContinuousOn (fun g : specialUnitaryGroup (Fin 2) ℂ ↦
      (intrinsicLog (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      {g | (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1} := by
  have hball : MapsTo (specialUnitaryGroup.toUnitary (n := Fin 2))
      {g | (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1} (Metric.ball 1 2) := fun g hg ↦ by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact norm_sub_one_lt_two_fin_two (u := specialUnitaryGroup.toUnitary g) g.2 hg
  have hA : ContinuousOn (fun g : specialUnitaryGroup (Fin 2) ℂ ↦
      ((Unitary.argSelfAdjoint (specialUnitaryGroup.toUnitary g) :
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))
      {g | (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1} :=
    continuous_subtype_val.comp_continuousOn (Unitary.continuousOn_argSelfAdjoint.comp
      specialUnitaryGroup.isEmbedding_toUnitary.continuous.continuousOn hball)
  refine hA.congr fun g hg ↦ ?_
  exact congrArg Subtype.val (intrinsicLog_eq_argSelfAdjoint_fin_two
    (u := specialUnitaryGroup.toUnitary g) g.2 hg)

end Matrix.specialUnitaryGroup
