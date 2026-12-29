/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Continuous endomorphisms act boundedly by application

The endomorphisms `E →L[𝕜] E` act on `E` by application (`ContinuousLinearMap.applyModule`);
the operator norm bounds this action, `‖f x‖ ≤ ‖f‖ ‖x‖` (`ContinuousLinearMap.le_opNorm`), so it
is a bounded scalar action (`ContinuousLinearMap.applyIsBoundedSMul`). This is what lets
operator-valued kernels act on vector-valued fields with the norms of the scalar case
(`Matrix.measuredApply`).
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Application is a bounded action** of the continuous endomorphisms with the operator
norm: `‖f • x‖ = ‖f x‖ ≤ ‖f‖ ‖x‖`. -/
instance applyIsBoundedSMul : IsBoundedSMul (E →L[𝕜] E) E :=
  IsBoundedSMul.of_norm_smul_le fun f x ↦ f.le_opNorm x

end ContinuousLinearMap
