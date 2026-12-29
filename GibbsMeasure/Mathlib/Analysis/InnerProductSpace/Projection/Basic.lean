/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Frédéric Dupuis, Heather Macbeth, Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The orthogonal projection onto a complete subspace

`Submodule.starProjection_def`: the definition of `Submodule.starProjection` as a lemma.

## Provenance
Open Mathlib PR #45002 (Tjeerd Jan Heeringa, head `ab9bc08c`) adds this lemma to
`Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean`, after `Submodule.starProjection`;
restaged at its name and statement for the PR's `Mathlib/Analysis/InnerProductSpace/Polar.lean`
(`GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Polar`). Delete it when the PR lands.
-/

public section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace Submodule

lemma starProjection_def (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    U.starProjection = U.subtypeL ∘L U.orthogonalProjectionOnto :=
  rfl

end Submodule
