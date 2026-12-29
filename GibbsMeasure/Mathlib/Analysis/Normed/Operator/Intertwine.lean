/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Intertwining ordered products of continuous linear maps

A common intertwiner of two families also intertwines their ordered products.
The domain and codomain may differ, and no inverse or isometry is needed.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A common intertwiner passes through every ordered product of two operator families. -/
theorem list_prod_comp_of_intertwine (A : α → F →L[𝕜] F) (B : α → E →L[𝕜] E)
    (J : E →L[𝕜] F) (h : ∀ a, A a ∘L J = J ∘L B a) (l : List α) :
    (l.map A).prod ∘L J = J ∘L (l.map B).prod := by
  induction l with
  | nil => ext x; rfl
  | cons a l ih =>
    ext x
    change A a ((l.map A).prod (J x)) = J (B a ((l.map B).prod x))
    exact (congrArg (A a) (DFunLike.congr_fun ih x)).trans
      (DFunLike.congr_fun (h a) ((l.map B).prod x))

end ContinuousLinearMap
