/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Regroup

/-!
# Traces in a transported Hilbert basis

A common unitary conjugation of a finite operator word cancels in the transported
basis. A scalar at each letter contributes its exact power. No summability premise
is needed because the diagonal series agree term by term.
-/

@[expose] public section

open scoped InnerProductSpace

/-- The existing basis constructor transports basis vectors along a linear isometry. -/
theorem HilbertBasis.ofRepr_symm_trans_apply
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : HilbertBasis ι 𝕜 E) (V : E ≃ₗᵢ[𝕜] F) (i : ι) :
    (HilbertBasis.ofRepr (V.symm.trans b.repr)) i = V (b i) := rfl

namespace ContinuousLinearMap

/-- Transporting the basis cancels the common conjugation of every letter, retaining
all scalar factors. The letters need agree only on the list. This identity also applies
before trace summability is established. -/
theorem tsum_inner_prod_smul_conj
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (b : HilbertBasis ι 𝕜 E) (V : E ≃ₗᵢ[𝕜] F) (z : 𝕜)
    {α : Type*} (l : List α) (A : α → E →L[𝕜] E)
    (D : α → F →L[𝕜] F) (hD : ∀ a ∈ l, D a = z • V.conjStarAlgEquiv (A a)) :
    (∑' i, ⟪V (b i), (l.map D).prod (V (b i))⟫_𝕜) =
        z ^ l.length * ∑' i, ⟪b i, (l.map A).prod (b i)⟫_𝕜 := by
  have hmap : l.map D = l.map fun a ↦ z • V.conjStarAlgEquiv (A a) :=
    List.map_congr_left hD
  rw [hmap]
  clear hD hmap
  have hp : (l.map fun a ↦ z • V.conjStarAlgEquiv (A a)).prod =
      z ^ l.length • V.conjStarAlgEquiv ((l.map A).prod) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, map_mul,
        smul_mul_smul_comm, pow_succ']
  rw [hp]
  simp only [_root_.smul_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, inner_smul_right, LinearIsometryEquiv.inner_map_map]
  exact tsum_mul_left

end ContinuousLinearMap
