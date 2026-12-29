/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Regroup

/-!
# Isometric compression of products of Hilbert–Schmidt maps

Extending a product of two Hilbert–Schmidt maps by an isometry and its adjoint
preserves its trace. The intermediate Hilbert space and all three bases may differ.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F G ι κ ν : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Extension by an isometry preserves the trace of a product of two Hilbert–Schmidt
maps, without requiring the isometry itself to be Hilbert–Schmidt. -/
theorem tsum_inner_isometry_comp_comp_adjoint
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (d : HilbertBasis ν 𝕜 G)
    (J : E →ₗᵢ[𝕜] F) (X : G →L[𝕜] E) (Y : E →L[𝕜] G)
    (hX : ∑' i, ‖X (d i)‖ₑ ^ 2 ≠ ∞) (hY : ∑' i, ‖Y (b i)‖ₑ ^ 2 ≠ ∞) :
    ∑' i, ⟪c i, (J.toContinuousLinearMap ∘L X ∘L Y ∘L
      adjoint J.toContinuousLinearMap) (c i)⟫_𝕜 =
        ∑' i, ⟪b i, (X ∘L Y) (b i)⟫_𝕜 := by
  let j := J.toContinuousLinearMap
  have hj : adjoint j ∘L j = ContinuousLinearMap.id 𝕜 E :=
    j.norm_map_iff_adjoint_comp_self.mp J.norm_map
  have hYj : ∑' i, ‖(Y ∘L adjoint j) (c i)‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hY)
      (tsum_enorm_apply_comp_sq_le Y (adjoint j) c b)
  have h := tsum_inner_comp_comp_apply_comm c b d j X (Y ∘L adjoint j) hX hYj
  simpa only [ContinuousLinearMap.comp_assoc, hj, ContinuousLinearMap.comp_id] using h

/-- Two isometric inclusions compress a rectangular magnetic sandwich whenever its
three bounded factors intertwine the corresponding inclusions. -/
theorem sandwich_comp_of_isometry_intertwine
    (J : E →ₗᵢ[𝕜] F) (K : G →ₗᵢ[𝕜] F)
    (R B U M : F →L[𝕜] F) (r b : E →L[𝕜] E) (u : G →L[𝕜] G) (m : G →L[𝕜] E)
    (hM : M = J.toContinuousLinearMap ∘L m ∘L adjoint K.toContinuousLinearMap)
    (hR : R ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L r)
    (hB : B ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L b)
    (hU : U ∘L K.toContinuousLinearMap = K.toContinuousLinearMap ∘L u) :
    R ∘L B ∘L R ∘L M ∘L U ∘L adjoint M =
      J.toContinuousLinearMap ∘L (r ∘L b ∘L r ∘L m ∘L u ∘L adjoint m) ∘L
        adjoint J.toContinuousLinearMap := by
  have hK : adjoint K.toContinuousLinearMap ∘L K.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 G :=
    K.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp K.norm_map
  have hMadj : adjoint M = K.toContinuousLinearMap ∘L adjoint m ∘L
      adjoint J.toContinuousLinearMap := by
    rw [hM, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]
  have hr (y) : R (J y) = J (r y) := DFunLike.congr_fun hR y
  have hb (y) : B (J y) = J (b y) := DFunLike.congr_fun hB y
  have hu (y) : U (K y) = K (u y) := DFunLike.congr_fun hU y
  have hk (y) : adjoint K.toContinuousLinearMap (K y) = y := DFunLike.congr_fun hK y
  ext y
  rw [comp_apply, comp_apply, comp_apply, comp_apply, comp_apply, hMadj]
  simp only [hM, comp_apply]
  change R (B (R (J (m (adjoint K.toContinuousLinearMap
    (U (K (adjoint m (adjoint J.toContinuousLinearMap y))))))))) =
      J (r (b (r (m (u (adjoint m (adjoint J.toContinuousLinearMap y)))))))
  rw [hu, hk, hr, hb, hr]

/-- A nonempty ordered product of isometric zero extensions is the zero extension
of the same ordered product. The empty product would instead be the ambient identity. -/
theorem list_prod_isometry_comp_adjoint (J : E →ₗᵢ[𝕜] F)
    (l : List (E →L[𝕜] E)) (hl : l ≠ []) :
    (l.map fun A ↦ J.toContinuousLinearMap ∘L A ∘L
      adjoint J.toContinuousLinearMap).prod =
        J.toContinuousLinearMap ∘L l.prod ∘L adjoint J.toContinuousLinearMap := by
  have hj : adjoint J.toContinuousLinearMap ∘L J.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 E :=
    J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map
  induction l with
  | nil => exact (hl rfl).elim
  | cons A l ih =>
    cases l with
    | nil => simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    | cons B l =>
      rw [List.map_cons, List.prod_cons, ih (by simp)]
      ext x
      exact congrArg (fun z ↦ J (A z))
        (DFunLike.congr_fun hj ((B :: l).prod (adjoint J.toContinuousLinearMap x)))

/-- Isometric zero extension preserves the trace of every ordered word containing
at least two Hilbert–Schmidt letters. The remaining letters need only be bounded. -/
theorem tsum_inner_list_prod_isometry_comp_adjoint
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (J : E →ₗᵢ[𝕜] F)
    (A B : E →L[𝕜] E) (l : List (E →L[𝕜] E))
    (hA : ∑' i, ‖A (b i)‖ₑ ^ 2 ≠ ∞) (hB : ∑' i, ‖B (b i)‖ₑ ^ 2 ≠ ∞) :
    ∑' i, ⟪c i, ((A :: B :: l).map fun W ↦ J.toContinuousLinearMap ∘L W ∘L
      adjoint J.toContinuousLinearMap).prod (c i)⟫_𝕜 =
        ∑' i, ⟪b i, (A :: B :: l).prod (b i)⟫_𝕜 := by
  rw [list_prod_isometry_comp_adjoint J _ (by simp)]
  have hY : ∑' i, ‖(B ∘L l.prod) (b i)‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hB)
      (tsum_enorm_apply_comp_sq_le B l.prod b b)
  exact tsum_inner_isometry_comp_comp_adjoint b c b J A (B ∘L l.prod) hA hY

/-- A finite ordered word of length at least two has the same trace after isometric
zero extension. Only its first two letters need to be Hilbert–Schmidt. -/
theorem tsum_inner_list_ofFn_prod_isometry_comp_adjoint
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (J : E →ₗᵢ[𝕜] F)
    {n : ℕ} (W : Fin (n + 2) → E →L[𝕜] E)
    (hW0 : ∑' j, ‖W 0 (b j)‖ₑ ^ 2 ≠ ∞)
    (hW1 : ∑' j, ‖W 1 (b j)‖ₑ ^ 2 ≠ ∞) :
    ∑' i, ⟪c i, (List.ofFn fun j ↦ J.toContinuousLinearMap ∘L W j ∘L
      adjoint J.toContinuousLinearMap).prod (c i)⟫_𝕜 =
        ∑' i, ⟪b i, (List.ofFn W).prod (b i)⟫_𝕜 := by
  have h := tsum_inner_list_prod_isometry_comp_adjoint b c J (W 0) (W 1)
    (List.ofFn fun i : Fin n ↦ W i.succ.succ) hW0 hW1
  simpa only [List.map_cons, List.map_ofFn, List.ofFn_succ, Fin.succ_zero_eq_one,
    Function.comp_def] using h

/-- Every positive power of an isometric zero extension is the zero extension
of the same power. The zeroth power would instead be the ambient identity. -/
theorem pow_isometry_comp_adjoint (J : E →ₗᵢ[𝕜] F) (A : E →L[𝕜] E) (n : ℕ) :
    (J.toContinuousLinearMap ∘L A ∘L adjoint J.toContinuousLinearMap) ^ (n + 1) =
      J.toContinuousLinearMap ∘L (A ^ (n + 1)) ∘L adjoint J.toContinuousLinearMap := by
  have hj (y : E) : adjoint J.toContinuousLinearMap (J y) = y :=
    DFunLike.congr_fun
      (J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map) y
  induction n with
  | zero => simp only [zero_add, pow_one]
  | succ n ih =>
    rw [pow_succ _ (n + 1), ih, pow_succ _ (n + 1)]
    ext x
    exact congrArg (fun y ↦ J ((A ^ (n + 1)) y))
      (hj (A (adjoint J.toContinuousLinearMap x)))

/-- Positive Gram powers of a rectangular operator commute with isometric
zero extension of its domain and codomain. -/
theorem adjoint_comp_pow_isometry_comp_adjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (J : E →ₗᵢ[𝕜] F) (K : G →ₗᵢ[𝕜] H) (T : E →L[𝕜] G) (n : ℕ) :
    let S := K.toContinuousLinearMap ∘L T ∘L adjoint J.toContinuousLinearMap
    (adjoint S ∘L S) ^ (n + 1) =
      J.toContinuousLinearMap ∘L ((adjoint T ∘L T) ^ (n + 1)) ∘L
        adjoint J.toContinuousLinearMap := by
  intro S
  have hk (y : G) : adjoint K.toContinuousLinearMap (K y) = y :=
    DFunLike.congr_fun
      (K.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp K.norm_map) y
  have hgram : adjoint S ∘L S =
      J.toContinuousLinearMap ∘L (adjoint T ∘L T) ∘L adjoint J.toContinuousLinearMap := by
    simp only [S, adjoint_comp, adjoint_adjoint]
    ext x
    exact congrArg (fun y ↦ J (adjoint T y))
      (hk (T (adjoint J.toContinuousLinearMap x)))
  exact (congrArg (fun A ↦ A ^ (n + 1)) hgram).trans
    (pow_isometry_comp_adjoint J (adjoint T ∘L T) n)

/-- All positive Schatten moments of a rectangular Hilbert–Schmidt map have
unchanged trace under separate isometric inclusions of its two boundary spaces. -/
theorem tsum_inner_adjoint_comp_pow_isometry_comp_adjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (d : HilbertBasis ν 𝕜 G)
    (J : E →ₗᵢ[𝕜] F) (K : G →ₗᵢ[𝕜] H) (T : E →L[𝕜] G)
    (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) (n : ℕ) :
    let S := K.toContinuousLinearMap ∘L T ∘L adjoint J.toContinuousLinearMap
    ∑' i, ⟪c i, ((adjoint S ∘L S) ^ (n + 1)) (c i)⟫_𝕜 =
      ∑' i, ⟪b i, ((adjoint T ∘L T) ^ (n + 1)) (b i)⟫_𝕜 := by
  intro S
  have hTa : ∑' i, ‖adjoint T (d i)‖ₑ ^ 2 ≠ ∞ := by
    rwa [← tsum_enorm_apply_sq_eq_adjoint T b d]
  have hY : ∑' i, ‖(T ∘L ((adjoint T ∘L T) ^ n)) (b i)‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hT)
      (tsum_enorm_apply_comp_sq_le T ((adjoint T ∘L T) ^ n) b b)
  have h := tsum_inner_isometry_comp_comp_adjoint b c d J (adjoint T)
    (T ∘L ((adjoint T ∘L T) ^ n)) hTa hY
  refine (congrArg (fun A : F →L[𝕜] F ↦ ∑' i, ⟪c i, A (c i)⟫_𝕜)
    (adjoint_comp_pow_isometry_comp_adjoint J K T n)).trans ?_
  simpa only [pow_succ', ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc] using h

end ContinuousLinearMap
