/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabFold
public import GibbsMeasure.Specification.ReflectionPositivity.SlabTransfer

/-!
# Layers of slabs: the fold identity, the slab Hölder inequality and cell arrays

A slab of height `h'` between two mirrors is cut into `H` slabs, and `m + 2 = (2M + 2) H` slabs
of a time cycle are grouped into `2M + 2` layers (`layerSlab`, `slabLayer`,
`list_prod_ofFn_layerSlab`). The slab trace formula then reads
`∫ tr ∏ⱼ ∏ₗ G_{j l}(D_{j l}) = Tr ∏ⱼ Yⱼ` with the layer operators `Yⱼ = ∏ₗ 𝔖[G_{j l}]`
(`integral_trace_layer_eq_tsum_inner_slabOp`). The fold of a layer carries its slabs on the odd
layers and the reflected slabs in the reverse order on the even layers (`foldLayer`); its layer
operators are `Y⋆` and `Y` (`list_prod_ofFn_slabOp_foldLayer`), so its partition function is
`Tr (Y⋆ Y)^{M+1}` (`integral_trace_foldLayer_eq`, [LP] `eq:slab-fold-holder`, first identity).
The layer operators are Hilbert–Schmidt as products of Hilbert–Schmidt operators, and the trace
Hölder inequality with equal exponents gives the slab Hölder inequality for layers
`|Z[𝔊]|^{2M+2} ≤ ∏ᵢ |Z[fold 𝔊ᵢ]|` (`norm_integral_trace_layer_pow_le_prod_foldLayer`,
[LP] `eq:slab-fold-holder`, second identity). Layers of one-step slabs need no slab kernels of
thicker slabs: the slab operators of the steps compose.

For a functional with such a layered slab-trace representation in which copies of a layer carry
the folds of its layer integrands, this is the one-direction comparison of the chessboard
iteration (`norm_pow_le_prod_of_eq_integral_trace_layer`); for cell arrays it is the hypothesis of
`MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_cellFold` in one direction
(`norm_pow_le_prod_layerCopy`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-trace`, Proposition `prop:slab-fold-holder`, Proposition
  `thm:slab-chessboard` (the one-direction step of its proof).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The adjoint of an ordered product is the ordered product of the adjoints in the reverse
order. -/
theorem adjoint_list_prod_ofFn : ∀ {H : ℕ} (A : Fin H → E →L[ℂ] E),
    adjoint (List.ofFn A).prod = (List.ofFn fun l ↦ adjoint (A l.rev)).prod
  | 0, A => by simp [one_def, adjoint_id]
  | H + 1, A => by
    rw [List.ofFn_succ, List.prod_cons, mul_def, adjoint_comp, adjoint_list_prod_ofFn,
      List.ofFn_succ', List.prod_concat, mul_def]
    simp only [Fin.rev_castSucc, Fin.rev_last]

end ContinuousLinearMap

namespace AbelianGauge

/-! ### Layers of slabs: the fold identity and the slab Hölder inequality -/

section Layer

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ} {m L M H : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **The fold of a layer** of `H` slabs over `2M + 2` layers: on the even layers the reflected
slabs in the reverse order, on the odd layers the slabs ([LP] `prop:slab-fold-holder`, a slab of
height `h'` cut into `H` slabs). -/
def foldLayer (G : Fin H → SlabData e' r L → Matrix J J ℂ) (j : Fin (2 * M + 2)) (l : Fin H) :
    SlabData e' r L → Matrix J J ℂ :=
  if (j : ℕ) % 2 = 0 then reflectIntegrand (G l.rev) else G l

/-- **The slab `l` of the layer `j`** of `(2M + 2) H = m + 2` slabs, in the trace order. -/
def layerSlab (hm : m + 2 = (2 * M + 2) * H) (j : Fin (2 * M + 2)) (l : Fin H) : Fin (m + 2) :=
  Fin.cast hm.symm (finProdFinEquiv (j, l))

/-- **The layer and the slab in it** of a slab of `(2M + 2) H = m + 2` slabs. -/
def slabLayer (hm : m + 2 = (2 * M + 2) * H) (i : Fin (m + 2)) : Fin (2 * M + 2) × Fin H :=
  finProdFinEquiv.symm (Fin.cast hm i)

@[simp]
theorem slabLayer_layerSlab (hm : m + 2 = (2 * M + 2) * H) (j : Fin (2 * M + 2)) (l : Fin H) :
    slabLayer hm (layerSlab hm j l) = (j, l) := by
  simp [slabLayer, layerSlab]

/-- An ordered product over `(2M + 2) H = m + 2` slabs is the ordered product over the layers of
the ordered products over their slabs. -/
theorem list_prod_ofFn_layerSlab {α : Type*} [Monoid α] (hm : m + 2 = (2 * M + 2) * H)
    (f : Fin (m + 2) → α) :
    (List.ofFn f).prod =
      (List.ofFn fun j ↦ (List.ofFn fun l ↦ f (layerSlab hm j l)).prod).prod := by
  rw [List.ofFn_congr hm, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun j ↦ ?_))
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun l ↦ congrArg f (Fin.ext ?_)))
  simp only [layerSlab, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

/-- **The slab trace formula in layers** ([LP] `eq:slab-trace`, the slabs grouped into
`2M + 2` layers of `H` slabs): with `G j l` the integrand of the slab `l` of the layer `j`,

`∫ tr ∏ⱼ ∏ₗ G_{j l}(D_{j l}) = Tr ∏ⱼ ∏ₗ 𝔖[G_{j l}]`. -/
theorem integral_trace_layer_eq_tsum_inner_slabOp (hr : 0 < r) (hm : m + 2 = (2 * M + 2) * H)
    {e : Fin (m + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (m + 2) j, Fin.last L) + τ = e (j, 0))
    {G : Fin (2 * M + 2) → Fin H → SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ j l i i', Measurable fun D ↦ G j l D i i')
    (h2 : ∀ j l, ∫⁻ p, slabAbsKernel (G j l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r 1 J))) :
    ∫ c, Matrix.trace (List.ofFn fun j ↦ (List.ofFn fun l ↦
        G j l (restrictSlab τ e' r e (layerSlab hm j l) (sliceData τ e' r c))).prod).prod =
      ∑' k, ⟪b k, (List.ofFn fun j ↦ (List.ofFn fun l ↦ slabOp (G j l)).prod).prod (b k)⟫_ℂ := by
  have h := integral_trace_eq_tsum_inner_slabOp (G := fun i ↦ G (slabLayer hm i).1
    (slabLayer hm i).2) hr he₁ he₂ (fun i ↦ hG _ _) (fun i ↦ h2 _ _) b
  simp only [list_prod_ofFn_layerSlab hm, slabLayer_layerSlab] at h
  exact h

omit [Fintype Y] [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_foldLayer {G : Fin H → SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ l i i', Measurable fun D ↦ G l D i i') (j : Fin (2 * M + 2)) (l : Fin H) (i i' : J) :
    Measurable fun D ↦ foldLayer G j l D i i' := by
  unfold foldLayer
  split_ifs
  · exact measurable_reflectIntegrand (hG l.rev) i i'
  · exact hG l i i'

omit [Fintype J] [DecidableEq J] in
theorem lintegral_slabAbsKernel_foldLayer_sq_ne_top [Finite J] (hr : 0 < r)
    {G : Fin H → SlabData e' r L → Matrix J J ℂ}
    (h2 : ∀ l, ∫⁻ p, slabAbsKernel (G l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞) (j : Fin (2 * M + 2))
    (l : Fin H) :
    ∫⁻ p, slabAbsKernel (foldLayer G j l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞ := by
  unfold foldLayer
  split_ifs
  · rw [lintegral_slabAbsKernel_reflectIntegrand_sq hr]
    exact h2 l.rev
  · exact h2 l

omit [Fintype J] [DecidableEq J] in
/-- **The layer operator of a folded layer**: on the even layers the adjoint of the layer
operator `Y = ∏ₗ 𝔖[G_l]`, on the odd layers `Y`. -/
theorem list_prod_ofFn_slabOp_foldLayer [Finite J] (hr : 0 < r)
    {G : Fin H → SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ l i i', Measurable fun D ↦ G l D i i')
    (h2 : ∀ l, ∫⁻ p, slabAbsKernel (G l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞) (j : Fin (2 * M + 2)) :
    (List.ofFn fun l ↦ slabOp (foldLayer G j l)).prod =
      if (j : ℕ) % 2 = 0 then ContinuousLinearMap.adjoint (List.ofFn fun l ↦ slabOp (G l)).prod
      else (List.ofFn fun l ↦ slabOp (G l)).prod := by
  unfold foldLayer
  split_ifs
  · rw [ContinuousLinearMap.adjoint_list_prod_ofFn]
    exact congrArg List.prod (List.ofFn_inj.2 (funext fun l ↦
      slabOp_reflectIntegrand hr (hG l.rev) (h2 l.rev)))
  · rfl

/-- **The fold identity for a layer** ([LP] `eq:slab-fold-holder`, first identity, for a layer of
`H` slabs): the fold of the layer `G` has the partition function `Tr (Y⋆ Y)^{M+1}`, with the layer
operator `Y = ∏ₗ 𝔖[G_l]`. -/
theorem integral_trace_foldLayer_eq (hr : 0 < r) (hm : m + 2 = (2 * M + 2) * H)
    {e : Fin (m + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (m + 2) j, Fin.last L) + τ = e (j, 0))
    {G : Fin H → SlabData e' r L → Matrix J J ℂ} (hG : ∀ l i i', Measurable fun D ↦ G l D i i')
    (h2 : ∀ l, ∫⁻ p, slabAbsKernel (G l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r 1 J))) :
    ∫ c, Matrix.trace (List.ofFn fun j ↦ (List.ofFn fun l ↦ foldLayer (M := M) G j l
        (restrictSlab τ e' r e (layerSlab hm j l) (sliceData τ e' r c))).prod).prod =
      ∑' k, ⟪b k, ((ContinuousLinearMap.adjoint (List.ofFn fun l ↦ slabOp (G l)).prod ∘L
        (List.ofFn fun l ↦ slabOp (G l)).prod) ^ (M + 1)) (b k)⟫_ℂ := by
  refine Eq.trans (integral_trace_layer_eq_tsum_inner_slabOp
    (G := fun j l ↦ foldLayer (M := M) G j l) hr hm he₁ he₂ (fun j ↦ measurable_foldLayer hG j)
    (fun j ↦ lintegral_slabAbsKernel_foldLayer_sq_ne_top hr h2 j) b) ?_
  have hprod : (List.ofFn fun j : Fin (2 * M + 2) ↦
      (List.ofFn fun l ↦ slabOp (foldLayer (M := M) G j l)).prod).prod =
      (ContinuousLinearMap.adjoint (List.ofFn fun l ↦ slabOp (G l)).prod ∘L
        (List.ofFn fun l ↦ slabOp (G l)).prod) ^ (M + 1) := by
    simp only [list_prod_ofFn_slabOp_foldLayer hr hG h2]
    exact (list_prod_ofFn_alternate _ _ M).trans
      (congrArg (· ^ (M + 1)) (ContinuousLinearMap.mul_def _ _))
  exact congrArg (fun X ↦ ∑' k, ⟪b k, X (b k)⟫_ℂ) hprod

/-- **The slab Hölder inequality for layers** ([LP] `eq:slab-fold-holder`, second identity, for
layers of `H` slabs): `|Z[𝔊]|^{2M+2} ≤ ∏ᵢ |Z[fold 𝔊ᵢ]|`, with `𝔊ᵢ` the `H` slab integrands of
the layer `i`; the layer operators `∏ₗ 𝔖[G_{i l}]` are Hilbert–Schmidt, as products of
Hilbert–Schmidt operators. -/
theorem norm_integral_trace_layer_pow_le_prod_foldLayer (hr : 0 < r)
    (hm : m + 2 = (2 * M + 2) * H) {e : Fin (m + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (m + 2) j, Fin.last L) + τ = e (j, 0))
    {G : Fin (2 * M + 2) → Fin H → SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ j l i i', Measurable fun D ↦ G j l D i i')
    (h2 : ∀ j l, ∫⁻ p, slabAbsKernel (G j l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞) :
    ‖∫ c, Matrix.trace (List.ofFn fun j ↦ (List.ofFn fun l ↦
        G j l (restrictSlab τ e' r e (layerSlab hm j l) (sliceData τ e' r c))).prod).prod‖ ^
          (2 * (M + 1)) ≤
      ∏ i, ‖∫ c, Matrix.trace (List.ofFn fun j ↦ (List.ofFn fun l ↦ foldLayer (G i) j l
        (restrictSlab τ e' r e (layerSlab hm j l) (sliceData τ e' r c))).prod).prod‖ := by
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  obtain ⟨v, hv, hb⟩ := exists_countable_hilbertBasis_slice (e := e') (k := 1) (I := J) hr
  obtain ⟨b⟩ := hb
  have hH : H ≠ 0 := by rintro rfl; omega
  set Yl : Fin (2 * M + 2) → Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r 1 J) :=
    fun j ↦ (List.ofFn fun l ↦ slabOp (G j l)).prod with hYl
  have htr := integral_trace_layer_eq_tsum_inner_slabOp hr hm he₁ he₂ hG h2 b
  have hfold := fun i ↦ integral_trace_foldLayer_eq (M := M) hr hm he₁ he₂ (hG i) (h2 i) b
  obtain ⟨F, hF⟩ : ∃ F : Fin (2 * M + 2) → ℝ, F = fun i ↦ ‖∑' k, ⟪b k,
      ((ContinuousLinearMap.adjoint (Yl i) ∘L Yl i) ^ (M + 1)) (b k)⟫_ℂ‖ :=
    ⟨_, rfl⟩
  have hR : (∏ i, ‖∫ c, Matrix.trace (List.ofFn fun j ↦ (List.ofFn fun l ↦ foldLayer (G i) j l
      (restrictSlab τ e' r e (layerSlab hm j l) (sliceData τ e' r c))).prod).prod‖) =
        ∏ i, F i :=
    Finset.prod_congr rfl fun i _ ↦ (congrArg norm (hfold i)).trans (congrFun hF i).symm
  have hHS : ∀ i, ∑' k, ‖Yl i (b k)‖ₑ ^ 2 ≠ ∞ := fun i ↦ by
    refine GibbsMeasure.prod_mem_of_ne_nil (P := fun a : Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e' r 1 J) ↦ ∑' k, ‖a (b k)‖ₑ ^ 2 ≠ ∞)
      (l := List.ofFn fun l ↦ slabOp (G i l))
      (fun a c ha ↦ ContinuousLinearMap.tsum_enorm_mul_apply_sq_ne_top c b ha)
      (by simpa using hH) ?_
    intro x hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
    exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_slabOp hr (hG i l) (h2 i l))
      (memLp_slabKernel hr (hG i l) (h2 i l)) b
  have key := ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_comp_pow_le b b 1
    (M + 1) (fun j ↦ Yl ⟨2 * j + 1, by omega⟩) (fun j ↦ Yl ⟨2 * j, by omega⟩)
    (fun j ↦ hHS _) (fun j ↦ hHS _)
  have hprod : (List.ofFn Yl).prod =
      ((1 : unitary (Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r 1 J))) :
        Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r 1 J)) *
        (List.ofFn fun j : Fin (M + 1) ↦ Yl ⟨2 * j, by omega⟩ ∘L
          Yl ⟨2 * j + 1, by omega⟩).prod := by
    rw [OneMemClass.coe_one, one_mul]
    exact (list_prod_ofFn_pairs M Yl).trans (congrArg List.prod
      (congrArg List.ofFn (funext fun j ↦ ContinuousLinearMap.mul_def _ _)))
  have hpairs : ∏ i, F i = ∏ j : Fin (M + 1), F ⟨2 * j + 1, by omega⟩ * F ⟨2 * j, by omega⟩ := by
    rw [← List.prod_ofFn, ← List.prod_ofFn, list_prod_ofFn_pairs M F]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j ↦ mul_comm _ _))
  rw [hR, hpairs, congrArg norm htr]
  change ‖∑' k, ⟪b k, (List.ofFn Yl).prod (b k)⟫_ℂ‖ ^ (2 * (M + 1)) ≤ _
  rw [congrArg (fun X ↦ ‖∑' k, ⟪b k, X (b k)⟫_ℂ‖) hprod]
  refine key.trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_))
  rw [hF]

/-! ### The one-direction comparison of the chessboard iteration -/

/-- **The one-direction comparison from a layered slab trace** ([LP] proof of Proposition
`thm:slab-chessboard`, one direction): if a functional `Z` is the slab trace of the layers
`Λ 𝔊 j` of `H` slabs, and the copy `R i 𝔊` carries in every layer the fold of the layer `i` of
`𝔊`, `Λ (R i 𝔊) = fold (Λ 𝔊 i)`, then `‖Z 𝔊‖^{2M+2} ≤ ∏ᵢ ‖Z (R i 𝔊)‖`. -/
theorem norm_pow_le_prod_of_eq_integral_trace_layer (hr : 0 < r)
    (hm : m + 2 = (2 * M + 2) * H) {e : Fin (m + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (m + 2) j, Fin.last L) + τ = e (j, 0)) {C : Type*} {Z : C → ℂ}
    {Λ : C → Fin (2 * M + 2) → Fin H → SlabData e' r L → Matrix J J ℂ}
    (hZ : ∀ 𝔊, Z 𝔊 = ∫ c, Matrix.trace (List.ofFn fun j ↦ (List.ofFn fun l ↦
      Λ 𝔊 j l (restrictSlab τ e' r e (layerSlab hm j l) (sliceData τ e' r c))).prod).prod)
    {R : Fin (2 * M + 2) → C → C} (hR : ∀ 𝔊 i, Λ (R i 𝔊) = foldLayer (Λ 𝔊 i))
    (hΛ : ∀ 𝔊 j l i i', Measurable fun D ↦ Λ 𝔊 j l D i i')
    (h2 : ∀ 𝔊 j l, ∫⁻ p, slabAbsKernel (Λ 𝔊 j l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞) (𝔊 : C) :
    ‖Z 𝔊‖ ^ (2 * (M + 1)) ≤ ∏ i, ‖Z (R i 𝔊)‖ := by
  simp only [hZ, hR]
  exact norm_integral_trace_layer_pow_le_prod_foldLayer hr hm he₁ he₂ (hΛ 𝔊) (h2 𝔊)

/-- **The slab fold pattern** of the content of a cell: the reflection `Θ` in the even layers,
the identity in the odd layers. -/
def slabFoldPattern {A : Type*} (Θ : A → A) (i : ℕ) : A → A :=
  if i % 2 = 0 then Θ else id

/-- **The one-direction comparison of a cell array** ([LP] proof of Proposition
`thm:slab-chessboard`, one direction; the hypothesis of
`MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_cellFold`): if in the direction `a`, with
`N_a = 2M + 2` layers of cells, the functional `Z` of cell arrays is the slab trace of the
integrands `Λ (layer j)` of `H` slabs of its layers, `Λ` carries the reflected contents `Θ` to the
reflected slabs in the reverse order, and the layer copies place `Θ` on the even layers, then
`‖Z 𝔊‖^{N_a} ≤ ∏ⱼ ‖Z (R_a^j 𝔊)‖`. -/
theorem norm_pow_le_prod_layerCopy (hr : 0 < r) (hm : m + 2 = (2 * M + 2) * H)
    {e : Fin (m + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (m + 2) j, Fin.last L) + τ = e (j, 0)) {d : ℕ} {N : Fin d → ℕ}
    {A : Type*} {θ : (a : Fin d) → Fin (N a) → A → A} {a : Fin d} (hN : N a = 2 * M + 2)
    {Θ : A → A} (hθ : ∀ i, θ a i = slabFoldPattern Θ i) {Z : ((∀ a, Fin (N a)) → A) → ℂ}
    {Λ : ((∀ a, Fin (N a)) → A) → Fin H → SlabData e' r L → Matrix J J ℂ}
    (hZ : ∀ 𝔊, Z 𝔊 = ∫ c, Matrix.trace (List.ofFn fun j ↦ (List.ofFn fun l ↦
      Λ (fun κ ↦ 𝔊 (Function.update κ a (Fin.cast hN.symm j))) l
        (restrictSlab τ e' r e (layerSlab hm j l) (sliceData τ e' r c))).prod).prod)
    (hΛ : ∀ 𝔊 l, Λ (fun κ ↦ Θ (𝔊 κ)) l = reflectIntegrand (Λ 𝔊 l.rev))
    (hmeas : ∀ 𝔊 l i i', Measurable fun D ↦ Λ 𝔊 l D i i')
    (h2 : ∀ 𝔊 l, ∫⁻ p, slabAbsKernel (Λ 𝔊 l) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞)
    (𝔊 : (∀ a, Fin (N a)) → A) :
    ‖Z 𝔊‖ ^ N a ≤ ∏ j, ‖Z (GibbsMeasure.layerCopy θ a j 𝔊)‖ := by
  have hR : ∀ (𝔊 : (∀ a, Fin (N a)) → A) (i : Fin (2 * M + 2)),
      (fun j l ↦ Λ (fun κ ↦ GibbsMeasure.layerCopy θ a (Fin.cast hN.symm i) 𝔊
        (Function.update κ a (Fin.cast hN.symm j))) l) =
        foldLayer (fun l ↦ Λ (fun κ ↦ 𝔊 (Function.update κ a (Fin.cast hN.symm i))) l) := by
    intro 𝔊 i
    funext j l
    simp only [GibbsMeasure.layerCopy, GibbsMeasure.layerMove, Function.update_self,
      Function.update_idem, hθ,
      slabFoldPattern, foldLayer, Fin.val_cast]
    split_ifs
    · exact hΛ _ l
    · rfl
  have key := norm_pow_le_prod_of_eq_integral_trace_layer hr hm he₁ he₂ (Z := Z)
    (Λ := fun 𝔊 j l ↦ Λ (fun κ ↦ 𝔊 (Function.update κ a (Fin.cast hN.symm j))) l) hZ
    (R := fun i ↦ GibbsMeasure.layerCopy θ a (Fin.cast hN.symm i)) hR (fun _ _ ↦ hmeas _)
    (fun _ _ ↦ h2 _) 𝔊
  calc ‖Z 𝔊‖ ^ N a = ‖Z 𝔊‖ ^ (2 * (M + 1)) := congrArg (‖Z 𝔊‖ ^ ·) (hN.trans (by ring))
    _ ≤ _ := key
    _ = _ := Fintype.prod_equiv (finCongr hN.symm) _ _ fun _ ↦ rfl

end Layer

end AbelianGauge
