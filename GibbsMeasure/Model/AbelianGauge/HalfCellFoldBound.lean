/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellFoldTrace

/-!
# The fold bound of the half-cell arrays across side counts

The half-cell torus functional of the folded copies of a bounded base-cell observable is the trace
of the powers of one positive operator `S = A⋆ (X⋆ X) A` of the cross-section of a direction `μ`
(`ofReal_halfTorusFunctional_eq_tsum_halfFoldOp`). Since `S = (X A)⋆ (X A)` with `A` of
square-integrable kernel, `S` is trace class (`tsum_enorm_inner_halfFoldOp_ne_top`), and the
functional is the real number `Tr S^{K_μ}` (`halfTorusFunctional_eq_toReal_tsum_halfFoldOp`).
Schatten monotonicity `Tr S^{RN} ≤ (Tr S^N)^R` for positive `S`
(`ContinuousLinearMap.tsum_enorm_inner_pow_mul_apply_le`) is then **the fold bound across side
counts in one direction** (`halfTorusFunctional_update_mul_le`, [VT] `eq:transfer-fold-upper`):

`Z_{K[μ ↦ R K_μ]}[∏_κ O^{(κ)}] ≤ Z_K[∏_κ O^{(κ)}]^R`.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-trace`, `eq:transfer-fold-upper`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProductSpace

namespace AbelianGauge

section TraceClass

variable (p L : ℕ) (μ : Fin 3) (Kt : Fin 2 → ℕ) [∀ j, NeZero (Kt j * p)]
  {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (w : Fin 4 → ℝ) (ρ M : ℝ) {r : ℝ}
  (V : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) (ev : Fin 2 ⊕ Fin 2 → ℝ)

/-- **The period operator is a Gram operator**: `S = (X A)⋆ (X A)`, `X` the slice operator of the
link step (`slabOp_chamberSymSlabIntegrand_one_one`). -/
theorem halfFoldOp_eq_star_mul (hr : 0 < r) :
    halfFoldOp p L μ Kt O w ρ M r V ev =
      star (slabSliceX (1 : ℤ) (crossSteps fun j ↦ Kt j * p) r (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
          w ρ M ev (crossBackground fun j ↦ Kt j * p) * halfRowOp p L μ Kt O w ρ M r V ev) *
        (slabSliceX (1 : ℤ) (crossSteps fun j ↦ Kt j * p) r (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
          w ρ M ev (crossBackground fun j ↦ Kt j * p) * halfRowOp p L μ Kt O w ρ M r V ev) := by
  have hL : halfLinkOp p Kt w ρ M r V ev =
      star (slabSliceX (1 : ℤ) (crossSteps fun j ↦ Kt j * p) r (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
        w ρ M ev (crossBackground fun j ↦ Kt j * p)) *
        slabSliceX (1 : ℤ) (crossSteps fun j ↦ Kt j * p) r (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
          w ρ M ev (crossBackground fun j ↦ Kt j * p) :=
    slabOp_chamberSymSlabIntegrand_one_one (1 : ℤ) (crossSteps fun j ↦ Kt j * p) hr
      (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
  have key : ∀ {R : Type} [Monoid R] [StarMul R] (a x : R),
      star a * (star x * x) * a = star (x * a) * (x * a) := fun a x ↦ by
    rw [star_mul]
    simp only [mul_assoc]
  exact (congrArg (fun T ↦ star (halfRowOp p L μ Kt O w ρ M r V ev) * T *
    halfRowOp p L μ Kt O w ρ M r V ev) hL).trans (key _ _)

/-- `⟪x, T⋆ T x⟫ = ‖T x‖²`, in `[0, ∞]`. -/
theorem enorm_inner_star_mul_self_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (x : E) : ‖⟪x, (star T * T) x⟫_ℂ‖ₑ = ‖T x‖ₑ ^ 2 := by
  have h := inner_mul_adjoint_apply (adjoint T) x
  rw [adjoint_adjoint] at h
  rw [star_eq_adjoint, h, ← ofReal_norm, ← ofReal_norm, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _)]

variable {ι : Type*} [Countable ι]

omit [Countable ι] in
/-- **The period operator is trace class**: `Tr S = ∑ᵢ ‖X A bᵢ‖² ≤ ‖X‖² ∑ᵢ ‖A bᵢ‖² < ∞`, `A` of
square-integrable kernel, for a bounded measurable observable. -/
theorem tsum_enorm_inner_halfFoldOp_ne_top (hr : 0 < r) (hO : Measurable O) {C : ℝ}
    (hC : ∀ F, |O F| ≤ C)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1
      (CrossModes (fun j ↦ Kt j * p) (Fin 2))))) :
    ∑' i, ‖⟪b i, halfFoldOp p L μ Kt O w ρ M r V ev (b i)⟫_ℂ‖ₑ ≠ ⊤ := by
  have := sigmaFinite_sliceMeasure (e := crossSteps fun j ↦ Kt j * p) (k := 1)
    (I := CrossModes (fun j ↦ Kt j * p) (Fin 2)) hr
  set X := slabSliceX (1 : ℤ) (crossSteps fun j ↦ Kt j * p) r (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
    w ρ M ev (crossBackground fun j ↦ Kt j * p)
  set A := halfRowOp p L μ Kt O w ρ M r V ev
  have hG := measurable_stepChamberIntegrand_const (1 : ℤ) (crossSteps fun j ↦ Kt j * p)
    (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
    (measurable_halfRowInsertion p μ Kt hO (r := r) (L := L)) (fun _ ↦ 1) (fun _ ↦ 1)
  have h2 := lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top (1 : ℤ)
    (crossSteps fun j ↦ Kt j * p) hr (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
    (norm_halfRowInsertion_le p μ Kt hC (r := r) (L := L)) (fun _ ↦ 1) (fun _ ↦ 1)
  have hA := tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_slabOp hr hG h2)
    (memLp_slabKernel hr hG h2) b
  rw [halfFoldOp_eq_star_mul p L μ Kt w ρ M V ev hr]
  simp only [enorm_inner_star_mul_self_apply]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) hA :
    ‖X‖ₑ ^ 2 * ∑' i, ‖A (b i)‖ₑ ^ 2 ≠ ⊤) ?_
  exact ContinuousLinearMap.tsum_enorm_comp_apply_sq_le X A b

end TraceClass

section Bound

variable (p L : ℕ) (K : Fin 3 → ℕ) (μ : Fin 3)
  {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} {w : Fin 4 → ℝ} {ρ : ℝ} (M : ℝ) {r : ℝ}

/-- **The trace identity with the cross-section given separately**: for transverse side counts
`Kt` equal to those of `K`, `Z_K[∏_κ O^{(κ)}] = Tr S^{K_μ}` with the period operator of `Kt`. -/
theorem ofReal_halfTorusFunctional_eq_tsum_halfFoldOp_of_eq [∀ ν, NeZero (K ν * p)]
    {Kt : Fin 2 → ℕ} [∀ j, NeZero (Kt j * p)] (hKt : (fun j ↦ K (μ.succAbove j)) = Kt)
    (hp : p = 2 * L + 3) (hKμ : 1 ≤ K μ) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) (hr : 0 < r)
    {V : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ} {ev : Fin 2 ⊕ Fin 2 → ℝ}
    (hV : star (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (Matrix.pauli 0) 0 0 (-Matrix.pauli 0) * (V : Matrix (Fin 2 ⊕ Fin 2) _ ℂ) =
        diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) (hO : IsHalfCellObservable p O) {C : ℝ}
    (hC : ∀ F, |O F| ≤ C) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1
      (CrossModes (fun j ↦ Kt j * p) (Fin 2))))) :
    ((halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (halfFoldOp p L μ Kt O w ρ M r V ev ^ K μ) (b i)⟫_ℂ := by
  subst hKt
  beta_reduce at b ⊢
  exact ofReal_halfTorusFunctional_eq_tsum_halfFoldOp p L K μ M hp hKμ hw hρ hr hV hev hO hC b

/-- **The functional is the trace of the powers of the period operator**, as a real number:
`Z_K[∏_κ O^{(κ)}] = (Tr S^N).toReal`, `Tr S^N < ∞`, `N = K_μ`. -/
theorem halfTorusFunctional_eq_toReal_tsum_halfFoldOp [∀ ν, NeZero (K ν * p)]
    {Kt : Fin 2 → ℕ} [∀ j, NeZero (Kt j * p)] (hKt : (fun j ↦ K (μ.succAbove j)) = Kt)
    {N : ℕ} (hN : K μ = N) (hp : p = 2 * L + 3) (hKμ : 1 ≤ K μ) (hw : ∀ i, 0 < w i)
    (hρ : |ρ| < 1) (hr : 0 < r)
    {V : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ} {ev : Fin 2 ⊕ Fin 2 → ℝ}
    (hV : star (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (Matrix.pauli 0) 0 0 (-Matrix.pauli 0) * (V : Matrix (Fin 2 ⊕ Fin 2) _ ℂ) =
        diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) (hO : IsHalfCellObservable p O) {C : ℝ}
    (hC : ∀ F, |O F| ≤ C) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1
      (CrossModes (fun j ↦ Kt j * p) (Fin 2))))) :
    halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) =
      (∑' i, ‖⟪b i, (halfFoldOp p L μ Kt O w ρ M r V ev ^ N) (b i)⟫_ℂ‖ₑ).toReal ∧
    ∑' i, ‖⟪b i, (halfFoldOp p L μ Kt O w ρ M r V ev ^ N) (b i)⟫_ℂ‖ₑ ≠ ⊤ := by
  subst hN
  have hS := halfFoldOp_nonneg p L μ Kt O w ρ M V ev hr
  have hfin : ∑' i, ‖⟪b i, (halfFoldOp p L μ Kt O w ρ M r V ev ^ K μ) (b i)⟫_ℂ‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top (tsum_enorm_inner_halfFoldOp_ne_top p L μ Kt w ρ M V
      ev hr hO.measurable hC b)) (tsum_enorm_inner_pow_apply_le b hS (by omega))
  refine ⟨Complex.ofReal_injective ?_, hfin⟩
  rw [ofReal_halfTorusFunctional_eq_tsum_halfFoldOp_of_eq p L K μ M hKt hp hKμ hw hρ hr hV hev
    hO hC b]
  exact (hasSum_inner_apply_of_nonneg b (CStarAlgebra.pow_nonneg _ _ hS) hfin).tsum_eq

/-- **The fold bound across side counts in one direction** ([VT] `eq:transfer-fold-upper`,
Schatten monotonicity of `s_μ ↦ 𝒵_s(O)^{1/s_μ}`): for a bounded base-cell observable, multiplying
the side count `K_μ` by `R ≥ 1`,
`Z_{K[μ ↦ R K_μ]}[∏_κ O^{(κ)}] ≤ Z_K[∏_κ O^{(κ)}]^R`. -/
theorem halfTorusFunctional_update_mul_le [∀ ν, NeZero (K ν * p)] {R : ℕ}
    [∀ ν, NeZero (Function.update K μ (R * K μ) ν * p)] (hR : 1 ≤ R) (hp : p = 2 * L + 3)
    (hKμ : 1 ≤ K μ) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) (hr : 0 < r)
    (hO : IsHalfCellObservable p O) {C : ℝ} (hC : ∀ F, |O F| ≤ C) :
    halfTorusFunctional p (Function.update K μ (R * K μ)) w ρ M r
        (fun F ↦ ∏ κ, halfCellCopy p (Function.update K μ (R * K μ)) κ O F) ≤
      halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) ^ R := by
  obtain ⟨V, ev, hV, hev⟩ := exists_unitary_conj_diagonal
    (γ := fun ν ↦ fromBlocks (Matrix.pauli ν) 0 0 (-Matrix.pauli ν))
    (fun ν ↦ (Matrix.isHermitian_pauli ν).fromBlocks (by simp) (Matrix.isHermitian_pauli ν).neg)
    (fromBlocks_neg_anticomm Matrix.pauli_mul_add_pauli_mul)
  obtain ⟨S, hS, ⟨b⟩⟩ := exists_countable_hilbertBasis_slice
    (e := crossSteps fun j ↦ K (μ.succAbove j) * p) (k := 1)
    (I := CrossModes (fun j ↦ K (μ.succAbove j) * p) (Fin 2)) hr
  have : Countable S := hS
  have hKt : (fun j ↦ Function.update K μ (R * K μ) (μ.succAbove j)) =
      fun j ↦ K (μ.succAbove j) :=
    funext fun j ↦ Function.update_of_ne (Fin.succAbove_ne μ j) _ _
  have hK'μ : 1 ≤ Function.update K μ (R * K μ) μ := by
    rw [Function.update_self]
    nlinarith
  have he : Function.update K μ (R * K μ) μ = K μ * R := by
    rw [Function.update_self, mul_comm]
  obtain ⟨h1, -⟩ := halfTorusFunctional_eq_toReal_tsum_halfFoldOp p L
    (Function.update K μ (R * K μ)) μ M hKt he hp hK'μ hw hρ hr hV hev hO hC b
  obtain ⟨h2, hfin⟩ := halfTorusFunctional_eq_toReal_tsum_halfFoldOp p L K μ M rfl rfl hp hKμ hw
    hρ hr hV hev hO hC b
  have hle := tsum_enorm_inner_pow_mul_apply_le b
    (halfFoldOp_nonneg p L μ (fun j ↦ K (μ.succAbove j)) O w ρ M V ev hr) (m := K μ) (k := R)
    (by omega) (by omega)
  rewrite [h1, h2]
  exact (ENNReal.toReal_mono (ENNReal.pow_ne_top hfin) hle).trans_eq (ENNReal.toReal_pow _ _)

end Bound

end AbelianGauge
