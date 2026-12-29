/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellInsertion
public import GibbsMeasure.Model.AbelianGauge.SlabStepPositivity
public import GibbsMeasure.Model.AbelianGauge.SlabUnequal
public import GibbsMeasure.Model.AbelianGauge.SlabPressure

/-!
# The period operator of the half-cell folds

On the cross-section `Y = ∏ⱼ ℤ/(Kt j p)` of a coordinate direction, a period of `p = 2L + 3`
time steps of the folded half-cell array carries three slab operators: `A` of the row insertion of
a base-cell observable over `L + 1` steps (the cells `κ_μ = 2i`), the source-free step `X⋆ X` of
the link plane, and `A⋆`, the reflected row (the cells `κ_μ = 2i + 1`). The **period operator**
(`halfFoldOp`)

`S = A⋆ (X⋆ X) A ≥ 0`

does not depend on the time side of the torus (`halfFoldOp_nonneg`). This is [VT]
`eq:transfer-fold-trace` at half-integer cell width: the fold of the cells is the trace of the
powers of one positive operator.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-trace`.
* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-operator-rules`, §5.1 `eq:slab-electric-square-root`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace AbelianGauge

section Operator

variable (p L : ℕ) (μ : Fin 3) (Kt : Fin 2 → ℕ) [∀ j, NeZero (Kt j * p)]
  (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (w : Fin 4 → ℝ) (ρ M r : ℝ)
  (V : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) (ev : Fin 2 ⊕ Fin 2 → ℝ)

/-- The spins of the frame `V`: `V⋆ diag(σ, -σ) V`. -/
noncomputable abbrev halfFrameSpin : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fun ν ↦ star (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
    fromBlocks (Matrix.pauli ν) 0 0 (-Matrix.pauli ν) * (V : Matrix (Fin 2 ⊕ Fin 2) _ ℂ)

/-- **The slab operator of a row of cells**: `A = 𝔖[G_row]` of the step-product integrand of the
row insertion over `L + 1` steps, on the cross-section `∏ⱼ ℤ/(Kt j p)`. -/
noncomputable def halfRowOp :
    Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1 (CrossModes (fun j ↦ Kt j * p)
      (Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1 (CrossModes (fun j ↦ Kt j * p)
        (Fin 2))) :=
  slabOp (stepChamberIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
    (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
    (halfRowInsertion p μ Kt O (L := L)) (fun _ _ ↦ 1) (fun _ _ ↦ 1))

/-- **The slab operator of the link step**: the source-free step `𝔖[G♯] = X⋆ X`. -/
noncomputable def halfLinkOp :
    Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1 (CrossModes (fun j ↦ Kt j * p)
      (Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1 (CrossModes (fun j ↦ Kt j * p)
        (Fin 2))) :=
  slabOp (chamberSymSlabIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
    (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p) (fun _ ↦ 1) (fun _ ↦ 1))

/-- **The period operator of the half-cell folds**: `S = A⋆ (X⋆ X) A`. -/
noncomputable def halfFoldOp :
    Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1 (CrossModes (fun j ↦ Kt j * p)
      (Fin 2))) →L[ℂ]
      Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ Kt j * p) r 1 (CrossModes (fun j ↦ Kt j * p)
        (Fin 2))) :=
  star (halfRowOp p L μ Kt O w ρ M r V ev) * halfLinkOp p Kt w ρ M r V ev *
    halfRowOp p L μ Kt O w ρ M r V ev

variable {r} in
/-- **The link step is positive**: `X⋆ X ≥ 0` (`slabOp_chamberSymSlabIntegrand_one_one_nonneg`). -/
theorem halfLinkOp_nonneg (hr : 0 < r) : 0 ≤ halfLinkOp p Kt w ρ M r V ev :=
  slabOp_chamberSymSlabIntegrand_one_one_nonneg (1 : ℤ) (crossSteps fun j ↦ Kt j * p) hr
    (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)

variable {r} in
/-- **The period operator is positive** ([VT] `eq:transfer-fold-trace`): the link step is
`X⋆ X ≥ 0` (`halfLinkOp_nonneg`), and `A⋆ (·) A` preserves positivity. -/
theorem halfFoldOp_nonneg (hr : 0 < r) : 0 ≤ halfFoldOp p L μ Kt O w ρ M r V ev :=
  star_left_conjugate_nonneg (halfLinkOp_nonneg p Kt w ρ M V ev hr) _

end Operator

/-! ### Products of periodic words -/

section Word

variable {M : Type*} [Monoid M]

/-- **A word of period three is a power**: for `f` on `3 m` letters with `f J` depending only on
`J mod 3`, `(f 0 ⋯ f (3m - 1)) = (f 0 f 1 f 2)^m`. -/
theorem list_prod_ofFn_eq_pow_of_period_three {m K : ℕ} (h : K + 2 = 3 * m)
    (f : Fin (K + 2) → M) (a b c : M) (hf : ∀ J : Fin (K + 2),
      f J = if (J : ℕ) % 3 = 0 then a else if (J : ℕ) % 3 = 1 then b else c) :
    (List.ofFn f).prod = (a * b * c) ^ m := by
  have h' : K + 2 = m * 3 := by omega
  rw [List.ofFn_congr h', List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  have hblock : ∀ i : Fin m, (List.ofFn fun j : Fin 3 ↦ f (Fin.cast h'.symm
      ⟨i * 3 + j, by omega⟩)).prod = a * b * c := by
    intro i
    simp [List.ofFn_succ, hf, mul_assoc]
  simp only [Function.comp_def, hblock]
  rw [List.ofFn_const, List.prod_replicate]

end Word

/-! ### The insertions are measurable and bounded -/

section Bounds

variable (p : ℕ) (μ : Fin 3) (Kt : Fin 2 → ℕ) [∀ j, NeZero (Kt j * p)] {r : ℝ}
  {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}

/-- **The row insertion is measurable** in the slab data. -/
theorem measurable_halfRowInsertion (hO : Measurable O)
    {e' : Fin 2 → ∀ j : Fin 2, ZMod (Kt j * p)} {L : ℕ} :
    Measurable (halfRowInsertion p μ Kt O (e' := e') (r := r) (L := L)) := by
  refine Finset.measurable_prod _ fun κt _ ↦ Complex.measurable_ofReal.comp (hO.comp ?_)
  refine measurable_pi_iff.2 fun σ ↦ ?_
  simp only [pullback_apply]
  exact measurable_const.mul (measurable_slabRead _)

omit [∀ j, NeZero (Kt j * p)] in
/-- **The row insertion is bounded** by `C^{#rows}` for a bounded observable `|O| ≤ C`. -/
theorem norm_halfRowInsertion_le {C : ℝ} (hC : ∀ F, |O F| ≤ C)
    {e' : Fin 2 → ∀ j : Fin 2, ZMod (Kt j * p)} {L : ℕ} (D : SlabData e' r L) :
    ‖halfRowInsertion p μ Kt O D‖ ≤ C ^ Fintype.card (∀ j, Fin (2 * Kt j)) := by
  rw [halfRowInsertion, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun κt _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC _

end Bounds

/-! ### The slab operators of the thick slabs of the periods -/

section Slabs

variable (p L : ℕ) (μ : Fin 3) (Kt : Fin 2 → ℕ) [∀ j, NeZero (Kt j * p)]
  {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (w : Fin 4 → ℝ) (ρ M : ℝ) {r : ℝ}
  (V : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) (ev : Fin 2 ⊕ Fin 2 → ℝ)

/-- **The reflected row is the adjoint of the row** ([LP] `eq:slab-operator-rules`): the slab
operator of the reflected row insertion is `A⋆`. -/
theorem slabOp_stepChamberIntegrand_halfRowInsertion_reflect (hr : 0 < r) (hO : Measurable O)
    {C : ℝ} (hC : ∀ F, |O F| ≤ C) :
    slabOp (stepChamberIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
        (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
        (fun D ↦ halfRowInsertion p μ Kt O (r := r) (L := L) (reflectSlabData D)) (fun _ _ ↦ 1)
        (fun _ _ ↦ 1)) = star (halfRowOp p L μ Kt O w ρ M r V ev) := by
  have hrefl := reflectIntegrand_stepChamberIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p)
    (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
    (halfRowInsertion p μ Kt O (r := r) (L := L)) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
  have hstar : ∀ D : SlabData (crossSteps fun j ↦ Kt j * p) r L,
      star (halfRowInsertion p μ Kt O (reflectSlabData D)) =
        halfRowInsertion p μ Kt O (reflectSlabData D) := fun D ↦ by
    rw [halfRowInsertion, star_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ Complex.conj_ofReal _
  simp only [hstar, map_one, CliffordAlgebra.reverse.map_one] at hrefl
  rw [← hrefl, halfRowOp, star_eq_adjoint]
  exact slabOp_reflectIntegrand hr
    (measurable_stepChamberIntegrand_const (1 : ℤ) _ _ w ρ M ev _
      (measurable_halfRowInsertion p μ Kt hO) (fun _ ↦ 1) (fun _ ↦ 1))
    (lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top (1 : ℤ) _ hr _ w ρ M ev _
      (norm_halfRowInsertion_le p μ Kt hC) (fun _ ↦ 1) (fun _ ↦ 1))

/-- **The link step of the periods**: the step-product integrand of one step without insertions is
the source-free step integrand. -/
theorem stepChamberIntegrand_one_eq (D : SlabData (crossSteps fun j ↦ Kt j * p) r 0) :
    stepChamberIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
        (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p) (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) D =
      chamberSymSlabIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
        (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p) (fun _ ↦ 1) (fun _ ↦ 1) D
    := by
  have hD : slabStep D (0 : Fin 1).rev = D := by
    refine Prod.ext (funext fun m ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
    · fin_cases m <;> rfl
    · fin_cases l; rfl
    · fin_cases l; rfl
  simp only [stepChamberIntegrand, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    Matrix.mul_one, one_smul, hD]

/-- **The slab operators of the thick slabs of the periods**: `A⋆` on the cells `κ_μ = 2i + 1`,
the link step `X⋆ X` and `A` on the cells `κ_μ = 2i`, for every time cycle. -/
theorem slabOp_stepChamberIntegrand_halfPeriodInsertion {T : Type*} [AddCommGroup T]
    [DecidableEq T] (τ : T) (hr : 0 < r) (hO : Measurable O) {C : ℝ} (hC : ∀ F, |O F| ≤ C)
    {K' : ℕ} (J : Fin (K' + 2)) :
    slabOp (stepChamberIntegrand τ (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
        (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
        (halfPeriodInsertion p μ Kt L O (r := r) J) (fun _ _ ↦ 1) (fun _ _ ↦ 1)) =
      if (J : ℕ) % 3 = 0 then star (halfRowOp p L μ Kt O w ρ M r V ev)
      else if (J : ℕ) % 3 = 1 then halfLinkOp p Kt w ρ M r V ev
      else halfRowOp p L μ Kt O w ρ M r V ev := by
  rw [stepChamberIntegrand_eq_of τ (1 : ℤ)]
  have key : ∀ (L' : ℕ) (hL' : halfPeriodHeight L J = L'),
      slabOp (stepChamberIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
        (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p)
        (halfPeriodInsertion p μ Kt L O (r := r) J) (fun _ _ ↦ 1) (fun _ _ ↦ 1)) =
      slabOp (stepChamberIntegrand (1 : ℤ) (crossSteps fun j ↦ Kt j * p) (Fin 2 ⊕ Fin 2)
        (halfFrameSpin V) w ρ M ev (crossBackground fun j ↦ Kt j * p) (L := L')
        (fun D : SlabData (crossSteps fun j ↦ Kt j * p) r L' ↦
          if (J : ℕ) % 3 = 0 then halfRowInsertion p μ Kt O (reflectSlabData D)
          else if (J : ℕ) % 3 = 1 then 1 else halfRowInsertion p μ Kt O D)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
    intro L' hL'
    unfold halfPeriodInsertion
    revert hL'
    generalize halfPeriodHeight L J = L''
    rintro rfl
    rfl
  split_ifs with h0 h1
  · rw [key L (by rw [halfPeriodHeight, ite_eq_right (by omega)])]
    simp only [h0, ite_true]
    exact slabOp_stepChamberIntegrand_halfRowInsertion_reflect p L μ Kt w ρ M V ev hr hO hC
  · rw [key 0 (by rw [halfPeriodHeight, ite_eq_left h1])]
    simp only [h1, one_ne_zero, ↓reduceIte]
    rw [halfLinkOp]
    exact congrArg slabOp (funext (stepChamberIntegrand_one_eq p Kt w ρ M V ev))
  · rw [key L (by rw [halfPeriodHeight, ite_eq_right h1])]
    simp only [h0, h1, ite_false]
    rfl

end Slabs

/-! ### The heights trace for an integrand of the field strength -/

section Congr

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e₁ e₂ : ι → X} {r : ℝ}
  {k : ℕ}

theorem configurationCongr_configurationCongr_symm (h : e₁ = e₂) (c : Configuration e₂ r k) :
    configurationCongr r k h (configurationCongr r k h.symm c) = c := by
  subst h
  rfl

end Congr

section FieldStrength

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]

/-- **The heights trace for an integrand of the field strength**
(`chamberFunctional_heights_eq_tsum_inner_slabOp` without half-slab insertions): if a scalar
function `Ψ` of the field strength is the product `∏_J G_J` of insertions of the thick slabs read
from the slice data, the chamber functional of `Ψ` is the trace of the ordered product of the slab
operators of the step-product integrands of the `G_J`. -/
theorem chamberFunctional_fieldStrength_eq_tsum_inner_slabOp (hr : 0 < r) {K k : ℕ}
    {L : Fin (K + 2) → ℕ} (hk : k + 2 = ∑ J, (L J + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    {G : (J : Fin (K + 2)) → SlabData e' r (L J) → ℂ} (hG : ∀ J, Measurable (G J))
    {CG : Fin (K + 2) → ℝ} (hGb : ∀ J D, ‖G J D‖ ≤ CG J)
    {Ψ : (CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) → ℂ}
    (hΨ : ∀ d : Configuration (timeSteps τ e') r 1, Ψ (fieldStrength _ r 1 d) =
      ∏ J, G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r d)))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r
        (fun c ↦ algebraMap ℂ _ (Ψ (fieldStrength _ r 1 c))) =
      ∑' i, ⟪b i, (List.ofFn fun J ↦ slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs (G J)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1))).prod (b i)⟫_ℂ := by
  have h := chamberFunctional_heights_eq_tsum_inner_slabOp τ e' hr hk e he hγ hγγ hγ0 hev hw0
    hwl hρ M bgs t₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Subalgebra.one_mem _)
    (fun _ ↦ Subalgebra.one_mem _) hG hGb b
  rw [list_prod_ofFn_map_pairBlocks_one] at h
  refine Eq.trans ?_ h
  congr 1
  funext c
  rw [Algebra.algebraMap_eq_smul_one, ← hΨ, fieldStrength_configurationCongr]

end FieldStrength

/-! ### The half-cell torus functional as the trace of the powers of the period operator -/

section Trace

variable (p L : ℕ) (K : Fin 3 → ℕ) [∀ ν, NeZero (K ν * p)] (μ : Fin 3)
  {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} {w : Fin 4 → ℝ} {ρ : ℝ} (M : ℝ) {r : ℝ}
  {V : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ} {ev : Fin 2 ⊕ Fin 2 → ℝ}

/-- The insertions of the thick slabs of the periods are measurable. -/
theorem measurable_halfPeriodInsertion (hO : Measurable O)
    {e' : Fin 2 → ∀ j : Fin 2, ZMod (K (μ.succAbove j) * p)} {K' : ℕ} (J : Fin (K' + 2)) :
    Measurable (halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O (e' := e') (r := r) J)
    := by
  unfold halfPeriodInsertion
  split_ifs
  · exact (measurable_halfRowInsertion p μ _ hO).comp measurable_reflectSlabData
  · exact measurable_const
  · exact measurable_halfRowInsertion p μ _ hO

omit [∀ ν, NeZero (K ν * p)] in
/-- The insertions of the thick slabs of the periods are bounded. -/
theorem norm_halfPeriodInsertion_le {C : ℝ} (hC : ∀ F, |O F| ≤ C)
    {e' : Fin 2 → ∀ j : Fin 2, ZMod (K (μ.succAbove j) * p)} {K' : ℕ} (J : Fin (K' + 2))
    (D : SlabData e' r (halfPeriodHeight L J)) :
    ‖halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O J D‖ ≤
      max (C ^ Fintype.card (∀ j, Fin (2 * K (μ.succAbove j)))) 1 := by
  unfold halfPeriodInsertion
  split_ifs
  · exact (norm_halfRowInsertion_le p μ _ hC _).trans (le_max_left _ _)
  · rw [norm_one]
    exact le_max_right _ _
  · exact (norm_halfRowInsertion_le p μ _ hC _).trans (le_max_left _ _)

variable {p L K μ} in
/-- **The copies of a base-cell observable read from the slab data**, for the configurations of
the time steps (`prod_halfCellCopy_eq_prod_halfPeriodInsertion` transported along
`fun_timeHom_single`). -/
theorem prod_halfCellCopy_eq_prod_halfPeriodInsertion_timeSteps (hp : p = 2 * L + 3)
    {Km k : ℕ} (hKm : Km + 2 = 3 * K μ)
    (hk : k + 2 = ∑ J : Fin (Km + 2), (halfPeriodHeight L J + 1)) (hkN : k + 2 = K μ * p)
    (hO : IsHalfCellObservable p O)
    (d : Configuration (timeSteps (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ)) r 1) :
    ((∏ κ, halfCellCopy p K κ O (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm
        (fieldStrength _ r 1 d)) : ℝ) : ℂ) =
      ∏ J : Fin (Km + 2), halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O J
        (restrictSlabSigma (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ) r
          (thickTimesSigma hk (halfPeriodTimesOf hkN)) J
          (sliceData 1 (sliceSteps (fun ν ↦ K ν * p) μ) r d)) := by
  have h := prod_halfCellCopy_eq_prod_halfPeriodInsertion hp hKm hk hkN hO
    (configurationCongr r 1 (fun_timeHom_single (1 : ZMod (K μ * p))
      (sliceSteps (fun ν ↦ K ν * p) μ)).symm d)
  rwa [fieldStrength_configurationCongr, configurationCongr_configurationCongr_symm] at h

/-- **The half-cell torus functional as the trace of the ordered product of the slab operators of
the thick slabs** of the periods, on the slices of the direction `μ`. -/
theorem ofReal_halfTorusFunctional_eq_tsum_inner_list_prod (hp : p = 2 * L + 3)
    (hKμ : 1 ≤ K μ) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) (hr : 0 < r)
    (hV : star (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (Matrix.pauli 0) 0 0 (-Matrix.pauli 0) * (V : Matrix (Fin 2 ⊕ Fin 2) _ ℂ) =
        diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) (hO : IsHalfCellObservable p O) {C : ℝ}
    (hC : ∀ F, |O F| ≤ C) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ K (μ.succAbove j) * p) r 1
      (CrossModes (fun j ↦ K (μ.succAbove j) * p) (Fin 2))))) :
    ((halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun J : Fin (3 * K μ - 2 + 2) ↦ slabOp (stepChamberIntegrand
        (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ) (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
        w ρ M ev (sliceBackground (fun ν ↦ K ν * p) μ)
        (halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O J) (fun _ _ ↦ 1)
        (fun _ _ ↦ 1))).prod (b i)⟫_ℂ := by
  classical
  let : LinearOrder (((ZMod ((fun ν ↦ K ν * p) μ) × SliceSpace (fun ν ↦ K ν * p) μ) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h2 : 2 ≤ K μ * p := by rw [hp]; nlinarith
  have hKm : 3 * K μ - 2 + 2 = 3 * K μ := by omega
  have hkN : K μ * p - 2 + 2 = K μ * p := Nat.sub_add_cancel h2
  have hk : K μ * p - 2 + 2 = ∑ J : Fin (3 * K μ - 2 + 2), (halfPeriodHeight L J + 1) := by
    rw [sum_halfPeriodHeight_add_one L hKm, hkN, hp]
  have hγ := isHermitian_conj (fun ν ↦ (Matrix.isHermitian_pauli ν).fromBlocks (B := 0) (C := 0)
    (by simp) (Matrix.isHermitian_pauli ν).neg) V
  have hγγ := clifford_conj (fromBlocks_neg_anticomm Matrix.pauli_mul_add_pauli_mul) V
  rw [ofReal_halfTorusFunctional_eq_chamberFunctional p K μ w ρ M hr V]
  have h := chamberFunctional_fieldStrength_eq_tsum_inner_slabOp (1 : ZMod (K μ * p))
    (sliceSteps (fun ν ↦ K ν * p) μ) hr hk (halfPeriodTimesOf hkN)
    (halfPeriodTimesOf_finRotate hkN) hγ hγγ hV hev (hw 0).le (hw 3).le hρ.le M
    (sliceBackground (fun ν ↦ K ν * p) μ) (-1)
    (measurable_halfPeriodInsertion p L K μ hO.measurable)
    (norm_halfPeriodInsertion_le p L K μ hC)
    (Ψ := fun F ↦ ((∏ κ, halfCellCopy p K κ O
      (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm F) : ℝ) : ℂ))
    (prod_halfCellCopy_eq_prod_halfPeriodInsertion_timeSteps hp hKm hk hkN hO) b
  try unfold sliceSteps at h
  try unfold sliceBackground at h
  try unfold crossSteps at h
  try unfold sliceSteps
  try unfold sliceBackground
  try unfold crossSteps
  with_reducible_and_instances exact h

/-- **The ordered product of the slab operators of the thick slabs of `K_μ` periods** is the power
`S^{K_μ}` of the period operator. -/
theorem list_prod_ofFn_slabOp_halfPeriodInsertion (hr : 0 < r) (hO : Measurable O) {C : ℝ}
    (hC : ∀ F, |O F| ≤ C) {Km : ℕ} (hKm : Km + 2 = 3 * K μ) :
    (List.ofFn fun J : Fin (Km + 2) ↦ slabOp (stepChamberIntegrand
      (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ) (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
      w ρ M ev (sliceBackground (fun ν ↦ K ν * p) μ)
      (halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O (r := r) J) (fun _ _ ↦ 1)
      (fun _ _ ↦ 1))).prod =
      halfFoldOp p L μ (fun j ↦ K (μ.succAbove j)) O w ρ M r V ev ^ K μ := by
  have h := list_prod_ofFn_eq_pow_of_period_three hKm
    (fun J ↦ slabOp (stepChamberIntegrand (1 : ZMod (K μ * p))
      (crossSteps fun j ↦ K (μ.succAbove j) * p) (Fin 2 ⊕ Fin 2) (halfFrameSpin V) w ρ M ev
      (crossBackground fun j ↦ K (μ.succAbove j) * p)
      (halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O (r := r) J) (fun _ _ ↦ 1)
      (fun _ _ ↦ 1))) _ _ _ fun J ↦
    slabOp_stepChamberIntegrand_halfPeriodInsertion p L μ (fun j ↦ K (μ.succAbove j)) w ρ M V ev
      (1 : ZMod (K μ * p)) hr hO hC J
  try unfold crossSteps at h
  try unfold crossBackground at h
  try unfold halfFoldOp
  try unfold sliceSteps
  try unfold sliceBackground
  try unfold crossSteps
  with_reducible_and_instances exact h

/-- **The trace of the ordered product of the slab operators of `K_μ` periods** is the trace of
`S^{K_μ}`, on the cross-section of the direction `μ`. -/
theorem tsum_inner_list_prod_slabOp_halfPeriodInsertion (hKμ : 1 ≤ K μ) (hr : 0 < r)
    (hO : Measurable O) {C : ℝ} (hC : ∀ F, |O F| ≤ C) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ K (μ.succAbove j) * p) r 1
      (CrossModes (fun j ↦ K (μ.succAbove j) * p) (Fin 2))))) :
    ∑' i, ⟪b i, (List.ofFn fun J : Fin (3 * K μ - 2 + 2) ↦ slabOp (stepChamberIntegrand
        (1 : ZMod (K μ * p)) (sliceSteps (fun ν ↦ K ν * p) μ) (Fin 2 ⊕ Fin 2) (halfFrameSpin V)
        w ρ M ev (sliceBackground (fun ν ↦ K ν * p) μ)
        (halfPeriodInsertion p μ (fun j ↦ K (μ.succAbove j)) L O J) (fun _ _ ↦ 1)
        (fun _ _ ↦ 1))).prod (b i)⟫_ℂ =
      ∑' i, ⟪b i, (halfFoldOp p L μ (fun j ↦ K (μ.succAbove j)) O w ρ M r V ev ^ K μ)
        (b i)⟫_ℂ := by
  rewrite [list_prod_ofFn_slabOp_halfPeriodInsertion p L K μ M hr hO hC (Km := 3 * K μ - 2)
    (by omega)]
  rfl

/-- **The half-cell torus functional of a bounded base-cell observable is the trace of the powers
of the period operator** ([VT] `eq:transfer-fold-trace` at half-integer width): in a frame `V`
in which the time spin matrix is diagonal, for every countable Hilbert basis,
`Z_K[∏_κ O^{(κ)}] = Tr S^{K_μ}`, `S = A⋆ (X⋆ X) A` (`halfFoldOp`) on the cross-section of the
direction `μ`. -/
theorem ofReal_halfTorusFunctional_eq_tsum_halfFoldOp (hp : p = 2 * L + 3) (hKμ : 1 ≤ K μ)
    (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) (hr : 0 < r)
    (hV : star (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (Matrix.pauli 0) 0 0 (-Matrix.pauli 0) * (V : Matrix (Fin 2 ⊕ Fin 2) _ ℂ) =
        diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1) (hO : IsHalfCellObservable p O) {C : ℝ}
    (hC : ∀ F, |O F| ≤ C) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (sliceMeasure (crossSteps fun j ↦ K (μ.succAbove j) * p) r 1
      (CrossModes (fun j ↦ K (μ.succAbove j) * p) (Fin 2))))) :
    ((halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (halfFoldOp p L μ (fun j ↦ K (μ.succAbove j)) O w ρ M r V ev ^ K μ)
        (b i)⟫_ℂ :=
  (ofReal_halfTorusFunctional_eq_tsum_inner_list_prod p L K μ M hp hKμ hw hρ hr hV hev hO hC
    b).trans (tsum_inner_list_prod_slabOp_halfPeriodInsertion p L K μ M hKμ hr hO.measurable hC b)

end Trace

end AbelianGauge
