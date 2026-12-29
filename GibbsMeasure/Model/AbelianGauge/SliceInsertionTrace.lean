/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertion
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTrace

/-!
# The slab operators of insertion slabs and their trace

The path integral of `integral_exp_mul_berezin_liftRead_eq_integral` runs over the slices `s` and
the temporal gauge parameters `a ∈ [0, r)^{T × Y⁰}`; the link-plane matrix of the slab `e i` reads
the slices `s_{e i}`, `s_{e i + τ}` and the parameters `a(e i, ·)` of its own time. This file
turns it into a trace of slab operators (the kernel form of [LP1, eq:diag-mixed-trace]).

* `integral_cfibreDensity_insStepMatrix_eq_gaugeAverage`: for a gauge-covariant kernel the gauge
  parameters of one insertion slab enter only through the phases of the row modes, so their
  integral is the gauge average with the row charge (`gaugeAverage`, the kernel of `P_G` composed
  with the electric convolution).
* `sliceInsIntegrand`: the slab integrand `w(x')ᴴ Ψ(x, α, x') w(x)` with the magnetic weights of
  the two slices; its transfer operator (`transferOp`, interior `α`) is the slab operator.
* `tsum_inner_list_prod_transferOp_sliceInsIntegrand_eq`: the trace of the product of the slab
  operators is the path integral of the magnetic weights times the slice-transfer weight with the
  link-plane matrices `Ψ` (the transfer-matrix trace formula
  `tsum_inner_list_prod_eq_integral_trace_transferKernel`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 eq:slab-electric-operators, §7.3 (proof of prop:diag-coordinate-insertions,
  eq:diag-mixed-trace).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
open scoped InnerProductSpace ENNReal

namespace AbelianGauge

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {m : ℕ}

section GaugeAverage

variable [DecidableEq Y] {s : Type*} [Fintype s]

/-- **The gauge average of one insertion slab** (step of the reduction of [LP1,
eq:diag-mixed-trace] below): for a gauge-covariant kernel (`hk`), the temporal gauge
parameters `α` of a link plane enter its insertion step matrix only through the diagonal phases of
the modes (`insStepMatrix_add`), so their integral is the gauge average with the charge
`slabCharge l` of the row, the kernel of `P_G` composed with the electric convolution:
`∫ (G Φ(A, ⌊[α] + b⌋, [α], ·)_{l l'})^♯(x - [d α, 0]) dα =
  r^{|Y⁰|} gaugeAverage (slabCharge l) (G Φ(A, ⌊b⌋, 0, ·)_{l l'})^♯ x`,
`⌊·⌋` the lift to `[0, r)`. -/
theorem integral_cfibreDensity_insStepMatrix_eq_gaugeAverage [Fact (0 < r)] (ev : s → ℝ) {q : ℝ}
    (hrq : r * q = 2 * Real.pi) {J S : Type*} [Fintype J] [LinearOrder (J × Fin 2 × s)]
    [Fintype S] (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j)) (L : S → (Fin n → ℤ) × Fin n)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      ExteriorAlgebra.fockWeight (ExteriorAlgebra.modePhase q (siteEval yJ) a) =
        ExteriorAlgebra.fockWeight (ExteriorAlgebra.modePhase q (siteEval yJ) a) * k A' A)
    (G : (CubicalCell Y (Fin n) 1 → ℝ) → ℂ) (A : CubicalCell Y (Fin n) 1 → ℝ)
    (b : CubicalCell Y (Fin n) 0 → AddCircle r) (x : Configuration e' r 1)
    (l l' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ∫ α, cfibreDensity e' r 1 (fun E ↦ G E * insStepMatrix e' s ev cl L k A
        (fun v ↦ (AddCircle.equivIco r 0 ((α v : AddCircle r) + b v) : ℝ))
        (fun v ↦ (α v : AddCircle r)) E l l') (x - realShift e' r 1 (coboundary e' 0 α))
      ∂(Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) =
    ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * gaugeAverage e' r 0 (slabCharge s l)
      (cfibreDensity e' r 1 fun E ↦ G E * insStepMatrix e' s ev cl L k A
        (fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ)) (0 : CubicalCell Y (Fin n) 0 → AddCircle r) E
          l l') x := by
  have hr : 0 < r := Fact.out
  have hpos : (0 : ℝ) < r ^ Fintype.card (CubicalCell Y (Fin n) 0) := pow_pos hr _
  have hstep (α : CubicalCell Y (Fin n) 0 → ℝ) (E : CubicalCell Y (Fin n) 1 → ℝ) :
      insStepMatrix e' s ev cl L k A
        (fun v ↦ (AddCircle.equivIco r 0 ((α v : AddCircle r) + b v) : ℝ))
        (fun v ↦ (α v : AddCircle r)) E l l' = gaugeCharacter r (slabCharge s l) α *
      insStepMatrix e' s ev cl L k A (fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ))
        (0 : CubicalCell Y (Fin n) 0 → AddCircle r) E l l' := by
    set ā : CubicalCell Y (Fin n) 0 → ℝ := fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ) with hā
    set a : CubicalCell Y (Fin n) 0 → ℝ := fun v ↦
      (AddCircle.equivIco r 0 ((α v : AddCircle r) + b v) : ℝ) - ā v with ha
    have h1 : (fun v ↦ (AddCircle.equivIco r 0 ((α v : AddCircle r) + b v) : ℝ)) = ā + a := by
      funext v
      simp only [ha, Pi.add_apply, add_sub_cancel]
    have h2 : (fun v ↦ (a v : AddCircle r)) = fun v ↦ (α v : AddCircle r) := by
      funext v
      simp only [ha, hā, AddCircle.coe_sub, AddCircle.coe_equivIco, add_sub_cancel_right]
    rw [h1, ← h2, show (fun v ↦ (a v : AddCircle r)) = 0 + fun v ↦ (a v : AddCircle r) from
      (zero_add _).symm, insStepMatrix_add e' ev hrq cl yJ hcl L hk, h2,
      ExteriorAlgebra.fockWeight, Matrix.diagonal_mul, prod_slabModePhase_eq_phaseCharacter,
      phaseCharacter_coe]
  have hfun (α : CubicalCell Y (Fin n) 0 → ℝ) :
      cfibreDensity e' r 1 (fun E ↦ G E * insStepMatrix e' s ev cl L k A
        (fun v ↦ (AddCircle.equivIco r 0 ((α v : AddCircle r) + b v) : ℝ))
        (fun v ↦ (α v : AddCircle r)) E l l') (x - realShift e' r 1 (coboundary e' 0 α)) =
      gaugeCharacter r (slabCharge s l) α * cfibreDensity e' r 1 (fun E ↦ G E *
        insStepMatrix e' s ev cl L k A (fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ))
          (0 : CubicalCell Y (Fin n) 0 → AddCircle r) E l l')
          (x - realShift e' r 1 (coboundary e' 0 α)) := by
    rw [← cfibreDensity_const_mul hr.ne']
    congr 1
    funext E
    rw [hstep α E, mul_left_comm]
  rw [integral_congr_ae (ae_of_all _ hfun), gaugeAverage, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul, volume_pi, Measure.restrict_pi_pi]

end GaugeAverage

/-! ### The slab operators of insertion slabs -/

section Operator

variable (e' r) in
/-- **The slab integrand of an insertion slab** at the lower slice `x`, the temporal gauge
parameters `α` of its link plane and the upper slice `x'`: the link-plane matrix `Ψ(x, α, x')`
between the magnetic weights of the two slices, `g(x, α, x') = w_{b'}(x')ᴴ Ψ(x, α, x') w_b(x)`,
`w_b = e^{-‖F + b‖²/4} N` (`magneticWeight`). Its transfer operator (`transferOp`, the interior
`α ∈ [0, r)^{Y⁰}`) is the slab operator of an insertion slab. -/
noncomputable def sliceInsIntegrand (N : Configuration e' r 1 → Matrix I J ℂ)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (Ψ : Configuration e' r 1 → (CubicalCell Y (Fin n) 0 → ℝ) → Configuration e' r 1 →
      Matrix I I ℂ) (x : Configuration e' r 1) (α : CubicalCell Y (Fin n) 0 → ℝ)
    (x' : Configuration e' r 1) : Matrix J J ℂ :=
  (Matrix.of (magneticWeight e' r 0 b' N x'))ᴴ * Ψ x α x' * Matrix.of (magneticWeight e' r 0 b N x)


omit [Fintype T] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The magnetic sandwich preserves finite sums of link-plane matrices. -/
theorem sliceInsIntegrand_finsetSum {κ : Type*} (s : Finset κ)
    (N : Configuration e' r 1 → Matrix I J ℂ) (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (Ψ : κ → Configuration e' r 1 → (CubicalCell Y (Fin n) 0 → ℝ) →
      Configuration e' r 1 → Matrix I I ℂ)
    (x : Configuration e' r 1) (α : CubicalCell Y (Fin n) 0 → ℝ)
    (x' : Configuration e' r 1) :
    sliceInsIntegrand e' r N b b' (fun x α x' ↦ ∑ j ∈ s, Ψ j x α x') x α x' =
      ∑ j ∈ s, sliceInsIntegrand e' r N b b' (Ψ j) x α x' := by
  simp only [sliceInsIntegrand, Matrix.mul_sum, Matrix.sum_mul]

omit [Fintype T] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The slab integrand is the link-plane matrix between the half-slab matrices, scaled by the two
half magnetic weights. -/
theorem sliceInsIntegrand_eq [Fintype Y] [Fintype I] (N : Configuration e' r 1 → Matrix I J ℂ)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (Ψ : Configuration e' r 1 → (CubicalCell Y (Fin n) 0 → ℝ) → Configuration e' r 1 →
      Matrix I I ℂ) (x : Configuration e' r 1) (α : CubicalCell Y (Fin n) 0 → ℝ)
    (x' : Configuration e' r 1) :
    sliceInsIntegrand e' r N b b' Ψ x α x' = (N x')ᴴ * (((Real.exp (-(∑ σ,
      (fieldStrength e' r 1 x' σ + b' σ) ^ 2) / 4) * Real.exp (-(∑ σ,
        (fieldStrength e' r 1 x σ + b σ) ^ 2) / 4) : ℝ) : ℂ) • Ψ x α x') * N x := by
  have hw (c : Configuration e' r 1) (b : CubicalCell Y (Fin n) 2 → ℝ) :
      Matrix.of (magneticWeight e' r 0 b N c) =
        ((Real.exp (-(∑ σ, (fieldStrength e' r 1 c σ + b σ) ^ 2) / 4) : ℝ) : ℂ) • N c := by
    ext i j
    rfl
  rw [sliceInsIntegrand, hw, hw, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  rw [mul_comm]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **The entries of a slab integrand** are below `|I|² C² e^{-‖F(x) + b‖²/4} B` for half-slab
matrices `‖N‖ ≤ C` and link-plane matrices `‖Ψ(x, α, x')‖ ≤ B` entrywise. -/
theorem enorm_sliceInsIntegrand_apply_le {N : Configuration e' r 1 → Matrix I J ℂ} {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (Ψ : Configuration e' r 1 → (CubicalCell Y (Fin n) 0 → ℝ) → Configuration e' r 1 →
      Matrix I I ℂ) (x : Configuration e' r 1) (α : CubicalCell Y (Fin n) 0 → ℝ)
    (x' : Configuration e' r 1) {B : ℝ≥0∞} (hB : ∀ i i', ‖Ψ x α x' i i'‖ₑ ≤ B) (j j' : J) :
    ‖sliceInsIntegrand e' r N b b' Ψ x α x' j j'‖ₑ ≤ Fintype.card I ^ 2 * ENNReal.ofReal C ^ 2 *
      ENNReal.ofReal (Real.exp (-(∑ σ, (fieldStrength e' r 1 x σ + b σ) ^ 2) / 4)) * B := by
  have hw (i : I) (j : J) : ‖magneticWeight e' r 0 b N x i j‖ₑ ≤ ENNReal.ofReal
      (Real.exp (-(∑ σ, (fieldStrength e' r 1 x σ + b σ) ^ 2) / 4)) * ENNReal.ofReal C := by
    rw [magneticWeight, enorm_mul, enorm_complex_ofReal, abs_of_nonneg (Real.exp_pos _).le,
      ← ofReal_norm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hNC x i j)) _
  have hw' (i : I) (j : J) : ‖star (magneticWeight e' r 0 b' N x' i j)‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm, norm_star]
    exact ENNReal.ofReal_le_ofReal (norm_magneticWeight_le b' hNC x' i j)
  simp only [sliceInsIntegrand, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  calc _ ≤ ∑ i', (∑ i, ‖star (magneticWeight e' r 0 b' N x' i j)‖ₑ * ‖Ψ x α x' i i'‖ₑ) *
        ‖magneticWeight e' r 0 b N x i' j'‖ₑ := by
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_)
        rw [enorm_mul]
        exact mul_le_mul_left ((enorm_sum_le _ _).trans_eq (by simp only [enorm_mul])) _
    _ ≤ ∑ _i' : I, (∑ _i : I, ENNReal.ofReal C * B) * (ENNReal.ofReal
        (Real.exp (-(∑ σ, (fieldStrength e' r 1 x σ + b σ) ^ 2) / 4)) * ENNReal.ofReal C) := by
        exact Finset.sum_le_sum fun i' _ ↦ mul_le_mul' (Finset.sum_le_sum fun i _ ↦
          mul_le_mul' (hw' i j) (hB i i')) (hw i' j')
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

variable [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **Square-integrable absolute transfer kernels from a translation bound**: if the entries of the
slab integrand are below `C e^{-‖F(x) + b‖²/4} H(x' - x - [dα, 0])` for a bounded measurable `H`
of finite integral, its absolute transfer kernel with the interior `[0, r)^{Y⁰}` is square
integrable. -/
theorem lintegral_transferAbsKernel_sq_ne_top_of_le [Finite J] (hr : 0 < r)
    {g : Configuration e' r 1 → (CubicalCell Y (Fin n) 0 → ℝ) → Configuration e' r 1 →
      Matrix J J ℂ} (b : CubicalCell Y (Fin n) 2 → ℝ) {H : Configuration e' r 1 → ℝ≥0∞}
    (hH : Measurable H) {M : ℝ≥0∞} (hM : M ≠ ∞) (hHM : ∀ c, H c ≤ M) (hH1 : ∫⁻ c, H c ≠ ∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hg : ∀ x α x' j j', ‖g x α x' j j'‖ₑ ≤ C * ENNReal.ofReal (Real.exp (-(∑ σ,
      (fieldStrength e' r 1 x σ + b σ) ^ 2) / 4)) *
        H (x' - x - realShift e' r 1 (coboundary e' 0 α))) :
    ∫⁻ p, transferAbsKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) g p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have : IsFiniteMeasure (boxMeasure₁ r) := isFiniteMeasure_restrict.2 (by simp)
  set ν := Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r with hν
  have hV : ν Set.univ ≠ ∞ := measure_ne_top _ _
  have hsub := measurable_sub_configuration (e := e') (k := 1) hr.ne'
  have hs : Measurable fun α : CubicalCell Y (Fin n) 0 → ℝ ↦
      realShift e' r 1 (coboundary e' 0 α) :=
    (measurable_realShift (e := e') (r := r) (k := 1)).comp
      (coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable
  have hF : Measurable (Function.uncurry fun (y : Configuration e' r 1)
      (α : CubicalCell Y (Fin n) 0 → ℝ) ↦ H (y - realShift e' r 1 (coboundary e' 0 α))) :=
    hH.comp (hsub.comp (measurable_fst.prodMk (hs.comp measurable_snd)))
  -- the gauge-averaged translation kernel `A(y) = ∫ H(y - [dα, 0]) dα`
  set A : Configuration e' r 1 → ℝ≥0∞ :=
    fun y ↦ ∫⁻ α, H (y - realShift e' r 1 (coboundary e' 0 α)) ∂ν with hA
  have hAm : Measurable A := hF.lintegral_prod_right'
  have hAM (y : Configuration e' r 1) : A y ≤ ν Set.univ * M :=
    (lintegral_mono fun α ↦ hHM _).trans_eq (by rw [lintegral_const, mul_comm])
  have hA1 : ∫⁻ y, A y = ν Set.univ * ∫⁻ c, H c := by
    simp only [hA]
    rw [lintegral_lintegral_swap hF.aemeasurable]
    have h (α : CubicalCell Y (Fin n) 0 → ℝ) :
        ∫⁻ y, H (y - realShift e' r 1 (coboundary e' 0 α)) = ∫⁻ c, H c := by
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right hr _).lintegral_comp hH
    simp only [h, lintegral_const]
    exact mul_comm _ _
  -- the kernel `A(x' - x) C e^{-‖F(x) + b‖²/4}` is square integrable
  have hL2 := memLp_translationKernel_mul (I := J) (J := J) hr
    (κ := fun _ y ↦ ((A y).toReal : ℂ)) (fun _ ↦ Complex.measurable_ofReal.comp hAm.ennreal_toReal)
    (K := ν Set.univ * M) (L := ν Set.univ * ∫⁻ c, H c)
    (fun _ y ↦ by
      rw [enorm_complex_ofReal, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.mul_ne_top hV hM) (hAM y))]
      exact hAM y)
    (fun _ ↦ (lintegral_mono fun y ↦ by
      rw [enorm_complex_ofReal, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le).trans_eq hA1)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hV hM) (ENNReal.mul_ne_top hV hH1))
    (w := fun x _ _ ↦ ((C.toReal * Real.exp (-(∑ σ, (fieldStrength e' r 1 x σ + b σ) ^ 2) / 4) :
      ℝ) : ℂ))
    (fun _ _ ↦ Complex.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun σ _ ↦ (((measurable_pi_apply σ).comp
        measurable_fieldStrength).add_const _).pow_const 2).neg.div_const 4))))
    (fun _ _ ↦ by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2)
        (ENNReal.ofReal_ne_top (r := C.toReal)))
        (lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := e') (k := 1) hr b).ne) ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun c ↦ ?_
      rw [enorm_complex_ofReal, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.exp_pos _).le), ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_pow,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      rw [Real.exp_le_exp]
      push_cast
      linarith)
  refine ne_top_of_le_ne_top (L2Kernel.lintegral_enorm_sq_lt_top hL2).ne
    (lintegral_mono fun p ↦ pow_le_pow_left₀ zero_le ?_ 2)
  -- the pointwise bound
  have hAt := ne_top_of_le_ne_top (ENNReal.mul_ne_top hV hM) (hAM (p.1.1 - p.2.1))
  calc transferAbsKernel ν g p ≤ ∫⁻ α, C * ENNReal.ofReal (Real.exp (-(∑ σ,
        (fieldStrength e' r 1 p.2.1 σ + b σ) ^ 2) / 4)) *
          H (p.1.1 - p.2.1 - realShift e' r 1 (coboundary e' 0 α)) ∂ν :=
        lintegral_mono fun α ↦ hg _ _ _ _ _
    _ = A (p.1.1 - p.2.1) * (C * ENNReal.ofReal (Real.exp (-(∑ σ,
        (fieldStrength e' r 1 p.2.1 σ + b σ) ^ 2) / 4))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)]
        exact mul_comm _ _
    _ = _ := by
        rw [enorm_mul, enorm_complex_ofReal, abs_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hAt, enorm_complex_ofReal, abs_of_nonneg (mul_nonneg
            ENNReal.toReal_nonneg (Real.exp_pos _).le), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hC]

omit [DecidableEq I] in
/-- **The trace of the slab operators of insertion slabs**: for link-plane matrices `Ψₜ(x, α, x')`
whose slab integrands (`sliceInsIntegrand`, the
magnetic weights of `β`) are measurable with square-integrable absolute transfer kernels, in every
countable Hilbert basis of `L²(G × J)`,

`Tr ∏ᵢ 𝔖_{e i} = ∫_{(s, a)} ∏ₜ e^{-‖F(s_t) + β^mag_t‖²/2}
  W(s, Ψ_{e i}(s_{e i}, a(e i, ·), s_{e i + τ}))`,

`𝔖_t` the transfer operator of the slab integrand of the time `t` with the interior
`[0, r)^{Y⁰}` and `W` the slice-transfer weight (`sliceInsTransferWeight`), the times `e i`
decreasing by `τ`. -/
theorem tsum_inner_list_prod_transferOp_sliceInsIntegrand_eq (hr : 0 < r) (e : Fin (m + 2) ≃ T)
    (he : ∀ i, e (finRotate (m + 2) i) + τ = e i) (N : Configuration e' r (0 + 1) → Matrix I J ℂ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    (Ψ : T → Configuration e' r (0 + 1) → (CubicalCell Y (Fin n) 0 → ℝ) →
      Configuration e' r (0 + 1) → Matrix I I ℂ)
    (hg : ∀ t (j j' : J), Measurable fun q : (Configuration e' r (0 + 1) ×
      (CubicalCell Y (Fin n) 0 → ℝ)) × Configuration e' r (0 + 1) ↦ sliceInsIntegrand e' r N
        (spatialSlice t β) (spatialSlice (t + τ) β) (Ψ t) q.1.1 q.1.2 q.2 j j')
    (h2 : ∀ t, ∫⁻ p, transferAbsKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦
      boxMeasure₁ r) (sliceInsIntegrand e' r N (spatialSlice t β) (spatialSlice (t + τ) β)
        (Ψ t)) p ^ 2 ∂((sliceMeasure e' r (0 + 1) J).prod (sliceMeasure e' r (0 + 1) J)) ≠ ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r (0 + 1) J))) :
    ∑' k, ⟪c k, (List.ofFn fun i ↦ transferOp
      (Z := Configuration e' r (0 + 1)) (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦
      boxMeasure₁ r) volume (sliceInsIntegrand e' r N (spatialSlice (e i) β)
        (spatialSlice (e i + τ) β) (Ψ (e i)))).prod (c k)⟫_ℂ =
      ∫ p, ((∏ t, Real.exp (-(∑ σ, (fieldStrength e' r (0 + 1) (p.1 t) σ +
          spatialSlice t β σ) ^ 2) / 2) : ℝ) : ℂ) *
        sliceInsTransferWeight τ e' r e N p.1
          (fun i ↦ Ψ (e i) (p.1 (e i)) (fun v ↦ p.2 (e i, v)) (p.1 (e i + τ)))
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r (0 + 1)))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 0 + 1) hr
  have : IsFiniteMeasure (boxMeasure₁ r) := isFiniteMeasure_restrict.2 (by simp)
  rw [tsum_inner_list_prod_eq_integral_trace_transferKernel
    (Z := Configuration e' r (0 + 1))
    (ζ := (volume : Measure (Configuration e' r (0 + 1))))
    (ν := fun _ ↦ Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
    (fun i ↦ hg (e i)) (fun i ↦ h2 (e i)) _ (fun i ↦ hasL2Kernel_transferOp
      (Z := Configuration e' r (0 + 1)) (hg (e i)) (h2 (e i)))]
  -- the paths of slices and gauge parameters, reindexed by the slabs
  let Φ := (MeasurableEquiv.piCongrLeft (fun _ ↦ Configuration e' r (0 + 1)) e).symm.prodCongr
    ((MeasurableEquiv.curry T (CubicalCell Y (Fin n) 0) ℝ).trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ CubicalCell Y (Fin n) 0 → ℝ) e).symm)
  have hΦ : MeasurePreserving Φ
      ((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r (0 + 1)))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r))
      ((Measure.pi fun _ : Fin (m + 2) ↦ (volume : Measure (Configuration e' r (0 + 1)))).prod
        (Measure.pi fun _ : Fin (m + 2) ↦
          Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) :=
    (MeasurePreserving.symm _ (measurePreserving_piCongrLeft
      (fun _ : T ↦ (volume : Measure (Configuration e' r (0 + 1)))) e)).prod
      ((measurePreserving_curry_pi T (CubicalCell Y (Fin n) 0) (boxMeasure₁ r)).trans
        (MeasurePreserving.symm _ (measurePreserving_piCongrLeft
          (fun _ : T ↦ Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) e)))
  rw [← hΦ.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hrot (i : Fin (m + 2)) : e ((finRotate (m + 2)).symm i) = e i + τ := by
    have := he ((finRotate (m + 2)).symm i)
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  have hΦ1 (j : Fin (m + 2)) : (Φ p).1 j = p.1 (e j) := rfl
  have hΦ2 (j : Fin (m + 2)) : (Φ p).2 j = fun v ↦ p.2 (e j, v) := rfl
  simp only [hΦ1, hΦ2, hrot, sliceInsIntegrand_eq]
  set f : T → ℝ := fun t ↦ Real.exp (-(∑ σ, (fieldStrength e' r (0 + 1) (p.1 t) σ +
    spatialSlice t β σ) ^ 2) / 4) with hf
  have hprod : ∏ t, Real.exp (-(∑ σ, (fieldStrength e' r (0 + 1) (p.1 t) σ +
      spatialSlice t β σ) ^ 2) / 2) = ∏ i, (f (e i + τ) * f (e i)) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_equiv ((finRotate (m + 2)).symm.trans e)
        (fun i ↦ f (e i + τ)) f (fun i ↦ by rw [Equiv.trans_apply, hrot]),
      Fintype.prod_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hf, ← Real.exp_add]
    congr 1
    ring
  rw [hprod, Complex.ofReal_prod, ← sliceInsTransferWeight_smul]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] [MeasurableSingletonClass J] in
/-- **The fibre densities at a slab step are measurable** in the lower slice, the gauge parameters
and the upper slice: `(x, α, x') ↦ h(x, α)^♯(x' - x - [dα, 0])`, for a measurable family `h` with
finite fibre densities of the norms. -/
theorem measurable_cfibreDensity_sub_realShift (hr : 0 < r)
    {h : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ) → (CubicalCell Y (Fin n) 1 → ℝ) →
      ℂ} (hh : Measurable (Function.uncurry h))
    (hfd : ∀ p c, fibreDensity e' r 1 (fun E ↦ ‖h p E‖ₑ) c ≠ ∞) :
    Measurable fun q : (Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) ×
        Configuration e' r 1 ↦
      cfibreDensity e' r 1 (h q.1) (q.2 - q.1.1 - realShift e' r 1 (coboundary e' 0 q.1.2)) := by
  have hsub := measurable_sub_configuration (e := e') (k := 1) hr.ne'
  have hq : Measurable fun q : (Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) ×
      Configuration e' r 1 ↦ (q.1, q.2 - q.1.1 - realShift e' r 1 (coboundary e' 0 q.1.2)) :=
    measurable_fst.prodMk (hsub.comp ((hsub.comp (measurable_snd.prodMk
      (measurable_fst.comp measurable_fst))).prodMk ((measurable_realShift (e := e') (r := r)
        (k := 1)).comp ((coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable
          |>.comp (measurable_snd.comp measurable_fst)))))
  have hfun : (fun q : (Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) ×
      Configuration e' r 1 ↦
        cfibreDensity e' r 1 (h q.1) (q.2 - q.1.1 - realShift e' r 1 (coboundary e' 0 q.1.2))) =
      fun q ↦ ∑ j, Complex.nnPartCoeff j * ((fibreDensity e' r 1
        (fun E ↦ Complex.nnPart (h q.1 E) j)
          (q.2 - q.1.1 - realShift e' r 1 (coboundary e' 0 q.1.2))).toReal : ℂ) :=
    funext fun q ↦ cfibreDensity_eq_sum_nnPart hr.ne' _ (hfd _ _)
  rw [hfun]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (Complex.measurable_ofReal.comp
    ((measurable_fibreDensity_uncurry (e := e') (k := 1)
      (h := fun p E ↦ Complex.nnPart (h p E) j) hr.ne'
        ((Complex.measurable_nnPart j).comp hh)).comp hq).ennreal_toReal)

omit [DecidableEq I] [Fintype J] [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
/-- **The slab integrands of fibre-density link-plane matrices are measurable**: the link-plane
matrix `Ψ(x, α, x')_{i i'} = h_{i i'}(x, α)^♯(x' - x - [dα, 0])` of a measurable family below a
Gaussian, between measurable half-slab matrices. -/
theorem measurable_sliceInsIntegrand_cfibreDensity_apply (hr : 0 < r)
    {N : Configuration e' r 1 → Matrix I J ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    {h : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ) → I → I →
      (CubicalCell Y (Fin n) 1 → ℝ) → ℂ}
    (hh : ∀ i i', Measurable (Function.uncurry fun p E ↦ h p i i' E)) {C ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ p i i' E, ‖h p i i' E‖ ≤ C * Real.exp (-(ε * ∑ σ, E σ ^ 2))) (j j' : J) :
    Measurable fun q : (Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) ×
        Configuration e' r 1 ↦
      sliceInsIntegrand e' r N b b' (fun x α x' ↦ Matrix.of fun i i' ↦ cfibreDensity e' r 1
        (h (x, α) i i') (x' - x - realShift e' r 1 (coboundary e' 0 α))) q.1.1 q.1.2 q.2 j j' := by
  have hΨ (i i' : I) := measurable_cfibreDensity_sub_realShift hr (h := fun p E ↦ h p i i' E)
    (hh i i') fun p c ↦ fibreDensity_ne_top_of_le_exp_neg_mul hr hε (fun E ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hdom p i i' E)) c
  have hw (b : CubicalCell Y (Fin n) 2 → ℝ) (i : I) (j : J) :=
    measurable_magneticWeight (e := e') (r := r) (k := 0) b hN i j
  simp only [sliceInsIntegrand, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.measurable_sum _ fun i' _ ↦ (Finset.measurable_sum _ fun i _ ↦ ?_).mul
    ((hw b i' j').comp (measurable_fst.comp measurable_fst))
  exact (continuous_star.measurable.comp ((hw b' i j).comp measurable_snd)).mul (hΨ i i')

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **The slab integrands of fibre-density link-plane matrices have square-integrable absolute
transfer kernels**: for `Ψ(x, α, x')_{i i'} =
h_{i i'}(x, α)^♯(x' - x - [dα, 0])` with `‖h_{i i'}(x, α)(E)‖ ≤ C e^{-ε ‖E‖²}`, `ε > 0`, and
bounded half-slab matrices. -/
theorem lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top [Finite J]
    (hr : 0 < r)
    {N : Configuration e' r 1 → Matrix I J ℂ} {CN : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    {h : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ) → I → I →
      (CubicalCell Y (Fin n) 1 → ℝ) → ℂ} {C ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ p i i' E, ‖h p i i' E‖ ≤ C * Real.exp (-(ε * ∑ σ, E σ ^ 2))) :
    ∫⁻ p, transferAbsKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x α x' ↦ Matrix.of fun i i' ↦ cfibreDensity e' r 1
        (h (x, α) i i') (x' - x - realShift e' r 1 (coboundary e' 0 α))) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
  obtain ⟨M, hM, hHM, hH1⟩ := exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e') (k := 1) hr
    C hε
  refine lintegral_transferAbsKernel_sq_ne_top_of_le hr b
    (measurable_fibreDensity (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun σ _ ↦
        (measurable_pi_apply σ).pow_const 2)).neg)))) hM hHM hH1
    (C := Fintype.card I ^ 2 * ENNReal.ofReal CN ^ 2) (by finiteness) fun x α x' j j' ↦ ?_
  refine enorm_sliceInsIntegrand_apply_le hNC b b' _ x α x' (fun i i' ↦ ?_) j j'
  refine (enorm_cfibreDensity_le hr.ne' _ _).trans (fibreDensity_mono hr.ne' (fun E ↦ ?_) _)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hdom (x, α) i i' E)

omit [DecidableEq I] [Fintype J] [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
/-- **The transfer kernel of a slab integrand** is the slab integrand of the averaged link-plane
matrix `Ψ̄(x, x') = ∫ Ψ(x, α, x') dν(α)`, for link-plane matrices with integrable entries. -/
theorem transferKernel_sliceInsIntegrand {ν : Measure (CubicalCell Y (Fin n) 0 → ℝ)}
    (N : Configuration e' r 1 → Matrix I J ℂ) (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    {Ψ : Configuration e' r 1 → (CubicalCell Y (Fin n) 0 → ℝ) → Configuration e' r 1 →
      Matrix I I ℂ} (hΨ : ∀ x x' i i', Integrable (fun α ↦ Ψ x α x' i i') ν)
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    transferKernel ν (sliceInsIntegrand e' r N b b' Ψ) p =
      sliceInsIntegrand e' r N b b' (fun x _ x' ↦ Matrix.of fun i i' ↦ ∫ α, Ψ x α x' i i' ∂ν)
        p.2.1 0 p.1.1 p.1.2 p.2.2 := by
  simp only [transferKernel, sliceInsIntegrand, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rw [integral_finsetSum _ fun i' _ ↦ (integrable_finsetSum _ fun i _ ↦
    (hΨ _ _ i i').const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [integral_mul_const, integral_finsetSum _ fun i _ ↦ (hΨ _ _ i i').const_mul _]
  simp only [integral_const_mul]

end Operator

/-! ### The slab operators of insertion slabs -/

section Insertion

variable [DecidableEq Y] {s : Type*} [Fintype s] [DecidableEq s]

omit [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq Y] [DecidableEq s] in
/-- **The entries of the insertion step matrices are below a Gaussian in the electric field**
(the entrywise form of `exists_sum_norm_exp_mul_insStepMatrix_le`), with an electric character
`e^{i⟨β, E⟩}`. -/
theorem exists_norm_exp_mul_insStepMatrix_apply_le {ev : s → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    {J S : Type*} [Fintype J] [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y)
    {L : S → (Fin n → ℤ) × Fin n} (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    {C ε : ℝ} (hε : 0 < ε)
    (hk : ∀ A' A a b, ‖k A' A a b‖ ≤ C * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    (β : CubicalCell Y (Fin n) 1 → ℝ) :
    ∃ C', ∀ A ā (θ : CubicalCell Y (Fin n) 0 → AddCircle r) E l l',
      ‖(Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) *
        insStepMatrix e' s ev cl L k A ā θ E l l'‖ ≤
        C' * Real.exp (-(min ε (1 / 2) / 2 * ∑ σ, E σ ^ 2)) := by
  obtain ⟨C', -, hC'⟩ := exists_sum_norm_exp_mul_insStepMatrix_le e' (r := r) hev cl hL hε hk
  refine ⟨C', fun A ā θ E l l' ↦ le_trans ?_ (hC' A ā θ E)⟩
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← norm_mul]
  refine (Finset.single_le_sum (f := fun l' ↦ ‖(Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
    insStepMatrix e' s ev cl L k A ā θ E l l'‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ l')).trans ?_
  exact Finset.single_le_sum (f := fun l ↦ ∑ l', ‖(Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
    insStepMatrix e' s ev cl L k A ā θ E l l'‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)


omit [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq s]
  [DecidableEq Y] in
/-- An insertion slab has a square-integrable transfer kernel. Strict Gaussian decay
on its local links and the retained heat on the other links control the electric difference;
the two magnetic weights control the full product of slice configurations. -/
theorem memLp_transferKernel_sliceInsIntegrand_insLinkMatrix [Fact (0 < r)]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Finite J]
    {ev : s → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) {Jloc S : Type*} [Fintype Jloc]
    [LinearOrder (Jloc × Fin 2 × s)] [Fintype S] (cl : Jloc ↪ SlabLabel n Y)
    {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {k : (S → ℝ) → (S → ℝ) →
      Matrix (Finset (Jloc × Fin 2 × s)) (Finset (Jloc × Fin 2 × s)) ℂ}
    (hkm : ∀ a b, Measurable (Function.uncurry fun A' A ↦ k A' A a b))
    {C ε : ℝ} (hε : 0 < ε)
    (hkb : ∀ A' A a b, ‖k A' A a b‖ ≤ C * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    {Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ} (hĀ : Measurable Ā)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    MemLp (transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' (insLinkMatrix e' s ev cl L k Ā bph β))) 2
      ((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) := by
  have hr : 0 < r := Fact.out
  let h : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ) →
      Finset (SlabIndex s n Y ×ₗ Fin 2) → Finset (SlabIndex s n Y ×ₗ Fin 2) →
        (CubicalCell Y (Fin n) 1 → ℝ) → ℂ := fun z i i' E ↦
    (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
      Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) *
      insStepMatrix e' s ev cl L k (Ā z.1)
        (fun v ↦ (AddCircle.equivIco r 0 ((z.2 v : AddCircle r) + bph v) : ℝ))
        (fun v ↦ (z.2 v : AddCircle r)) E i i'
  obtain ⟨C', hC'⟩ := exists_norm_exp_mul_insStepMatrix_apply_le (r := r) hev cl hL hε hkb β
  have hε' : 0 < min ε (1 / 2) / 2 := by positivity
  have hdom z i i' E : ‖h z i i' E‖ ≤
      C' * Real.exp (-(min ε (1 / 2) / 2 * ∑ σ, E σ ^ 2)) := hC' _ _ _ E i i'
  have hθ : Measurable fun z : (Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) ×
      (CubicalCell Y (Fin n) 1 → ℝ) ↦ fun v ↦ (z.1.2 v : AddCircle r) :=
    measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
  have hh i i' : Measurable (Function.uncurry fun z E ↦ h z i i' E) :=
    ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun σ _ ↦ ((measurable_pi_apply σ).comp measurable_snd).pow_const
        2).neg.div_const 2))).mul ((by fun_prop : Continuous fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
          Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I)).measurable.comp measurable_snd)).mul
      (measurable_insStepMatrix_apply e' ev cl L hkm
        (hĀ.comp (measurable_fst.comp measurable_fst))
        (measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
          ((AddCircle.measurableEquivIco r 0).measurable.comp
            (((measurable_pi_apply v).comp hθ).add_const _))) hθ measurable_snd i i')
  have hm := measurable_sliceInsIntegrand_cfibreDensity_apply hr hN b b'
    (h := h) hh hε' hdom
  have h2 := lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top
    hr hNC b b' (h := h) hε' hdom
  exact memLp_transferKernel (ν := Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
    (ζ := (volume : Measure (Configuration e' r 1))) hm h2

omit [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq s]
  [DecidableEq Y] in
/-- Every entry of an insertion link matrix is integrable in its temporal gauge parameters.
A strict Gaussian bound on the local kernel supplies a bounded periodisation; neither a
measurable choice of the fixed spatial lift nor gauge covariance is needed here. -/
theorem integrable_insLinkMatrix [Fact (0 < r)] {ev : s → ℝ}
    (hev : ∀ σ, |ev σ| ≤ 1) {J S : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y)
    {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hkm : ∀ a b, Measurable (Function.uncurry fun A' A ↦ k A' A a b))
    {C ε : ℝ} (hε : 0 < ε)
    (hkb : ∀ A' A a b, ‖k A' A a b‖ ≤ C * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    (Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (x x' : Configuration e' r 1) (i i' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Integrable (fun α ↦ insLinkMatrix e' s ev cl L k Ā bph β x α x' i i')
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
  let : DecidableEq Y := Classical.decEq Y
  have hr : 0 < r := Fact.out
  have : IsFiniteMeasure (boxMeasure₁ r) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C', hC'⟩ := exists_norm_exp_mul_insStepMatrix_apply_le (r := r) hev cl hL hε hkb β
  have hε' : 0 < min ε (1 / 2) / 2 := by positivity
  obtain ⟨M, hM, hHM, -⟩ := exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e') (k := 1) hr
    C' hε'
  simp only [insLinkMatrix, Matrix.of_apply]
  let h : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ) →
      (CubicalCell Y (Fin n) 1 → ℝ) → ℂ := fun z E ↦
    (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) *
      insStepMatrix e' s ev cl L k (Ā x)
      (fun v ↦ (AddCircle.equivIco r 0 ((z.2 v : AddCircle r) + bph v) : ℝ))
      (fun v ↦ (z.2 v : AddCircle r)) E i i'
  have hθ : Measurable fun z : (Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) ×
      (CubicalCell Y (Fin n) 1 → ℝ) ↦ fun v ↦ (z.1.2 v : AddCircle r) :=
    measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
  have hh : Measurable (Function.uncurry h) :=
    ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun σ _ ↦ ((measurable_pi_apply σ).comp measurable_snd).pow_const
        2).neg.div_const 2))).mul ((by fun_prop : Continuous fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
          Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I)).measurable.comp measurable_snd)).mul
      (measurable_insStepMatrix_apply e' ev cl L hkm
          measurable_const (measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
            ((AddCircle.measurableEquivIco r 0).measurable.comp
              (((measurable_pi_apply v).comp hθ).add_const _))) hθ measurable_snd i i')
  have hle (z) (c : Configuration e' r 1) : fibreDensity e' r 1 (fun E ↦ ‖h z E‖ₑ) c ≤
      fibreDensity e' r 1 (fun E ↦ ENNReal.ofReal
        (C' * Real.exp (-(min ε (1 / 2) / 2 * ∑ σ, E σ ^ 2)))) c :=
    fibreDensity_mono hr.ne' (fun E ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC' _ _ _ E i i')) c
  have hm := (measurable_cfibreDensity_sub_realShift hr hh fun z c ↦
    ne_top_of_le_ne_top hM ((hle z c).trans (hHM c))).comp
      (f := fun α : CubicalCell Y (Fin n) 0 → ℝ ↦ ((x, α), x'))
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded_enorm (C := M)
    (by simpa using hM) (ae_of_all _ fun α ↦ ?_)⟩
  exact (enorm_cfibreDensity_le hr.ne' (h (x, α)) _).trans ((hle (x, α) _).trans (hHM _))

omit [Fintype I] [DecidableEq I] [DecidableEq s] in
/-- **The transfer kernel of an insertion slab** (step of the reduction of [LP1,
eq:diag-mixed-trace] below): for a gauge-covariant kernel below a Gaussian, integrating out
the temporal gauge parameters of the link plane
(`integral_cfibreDensity_insStepMatrix_eq_gaugeAverage`) leaves the slab integrand of the
gauge-averaged link-plane matrix
`Ψ̄(x, x')_{i i'} = r^{|Y⁰|} gaugeAverage (slabCharge i) (G Φ(Ā(x), ⌊b⌋, 0)_{i i'})^♯ (x' - x)`,
`G = e^{-‖·‖²/2} e^{i⟨β, ·⟩}` with the electric character of `β` (the kernel
`e^{i⟨β_j, A' - A⟩}` of [LP1, proof of prop:diag-coordinate-insertions]): the kernel of `P_G`
composed with the Bloch-twisted electric convolution on the link plane. -/
theorem transferKernel_sliceInsIntegrand_insLinkMatrix [Fact (0 < r)] {ev : s → ℝ}
    (hev : ∀ σ, |ev σ| ≤ 1) {q : ℝ} (hrq : r * q = 2 * Real.pi) {J S : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j)) {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      ExteriorAlgebra.fockWeight (ExteriorAlgebra.modePhase q (siteEval yJ) a) =
        ExteriorAlgebra.fockWeight (ExteriorAlgebra.modePhase q (siteEval yJ) a) * k A' A)
    (hkm : ∀ a b, Measurable (Function.uncurry fun A' A ↦ k A' A a b)) {C ε : ℝ} (hε : 0 < ε)
    (hkb : ∀ A' A a b, ‖k A' A a b‖ ≤ C * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    (Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ)
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (N : Configuration e' r 1 → Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) I ℂ)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (p : (Configuration e' r 1 × I) × (Configuration e' r 1 × I)) :
    transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (sliceInsIntegrand e' r N b b' (insLinkMatrix e' s ev cl L k Ā bph β)) p =
      sliceInsIntegrand e' r N b b' (fun x _ x' ↦ Matrix.of fun i i' ↦
        ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * gaugeAverage e' r 0
          (slabCharge s i) (cfibreDensity e' r 1 fun E ↦
            (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) *
              insStepMatrix e' s ev cl L k (Ā x) (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
              (0 : CubicalCell Y (Fin n) 0 → AddCircle r) E i i') (x' - x))
        p.2.1 0 p.1.1 p.1.2 p.2.2 := by
  have hint := integrable_insLinkMatrix hev cl hL hkm hε hkb Ā bph β
  rw [transferKernel_sliceInsIntegrand N b b' hint p]
  congr 1
  funext x α' x'
  ext i i'
  simp only [Matrix.of_apply, insLinkMatrix]
  exact integral_cfibreDensity_insStepMatrix_eq_gaugeAverage ev hrq cl yJ hcl L hk _ (Ā x) bph
    (x' - x) i i'

end Insertion

/-! ### The chamber functional with insertions as a trace of slab operators -/

open ExteriorAlgebra in
/-- **Reduction of [LP1, eq:diag-mixed-trace] to a trace of transfer operators**: under the
hypotheses of `integral_exp_mul_berezin_liftRead_eq_integral` (kernels `kₜ` with the conditions of
[LP1, eq:diag-kernel-conditions]), the Maxwell-weighted chamber functional with a curvature
character `φ_β(F) = e^{i⟨β, F⟩}` ([LP1, eq:diag-coordinate-bound]) and the kernel insertions
`G[kₜ]` at the link planes is the trace of the product of the slab operators, in every countable
Hilbert basis of `L²(G × Fock)`:

`∫ e^{-‖F‖²/2} φ_β(F) ∫ e^{G(𝒟)} ∏ᵢ G[k_{e i}] = Tr ∏ᵢ 𝔖_{e i}`,

`𝔖_t` the transfer operator (interior: the temporal gauge parameters `[0, r)^{Y⁰}`) of the slab
integrand `w(x')ᴴ u_t(x) Ψ_t(x, α, x') w(x)` (`sliceInsIntegrand`), `Ψ_t` the link-plane matrix
of the insertion slab `t` with the electric character of `β^el_t` (`insLinkMatrix`),
`u_t = e^{i⟨β^mag_t, F⟩}` the magnetic unitary of the lower slice and `w` the unshifted magnetic
weights of the half-slab matrices. The operators are Hilbert–Schmidt: the link-plane matrices are
fibre densities of functions below a Gaussian in the electric field
(`exists_sum_norm_exp_mul_insStepMatrix_le`). Their kernels are computed by
`transferKernel_sliceInsIntegrand_insLinkMatrix`. Owed for eq:diag-mixed-trace itself
(Divergences row C10-MT): the instance `kₜ = k_X^{(1/4)}` (`regularizedKernel`) and the
identification `𝔖_t = M⋆ K_β^{1/2} (α_β X)_Ξ K_β^{1/2} M u_t` on the quotient. -/
theorem integral_exp_mul_berezin_liftRead_eq_trace [DecidableEq T] [DecidableEq Y] {s : Type*}
    [Fintype s] [DecidableEq s] [Fact (0 < r)] {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {ε : s → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ) {β₀ : Configuration (timeSteps τ e') r 1}
    (hβ₀ : fieldStrength (timeSteps τ e') r 1 β₀ = 0) (hβ₀s : linkField β₀ = slabBackground bgs t₀)
    {J S : T → Type*} [∀ t, Fintype (J t)] [∀ t, LinearOrder (J t × Fin 2 × s)]
    [∀ t, Fintype (S t)] (cl : ∀ t, J t ↪ SlabLabel n Y) (hc : ∀ t j, (cl t j).2.1.right⁻¹ 0 = 0)
    (yJ : ∀ t, J t → Fin n → ℤ)
    (hcl : ∀ t j, (cl t j).1 = Fintype.linearCombination ℤ e' (yJ t j))
    (L : ∀ t, S t → (Fin n → ℤ) × Fin n) (hL : ∀ t, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L t σ).1, (L t σ).2) : CubicalCell Y (Fin n) 1))
    (kr : ∀ t, (S t → ℝ) → (S t → ℝ) →
      Matrix (Finset (J t × Fin 2 × s)) (Finset (J t × Fin 2 × s)) ℂ)
    (hkr : ∀ t A' A I I', kr t A' A I I' ≠ 0 → Even (I'.card + I.card))
    (hk : ∀ t A' A a, kr t (A' + linkGradient (L t) a) (A + linkGradient (L t) a) *
      fockWeight (modePhase q (siteEval (yJ t)) a) =
        fockWeight (modePhase q (siteEval (yJ t)) a) * kr t A' A)
    (hkm : ∀ t a b, Measurable (Function.uncurry fun A' A ↦ kr t A' A a b)) {C ε' : ℝ}
    (hε' : 0 < ε')
    (hkb : ∀ t A' A a b, ‖kr t A' A a b‖ ≤ C * Real.exp (-(ε' * ∑ σ, (A' σ - A σ) ^ 2)))
    (t' : T → ℤ) (ht' : ∀ t, t' t • τ = t) {lo hi : T → Fin (n + 1) → ℤ}
    (hlo : ∀ t, lo t 0 = 2 * t' t - 1) (hhi : ∀ t, hi t 0 = 2 * t' t + 3)
    {H : T → Set (CubicalCell Y (Fin n) 2)}
    (hH : ∀ t, ∀ σ ∈ boxCells coordFrame (fun i ↦ lo t i.succ) (fun i ↦ hi t i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H t)
    (hS : ∀ t σ, linkEquiv (Fin.cons (t' t + 1) (L t σ).1, (L t σ).2.succ) ∈
        boxCells coordFrame (lo t) (hi t) 1 ∧
      linkEquiv (Fin.cons (t' t) (L t σ).1, (L t σ).2.succ) ∈ boxCells coordFrame (lo t) (hi t) 1 ∧
      linkEquiv (Fin.cons (t' t) (L t σ).1, 0) ∈ boxCells coordFrame (lo t) (hi t) 1 ∧
      linkEquiv (Fin.cons (t' t) ((L t σ).1 + Pi.single (L t σ).2 1), 0) ∈
        boxCells coordFrame (lo t) (hi t) 1)
    (hJ : ∀ t j, linkEquiv (Fin.cons (t' t) (yJ t j), 0) ∈ boxCells coordFrame (lo t) (hi t) 1)
    {Ā : T → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ} (hĀm : ∀ t, Measurable (Ā t))
    (hĀ : ∀ t x b, (Ā t x b : AddCircle r) =
      phase e' r (0 + 1) (x + configurationSlice τ e' r 1 t β₀) b)
    (hĀF : ∀ t x, ∀ σ ∈ H t, coboundary e' 1 (Ā t x) σ = fieldStrength e' r (0 + 1) x σ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ (Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ e') r 1 c σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ * fieldStrength (timeSteps τ e') r 1 c σ : ℝ) * Complex.I) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
            (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField c))) *
          (List.ofFn fun i ↦ liftRead (timeHom τ e') (latticeInsKernel (timeHom τ e')
            (fun j ↦ lowerChamber (e i) (cl (e i) j)) (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q
              (t' (e i)) (L (e i)) (yJ (e i)) (kr (e i))) (c + β₀)).prod) =
      ∑' j, ⟪B j, (List.ofFn fun i ↦ transferOp (Z := Configuration e' r (0 + 1))
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦
        boxMeasure₁ r) volume (sliceInsIntegrand e' r (slabMatrix τ e' γ w ρ M ev bgs) 0 0
          fun x α x' ↦ Complex.exp ((∑ σ, spatialSlice (e i) β σ *
              fieldStrength e' r (0 + 1) x σ : ℝ) * Complex.I) •
            insLinkMatrix e' s ev (cl (e i)) (L (e i)) (kr (e i)) (Ā (e i))
              (temporalPhase τ e' r (e i) β₀) (temporalSlice (e i) β) x α x')).prod (B j)⟫_ℂ := by
  have hr : 0 < r := Fact.out
  have hev1 (σ : s) : |ev σ| ≤ 1 := by rcases hev σ with h | h <;> simp [h]
  obtain ⟨CN, hCN⟩ := exists_norm_slabMatrix_le τ e' (r := r) γ w ρ M ev bgs
  -- the link-plane functions of the slabs, with the magnetic character of the lower slice
  let u : T → Configuration e' r (0 + 1) → ℂ := fun t x ↦
    Complex.exp ((∑ σ, spatialSlice t β σ * fieldStrength e' r (0 + 1) x σ : ℝ) * Complex.I)
  let h : ∀ t, Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ) →
      Finset (SlabIndex s n Y ×ₗ Fin 2) → Finset (SlabIndex s n Y ×ₗ Fin 2) →
        (CubicalCell Y (Fin n) 1 → ℝ) → ℂ := fun t p l l' E ↦
    u t p.1 * ((Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
      Complex.exp ((∑ σ, temporalSlice t β σ * E σ : ℝ) * Complex.I) *
      insStepMatrix e' s ev (cl t) (L t) (kr t) (Ā t p.1)
        (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) +
          temporalPhase τ e' r t β₀ v) : ℝ)) (fun v ↦ (p.2 v : AddCircle r)) E l l')
  have hΨ (t : T) (x : Configuration e' r (0 + 1)) (α : CubicalCell Y (Fin n) 0 → ℝ)
      (x' : Configuration e' r (0 + 1)) :
      Complex.exp ((∑ σ, spatialSlice t β σ * fieldStrength e' r (0 + 1) x σ : ℝ) * Complex.I) •
        insLinkMatrix e' s ev (cl t) (L t) (kr t) (Ā t) (temporalPhase τ e' r t β₀)
          (temporalSlice t β) x α x' = Matrix.of fun l l' ↦
        cfibreDensity e' r (0 + 1) (h t (x, α) l l') (x' - x -
          realShift e' r (0 + 1) (coboundary e' 0 α)) := by
    ext l l'
    simp only [insLinkMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h, u]
    rw [cfibreDensity_const_mul hr.ne']
  have hh (t : T) (l l') : Measurable (Function.uncurry fun p E ↦ h t p l l' E) := by
    have hθ : Measurable fun z : (Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ)) ×
        (CubicalCell Y (Fin n) 1 → ℝ) ↦ fun v ↦ (z.1.2 v : AddCircle r) :=
      measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
    have hu : Measurable fun z : (Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ)) ×
        (CubicalCell Y (Fin n) 1 → ℝ) ↦ u t z.1.1 :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (Finset.measurable_sum _
        fun σ _ ↦ measurable_const.mul ((measurable_pi_apply σ).comp
          (measurable_fieldStrength.comp (measurable_fst.comp measurable_fst))))).mul_const _)
    refine hu.mul (((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun σ _ ↦ ((measurable_pi_apply σ).comp measurable_snd).pow_const
        2).neg.div_const 2))).mul ((by fun_prop : Continuous fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
          Complex.exp ((∑ σ, temporalSlice t β σ * E σ : ℝ) * Complex.I)).measurable.comp
            measurable_snd)).mul ?_)
    exact measurable_insStepMatrix_apply e' ev (cl t) (L t) (hkm t)
      ((hĀm t).comp (measurable_fst.comp measurable_fst))
      (measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco r 0).measurable.comp
          (((measurable_pi_apply v).comp hθ).add_const _))) hθ measurable_snd l l'
  have hdom (t : T) : ∃ C', ∀ p l l' E,
      ‖h t p l l' E‖ ≤ C' * Real.exp (-(min ε' (1 / 2) / 2 * ∑ σ, E σ ^ 2)) := by
    obtain ⟨C', hC'⟩ := exists_norm_exp_mul_insStepMatrix_apply_le (r := r) hev1 (cl t) (hL t)
      hε' (hkb t) (temporalSlice t β)
    refine ⟨C', fun p l l' E ↦ ?_⟩
    have := hC' (Ā t p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) +
      temporalPhase τ e' r t β₀ v) : ℝ)) (fun v ↦ (p.2 v : AddCircle r)) E l l'
    simp only [h, u, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one] at this ⊢
    exact this
  choose C' hC' using hdom
  have hε'' : 0 < min ε' (1 / 2) / 2 := by positivity
  rw [integral_exp_mul_berezin_liftRead_eq_integral τ e' e he hγ hγγ hγ0 hev hw0 hwl hρ M bgs t₀
    hrq hε hβ₀ hβ₀s cl hc yJ hcl L hL kr hkr hk hkm hε' hkb t' ht' hlo hhi hH hS hJ hĀm hĀ hĀF β]
  have key := tsum_inner_list_prod_transferOp_sliceInsIntegrand_eq hr e he
    (slabMatrix τ e' γ w ρ M ev bgs) 0 (fun t x α x' ↦ Matrix.of fun l l' ↦
      cfibreDensity e' r (0 + 1) (h t (x, α) l l')
        (x' - x - realShift e' r (0 + 1) (coboundary e' 0 α)))
    (fun t ↦ measurable_sliceInsIntegrand_cfibreDensity_apply hr
      (measurable_slabMatrix_apply τ e' γ w ρ M ev bgs) _ _ (h := h t) (hh t) hε'' (hC' t))
    (fun t ↦ lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top hr hCN _ _
      (h := h t) hε'' (hC' t)) B
  have h0s (t : T) : spatialSlice t (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) = 0 := rfl
  simp only [h0s, Pi.zero_apply, add_zero] at key
  simp only [hΨ]
  exact key.symm

end AbelianGauge
