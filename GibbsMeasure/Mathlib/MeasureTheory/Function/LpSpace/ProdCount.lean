/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ScalarMultiplication

/-!
# `L²` of a product with counting measure

For a finite type `I` with counting measure, `L²(μ × count)` is the Hilbert direct sum of `|I|`
copies of `L²(μ)`: a function is the family of its **fibres** `f(·, j)` (`MeasureTheory.Lp.fibre`),
with `‖f‖² = ∑ⱼ ‖f(·, j)‖²` (`MeasureTheory.Lp.norm_sq_eq_sum_norm_fibre_sq`), and a function on
`α` is placed in the fibre `i` by `MeasureTheory.Lp.ofFibre`. A matrix `M` on `I` acts on the
fibres, `(M f)(x, i) = ∑ⱼ M i j f(x, j)` (`MeasureTheory.Lp.fibreMatrix`): the operator
`1 ⊗ M` on `L²(μ) ⊗ ℂ^I`.

## Main results

* `MeasureTheory.ae_prod_count_iff`: almost everywhere for `μ × count` is almost everywhere on
  every fibre.
* `MeasureTheory.lintegral_prod_count`, `MeasureTheory.integral_prod_count`:
  `∫ F d(μ × count) = ∑ⱼ ∫ F(·, j) dμ`.
* `MeasureTheory.Lp.coeFn_fibre`, `MeasureTheory.Lp.coeFn_ofFibre`,
  `MeasureTheory.Lp.coeFn_fibreMatrix`, `MeasureTheory.Lp.fibre_ofFibre`,
  `MeasureTheory.Lp.sum_ofFibre_fibre`, `MeasureTheory.Lp.fibre_fibreMatrix`,
  `MeasureTheory.Lp.fibreMatrix_one`, `MeasureTheory.Lp.fibreMatrix_mul`.
* `MeasureTheory.Lp.inner_ofFibre_left`: the fibre inclusion is the adjoint of the fibre;
  `MeasureTheory.Lp.adjoint_fibreMatrix`: `(1 ⊗ M)† = 1 ⊗ Mᴴ`.
* Diagonal matrices act mode by mode: `MeasureTheory.Lp.fibreMatrix_diagonal`
  (`1 ⊗ diag w = ∑ᵢ wᵢ Pᵢ`), `MeasureTheory.Lp.inner_fibreMatrix_diagonal`,
  `MeasureTheory.Lp.norm_fibreMatrix_diagonal_le` (`‖1 ⊗ diag w‖ ≤ ∑ᵢ ‖wᵢ‖`) and
  `MeasureTheory.Lp.fibreMatrix_diagonal_const_comp` (a constant diagonal is a scalar).
* `MeasureTheory.Lp.fibreMatrixMul m`: multiplication by an essentially bounded matrix function,
  `(M_m f)(x, i) = ∑ⱼ m(x)_{ij} f(x, j)` from `L²(μ × count_J)` to `L²(μ × count_I)`
  (`MeasureTheory.Lp.coeFn_fibreMatrixMul`); a kernel operator after it has the kernel
  `(y, (x, j)) ↦ ∑ₗ K(y, (x, l)) m(x)_{lj}` (`MeasureTheory.HasL2Kernel.comp_fibreMatrixMul`), and a
  matrix field after a kernel operator has the kernel
  `((x, i), y) ↦ ∑ₗ m(x)_{il} K((x, l), y)` (`HasL2Kernel.fibreMatrixMul_comp`).
  Constant fields recover `fibreMatrix` and `HasL2Kernel.fibreMatrix_comp`.
  `HasL2Kernel.fibreMatrixMul_sandwich` puts independent fields on both sides.
* `MeasureTheory.integrable_prod_count_of_forall`, `MeasureTheory.MemLp.fibre`: integrability and
  square integrability fibre by fibre.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {α I : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] [MeasurableSpace I]
  [MeasurableSingletonClass I] [Finite I]

omit [SFinite μ] in
/-- **Almost everywhere for a product with counting measure** is almost everywhere on every
fibre. -/
theorem ae_prod_count_iff {P : α × I → Prop} :
    (∀ᵐ q ∂μ.prod Measure.count, P q) ↔ ∀ i, ∀ᵐ x ∂μ, P (x, i) := by
  simp only [ae_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have h1 : μ.prod Measure.count ({x | ¬P (x, i)} ×ˢ {i}) = 0 := by
      refine measure_mono_null ?_ h
      rintro ⟨x, j⟩ ⟨hx, rfl⟩
      exact hx
    rwa [Measure.prod_prod, Measure.count_singleton, mul_one] at h1
  · have := Fintype.ofFinite I
    refine measure_mono_null (t := ⋃ i, {x | ¬P (x, i)} ×ˢ {i}) ?_
      (measure_iUnion_null fun i ↦ ?_)
    · rintro ⟨x, j⟩ hq
      exact mem_iUnion.2 ⟨j, hq, rfl⟩
    · rw [Measure.prod_prod, h i, zero_mul]

omit [SFinite μ] in
/-- **The fibre inclusion `x ↦ (x, j)` is dominated by the product with counting measure.** -/
theorem map_prodMk_right_le_prod_count (j : I) :
    μ.map (fun x ↦ (x, j)) ≤ μ.prod Measure.count := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.map_apply measurable_prodMk_right hA]
  calc μ ((fun x ↦ (x, j)) ⁻¹' A)
      = μ.prod Measure.count (((fun x ↦ (x, j)) ⁻¹' A) ×ˢ {j}) := by
        rw [Measure.prod_prod, Measure.count_singleton, mul_one]
    _ ≤ μ.prod Measure.count A := measure_mono (by rintro ⟨x, i⟩ ⟨hx, rfl⟩; exact hx)

/-- **The integral for a product with counting measure** is the sum of the fibre integrals. -/
theorem lintegral_prod_count [Fintype I] {F : α × I → ℝ≥0∞}
    (hF : AEMeasurable F (μ.prod Measure.count)) :
    ∫⁻ q, F q ∂μ.prod Measure.count = ∑ j, ∫⁻ x, F (x, j) ∂μ := by
  rw [lintegral_prod_symm _ hF, lintegral_fintype]
  simp

/-- **The Bochner integral for a product with counting measure** is the sum of the fibre
integrals. -/
theorem integral_prod_count [Fintype I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : α × I → E} (hF : Integrable F (μ.prod Measure.count)) :
    ∫ q, F q ∂μ.prod Measure.count = ∑ j, ∫ x, F (x, j) ∂μ := by
  rw [integral_prod_symm F hF, integral_fintype (μ := Measure.count)
    (f := fun j ↦ ∫ x, F (x, j) ∂μ) hF.integral_prod_right]
  simp [measureReal_def]

omit [SFinite μ] in
/-- **A function on `μ × count` with integrable fibres is integrable.** -/
theorem integrable_prod_count_of_forall {F : α × I → ℂ}
    (h : ∀ i, Integrable (fun x ↦ F (x, i)) μ) : Integrable F (μ.prod Measure.count) := by
  classical
  have := Fintype.ofFinite I
  have hF : F = fun q ↦ ∑ i, F (q.1, i) * (if q.2 = i then (1 : ℂ) else 0) := by
    funext q
    rw [Finset.sum_eq_single q.2 (fun i _ hi ↦ by rw [ite_eq_right (Ne.symm hi), mul_zero])
      (by simp), ite_eq_left rfl, mul_one]
  rw [hF]
  exact integrable_finsetSum _ fun i _ ↦
    (h i).mul_prod (g := fun j : I ↦ if j = i then (1 : ℂ) else 0) Integrable.of_finite

omit [SFinite μ] in
/-- Membership on a finite counting factor is membership on every fibre. -/
theorem memLp_prod_count_iff {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {F : α × I → E} :
    MemLp F p (μ.prod Measure.count) ↔ ∀ i, MemLp (fun x ↦ F (x, i)) p μ := by
  constructor
  · intro h i
    exact (h.mono_measure (map_prodMk_right_le_prod_count i)).comp_of_map
      measurable_prodMk_right.aemeasurable
  · intro h
    classical
    let : Fintype I := Fintype.ofFinite I
    have heq : F = fun q ↦ ∑ i, (Prod.snd ⁻¹' ({i} : Set I)).indicator
        (fun q : α × I ↦ F (q.1, i)) q := by
      funext q
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
      simp
    rw [heq]
    exact memLp_finsetSum Finset.univ fun i _ ↦
      ((h i).comp_fst (Measure.count : Measure I)).indicator
        (measurable_snd (measurableSet_singleton i)).nullMeasurableSet


omit [SFinite μ] in
/-- Membership on a product with counting measure implies membership on every fibre. -/
theorem MemLp.fibre {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {F : α × I → E}
    (hF : MemLp F p (μ.prod Measure.count)) (i : I) :
    MemLp (fun x ↦ F (x, i)) p μ :=
  memLp_prod_count_iff.mp hF i

namespace Lp

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [SFinite μ] in
theorem memLp_fibre (f : Lp E 2 (μ.prod (Measure.count : Measure I))) (j : I) :
    MemLp (fun x ↦ f (x, j)) 2 μ :=
  ((Lp.memLp f).mono_measure (map_prodMk_right_le_prod_count j)).comp_of_map
    measurable_prodMk_right.aemeasurable

omit [SFinite μ] in
theorem eLpNorm_fibre_le (f : Lp E 2 (μ.prod (Measure.count : Measure I))) (j : I) :
    eLpNorm (fun x ↦ f (x, j)) 2 μ ≤ eLpNorm f 2 (μ.prod (Measure.count : Measure I)) := by
  have hmap := map_prodMk_right_le_prod_count (μ := μ) j
  exact (eLpNorm_map_measure ((Lp.aestronglyMeasurable f).mono_measure hmap)
    measurable_prodMk_right.aemeasurable).symm.trans_le (eLpNorm_mono_measure _ hmap)

variable (𝕜) in
/-- **The fibre** `f ↦ f(·, j)` of `L²(μ × count)`. -/
def fibre (j : I) : Lp E 2 (μ.prod (Measure.count : Measure I)) →L[𝕜] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_fibre f j).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_prod_count_iff.1 (Lp.coeFn_add f g) j)
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_prod_count_iff.1 (Lp.coeFn_smul c f) j) }
    1 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, one_mul, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_fibre_le f j)

omit [SFinite μ] in
theorem coeFn_fibre (j : I) (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    (fibre 𝕜 j f : α → E) =ᵐ[μ] fun x ↦ f (x, j) :=
  (memLp_fibre f j).coeFn_toLp

omit [Finite I] in
/-- **The squared `L²` norm is the integral of the squared norm.** -/
theorem eLpNorm_two_sq {β : Type*} [MeasurableSpace β] {ν : Measure β} {h : β → E}
    (hh : AEStronglyMeasurable h ν) : eLpNorm h 2 ν ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 ∂ν := by
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := ν) two_ne_zero hh
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
  exact h2

/-- **The squared `L²` norm for a product with counting measure** is the sum over the fibres. -/
theorem eLpNorm_two_sq_prod_count [Fintype I] {h : α × I → E}
    (hh : AEStronglyMeasurable h (μ.prod (Measure.count : Measure I))) :
    eLpNorm h 2 (μ.prod (Measure.count : Measure I)) ^ 2 = ∑ j, ∫⁻ x, ‖h (x, j)‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_two_sq hh, lintegral_prod_count (hh.enorm.pow_const 2)]

/-- **Parseval for the fibres**: `‖f‖² = ∑ⱼ ‖f(·, j)‖²`. -/
theorem enorm_sq_eq_sum_enorm_fibre_sq [Fintype I]
    (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    ‖f‖ₑ ^ 2 = ∑ j, ‖fibre 𝕜 j f‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_two_sq_prod_count (Lp.aestronglyMeasurable f)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lp.enorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
  exact lintegral_congr_ae ((coeFn_fibre (𝕜 := 𝕜) j f).mono fun x hx ↦ by simp only [hx])

theorem norm_sq_eq_sum_norm_fibre_sq [Fintype I] (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    ‖f‖ ^ 2 = ∑ j, ‖fibre 𝕜 j f‖ ^ 2 := by
  have h := congrArg ENNReal.toReal (enorm_sq_eq_sum_enorm_fibre_sq (𝕜 := 𝕜) f)
  rw [ENNReal.toReal_sum fun j _ ↦ by simp] at h
  simpa only [ENNReal.toReal_pow, toReal_enorm] using h

omit [SFinite μ] in
theorem memLp_ofFibre (g : Lp E 2 μ) (i : I) :
    MemLp ((Prod.snd ⁻¹' {i}).indicator fun q : α × I ↦ g q.1) 2
      (μ.prod (Measure.count : Measure I)) :=
  ((Lp.memLp g).comp_fst Measure.count).indicator
    (measurable_snd (measurableSet_singleton i)).nullMeasurableSet

theorem eLpNorm_ofFibre (g : Lp E 2 μ) (i : I) :
    eLpNorm ((Prod.snd ⁻¹' {i}).indicator fun q : α × I ↦ g q.1) 2
      (μ.prod (Measure.count : Measure I)) =
      eLpNorm g 2 μ := by
  have := Fintype.ofFinite I
  have h : eLpNorm ((Prod.snd ⁻¹' {i}).indicator fun q : α × I ↦ g q.1) 2
      (μ.prod (Measure.count : Measure I)) ^ 2 = eLpNorm g 2 μ ^ 2 := by
    rw [eLpNorm_two_sq_prod_count (memLp_ofFibre g i).aestronglyMeasurable,
      eLpNorm_two_sq (Lp.aestronglyMeasurable g),
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [indicator, hj]) (by simp)]
    simp [indicator]
  calc _ = _ := (ENNReal.pow_rpow_inv_natCast (n := 2) two_ne_zero _).symm
    _ = eLpNorm g 2 μ := by rw [h, ENNReal.pow_rpow_inv_natCast two_ne_zero]

variable (𝕜) in
/-- **The inclusion of the fibre `i`**: `g ↦ ((x, i') ↦ [i' = i] g x)`. -/
def ofFibre (i : I) : Lp E 2 μ →L[𝕜] Lp E 2 (μ.prod (Measure.count : Measure I)) :=
  LinearMap.mkContinuous
    { toFun g := (memLp_ofFibre g i).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f g)] with q hq
        rw [Pi.add_apply]
        by_cases h : q ∈ Prod.snd ⁻¹' {i}
        · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h, hq, Pi.add_apply]
        · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, add_zero]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with q hq
        rw [Pi.smul_apply]
        by_cases h : q ∈ Prod.snd ⁻¹' {i}
        · rw [indicator_of_mem h, indicator_of_mem h, hq, Pi.smul_apply]
        · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero] }
    1 fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, one_mul, Lp.norm_def, eLpNorm_ofFibre]

theorem coeFn_ofFibre (i : I) (g : Lp E 2 μ) :
    (ofFibre 𝕜 i g : α × I → E) =ᵐ[μ.prod (Measure.count : Measure I)]
      (Prod.snd ⁻¹' {i}).indicator fun q ↦ g q.1 :=
  (memLp_ofFibre g i).coeFn_toLp

theorem fibre_ofFibre [DecidableEq I] (i j : I) (g : Lp E 2 μ) :
    fibre 𝕜 j (ofFibre 𝕜 i g) = if j = i then g else 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibre (𝕜 := 𝕜) j (ofFibre 𝕜 i g),
    ae_prod_count_iff.1 (coeFn_ofFibre (𝕜 := 𝕜) i g) j, Lp.coeFn_zero E 2 μ] with x h1 h2 h3
  by_cases h : j = i
  · rw [ite_eq_left h, h1, h2, indicator_of_mem (show (x, j) ∈ Prod.snd ⁻¹' {i} from h)]
  · rw [ite_eq_right h, h1, h2, indicator_of_notMem (show (x, j) ∉ Prod.snd ⁻¹' {i} from h), h3,
      Pi.zero_apply]

omit [SFinite μ] in
/-- **A function on `μ × count` is determined by its fibres.** -/
theorem ext_fibre {f g : Lp E 2 (μ.prod (Measure.count : Measure I))}
    (h : ∀ j, fibre 𝕜 j f = fibre 𝕜 j g) : f = g := by
  refine Lp.ext (ae_prod_count_iff.2 fun j ↦ ?_)
  filter_upwards [coeFn_fibre (𝕜 := 𝕜) j f, coeFn_fibre (𝕜 := 𝕜) j g] with x h1 h2
  rw [← h1, ← h2, h j]

theorem sum_ofFibre_fibre [Fintype I] (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    ∑ i, ofFibre 𝕜 i (fibre 𝕜 i f) = f := by
  classical
  refine ext_fibre (𝕜 := 𝕜) fun j ↦ ?_
  rw [map_sum, Finset.sum_eq_single j
    (fun i _ hi ↦ by rw [fibre_ofFibre, ite_eq_right (Ne.symm hi)]) (by simp), fibre_ofFibre,
    ite_eq_left rfl]

/-- **A matrix acting on the fibres**: `(M f)(x, i) = ∑ⱼ M i j f(x, j)`, the operator `1 ⊗ M`. -/
def fibreMatrix [Fintype I] (M : Matrix I I 𝕜) :
    Lp E 2 (μ.prod (Measure.count : Measure I)) →L[𝕜] Lp E 2 (μ.prod (Measure.count : Measure I)) :=
  ∑ i, ∑ j, M i j • (ofFibre 𝕜 i ∘L fibre 𝕜 j)

theorem fibre_fibreMatrix [Fintype I] (M : Matrix I I 𝕜) (i : I)
    (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    fibre 𝕜 i (fibreMatrix M f) = ∑ j, M i j • fibre 𝕜 j f := by
  classical
  simp only [fibreMatrix, FunLike.coe_sum, Finset.sum_apply, map_sum,
    FunLike.coe_smul, Pi.smul_apply, map_smul, ContinuousLinearMap.comp_apply,
    fibre_ofFibre]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Ne.symm hi']) (by simp)]
  simp

/-- **The identity matrix acts as the identity**: `1 ⊗ 1 = 1`. -/
theorem fibreMatrix_one [Fintype I] [DecidableEq I] :
    fibreMatrix (E := E) (μ := μ) (1 : Matrix I I 𝕜) = 1 := by
  ext1 f
  refine ext_fibre (𝕜 := 𝕜) fun i ↦ ?_
  rw [fibre_fibreMatrix, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.one_apply_ne (Ne.symm hj), zero_smul]) (by simp),
    Matrix.one_apply_eq, one_smul]
  rfl

/-- **Matrices act multiplicatively**: `1 ⊗ M N = (1 ⊗ M)(1 ⊗ N)`. -/
theorem fibreMatrix_mul [Fintype I] (M N : Matrix I I 𝕜) :
    fibreMatrix (E := E) (μ := μ) (M * N) = fibreMatrix M ∘L fibreMatrix N := by
  ext1 f
  refine ext_fibre (𝕜 := 𝕜) fun i ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, fibre_fibreMatrix, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- **A diagonal matrix acts mode by mode**: `1 ⊗ diag w = ∑ᵢ wᵢ Pᵢ`, `Pᵢ` the projection onto
the fibre `i`. -/
theorem fibreMatrix_diagonal [Fintype I] [DecidableEq I] (w : I → 𝕜) :
    fibreMatrix (E := E) (μ := μ) (Matrix.diagonal w) =
      ∑ i, w i • (ofFibre 𝕜 i ∘L fibre 𝕜 i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun j _ hj ↦ ContinuousLinearMap.ext fun f ↦ by
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), _root_.smul_apply, zero_smul]; rfl) (by simp),
    Matrix.diagonal_apply_eq]

/-- **A constant diagonal matrix is a scalar**: `(1 ⊗ c) T = c T`. -/
theorem fibreMatrix_diagonal_const_comp [Fintype I] [DecidableEq I] (c : 𝕜) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : F →L[𝕜] Lp E 2 (μ.prod (Measure.count : Measure I))) :
    fibreMatrix (Matrix.diagonal fun _ : I ↦ c) ∘L T = c • T := by
  ext1 f
  refine ext_fibre (𝕜 := 𝕜) fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, fibre_fibreMatrix, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_smul]) (by simp),
    Matrix.diagonal_apply_eq, _root_.smul_apply, map_smul]

theorem coeFn_fibreMatrix [Fintype I] (M : Matrix I I 𝕜)
    (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    (fibreMatrix M f : α × I → E) =ᵐ[μ.prod Measure.count] fun q ↦ ∑ j, M q.2 j • f (q.1, j) := by
  refine ae_prod_count_iff.2 fun i ↦ ?_
  have hs := Lp.coeFn_fibre (𝕜 := 𝕜) i (fibreMatrix M f)
  rw [fibre_fibreMatrix] at hs
  have hsum : ∀ᵐ x ∂μ, ∀ j, fibre 𝕜 j f x = f (x, j) := ae_all_iff.2 fun j ↦ coeFn_fibre j f
  have hsm : ∀ᵐ x ∂μ, ((∑ j, M i j • fibre 𝕜 j f : Lp E 2 μ) : α → E) x =
      ∑ j, M i j • fibre 𝕜 j f x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ M i j • fibre 𝕜 j f),
      ae_all_iff.2 fun j ↦ Lp.coeFn_smul (M i j) (fibre 𝕜 j f)] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h2 j, Pi.smul_apply]
  filter_upwards [hs, hsum, hsm] with x h1 h2 h3
  rw [← h1, h3]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]

end Lp

namespace Lp

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

omit [SFinite μ] in
theorem norm_fibre_le (j : I) : ‖fibre 𝕜 j (E := E) (μ := μ)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_ofFibre_le (i : I) : ‖ofFibre 𝕜 i (E := E) (μ := μ)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `‖1 ⊗ diag w‖ ≤ ∑ᵢ ‖wᵢ‖`. -/
theorem norm_fibreMatrix_diagonal_le [Fintype I] [DecidableEq I] (w : I → 𝕜) :
    ‖fibreMatrix (E := E) (μ := μ) (Matrix.diagonal w)‖ ≤ ∑ i, ‖w i‖ := by
  rw [fibreMatrix_diagonal]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_ofFibre_le i)).trans (norm_fibre_le i)))

/-- **The fibre inclusion is the adjoint of the fibre**: `⟪ι_i g, f⟫ = ⟪g, f(·, i)⟫`. -/
theorem inner_ofFibre_left (i : I) (g : Lp E 2 μ)
    (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    ⟪ofFibre 𝕜 i g, f⟫_𝕜 = ⟪g, fibre 𝕜 i f⟫_𝕜 := by
  have := Fintype.ofFinite I
  have h1 := ae_prod_count_iff.1 (coeFn_ofFibre (𝕜 := 𝕜) i g)
  rw [L2.inner_def, L2.inner_def, integral_prod_count (L2.integrable_inner _ _),
    Finset.sum_eq_single i]
  · refine integral_congr_ae ?_
    filter_upwards [h1 i, coeFn_fibre (𝕜 := 𝕜) i f] with x hx hf
    rw [hx, hf, indicator_of_mem (show (x, i) ∈ Prod.snd ⁻¹' {i} from rfl)]
  · intro j _ hj
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1 j] with x hx
    rw [hx, indicator_of_notMem (show (x, j) ∉ Prod.snd ⁻¹' {i} from hj), inner_zero_left]
    rfl
  · simp

theorem inner_ofFibre_right (i : I) (g : Lp E 2 μ)
    (f : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    ⟪f, ofFibre 𝕜 i g⟫_𝕜 = ⟪fibre 𝕜 i f, g⟫_𝕜 := by
  rw [← inner_conj_symm, inner_ofFibre_left, inner_conj_symm]

/-- **A diagonal matrix in matrix coefficients**: `⟪f, (1 ⊗ diag w) g⟫ = ∑ᵢ wᵢ ⟪Pᵢ f, g⟫`,
`Pᵢ = ι_i ∘ (·)(·, i)` the projection onto the fibre `i`. -/
theorem inner_fibreMatrix_diagonal [Fintype I] [DecidableEq I] (w : I → 𝕜)
    (f g : Lp E 2 (μ.prod (Measure.count : Measure I))) :
    ⟪f, fibreMatrix (Matrix.diagonal w) g⟫_𝕜 = ∑ i, w i * ⟪ofFibre 𝕜 i (fibre 𝕜 i f), g⟫_𝕜 := by
  rw [fibreMatrix_diagonal, _root_.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply,
    inner_ofFibre_right, inner_ofFibre_left]

theorem inner_fibreMatrix_diagonal_comp [Fintype I] [DecidableEq I] (w : I → 𝕜) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : F →L[𝕜] Lp E 2 (μ.prod (Measure.count : Measure I)))
    (f : Lp E 2 (μ.prod (Measure.count : Measure I))) (g : F) :
    ⟪f, (fibreMatrix (Matrix.diagonal w) ∘L T) g⟫_𝕜 =
      ∑ i, w i * ⟪ofFibre 𝕜 i (fibre 𝕜 i f), T g⟫_𝕜 := by
  rw [ContinuousLinearMap.comp_apply, inner_fibreMatrix_diagonal]

/-- **The adjoint of a matrix on the fibres** is the matrix of the conjugate transpose:
`(1 ⊗ M)† = 1 ⊗ Mᴴ`. -/
theorem adjoint_fibreMatrix [CompleteSpace E] [Fintype I] (M : Matrix I I 𝕜) :
    ContinuousLinearMap.adjoint (fibreMatrix (E := E) (μ := μ) M) =
      fibreMatrix M.conjTranspose := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  simp only [fibreMatrix, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_ofFibre_left, inner_ofFibre_right, Matrix.conjTranspose_apply, RCLike.star_def,
    RCLike.conj_conj]
  exact Finset.sum_comm

end Lp

/-! ### Multiplication by a matrix function -/

section MatrixMul

variable {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Finite J]

namespace Lp

variable {𝕜 : Type*} [RCLike 𝕜]

variable (μ) in
/-- **Multiplication by an essentially bounded matrix function**:
`(M_m f)(x, i) = ∑ⱼ m(x)_{ij} f(x, j)`, from `L²(μ × count_J)` to `L²(μ × count_I)`. -/
def fibreMatrixMul [Fintype I] [Fintype J] (m : α → Matrix I J 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) :
    Lp 𝕜 2 (μ.prod (Measure.count : Measure J)) →L[𝕜]
      Lp 𝕜 2 (μ.prod (Measure.count : Measure I)) :=
  ∑ i, ∑ j, ofFibre 𝕜 i ∘L (mulOfMemLpTop 2 μ (fun x ↦ m x i j) (hm i j) ∘L fibre 𝕜 j)

theorem fibre_fibreMatrixMul [Fintype I] [Fintype J] (m : α → Matrix I J 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) (i : I)
    (f : Lp 𝕜 2 (μ.prod (Measure.count : Measure J))) :
    fibre 𝕜 i (fibreMatrixMul μ m hm f) =
      ∑ j, mulOfMemLpTop 2 μ (fun x ↦ m x i j) (hm i j) (fibre 𝕜 j f) := by
  classical
  simp only [fibreMatrixMul, FunLike.coe_sum, Finset.sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, fibre_ofFibre]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Ne.symm hi']) (by simp)]
  simp

theorem coeFn_fibreMatrixMul [Fintype I] [Fintype J] (m : α → Matrix I J 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) (f : Lp 𝕜 2 (μ.prod (Measure.count : Measure J))) :
    (fibreMatrixMul μ m hm f : α × I → 𝕜) =ᵐ[μ.prod Measure.count]
      fun q ↦ ∑ j, m q.1 q.2 j * f (q.1, j) := by
  refine ae_prod_count_iff.2 fun i ↦ ?_
  have hs := Lp.coeFn_fibre (𝕜 := 𝕜) i (fibreMatrixMul μ m hm f)
  rw [fibre_fibreMatrixMul] at hs
  have hsum : ∀ᵐ x ∂μ, ∀ j, fibre 𝕜 j f x = f (x, j) := ae_all_iff.2 fun j ↦ coeFn_fibre j f
  have hmul : ∀ᵐ x ∂μ, ∀ j, mulOfMemLpTop 2 μ (fun x ↦ m x i j) (hm i j) (fibre 𝕜 j f) x =
      m x i j * fibre 𝕜 j f x := ae_all_iff.2 fun j ↦ coeFn_mulOfMemLpTop _ _ _
  filter_upwards [hs, hsum, hmul, Lp.coeFn_fun_finsetSum Finset.univ
    (fun j ↦ mulOfMemLpTop 2 μ (fun x ↦ m x i j) (hm i j) (fibre 𝕜 j f))] with x h1 h2 h3 h4
  rw [← h1, h4]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h3 j, h2 j]

/-- Constant matrix fields recover the existing fibre matrix action. -/
theorem fibreMatrixMul_const [Fintype I] (M : Matrix I I 𝕜) :
    Lp.fibreMatrixMul μ (fun _ ↦ M) (fun i j ↦ memLp_top_const (M i j)) =
      Lp.fibreMatrix (E := 𝕜) (μ := μ) M := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_fibreMatrixMul (fun _ : α ↦ M)
    (fun i j ↦ memLp_top_const (M i j)) f, Lp.coeFn_fibreMatrix M f] with q h1 h2
  simp only [h1, h2, smul_eq_mul]

end Lp

/-- **A kernel operator after a matrix multiplication** has the kernel
`(y, (x, j)) ↦ ∑ₗ K(y, (x, l)) m(x)_{lj}`, when the rows `K(y, ·)` are in `L²`. -/
theorem HasL2Kernel.comp_fibreMatrixMul {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [Fintype I] [Fintype J] {T : Lp ℂ 2 (μ.prod (Measure.count : Measure I)) →L[ℂ] Lp ℂ 2 ν}
    {K : Y × (α × I) → ℂ} (hT : HasL2Kernel T K)
    (hK : ∀ᵐ y ∂ν, MemLp (fun q ↦ K (y, q)) 2 (μ.prod Measure.count)) (m : α → Matrix I J ℂ)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) :
    HasL2Kernel (T ∘L Lp.fibreMatrixMul μ m hm)
      fun p ↦ ∑ l, K (p.1, (p.2.1, l)) * m p.2.1 l p.2.2 := by
  intro f
  have hMf := Lp.coeFn_fibreMatrixMul m hm f
  filter_upwards [hT (Lp.fibreMatrixMul μ m hm f), hK] with y hy hrow
  rw [ContinuousLinearMap.comp_apply, hy]
  have hrowl (l : I) : MemLp (fun x ↦ K (y, (x, l))) 2 μ := hrow.fibre l
  have hfj (j : J) : MemLp (fun x ↦ f (x, j)) 2 μ := (Lp.memLp f).fibre j
  have hmf (l : I) (j : J) : MemLp (fun x ↦ m x l j * f (x, j)) 2 μ :=
    MemLp.fun_mul (r := 2) (hm l j) (hfj j)
  have hterm (l : I) (j : J) :
      Integrable (fun x ↦ K (y, (x, l)) * (m x l j * f (x, j))) μ :=
    (hrowl l).integrable_mul (hmf l j)
  calc ∫ q, K (y, q) * (Lp.fibreMatrixMul μ m hm f : α × I → ℂ) q ∂(μ.prod Measure.count)
      = ∑ l, ∫ x, K (y, (x, l)) * ∑ j, m x l j * f (x, j) ∂μ := by
        have hi : Integrable (fun q ↦ K (y, q) * (Lp.fibreMatrixMul μ m hm f : α × I → ℂ) q)
            (μ.prod Measure.count) := hrow.integrable_mul (Lp.memLp _)
        rw [integral_prod_count hi]
        refine Finset.sum_congr rfl fun l _ ↦ integral_congr_ae ?_
        filter_upwards [ae_prod_count_iff.1 hMf l] with x hx
        rw [hx]
    _ = ∑ j, ∫ x, (∑ l, K (y, (x, l)) * m x l j) * f (x, j) ∂μ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun l _ ↦ integral_finsetSum _ fun j _ ↦ hterm l j,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_finsetSum _ fun l _ ↦ hterm l j]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Finset.sum_mul, mul_assoc]
    _ = ∫ q, (∑ l, K (y, (q.1, l)) * m q.1 l q.2) * f q ∂(μ.prod Measure.count) := by
        refine (integral_prod_count (F := fun q ↦ (∑ l, K (y, (q.1, l)) * m q.1 l q.2) * f q)
          (integrable_prod_count_of_forall fun j ↦ ?_)).symm
        refine (integrable_finsetSum Finset.univ fun l _ ↦ hterm l j).congr (ae_of_all _ fun x ↦ ?_)
        simp only [Finset.sum_mul, mul_assoc]

/-- Multiplication by a matrix field after an integral operator. -/
theorem HasL2Kernel.fibreMatrixMul_comp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [Fintype I] [Fintype J]
    {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod (Measure.count : Measure J))}
    {K : (α × J) × Y → ℂ} (hT : HasL2Kernel T K)
    (hK : ∀ᵐ q ∂(μ.prod Measure.count), MemLp (fun y ↦ K (q, y)) 2 ν)
    (m : α → Matrix I J ℂ) (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) :
    HasL2Kernel (Lp.fibreMatrixMul μ m hm ∘L T)
      fun p ↦ ∑ l, m p.1.1 p.1.2 l * K ((p.1.1, l), p.2) := by
  intro f
  have hTf : ∀ᵐ x ∂μ, ∀ l, (T f : α × J → ℂ) (x, l) = ∫ y, K ((x, l), y) * f y ∂ν :=
    ae_all_iff.2 (ae_prod_count_iff.1 (hT f))
  have hrow : ∀ᵐ x ∂μ, ∀ l, MemLp (fun y ↦ K ((x, l), y)) 2 ν :=
    ae_all_iff.2 (ae_prod_count_iff.1 hK)
  refine ae_prod_count_iff.2 fun i ↦ ?_
  filter_upwards [ae_prod_count_iff.1 (Lp.coeFn_fibreMatrixMul m hm (T f)) i, hTf, hrow]
    with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1]
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
    (integral_finsetSum (f := fun l y ↦ m x i l * K ((x, l), y) * f y) Finset.univ fun l _ ↦
      ((h3 l).integrable_mul (p := 2) (q := 2) (Lp.memLp f)).const_mul (m x i l) |>.congr
        (ae_of_all _ fun y ↦ (mul_assoc _ _ _).symm)).symm |>.trans ?_
  · rw [h2 l, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (mul_assoc _ _ _).symm)
  · exact integral_congr_ae (ae_of_all _ fun y ↦ (Finset.sum_mul _ _ _).symm)

/-- **A matrix on the fibres after a kernel operator** has the kernel
`((x, i), y) ↦ ∑ₗ M_{il} K((x, l), y)`, when the rows `K((x, l), ·)` are in `L²`. -/
theorem HasL2Kernel.fibreMatrix_comp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [Fintype I] {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod (Measure.count : Measure I))}
    {K : (α × I) × Y → ℂ} (hT : HasL2Kernel T K)
    (hK : ∀ᵐ q ∂(μ.prod Measure.count), MemLp (fun y ↦ K (q, y)) 2 ν) (M : Matrix I I ℂ) :
    HasL2Kernel (Lp.fibreMatrix M ∘L T) fun p ↦ ∑ l, M p.1.2 l * K ((p.1.1, l), p.2) := by
  simpa only [Lp.fibreMatrixMul_const] using
    hT.fibreMatrixMul_comp hK (fun _ ↦ M) (fun i j ↦ memLp_top_const (M i j))

/-- Matrix fields on both sides of a kernel operator, between arbitrary measured bases
and finite fibres. Row square integrability suffices; no full-product bound is assumed. -/
theorem HasL2Kernel.fibreMatrixMul_sandwich
    {β K L : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    [Fintype I] [Fintype J] [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    {T : Lp ℂ 2 (μ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ν.prod (Measure.count : Measure I))}
    {k : (β × I) × (α × J) → ℂ} (hT : HasL2Kernel T k)
    (hk : ∀ᵐ p ∂(ν.prod Measure.count), MemLp (fun q ↦ k (p, q)) 2 (μ.prod Measure.count))
    (a : β → Matrix K I ℂ) (ha : ∀ i j, MemLp (fun x ↦ a x i j) ∞ ν)
    (b : α → Matrix J L ℂ) (hb : ∀ i j, MemLp (fun x ↦ b x i j) ∞ μ) :
    HasL2Kernel (Lp.fibreMatrixMul ν a ha ∘L T ∘L Lp.fibreMatrixMul μ b hb)
      fun p ↦ ∑ i, ∑ j, a p.1.1 p.1.2 i * k ((p.1.1, i), (p.2.1, j)) *
        b p.2.1 j p.2.2 := by
  have hright := hT.comp_fibreMatrixMul hk b hb
  have hrow : ∀ᵐ p ∂(ν.prod Measure.count), MemLp
      (fun q : α × L ↦ ∑ j, k (p, (q.1, j)) * b q.1 j q.2) 2 (μ.prod Measure.count) := by
    filter_upwards [hk] with p hp
    refine memLp_prod_count_iff.mpr fun i ↦ memLp_finsetSum Finset.univ fun j _ ↦ ?_
    exact MemLp.fun_mul (r := 2) (hp.fibre j) (hb j i)
  simpa only [ContinuousLinearMap.comp_assoc, Finset.mul_sum, mul_assoc] using
    hright.fibreMatrixMul_comp hrow a ha

end MatrixMul

end MeasureTheory
