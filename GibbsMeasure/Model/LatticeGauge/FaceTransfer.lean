/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.ExpKernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Gram
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Gram
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-!
# The face transfer operator of the Wilson action

Let a finite graph `(V, E)`, with the bond `b` running from `s b` to `t b`, be the spatial
cross-section of a lattice, `G` a group with a Haar probability `ν` (invariant under left
multiplication and inversion), `ρ` a unitary representation and `β ≥ 0`. Between two layers with
spatial configurations `U, U' : E → G` the source-free Wilson weight, integrated over the time-like
bonds `W : V → G`, is the **face kernel** ([Y] (6.3) at `W = 0`)

  `K⁰(U, U') = ∫ ∏_b e^{β Re tr ρ(U_b W_{t b} U'_b⁻¹ W_{s b}⁻¹)} dW` (`LatticeGauge.faceKernel`).

The bond weight is the Gram kernel of Gaussian features,
`e^{β Re tr ρ(g h⁻¹)} = ∫ F(g, ξ) F(h, ξ) dγ(ξ)` with `F(g, ξ) = e^{√β ⟨ρ(g), ξ⟩ - β |ρ(g)|²/2}`,
`ξ` a standard Gaussian vector in the real coordinates of `n × n` matrices
(`integral_bondFeature_mul`). Averaging the features over the gauge transformations of one layer,
`B(U, ξ) = ∫ ∏_b F(W_{s b}⁻¹ U_b W_{t b}, ξ_b) dW` (`LatticeGauge.faceFeature`), and using that the
trace is a class function and the Haar measure is invariant under `W' ↦ W W'⁻¹`:

* `integral_faceFeature_mul`: **`K⁰(U, U') = ∫ B(U, ξ) B(U', ξ) dγ(ξ)`**, a Gram kernel;
* `memLp_faceFeature`: `B` is square-integrable, `∫∫ B² = ∫ K⁰(U, U) dU ≤ e^{|β| n |E|}`;
* `faceTransfer_eq_comp_adjoint`: hence the operator with kernel `K⁰` is `T T⋆`, `T` the
  Hilbert–Schmidt operator with kernel `B` ([Y] Lemma 6.4 (2): `K⁰ ≥ 0`, with a Hilbert–Schmidt
  factor in place of the square root that [Y] obtains from Mercer's theorem);
* `re_tsum_inner_pow_mul_le_of_faceKernel`: for every bounded `Y` on the layer space,
  `Z_m = Tr (Y K⁰ Y⋆ K⁰)^m` is a nonnegative real and `Z_{mk} ≤ Z_m^k` ([Y] Lemma 6.4 (3)–(4)).

## What is not here

The transfer representation (6.4) of the torus partition function, `Z_𝔫(W) = Tr (∏ M_i K_i)`, and
the mirror relation `Y_{a+1} = Y_a⋆` of the slab operators for a mirror-periodic source, which
turn the last item into [Y] (6.5), are not formalized here. The statements are about any operators
with the kernels `K⁰` and `B` (`HasL2Kernel`); the integral operator of a square-integrable kernel
is not constructed in this file.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, (6.3), Lemma 6.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The real coordinates of a complex square matrix: the real and imaginary parts of the
entries. -/
def realCoord (M : Matrix n n ℂ) : (n × n) ⊕ (n × n) → ℝ :=
  Sum.elim (fun ij ↦ (M ij.1 ij.2).re) fun ij ↦ (M ij.1 ij.2).im

/-- `⟨M, M'⟩_ℝ = Re tr (M M'ᴴ)`. -/
theorem sum_realCoord_mul_realCoord (M M' : Matrix n n ℂ) :
    ∑ j, realCoord M j * realCoord M' j = (trace (M * M'ᴴ)).re := by
  simp only [realCoord, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, trace, diag_apply,
    mul_apply, conjTranspose_apply, Complex.re_sum, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re]

end Matrix

namespace LatticeGauge

open Matrix

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### One bond -/

/-- The Wilson weight `e^{β Re tr ρ(g)}` of one bond. -/
def bondWeight (ρ : G →* unitaryGroup n ℂ) (β : ℝ) (g : G) : ℝ :=
  rexp (β * RCLike.re (trace (ρ g : Matrix n n ℂ)))

theorem bondWeight_pos (ρ : G →* unitaryGroup n ℂ) (β : ℝ) (g : G) : 0 < bondWeight ρ β g :=
  exp_pos _

theorem bondWeight_le (ρ : G →* unitaryGroup n ℂ) (β : ℝ) (g : G) :
    bondWeight ρ β g ≤ rexp (|β| * Fintype.card n) := by
  refine exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (UnitaryGroup.abs_re_trace_le_card (ρ g)) (abs_nonneg β)

/-- The trace is a class function: `e^{β Re tr ρ(c⁻¹ g c)} = e^{β Re tr ρ(g)}`. -/
theorem bondWeight_conj (ρ : G →* unitaryGroup n ℂ) (β : ℝ) (c g : G) :
    bondWeight ρ β (c⁻¹ * g * c) = bondWeight ρ β g := by
  have h1 : (ρ c : Matrix n n ℂ) * (ρ c⁻¹ : Matrix n n ℂ) = 1 := by
    rw [← UnitaryGroup.mul_val, ← map_mul, mul_inv_cancel, map_one, UnitaryGroup.one_val]
  unfold bondWeight
  rw [map_mul, map_mul, UnitaryGroup.mul_val, UnitaryGroup.mul_val, trace_mul_cycle, h1,
    Matrix.one_mul]

/-- The trace is real under inversion: `e^{β Re tr ρ(g⁻¹)} = e^{β Re tr ρ(g)}`. -/
theorem bondWeight_inv (ρ : G →* unitaryGroup n ℂ) (β : ℝ) (g : G) :
    bondWeight ρ β g⁻¹ = bondWeight ρ β g := by
  unfold bondWeight
  rw [map_inv, UnitaryGroup.inv_val, star_eq_conjTranspose, trace_conjTranspose, RCLike.star_def,
    RCLike.conj_re]

variable (ρ : G →* unitaryGroup n ℂ)

/-- **The Gaussian feature of a bond**: `F(g, ξ) = e^{√β ⟨ρ(g), ξ⟩ - β |ρ(g)|²/2}`, `⟨·, ·⟩` the
real inner product of the coordinates of `n × n` matrices. -/
def bondFeature (β : ℝ) (g : G) (ξ : (n × n) ⊕ (n × n) → ℝ) : ℝ :=
  gaussianFeature (fun j ↦ √β * realCoord (ρ g : Matrix n n ℂ) j) ξ

theorem bondFeature_pos (β : ℝ) (g : G) (ξ : (n × n) ⊕ (n × n) → ℝ) :
    0 < bondFeature ρ β g ξ :=
  gaussianFeature_pos _ _

/-- **The bond weight is the Gram kernel of the bond features**:
`∫ F(g, ξ) F(h, ξ) dγ(ξ) = e^{β Re tr ρ(g h⁻¹)}` for `β ≥ 0`. -/
theorem integral_bondFeature_mul {β : ℝ} (hβ : 0 ≤ β) (g h : G) :
    ∫ ξ, bondFeature ρ β g ξ * bondFeature ρ β h ξ ∂stdGaussianPi ((n × n) ⊕ (n × n)) =
      bondWeight ρ β (g * h⁻¹) := by
  simp only [bondFeature]
  rw [integral_gaussianFeature_mul, bondWeight]
  congr 1
  have hs := Real.mul_self_sqrt hβ
  have hsum : ∑ j, √β * realCoord (ρ g : Matrix n n ℂ) j * (√β * realCoord (ρ h : Matrix n n ℂ) j)
      = β * ∑ j, realCoord (ρ g : Matrix n n ℂ) j * realCoord (ρ h : Matrix n n ℂ) j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      linear_combination (realCoord (ρ g : Matrix n n ℂ) j * realCoord (ρ h : Matrix n n ℂ) j) * hs
  rw [hsum, sum_realCoord_mul_realCoord, map_mul, map_inv, UnitaryGroup.mul_val,
    UnitaryGroup.inv_val, star_eq_conjTranspose, RCLike.re_to_complex]

theorem integrable_bondFeature_mul (β : ℝ) (g h : G) :
    Integrable (fun ξ ↦ bondFeature ρ β g ξ * bondFeature ρ β h ξ)
      (stdGaussianPi ((n × n) ⊕ (n × n))) :=
  integrable_gaussianFeature_mul _ _

/-! ### The face kernel and its Gram factorisation -/

variable {V E : Type*} [Fintype E]

/-- The source-free Wilson weight between two layers of the cross-section `(V, E, s, t)`, with
spatial configurations `U, U'` and time-like bonds `W`. -/
def faceWeight (β : ℝ) (s t : E → V) (U U' : E → G) (W : V → G) : ℝ :=
  ∏ b, bondWeight ρ β (U b * W (t b) * (U' b)⁻¹ * (W (s b))⁻¹)

theorem faceWeight_nonneg (β : ℝ) (s t : E → V) (U U' : E → G) (W : V → G) :
    0 ≤ faceWeight ρ β s t U U' W :=
  Finset.prod_nonneg fun _ _ ↦ (bondWeight_pos ρ β _).le

theorem faceWeight_le (β : ℝ) (s t : E → V) (U U' : E → G) (W : V → G) :
    faceWeight ρ β s t U U' W ≤ rexp (|β| * Fintype.card n) ^ Fintype.card E := by
  calc faceWeight ρ β s t U U' W ≤ ∏ _b : E, rexp (|β| * Fintype.card n) :=
        Finset.prod_le_prod₀ (fun b _ ↦ (bondWeight_pos ρ β _).le) fun b _ ↦ bondWeight_le ρ β _
    _ = rexp (|β| * Fintype.card n) ^ Fintype.card E := by
        rw [Finset.prod_const, Finset.card_univ]

/-- The product of the features of two configurations, integrated over `ξ`, is the face weight at
the relative gauge transformation `W W'⁻¹`. -/
theorem integral_prod_bondFeature_mul {β : ℝ} (hβ : 0 ≤ β) (s t : E → V) (U U' : E → G)
    (W W' : V → G) :
    Integrable (fun ξ : E → (n × n) ⊕ (n × n) → ℝ ↦
        (∏ b, bondFeature ρ β ((W (s b))⁻¹ * U b * W (t b)) (ξ b)) *
          ∏ b, bondFeature ρ β ((W' (s b))⁻¹ * U' b * W' (t b)) (ξ b))
        (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))) ∧
      ∫ ξ, (∏ b, bondFeature ρ β ((W (s b))⁻¹ * U b * W (t b)) (ξ b)) *
          ∏ b, bondFeature ρ β ((W' (s b))⁻¹ * U' b * W' (t b)) (ξ b)
        ∂Measure.pi (fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))) =
      faceWeight ρ β s t U U' fun x ↦ W x * (W' x)⁻¹ := by
  simp_rw [← Finset.prod_mul_distrib]
  refine ⟨Integrable.fintype_prod (f := fun b ξ ↦
    bondFeature ρ β ((W (s b))⁻¹ * U b * W (t b)) ξ *
      bondFeature ρ β ((W' (s b))⁻¹ * U' b * W' (t b)) ξ)
    fun b ↦ integrable_bondFeature_mul ρ β _ _, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun b ξ ↦
    bondFeature ρ β ((W (s b))⁻¹ * U b * W (t b)) ξ *
      bondFeature ρ β ((W' (s b))⁻¹ * U' b * W' (t b)) ξ)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [integral_bondFeature_mul ρ hβ]
  have hg : (W (s b))⁻¹ * U b * W (t b) * ((W' (s b))⁻¹ * U' b * W' (t b))⁻¹ =
      (W (s b))⁻¹ * (U b * (W (t b) * (W' (t b))⁻¹) * (U' b)⁻¹ *
        (W (s b) * (W' (s b))⁻¹)⁻¹) * W (s b) := by
    group
  rw [hg, bondWeight_conj]

/-! ### Measurability -/

variable [MeasurableSpace G]


theorem measurable_realCoord (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    (j : (n × n) ⊕ (n × n)) : Measurable fun g ↦ realCoord (ρ g : Matrix n n ℂ) j := by
  rcases j with ij | ij
  · exact Complex.measurable_re.comp (hρ ij.1 ij.2)
  · exact Complex.measurable_im.comp (hρ ij.1 ij.2)

theorem measurable_bondWeight (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    (β : ℝ) : Measurable (bondWeight ρ β) := by
  refine measurable_exp.comp (measurable_const.mul (RCLike.measurable_re.comp ?_))
  simp only [trace, diag_apply]
  exact Finset.measurable_sum _ fun i _ ↦ hρ i i

theorem measurable_bondFeature (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    (β : ℝ) : Measurable fun q : G × ((n × n) ⊕ (n × n) → ℝ) ↦ bondFeature ρ β q.1 q.2 := by
  refine measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hc : Measurable fun q : G × ((n × n) ⊕ (n × n) → ℝ) ↦
      √β * realCoord (ρ q.1 : Matrix n n ℂ) j :=
    (measurable_const.mul (measurable_realCoord ρ hρ j)).comp measurable_fst
  exact (hc.mul ((measurable_pi_apply j).comp measurable_snd)).sub
    ((hc.pow_const 2).div_const 2)

variable [Fintype V]

/-- **The face kernel** ([Y] (6.3) at `W = 0`): the source-free Wilson weight between two layers,
integrated over the time-like bonds. -/
def faceKernel (ν : Measure G) (β : ℝ) (s t : E → V) (p : (E → G) × (E → G)) : ℝ :=
  ∫ W, faceWeight ρ β s t p.1 p.2 W ∂Measure.pi fun _ : V ↦ ν

/-- **The gauge-averaged feature of a layer**:
`B(U, ξ) = ∫ ∏_b F(W_{s b}⁻¹ U_b W_{t b}, ξ_b) dW`. -/
def faceFeature (ν : Measure G) (β : ℝ) (s t : E → V)
    (p : (E → G) × (E → (n × n) ⊕ (n × n) → ℝ)) : ℝ :=
  ∫ W, ∏ b, bondFeature ρ β ((W (s b))⁻¹ * p.1 b * W (t b)) (p.2 b) ∂Measure.pi fun _ : V ↦ ν

variable [MeasurableMul₂ G] [MeasurableInv G]

omit [Fintype V] in
theorem measurable_faceWeight (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    (β : ℝ) (s t : E → V) :
    Measurable fun q : ((E → G) × (E → G)) × (V → G) ↦ faceWeight ρ β s t q.1.1 q.1.2 q.2 := by
  refine Finset.measurable_prod _ fun b _ ↦ (measurable_bondWeight ρ hρ β).comp ?_
  have h1 : Measurable fun q : ((E → G) × (E → G)) × (V → G) ↦ q.1.1 b :=
    (measurable_pi_apply b).comp measurable_fst.fst
  have h2 : Measurable fun q : ((E → G) × (E → G)) × (V → G) ↦ q.1.2 b :=
    (measurable_pi_apply b).comp measurable_fst.snd
  have hW : ∀ x, Measurable fun q : ((E → G) × (E → G)) × (V → G) ↦ q.2 x :=
    fun x ↦ (measurable_pi_apply x).comp measurable_snd
  exact ((h1.mul (hW (t b))).mul h2.inv).mul (hW (s b)).inv

omit [Fintype V] in
theorem measurable_faceFeature_integrand
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β : ℝ) (s t : E → V) :
    Measurable fun q : ((E → G) × (E → (n × n) ⊕ (n × n) → ℝ)) × (V → G) ↦
      ∏ b, bondFeature ρ β ((q.2 (s b))⁻¹ * q.1.1 b * q.2 (t b)) (q.1.2 b) := by
  refine Finset.measurable_prod _ fun b _ ↦ ?_
  have hW : ∀ x, Measurable fun q : ((E → G) × (E → (n × n) ⊕ (n × n) → ℝ)) × (V → G) ↦
      q.2 x := fun x ↦ (measurable_pi_apply x).comp measurable_snd
  have hU : Measurable fun q : ((E → G) × (E → (n × n) ⊕ (n × n) → ℝ)) × (V → G) ↦ q.1.1 b :=
    (measurable_pi_apply b).comp measurable_fst.fst
  have hξ : Measurable fun q : ((E → G) × (E → (n × n) ⊕ (n × n) → ℝ)) × (V → G) ↦ q.1.2 b :=
    (measurable_pi_apply b).comp measurable_fst.snd
  have hg : Measurable fun q : ((E → G) × (E → (n × n) ⊕ (n × n) → ℝ)) × (V → G) ↦
      (q.2 (s b))⁻¹ * q.1.1 b * q.2 (t b) :=
    ((hW (s b)).inv.mul hU).mul (hW (t b))
  have hmap : Measurable fun q : ((E → G) × (E → (n × n) ⊕ (n × n) → ℝ)) × (V → G) ↦
      ((q.2 (s b))⁻¹ * q.1.1 b * q.2 (t b), q.1.2 b) := hg.prodMk hξ
  have h := (measurable_bondFeature ρ hρ β).comp hmap
  exact h

/-- **The Haar measure of the gauge transformations is invariant under `W' ↦ W W'⁻¹`.** -/
theorem integral_pi_mul_inv (ν : Measure G) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    [ν.IsInvInvariant] (W : V → G) {f : (V → G) → ℝ} (hf : Measurable f) :
    ∫ W', f (fun x ↦ W x * (W' x)⁻¹) ∂Measure.pi (fun _ ↦ ν) =
      ∫ X, f X ∂Measure.pi fun _ ↦ ν := by
  have hmp : MeasurePreserving (fun (W' : V → G) (x : V) ↦ W x * (W' x)⁻¹)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_pi _ _ fun x ↦
      (measurePreserving_mul_left ν (W x)).comp (Measure.measurePreserving_inv ν)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

variable (ν : Measure G) [IsProbabilityMeasure ν]

theorem stronglyMeasurable_faceFeature
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β : ℝ) (s t : E → V) :
    StronglyMeasurable (faceFeature ρ ν β s t) :=
  (measurable_faceFeature_integrand ρ hρ β s t).stronglyMeasurable.integral_prod_right'

theorem stronglyMeasurable_faceKernel
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β : ℝ) (s t : E → V) :
    StronglyMeasurable (faceKernel ρ ν β s t) :=
  (measurable_faceWeight ρ hρ β s t).stronglyMeasurable.integral_prod_right'

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem faceKernel_le (β : ℝ) (s t : E → V) (p : (E → G) × (E → G)) :
    faceKernel ρ ν β s t p ≤ rexp (|β| * Fintype.card n) ^ Fintype.card E := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun W ↦ faceWeight_nonneg ρ β s t _ _ W)
    (integrable_const _) (ae_of_all _ fun W ↦ faceWeight_le ρ β s t _ _ W)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure ν] in
theorem faceKernel_nonneg (β : ℝ) (s t : E → V) (p : (E → G) × (E → G)) :
    0 ≤ faceKernel ρ ν β s t p :=
  integral_nonneg fun W ↦ faceWeight_nonneg ρ β s t _ _ W

variable [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

/-- **The face kernel is the Gram kernel of the gauge-averaged features**:
`K⁰(U, U') = ∫ B(U, ξ) B(U', ξ) dγ(ξ)`, the product being integrable. -/
theorem integral_faceFeature_mul (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) (s t : E → V) (U U' : E → G) :
    Integrable (fun ξ ↦ faceFeature ρ ν β s t (U, ξ) * faceFeature ρ ν β s t (U', ξ))
        (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))) ∧
      ∫ ξ, faceFeature ρ ν β s t (U, ξ) * faceFeature ρ ν β s t (U', ξ)
          ∂Measure.pi (fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))) =
        faceKernel ρ ν β s t (U, U') := by
  let μV : Measure (V → G) := Measure.pi fun _ ↦ ν
  let γE : Measure (E → (n × n) ⊕ (n × n) → ℝ) :=
    Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))
  let φ : (V → G) → (E → G) → (E → (n × n) ⊕ (n × n) → ℝ) → ℝ := fun W U ξ ↦
    ∏ b, bondFeature ρ β ((W (s b))⁻¹ * U b * W (t b)) (ξ b)
  let F : (E → (n × n) ⊕ (n × n) → ℝ) × ((V → G) × (V → G)) → ℝ := fun q ↦
    φ q.2.1 U q.1 * φ q.2.2 U' q.1
  have hprod : ∀ ξ, faceFeature ρ ν β s t (U, ξ) * faceFeature ρ ν β s t (U', ξ) =
      ∫ w, F (ξ, w) ∂μV.prod μV := fun ξ ↦
    (integral_prod_mul (fun W ↦ φ W U ξ) fun W ↦ φ W U' ξ).symm
  have hξ : ∀ w : (V → G) × (V → G), Integrable (fun ξ ↦ F (ξ, w)) γE ∧
      ∫ ξ, F (ξ, w) ∂γE = faceWeight ρ β s t U U' (fun x ↦ w.1 x * (w.2 x)⁻¹) :=
    fun w ↦ integral_prod_bondFeature_mul ρ hβ s t U U' w.1 w.2
  -- the face weight at the relative gauge transformation
  let H : (V → G) × (V → G) → ℝ := fun w ↦ faceWeight ρ β s t U U' fun x ↦ w.1 x * (w.2 x)⁻¹
  have hX : Measurable fun X : V → G ↦ faceWeight ρ β s t U U' X := by
    have hp : Measurable fun X : V → G ↦ (((U, U') : (E → G) × (E → G)), X) :=
      measurable_const.prodMk measurable_id
    have h := (measurable_faceWeight ρ hρ β s t).comp hp
    exact h
  have hHm : Measurable H := by
    have h1 : ∀ x : V, Measurable fun w : (V → G) × (V → G) ↦ w.1 x := fun x ↦
      (measurable_pi_apply x).comp measurable_fst
    have h2 : ∀ x : V, Measurable fun w : (V → G) × (V → G) ↦ w.2 x := fun x ↦
      (measurable_pi_apply x).comp measurable_snd
    have hc : Measurable fun w : (V → G) × (V → G) ↦ fun x ↦ w.1 x * (w.2 x)⁻¹ :=
      measurable_pi_iff.2 fun x ↦ (h1 x).mul (h2 x).inv
    have h := hX.comp hc
    exact h
  have hHi : Integrable H (μV.prod μV) :=
    Integrable.of_bound hHm.aestronglyMeasurable _ (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (faceWeight_nonneg ρ β s t U U' _)]
      exact faceWeight_le ρ β s t U U' _)
  -- measurability of the joint integrand
  have hFm : Measurable F := by
    have hm := measurable_faceFeature_integrand ρ hρ β s t
    have hp1 : Measurable fun q : (E → (n × n) ⊕ (n × n) → ℝ) × ((V → G) × (V → G)) ↦
        (((U, q.1) : (E → G) × (E → (n × n) ⊕ (n × n) → ℝ)), q.2.1) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd.fst
    have hp2 : Measurable fun q : (E → (n × n) ⊕ (n × n) → ℝ) × ((V → G) × (V → G)) ↦
        (((U', q.1) : (E → G) × (E → (n × n) ⊕ (n × n) → ℝ)), q.2.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd.snd
    have h := (hm.comp hp1).mul (hm.comp hp2)
    exact h
  have hFnn : ∀ q, 0 ≤ F q := fun q ↦
    mul_nonneg (Finset.prod_nonneg fun b _ ↦ (bondFeature_pos ρ β _ _).le)
      (Finset.prod_nonneg fun b _ ↦ (bondFeature_pos ρ β _ _).le)
  have hint : Integrable F (γE.prod (μV.prod μV)) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun w ↦ (hξ w).1, hHi.congr (ae_of_all _ fun w ↦ ?_)⟩
    change faceWeight ρ β s t U U' (fun x ↦ w.1 x * (w.2 x)⁻¹) = _
    rw [← (hξ w).2]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ (Real.norm_of_nonneg (hFnn _)).symm)
  refine ⟨hint.integral_prod_left.congr (ae_of_all _ fun ξ ↦ (hprod ξ).symm), ?_⟩
  calc ∫ ξ, faceFeature ρ ν β s t (U, ξ) * faceFeature ρ ν β s t (U', ξ) ∂γE
      = ∫ ξ, ∫ w, F (ξ, w) ∂μV.prod μV ∂γE := integral_congr_ae (ae_of_all _ hprod)
    _ = ∫ w, ∫ ξ, F (ξ, w) ∂γE ∂μV.prod μV :=
        integral_integral_swap (f := fun ξ w ↦ F (ξ, w)) hint
    _ = ∫ w, H w ∂μV.prod μV := integral_congr_ae (ae_of_all _ fun w ↦ (hξ w).2)
    _ = ∫ W, ∫ W', H (W, W') ∂μV ∂μV := integral_prod H hHi
    _ = ∫ _W : V → G, faceKernel ρ ν β s t (U, U') ∂μV := by
        refine integral_congr_ae (ae_of_all _ fun W ↦ ?_)
        change ∫ W', faceWeight ρ β s t U U' (fun x ↦ W x * (W' x)⁻¹) ∂μV =
          ∫ X, faceWeight ρ β s t U U' X ∂μV
        exact integral_pi_mul_inv ν W hX
    _ = faceKernel ρ ν β s t (U, U') := by
        rw [integral_const, probReal_univ, one_smul]

/-- **The gauge-averaged features are square-integrable**: `∫∫ B(U, ξ)² dγ dU = ∫ K⁰(U, U) dU`,
at most `e^{|β| n |E|}`. -/
theorem memLp_faceFeature (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) (s t : E → V) :
    MemLp (fun p ↦ (faceFeature ρ ν β s t p : ℂ)) 2
      ((Measure.pi fun _ : E ↦ ν).prod
        (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n)))) := by
  have hm := stronglyMeasurable_faceFeature ρ ν hρ β s t
  have hR : MemLp (faceFeature ρ ν β s t) 2 ((Measure.pi fun _ : E ↦ ν).prod
      (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n)))) := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
      integrable_prod_iff (hm.measurable.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun U ↦ ?_, ?_⟩
    · simpa only [sq] using (integral_faceFeature_mul ρ ν hρ hβ s t U U).1
    · have hp : Measurable fun U : E → G ↦ ((U, U) : (E → G) × (E → G)) :=
        measurable_id.prodMk measurable_id
      have hK := (stronglyMeasurable_faceKernel ρ ν hρ β s t).measurable.comp hp
      refine (Integrable.of_bound hK.aestronglyMeasurable
        (rexp (|β| * Fintype.card n) ^ Fintype.card E) (ae_of_all _ fun U ↦ ?_)).congr
        (ae_of_all _ fun U ↦ ?_)
      · rw [Function.comp_apply, Real.norm_of_nonneg (faceKernel_nonneg ρ ν β s t _)]
        exact faceKernel_le ρ ν β s t _
      · rw [Function.comp_apply, ← (integral_faceFeature_mul ρ ν hρ hβ s t U U).2]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        simp only [sq, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_self_nonneg _)]
  exact hR.ofReal

/-- The face kernel as a complex Gram kernel. -/
theorem faceKernel_eq_integral_mul_conj
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    (s t : E → V) (p : (E → G) × (E → G)) :
    (faceKernel ρ ν β s t p : ℂ) =
      ∫ ξ, (faceFeature ρ ν β s t (p.1, ξ) : ℂ) * conj (faceFeature ρ ν β s t (p.2, ξ) : ℂ)
        ∂Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n)) := by
  simp_rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, (integral_faceFeature_mul ρ ν hρ hβ s t p.1 p.2).2]

/-- **The face operator is `T T⋆` with `T` Hilbert–Schmidt** ([Y] Lemma 6.4 (2)): an operator `K`
on `L²(G^E)` with the face kernel is `T T⋆`, where `T : L²(γ) → L²(G^E)` is an operator with the
kernel `B` of the gauge-averaged features and `S` with the kernel `B(U, ξ)` read from `(ξ, U)` is
`T⋆`; `T` is Hilbert–Schmidt in every Hilbert basis. -/
theorem faceTransfer_eq_comp_adjoint
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    (s t : E → V)
    {K : Lp ℂ 2 (Measure.pi fun _ : E ↦ ν) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ ν)}
    (hK : HasL2Kernel K fun p ↦ (faceKernel ρ ν β s t p : ℂ))
    {T : Lp ℂ 2 (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : E ↦ ν)}
    (hT : HasL2Kernel T fun p ↦ (faceFeature ρ ν β s t p : ℂ))
    {S : Lp ℂ 2 (Measure.pi fun _ : E ↦ ν) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n)))}
    (hS : HasL2Kernel S fun p ↦ (faceFeature ρ ν β s t (p.2, p.1) : ℂ)) :
    S = ContinuousLinearMap.adjoint T ∧ K = T ∘L ContinuousLinearMap.adjoint T ∧
      ∀ {κ : Type*} (c : HilbertBasis κ ℂ
        (Lp ℂ 2 (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))))),
        ∑' k, ‖T (c k)‖ₑ ^ 2 ≠ ∞ := by
  have hB := memLp_faceFeature ρ ν hρ hβ s t
  have hK' : HasL2Kernel K fun p ↦ ∫ ξ, (faceFeature ρ ν β s t (p.1, ξ) : ℂ) *
      conj (faceFeature ρ ν β s t (p.2, ξ) : ℂ)
        ∂Measure.pi (fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))) := by
    simpa only [faceKernel_eq_integral_mul_conj ρ ν hρ hβ s t] using hK
  have hS' : HasL2Kernel S fun p ↦ conj (faceFeature ρ ν β s t (p.2, p.1) : ℂ) := by
    simpa only [Complex.conj_ofReal] using hS
  obtain ⟨h1, h2⟩ := HasL2Kernel.eq_comp_adjoint_of_gram hB hK' hT hS'
  exact ⟨h1, h2, fun c ↦ tsum_enorm_apply_sq_ne_top_of_hasL2Kernel hT hB c⟩

/-- **[Y] Lemma 6.4 (3)–(4) through the face operator**: for an operator `K` with the face kernel
and every bounded `Y` on `L²(G^E)`, the traces `Z_m = Tr (Y K Y⋆ K)^m`, `m ≥ 1`, are nonnegative
reals and `Z_{mk} ≤ Z_m^k`. -/
theorem re_tsum_inner_pow_mul_le_of_faceKernel
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    (s t : E → V)
    {K : Lp ℂ 2 (Measure.pi fun _ : E ↦ ν) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ ν)}
    (hK : HasL2Kernel K fun p ↦ (faceKernel ρ ν β s t p : ℂ))
    {T : Lp ℂ 2 (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : E ↦ ν)}
    (hT : HasL2Kernel T fun p ↦ (faceFeature ρ ν β s t p : ℂ))
    {S : Lp ℂ 2 (Measure.pi fun _ : E ↦ ν) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n)))}
    (hS : HasL2Kernel S fun p ↦ (faceFeature ρ ν β s t (p.2, p.1) : ℂ))
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ ν)))
    (Y : Lp ℂ 2 (Measure.pi fun _ : E ↦ ν) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ ν))
    {m : ℕ} (hm : m ≠ 0) :
    (∑' i, ⟪b i, ((Y * K * ContinuousLinearMap.adjoint Y * K) ^ m) (b i)⟫_ℂ) =
        ((∑' i, ⟪b i, ((Y * K * ContinuousLinearMap.adjoint Y * K) ^ m) (b i)⟫_ℂ).re : ℂ) ∧
      0 ≤ (∑' i, ⟪b i, ((Y * K * ContinuousLinearMap.adjoint Y * K) ^ m) (b i)⟫_ℂ).re ∧
      ∀ {k : ℕ}, k ≠ 0 →
        (∑' i, ⟪b i, ((Y * K * ContinuousLinearMap.adjoint Y * K) ^ (m * k)) (b i)⟫_ℂ).re ≤
          (∑' i, ⟪b i, ((Y * K * ContinuousLinearMap.adjoint Y * K) ^ m) (b i)⟫_ℂ).re ^ k := by
  obtain ⟨-, hKT, hTHS⟩ := faceTransfer_eq_comp_adjoint ρ ν hρ hβ s t hK hT hS
  obtain ⟨w, c, -⟩ := exists_hilbertBasis ℂ
    (Lp ℂ 2 (Measure.pi fun _ : E ↦ stdGaussianPi ((n × n) ⊕ (n × n))))
  exact ContinuousLinearMap.re_tsum_inner_pow_mul_le b c (hTHS c) hKT Y hm

end LatticeGauge
