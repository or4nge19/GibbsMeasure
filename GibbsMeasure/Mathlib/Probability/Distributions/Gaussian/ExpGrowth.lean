/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.IntegrableExpNorm
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Functions of exponential growth and Gaussian integrals

For a function `f` between normed groups, `HasExpGrowth f` means `‖f x‖ ≤ C exp (c ‖x‖)` for some
`C` and some `c ≥ 0`, and `HasLinearGrowth f` means `‖f x‖ ≤ a + b ‖x‖`. Exponential growth is
stable under products and under composition with functions of linear growth, and the exponential of
a function of linear growth has exponential growth. By Fernique's theorem, functions of exponential
growth are integrable against every Gaussian measure (`HasExpGrowth.integrable`).

On the line, `x ↦ ∫ F (x + z) dγ(z)` is differentiable with derivative `∫ F' (x + z) dγ(z)` as soon
as `F` and `F'` have exponential growth (`hasDerivAt_integral_comp_add_gaussianReal`). These are the
integrability and differentiation facts behind Talagrand's operators `T_{m,v}` (Vol. II, §14.7).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- `f` has exponential growth: `‖f x‖ ≤ C exp (c ‖x‖)` for some `C` and some `c ≥ 0`. -/
def HasExpGrowth (f : E → F) : Prop := ∃ C c : ℝ, 0 ≤ c ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (c * ‖x‖)

/-- `f` has linear growth: `‖f x‖ ≤ a + b ‖x‖` for some `a` and some `b ≥ 0`. -/
def HasLinearGrowth (f : E → F) : Prop := ∃ a b : ℝ, 0 ≤ b ∧ ∀ x, ‖f x‖ ≤ a + b * ‖x‖

/-- `exp (c |x|)` is integrable against every real Gaussian law. -/
lemma integrable_exp_mul_abs_gaussianReal (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    Integrable (fun x ↦ Real.exp (c * |x|)) (gaussianReal μ v) :=
  IsGaussian.integrable_exp_mul_norm (gaussianReal μ v) c

/-- A function with a Lipschitz bound is Lipschitz with the corresponding nonnegative constant. -/
lemma lipschitzWith_toNNReal_of_abs_sub_le {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ x y, |f y - f x| ≤ L * |y - x|) : LipschitzWith (Real.toNNReal L) f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact (h y x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

/-! ### Exponential growth -/

namespace HasExpGrowth

/-- The constant `C` in an exponential bound is nonnegative. -/
lemma nonneg_of_bound {f : E → F} {C c : ℝ} (h : ∀ x, ‖f x‖ ≤ C * Real.exp (c * ‖x‖)) :
    0 ≤ C := by
  simpa using (norm_nonneg (f 0)).trans (h 0)

lemma exists_nonneg {f : E → F} (hf : HasExpGrowth f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (c * ‖x‖) :=
  let ⟨C, c, hc, h⟩ := hf
  ⟨C, c, nonneg_of_bound h, hc, h⟩

lemma of_norm_le {f : E → F} {C c : ℝ} (h : ∀ x, ‖f x‖ ≤ C * Real.exp (c * ‖x‖)) :
    HasExpGrowth f :=
  ⟨C, max c 0, le_max_right _ _, fun x ↦ (h x).trans <| mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (nonneg_of_bound h)⟩

lemma of_abs_le {f : ℝ → ℝ} {C c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |f x| ≤ C * Real.exp (c * |x|)) :
    HasExpGrowth f := ⟨C, c, hc, h⟩

lemma of_bounded {f : E → F} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : HasExpGrowth f :=
  ⟨C, 0, le_rfl, fun x ↦ by simpa using h x⟩

lemma const (c : F) : HasExpGrowth fun _ : E ↦ c := of_bounded fun _ ↦ le_rfl

lemma mono {f : E → F} {g : E → G} (hf : HasExpGrowth f) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    HasExpGrowth g :=
  let ⟨C, c, hc, hC⟩ := hf
  ⟨C, c, hc, fun x ↦ (h x).trans (hC x)⟩

lemma of_norm_mul_le {H : Type*} [NormedAddCommGroup H] {f : E → F} {g : E → G} {k : E → H}
    (hf : HasExpGrowth f) (hg : HasExpGrowth g) (h : ∀ x, ‖k x‖ ≤ ‖f x‖ * ‖g x‖) :
    HasExpGrowth k := by
  obtain ⟨A, a, hA, ha, hf⟩ := hf.exists_nonneg
  obtain ⟨B, b, hB, hb, hg⟩ := hg.exists_nonneg
  refine ⟨A * B, a + b, by positivity, fun x ↦ (h x).trans ?_⟩
  calc ‖f x‖ * ‖g x‖ ≤ (A * Real.exp (a * ‖x‖)) * (B * Real.exp (b * ‖x‖)) := by
        gcongr
        exacts [hf x, hg x]
    _ = A * B * Real.exp ((a + b) * ‖x‖) := by rw [add_mul, Real.exp_add]; ring

lemma mul {f g : E → ℝ} (hf : HasExpGrowth f) (hg : HasExpGrowth g) :
    HasExpGrowth fun x ↦ f x * g x := hf.of_norm_mul_le hg fun _ ↦ norm_mul_le _ _

lemma smul [NormedSpace ℝ F] {f : E → ℝ} {g : E → F} (hf : HasExpGrowth f)
    (hg : HasExpGrowth g) : HasExpGrowth fun x ↦ f x • g x :=
  hf.of_norm_mul_le hg fun _ ↦ norm_smul_le _ _

lemma const_mul {f : E → ℝ} (hf : HasExpGrowth f) (a : ℝ) : HasExpGrowth fun x ↦ a * f x :=
  (const a).mul hf

lemma add {f g : E → F} (hf : HasExpGrowth f) (hg : HasExpGrowth g) :
    HasExpGrowth fun x ↦ f x + g x := by
  obtain ⟨A, a, hA, ha, hf⟩ := hf.exists_nonneg
  obtain ⟨B, b, hB, hb, hg⟩ := hg.exists_nonneg
  refine ⟨A + B, a + b, by positivity, fun x ↦ ?_⟩
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ A * Real.exp (a * ‖x‖) + B * Real.exp (b * ‖x‖) := add_le_add (hf x) (hg x)
    _ ≤ A * Real.exp ((a + b) * ‖x‖) + B * Real.exp ((a + b) * ‖x‖) := by gcongr <;> linarith
    _ = _ := by ring

lemma neg {f : E → F} (hf : HasExpGrowth f) : HasExpGrowth fun x ↦ -f x :=
  hf.mono fun x ↦ (norm_neg (f x)).le

lemma sub {f g : E → F} (hf : HasExpGrowth f) (hg : HasExpGrowth g) :
    HasExpGrowth fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (h : ∀ i ∈ s, HasExpGrowth (f i)) :
    HasExpGrowth fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma pow {f : E → ℝ} (hf : HasExpGrowth f) (n : ℕ) : HasExpGrowth fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using const (E := E) (1 : ℝ)
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma abs {f : E → ℝ} (hf : HasExpGrowth f) : HasExpGrowth fun x ↦ |f x| :=
  hf.mono fun x ↦ (abs_abs (f x)).le

/-- Exponential growth is preserved by composition with functions of linear growth. -/
lemma comp {f : G → F} (hf : HasExpGrowth f) {T : E → G} (hT : HasLinearGrowth T) :
    HasExpGrowth fun x ↦ f (T x) := by
  obtain ⟨C, c, hC, hc, hf⟩ := hf.exists_nonneg
  obtain ⟨a, b, hb, hT⟩ := hT
  refine ⟨C * Real.exp (c * a), c * b, by positivity, fun x ↦ (hf _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_left (hT x) hc]

/-- Shifting the argument preserves exponential growth. -/
lemma comp_add_const {f : E → F} (hf : HasExpGrowth f) (a : E) :
    HasExpGrowth fun x ↦ f (a + x) :=
  hf.comp ⟨‖a‖, 1, zero_le_one, fun x ↦ by simpa using norm_add_le a x⟩

/-- Scaling the argument preserves exponential growth. -/
lemma comp_const_mul {f : ℝ → F} (hf : HasExpGrowth f) (a : ℝ) : HasExpGrowth fun x ↦ f (a * x) :=
  hf.comp ⟨0, ‖a‖, norm_nonneg a, fun x ↦ by simp⟩

/-- A uniform exponential bound on `f (x + z)` for `x` in a ball. -/
lemma bound_shift {f : E → F} (hf : HasExpGrowth f) (x₀ : E) (r : ℝ) :
    ∃ C c : ℝ, 0 ≤ c ∧ ∀ x ∈ Metric.ball x₀ r, ∀ z, ‖f (x + z)‖ ≤ C * Real.exp (c * ‖z‖) := by
  obtain ⟨C, c, hC, hc, h⟩ := hf.exists_nonneg
  refine ⟨C * Real.exp (c * (‖x₀‖ + r)), c, hc, fun x hx z ↦ (h _).trans ?_⟩
  have hx' : ‖x‖ ≤ ‖x₀‖ + r := (norm_le_norm_add_norm_sub' x x₀).trans
    (add_le_add_right (mem_ball_iff_norm.1 hx).le _)
  rw [mul_assoc, ← Real.exp_add, ← mul_add]
  gcongr
  linarith [norm_add_le x z]

/-- **Functions of exponential growth are integrable against every Gaussian measure.** -/
theorem integrable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (μ : Measure E) [IsGaussian μ] {f : E → F} (hf : HasExpGrowth f)
    (hm : AEStronglyMeasurable f μ) : Integrable f μ :=
  let ⟨C, c, hC, _, h⟩ := hf.exists_nonneg
  IsGaussian.integrable_of_norm_le_mul_exp_mul_norm μ (C := max C c) hm fun x ↦ (h x).trans <| by
    gcongr <;> simp

lemma integrable_gaussianReal {f : ℝ → F} (hf : HasExpGrowth f) {μ : ℝ} {v : ℝ≥0}
    (hfm : AEStronglyMeasurable f (gaussianReal μ v)) : Integrable f (gaussianReal μ v) :=
  hf.integrable _ hfm

end HasExpGrowth

/-! ### Linear growth -/

namespace HasLinearGrowth

lemma const (c : F) : HasLinearGrowth fun _ : E ↦ c := ⟨‖c‖, 0, le_rfl, fun x ↦ by simp⟩

lemma of_clm [NormedSpace ℝ E] [NormedSpace ℝ F] (T : E →L[ℝ] F) : HasLinearGrowth T :=
  ⟨0, ‖T‖, norm_nonneg T, fun x ↦ by simpa using T.le_opNorm x⟩

lemma id : HasLinearGrowth fun x : E ↦ x := ⟨0, 1, zero_le_one, fun x ↦ by simp⟩

lemma mono {f : E → F} {g : E → G} (hf : HasLinearGrowth f) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    HasLinearGrowth g :=
  let ⟨a, b, hb, hC⟩ := hf
  ⟨a, b, hb, fun x ↦ (h x).trans (hC x)⟩

lemma norm {f : E → F} (hf : HasLinearGrowth f) : HasLinearGrowth fun x ↦ ‖f x‖ :=
  hf.mono fun x ↦ (norm_norm (f x)).le

/-- A Lipschitz function has linear growth. -/
lemma _root_.LipschitzWith.hasLinearGrowth {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasLinearGrowth f :=
  ⟨‖f 0‖, K, K.2, fun x ↦ (norm_le_norm_add_norm_sub' (f x) (f 0)).trans <|
    add_le_add_right (by simpa using hf.norm_sub_le x 0) _⟩

lemma of_lipschitz {f : ℝ → ℝ} {L : ℝ} (h : ∀ x y, |f y - f x| ≤ L * |y - x|) :
    HasLinearGrowth f :=
  (lipschitzWith_toNNReal_of_abs_sub_le h).hasLinearGrowth

/-- A function with bounded derivative has linear growth. -/
lemma of_norm_fderiv_le [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
    (hf : Differentiable ℝ f) {C : ℝ} (h : ∀ x, ‖fderiv ℝ f x‖ ≤ C) : HasLinearGrowth f := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  exact (lipschitzWith_of_nnNorm_fderiv_le (C := ⟨C, hC⟩) hf h).hasLinearGrowth

lemma of_bounded_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {L : ℝ}
    (hL : ∀ x, |f' x| ≤ L) : HasLinearGrowth f :=
  of_norm_fderiv_le (fun x ↦ (hf x).differentiableAt) (C := L) fun x ↦ by
    rw [← norm_deriv_eq_norm_fderiv, (hf x).deriv]
    exact hL x

lemma toHasExpGrowth {f : E → F} (hf : HasLinearGrowth f) : HasExpGrowth f := by
  obtain ⟨a, b, hb, h⟩ := hf
  refine ⟨|a| + b, 1, zero_le_one, fun x ↦ (h x).trans ?_⟩
  have h₁ : ‖x‖ + 1 ≤ Real.exp (1 * ‖x‖) := by simpa using Real.add_one_le_exp ‖x‖
  have h₂ : 1 ≤ Real.exp (1 * ‖x‖) := by linarith [norm_nonneg x]
  calc a + b * ‖x‖ ≤ |a| * 1 + b * ‖x‖ := by linarith [le_abs_self a]
    _ ≤ |a| * Real.exp (1 * ‖x‖) + b * Real.exp (1 * ‖x‖) := by gcongr; linarith
    _ = _ := by ring

/-- `exp (f x)` has exponential growth when `f x ≤ a + b ‖x‖`. -/
lemma _root_.ProbabilityTheory.hasExpGrowth_exp {f : E → ℝ} {a b : ℝ} (h : ∀ x, f x ≤ a + b * ‖x‖) :
    HasExpGrowth fun x ↦ Real.exp (f x) :=
  .of_norm_le (C := Real.exp a) (c := b) fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.2 (h x)

/-- The exponential of a function of linear growth has exponential growth. -/
lemma exp {f : E → ℝ} (hf : HasLinearGrowth f) : HasExpGrowth fun x ↦ Real.exp (f x) :=
  let ⟨_, _, _, h⟩ := hf
  hasExpGrowth_exp fun x ↦ (le_abs_self _).trans (h x)

lemma add {f g : E → F} (hf : HasLinearGrowth f) (hg : HasLinearGrowth g) :
    HasLinearGrowth fun x ↦ f x + g x := by
  obtain ⟨a, b, hb, h⟩ := hf
  obtain ⟨a', b', hb', h'⟩ := hg
  refine ⟨a + a', b + b', by positivity, fun x ↦ (norm_add_le _ _).trans ?_⟩
  linarith [h x, h' x]

lemma neg {f : E → F} (hf : HasLinearGrowth f) : HasLinearGrowth fun x ↦ -f x :=
  hf.mono fun x ↦ (norm_neg (f x)).le

lemma sub {f g : E → F} (hf : HasLinearGrowth f) (hg : HasLinearGrowth g) :
    HasLinearGrowth fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma const_mul {f : E → ℝ} (hf : HasLinearGrowth f) (c : ℝ) :
    HasLinearGrowth fun x ↦ c * f x := by
  obtain ⟨a, b, hb, h⟩ := hf
  refine ⟨|c| * a, |c| * b, by positivity, fun x ↦ ?_⟩
  rw [norm_mul, Real.norm_eq_abs, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)

lemma sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (h : ∀ i ∈ s, HasLinearGrowth (f i)) :
    HasLinearGrowth fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma comp {f : G → F} (hf : HasLinearGrowth f) {T : E → G} (hT : HasLinearGrowth T) :
    HasLinearGrowth fun x ↦ f (T x) := by
  obtain ⟨a, b, hb, h⟩ := hf
  obtain ⟨a', b', hb', h'⟩ := hT
  refine ⟨a + b * a', b * b', by positivity, fun x ↦ (h _).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left (h' x) hb]

/-- `exp (m f)` has exponential growth when `f` has linear growth. -/
lemma exp_mul {f : E → ℝ} (hf : HasLinearGrowth f) (m : ℝ) :
    HasExpGrowth fun x ↦ Real.exp (m * f x) := (hf.const_mul m).exp

/-- Adding a constant preserves linear growth. -/
lemma add_const {f : E → F} (hf : HasLinearGrowth f) (c : F) : HasLinearGrowth fun x ↦ f x + c :=
  hf.add (const c)

lemma comp_add_const {f : E → F} (hf : HasLinearGrowth f) (c : E) :
    HasLinearGrowth fun x ↦ f (c + x) := hf.comp ((const c).add id)

end HasLinearGrowth

/-- **Differentiation under a Gaussian integral of a shifted function**: if `F` and `F'` have
exponential growth, `x ↦ ∫ F (x + z) dγ(z)` has derivative `∫ F' (x + z) dγ(z)`. -/
theorem hasDerivAt_integral_comp_add_gaussianReal {F F' : ℝ → ℝ}
    (hF : ∀ y, HasDerivAt F (F' y) y) (hFg : HasExpGrowth F) (hF'g : HasExpGrowth F')
    (hF'm : Measurable F') (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (fun x => ∫ z, F (x + z) ∂gaussianReal μ v)
      (∫ z, F' (x + z) ∂gaussianReal μ v) x := by
  obtain ⟨C, c, _, hb⟩ := hF'g.bound_shift x 1
  have hFm : Measurable F :=
    (continuous_iff_continuousAt.2 fun y => (hF y).continuousAt).measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal μ v)
    (F := fun x z => F (x + z)) (F' := fun x z => F' (x + z))
    (bound := fun z => C * Real.exp (c * ‖z‖)) (s := Metric.ball x 1)
    (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun y =>
      (hFm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  · exact (hFg.comp_add_const x).integrable_gaussianReal
      (hFm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  · exact (hF'm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z y hy => by
      exact hb y hy z
  · exact (integrable_exp_mul_abs_gaussianReal μ v c).const_mul C
  · exact Filter.Eventually.of_forall fun z y _ => (hF (y + z)).comp_add_const y z

end ProbabilityTheory
