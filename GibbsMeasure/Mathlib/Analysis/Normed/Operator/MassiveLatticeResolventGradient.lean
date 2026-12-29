/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.LatticeHeatKernel
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolvent
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The gradient of the massive lattice resolvent

For a finite additive group `X` with steps `e : ι → X`, spacing `h > 0`, a Banach space `E` and
`s > 0`, let `R_s = (s⁻² + Δ_h)⁻¹` on `X → E` with the supremum norm (`latticeLaplacianCLM`,
`MassiveLatticeResolvent.lean`) and `D_μ f(x) = h⁻¹ (f(x + e μ) - f(x))` (`latticeDerivCLM`). This
file proves the derivative and Hölder lines of research note rs17 (15.3), and (15.7)–(15.8), with
constants independent of `h`, the volume, `E` and the dimension.

## Main statements

* `norm_latticeDerivCLM_mul_exp_le`, `norm_latticeDerivCLM_mul_latticeDerivCLM_mul_exp_le`:
  `‖D_μ e^{-tΔ_h}‖ ≤ t^{-1/2}`, `‖D_ν D_μ e^{-tΔ_h}‖ ≤ 2 / t` (sharper than rs17 (15.5), which
  `norm_latticeDerivCLM_mul_exp_le_rs17` records as stated). The `μ` factor of the semigroup is the
  one-dimensional semigroup of `LatticeHeatKernel.lean`; the other factors are contractions.
* `ringInverse_massiveLaplacian_eq_integral`: `R_s = ∫_0^∞ e^{-t/s²} e^{-tΔ_h} dt`.
* `norm_latticeDerivCLM_mul_ringInverse_le`: **rs17 (15.3), second line**, `‖D_μ R_s‖ ≤ 6 s`.
* `norm_translateCLM_sub_one_mul_latticeDerivCLM_mul_ringInverse_le`,
  `norm_latticeDerivCLM_mul_ringInverse_apply_sub_le`: **rs17 (15.3), third line**: along a path
  `l` of steps `± e ν`, `‖D_μ R_s f (x + Σ l) - D_μ R_s f (x)‖ ≤ 32/(1-α) s^{1-α} (h |l|)^α ‖f‖`,
  `0 ≤ α < 1`; `h |l|` is the physical length of the path, so this is the Hölder bound in the
  graph distance.
* `latticeLaplacianCLM_smul_apply`: the discrete product rule;
  `latticeLaplacian_smul_eq_codiff_add`: its derivative-free form, the flux
  `D_νχ (u + u(· + e ν))` inside a divergence;
  `latticeLaplacianCLM_apply_eq_sum_latticeDerivCLM_neg_add`: the flat Hodge identity
  `Δ_h B_ν = ∑_μ D_μ^* (D_μ B_ν - D_ν B_μ) + D_ν (∑_μ D_μ^* B_μ)` on the components of a link field;
  `norm_massiveLaplacian_smul_apply_le`: **rs17 (15.7)**;
  `norm_latticeDerivCLM_apply_sub_le_of_cutoff`: **rs17 (15.8)**, the local Hölder lemma.

**Hölder inputs** (rs17 §24). For `f` Hölder along paths, `‖f(x + Σ l) - f(x)‖ ≤ F (h |l|)^β`
for every path `l` of steps `± e ν` (the Hölder seminorm in the graph distance), and
`D_ν^* = latticeDerivCLM E (-e) h ν`, `D_ν^* f(x) = h⁻¹ (f(x - e ν) - f(x))`:

* `norm_latticeDerivCLM_mul_exp_apply_le`: `‖D_μ e^{-tΔ_h} f‖ ≤ F t^{-(1-β)/2}`, `0 ≤ β ≤ 1`
  (rs17 (24.1)–(24.4) for one difference, from the kernel moments of `LatticeHeatKernel.lean`);
  `norm_latticeDerivCLM_mul_exp_mul_apply_le`, `…_mul_latticeDerivCLM_mul_exp_mul_apply_le`: the
  second- and third-order integrands (`r = 2, 3`).
* `norm_latticeDerivCLM_mul_ringInverse_mul_apply_le`: **rs17 (24.5)**,
  `‖D_μ R_s D_ν^* f‖ ≤ 4/β s^β F` (rs17: `72d/β`, `…_rs17`).
* `norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le`: **rs17 (24.6)**, the Hölder
  line with `8/β + 11/(1-β)` (rs17: `96d/β + 288d/(1-β)`, `…_rs17`); `…_of_lt`: **(24.7)** with
  `s^{β-α}` (rs17: `144d/β + 288d/(1-β)`, `…_of_lt_rs17`).
* `massiveLaplacian_smul_apply_eq`: the cutoff identity **(24.9)–(24.10)**;
  `norm_latticeDerivCLM_apply_le_of_massiveLaplacian_eq`,
  `norm_latticeDerivCLM_apply_add_sum_sub_le_of_massiveLaplacian_eq`: the divergence-form bounds;
  `norm_latticeDerivCLM_apply_le_of_cutoff_eq`, `…_add_sum_sub_le_of_cutoff_eq`:
  **(24.11)–(24.12)**.

All constants are independent of `h`, the volume, `E` and the dimension. The first and last lines
of (15.3) are `isUnit_and_norm_ringInverse_massiveLaplacian_le` and
`norm_latticeLaplacian_comp_ringInverse_le`. The bounds for `R_s D_μ^*` are in
`GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventLocal`.
-/

@[expose] public section

open NormedSpace MeasureTheory Set Filter Topology

namespace LatticeResolvent

variable {X ι E : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-! ### Translations and differences -/

omit [Fintype X] in
theorem translateCLM_add (a b : X) :
    (translateCLM (a + b) : (X → E) →L[ℝ] (X → E)) = translateCLM a * translateCLM b :=
  ContinuousLinearMap.ext fun f ↦ funext fun x ↦ by simp [add_assoc]

omit [Fintype X] in
@[simp]
theorem translateCLM_zero : (translateCLM 0 : (X → E) →L[ℝ] (X → E)) = 1 :=
  ContinuousLinearMap.ext fun f ↦ funext fun x ↦ by simp

omit [Fintype X] in
theorem commute_translateCLM (a b : X) :
    Commute (translateCLM a : (X → E) →L[ℝ] (X → E)) (translateCLM b) := by
  rw [Commute, SemiconjBy, ← translateCLM_add, ← translateCLM_add, add_comm]

variable (E) in
/-- **Translation by `v` as a unit** of the operator algebra; its inverse is the translation by
`-v`. -/
noncomputable def translateUnit (v : X) : ((X → E) →L[ℝ] (X → E))ˣ where
  val := translateCLM v
  inv := translateCLM (-v)
  val_inv := by rw [← translateCLM_add, add_neg_cancel, translateCLM_zero]
  inv_val := by rw [← translateCLM_add, neg_add_cancel, translateCLM_zero]

variable (E) in
/-- **The forward difference** at spacing `h` in the direction `μ`,
`D_μ f(x) = h⁻¹ (f(x + e μ) - f(x))`. -/
noncomputable def latticeDerivCLM (e : ι → X) (h : ℝ) (μ : ι) : (X → E) →L[ℝ] (X → E) :=
  h⁻¹ • (translateCLM (e μ) - 1)

omit [Fintype X] [Fintype ι] in
theorem latticeDerivCLM_apply (e : ι → X) (h : ℝ) (μ : ι) (f : X → E) (x : X) :
    latticeDerivCLM E e h μ f x = h⁻¹ • (f (x + e μ) - f x) := by
  simp [latticeDerivCLM]

omit [Fintype X] in
theorem commute_translateCLM_neighbourSumCLM (v : X) (e : ι → X) :
    Commute (translateCLM v) (neighbourSumCLM E e) :=
  Commute.sum_right _ _ _ fun _ _ ↦
    (commute_translateCLM _ _).add_right (commute_translateCLM _ _)

omit [Fintype X] in
theorem commute_translateCLM_latticeLaplacianCLM (v : X) (e : ι → X) (h : ℝ) :
    Commute (translateCLM v) (latticeLaplacianCLM E e h) := by
  rw [latticeLaplacianCLM, ← ContinuousLinearMap.one_def]
  exact (((Commute.one_right _).smul_right _).sub_right
    (commute_translateCLM_neighbourSumCLM v e)).smul_right _

omit [Fintype X] in
theorem commute_latticeDerivCLM_latticeLaplacianCLM (e : ι → X) (h : ℝ) (μ : ι) :
    Commute (latticeDerivCLM E e h μ) (latticeLaplacianCLM E e h) :=
  ((commute_translateCLM_latticeLaplacianCLM _ e h).sub_left (Commute.one_left _)).smul_left _

/-! ### The heat semigroup -/

variable [CompleteSpace E]

/-- **The lattice heat semigroup is a contraction**: `‖e^{-tΔ_h}‖ ≤ 1` for `t ≥ 0`. -/
theorem norm_exp_neg_smul_latticeLaplacianCLM_le_one (e : ι → X) (h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((-t) • latticeLaplacianCLM E e h)‖ ≤ 1 := by
  have harg : (-t) • latticeLaplacianCLM E e h = (t * (h ^ 2)⁻¹) •
      (neighbourSumCLM E e - (2 * Fintype.card ι : ℝ) • (1 : (X → E) →L[ℝ] (X → E))) := by
    rw [latticeLaplacianCLM, ContinuousLinearMap.one_def]
    module
  rw [harg]
  exact norm_exp_smul_sub_smul_one_le_one ContinuousLinearMap.norm_id_le
    (norm_neighbourSumCLM_le e) (by positivity)

/-- **The heat semigroup factors through one direction**: for `t ≥ 0` and a direction `μ`,
`e^{-tΔ_h} = exp (τ (T_{e μ} + T_{e μ}⁻¹ - 2)) P` with `τ = t / h²`, where `P` (the semigroup of
the other directions) is a contraction commuting with every translation. -/
theorem exists_exp_neg_smul_latticeLaplacianCLM_eq_mul (e : ι → X) (h : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (μ : ι) : ∃ P : (X → E) →L[ℝ] (X → E), ‖P‖ ≤ 1 ∧ (∀ v, Commute (translateCLM v) P) ∧
      exp ((-t) • latticeLaplacianCLM E e h) =
        exp ((t * (h ^ 2)⁻¹) • ((translateUnit E (e μ) : (X → E) →L[ℝ] (X → E)) +
          ↑(translateUnit E (e μ))⁻¹ - 2)) * P := by
  classical
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  set τ := t * (h ^ 2)⁻¹ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set u := translateUnit E (e μ)
  set A : (X → E) →L[ℝ] (X → E) := (u : (X → E) →L[ℝ] (X → E)) + ↑u⁻¹ with hA
  set S' : (X → E) →L[ℝ] (X → E) :=
    ∑ ν ∈ Finset.univ.erase μ, (translateCLM (e ν) + translateCLM (-e ν)) with hS'
  set c' : ℝ := 2 * ((Fintype.card ι : ℝ) - 1) with hc'
  have hS : neighbourSumCLM E e = A + S' :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ μ)).symm
  have hS'le : ‖S'‖ ≤ c' := by
    refine (norm_sum_le _ _).trans ?_
    have hcard : ((Finset.univ.erase μ).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
        Nat.cast_sub (Fintype.card_pos_iff.2 ⟨μ⟩), Nat.cast_one]
    calc ∑ ν ∈ Finset.univ.erase μ, ‖(translateCLM (e ν) + translateCLM (-e ν) :
          (X → E) →L[ℝ] (X → E))‖
        ≤ ∑ _ν ∈ Finset.univ.erase μ, (2 : ℝ) := Finset.sum_le_sum fun ν _ ↦ by
          have h₁ := norm_translateCLM_le (E := E) (e ν)
          have h₂ := norm_translateCLM_le (E := E) (-e ν)
          exact (norm_add_le _ _).trans (by linarith)
      _ = c' := by rw [Finset.sum_const, nsmul_eq_mul, hcard, hc']; ring
  have h2 : (2 : (X → E) →L[ℝ] (X → E)) = (2 : ℝ) • 1 := by rw [two_smul, one_add_one_eq_two]
  have harg : (-t) • latticeLaplacianCLM E e h = τ • (A - 2) + τ • (S' - c' • 1) := by
    rw [latticeLaplacianCLM, hS, h2, ← ContinuousLinearMap.one_def, hτ, hc']
    module
  have hAS : Commute A S' :=
    Commute.sum_right _ _ _ fun _ _ ↦ ((commute_translateCLM _ _).add_right
      (commute_translateCLM _ _)).add_left ((commute_translateCLM _ _).add_right
      (commute_translateCLM _ _))
  have hcomm : Commute (τ • (A - 2)) (τ • (S' - c' • 1)) :=
    (((hAS.sub_right ((Commute.one_right A).smul_right c')).sub_left
      (Commute.ofNat_left 2 _)).smul_left τ).smul_right τ
  refine ⟨exp (τ • (S' - c' • 1)),
    norm_exp_smul_sub_smul_one_le_one ContinuousLinearMap.norm_id_le hS'le hτ0,
    fun v ↦ ?_, by rw [harg, exp_add_of_commute hcomm]⟩
  have hvS : Commute (translateCLM v : (X → E) →L[ℝ] (X → E)) S' :=
    Commute.sum_right _ _ _ fun _ _ ↦ (commute_translateCLM _ _).add_right
      (commute_translateCLM _ _)
  exact (((hvS.sub_right ((Commute.one_right _).smul_right c')).smul_right τ)).exp_right

/-- **The gradient of the lattice heat semigroup** (rs17 (15.5), first bound, in the sharp form
`t^{-1/2}`; rs17 states `2 t^{-1/2}`, `norm_latticeDerivCLM_mul_exp_le_two_mul`): for `h, t > 0`,
`‖D_μ e^{-tΔ_h}‖ ≤ t^{-1/2}` on `X → E` with the supremum norm, uniformly in the volume, `E` and
`h`. The `μ` factor of the semigroup is `exp (τ (S_μ + S_μ⁻¹ - 2))`, `τ = t / h²`
(`NormedSpace.norm_sub_one_mul_exp_smul_add_inv_sub_two_le`,
`latticeHeatKernel_zero_le_inv_sqrt`); the other factors are contractions. -/
theorem norm_latticeDerivCLM_mul_exp_le (e : ι → X) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (μ : ι) :
    ‖latticeDerivCLM E e h μ * exp ((-t) • latticeLaplacianCLM E e h)‖ ≤ (√t)⁻¹ := by
  obtain ⟨P, hP, -, hexp⟩ := exists_exp_neg_smul_latticeLaplacianCLM_eq_mul (E := E) e h ht.le μ
  set τ := t * (h ^ 2)⁻¹ with hτ
  have hτ0 : 0 < τ := by positivity
  set u := translateUnit E (e μ)
  rw [hexp, latticeDerivCLM, smul_mul_assoc, ← mul_assoc, norm_smul,
    Real.norm_of_nonneg (inv_pos.2 hh).le]
  have h1 := norm_sub_one_mul_exp_smul_add_inv_sub_two_le ContinuousLinearMap.norm_id_le u
    (norm_translateCLM_le (E := E) (e μ)) (norm_translateCLM_le (E := E) (-e μ)) hτ0.le
  have hp := latticeHeatKernel_zero_le_inv_sqrt hτ0
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsq : √(4 * τ) = 2 * √t / h := by
    rw [show 4 * τ = (2 * √t / h) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt ht.le, hτ]; ring]
    exact Real.sqrt_sq (by positivity)
  calc h⁻¹ * ‖((u : (X → E) →L[ℝ] (X → E)) - 1) *
        exp (τ • ((u : (X → E) →L[ℝ] (X → E)) + ↑u⁻¹ - 2)) * P‖
      ≤ h⁻¹ * (‖((u : (X → E) →L[ℝ] (X → E)) - 1) *
          exp (τ • ((u : (X → E) →L[ℝ] (X → E)) + ↑u⁻¹ - 2))‖ * 1) := by
        gcongr
        exact (norm_mul_le _ _).trans (by gcongr)
    _ ≤ h⁻¹ * (2 * (√(4 * τ))⁻¹ * 1) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = (√t)⁻¹ := by rw [hsq]; field_simp

/-- **The second difference of the heat semigroup** (rs17 (15.5), second bound, in the sharp form
`2 / t`; rs17 states `8 / t`): `‖D_ν D_μ e^{-tΔ_h}‖ ≤ 2 t⁻¹` for `h, t > 0`, from
`e^{-tΔ} = e^{-tΔ/2} e^{-tΔ/2}` and `norm_latticeDerivCLM_mul_exp_le` twice. -/
theorem norm_latticeDerivCLM_mul_latticeDerivCLM_mul_exp_le (e : ι → X) {h t : ℝ} (hh : 0 < h)
    (ht : 0 < t) (ν μ : ι) :
    ‖latticeDerivCLM E e h ν * latticeDerivCLM E e h μ *
        exp ((-t) • latticeLaplacianCLM E e h)‖ ≤ 2 * t⁻¹ := by
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  set L := latticeLaplacianCLM E e h
  have hsplit : exp ((-t) • L) = exp ((-(t / 2)) • L) * exp ((-(t / 2)) • L) := by
    rw [← exp_add_of_commute (((Commute.refl L).smul_left (-(t / 2))).smul_right (-(t / 2))),
      ← add_smul]
    congr 2
    ring
  have hc : Commute (latticeDerivCLM E e h μ) (exp ((-(t / 2)) • L)) :=
    ((commute_latticeDerivCLM_latticeLaplacianCLM e h μ).smul_right _).exp_right
  have heq : latticeDerivCLM E e h ν * latticeDerivCLM E e h μ * exp ((-t) • L) =
      (latticeDerivCLM E e h ν * exp ((-(t / 2)) • L)) *
        (latticeDerivCLM E e h μ * exp ((-(t / 2)) • L)) := by
    conv_lhs => rw [hsplit, mul_assoc, ← mul_assoc (latticeDerivCLM E e h μ), hc.eq]
    simp only [mul_assoc]
  rw [heq]
  refine (norm_mul_le _ _).trans ?_
  have h1 := norm_latticeDerivCLM_mul_exp_le (E := E) e hh (half_pos ht) ν
  have h2 := norm_latticeDerivCLM_mul_exp_le (E := E) e hh (half_pos ht) μ
  calc _ ≤ (√(t / 2))⁻¹ * (√(t / 2))⁻¹ := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * t⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        field_simp

/-- **rs17 (15.5)** as stated: `‖D_μ p_t‖₁ ≤ 2 t^{-1/2}` and `‖D_ν D_μ p_t‖₁ ≤ 8 t⁻¹`, in the
operator norm of the supremum norm (the `ℓ¹` norm of the kernel). -/
theorem norm_latticeDerivCLM_mul_exp_le_rs17 (e : ι → X) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (ν μ : ι) :
    ‖latticeDerivCLM E e h μ * exp ((-t) • latticeLaplacianCLM E e h)‖ ≤
        2 * t ^ (-(1 / 2 : ℝ)) ∧
      ‖latticeDerivCLM E e h ν * latticeDerivCLM E e h μ *
        exp ((-t) • latticeLaplacianCLM E e h)‖ ≤ 8 * t⁻¹ := by
  refine ⟨(norm_latticeDerivCLM_mul_exp_le e hh ht μ).trans ?_,
    (norm_latticeDerivCLM_mul_latticeDerivCLM_mul_exp_le e hh ht ν μ).trans ?_⟩
  · rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    have : 0 ≤ (√t)⁻¹ := by positivity
    linarith
  · have : 0 ≤ t⁻¹ := by positivity
    linarith

omit [Fintype ι] [CompleteSpace E] in
/-- **Translation along a path, on a vector**: if every step of `l` is `± e ν` and
`‖(T_{e ν} - 1) w‖ ≤ a` for every `ν`, then `‖(T_{Σ l} - 1) w‖ ≤ |l| a`; telescoping along
the path, with `T_{-e ν} - 1 = -T_{-e ν} (T_{e ν} - 1)`. -/
theorem norm_translateCLM_sum_sub_one_apply_le (e : ι → X) {w : X → E} {a : ℝ}
    (ha : ∀ ν, ‖(translateCLM (e ν) - 1 : (X → E) →L[ℝ] (X → E)) w‖ ≤ a) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(translateCLM l.sum - 1 : (X → E) →L[ℝ] (X → E)) w‖ ≤ l.length * a := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hT : ∀ (u : X) (g : X → E), ‖(translateCLM u : (X → E) →L[ℝ] (X → E)) g‖ ≤ ‖g‖ :=
      fun u g ↦ ((translateCLM (E := E) u).le_opNorm g).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_translateCLM_le u))
    obtain ⟨ν, hν⟩ := hl v List.mem_cons_self
    have hstep : ‖(translateCLM v - 1 : (X → E) →L[ℝ] (X → E)) w‖ ≤ a := by
      rcases hν with rfl | rfl
      · exact ha ν
      · have heq : (translateCLM (-e ν) - 1 : (X → E) →L[ℝ] (X → E)) w =
            -(translateCLM (-e ν) ((translateCLM (e ν) - 1 : (X → E) →L[ℝ] (X → E)) w)) := by
          ext x
          simp [translateCLM_apply]
        rw [heq, norm_neg]
        exact (hT _ _).trans (ha ν)
    have ih' := ih fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
    have heq : (translateCLM (v :: l).sum - 1 : (X → E) →L[ℝ] (X → E)) w =
        translateCLM v ((translateCLM l.sum - 1 : (X → E) →L[ℝ] (X → E)) w) +
          (translateCLM v - 1 : (X → E) →L[ℝ] (X → E)) w := by
      ext x
      simp [translateCLM_apply, add_assoc]
    rw [heq, List.length_cons, Nat.cast_succ]
    calc _ ≤ ‖(translateCLM l.sum - 1 : (X → E) →L[ℝ] (X → E)) w‖ + a :=
          (norm_add_le _ _).trans (add_le_add (hT _ _) hstep)
      _ ≤ l.length * a + a := by gcongr
      _ = (l.length + 1) * a := by ring

omit [Fintype ι] [CompleteSpace E] in
/-- **Translation along a path of lattice steps**: if every step of the list `l` is `± e ν` and
`‖(T_{e ν} - 1) L‖ ≤ a` for every `ν`, then `‖(T_{Σ l} - 1) L‖ ≤ |l| a`
(`norm_translateCLM_sum_sub_one_apply_le` on each `L f`). -/
theorem norm_translateCLM_sum_sub_one_mul_le (e : ι → X) {L : (X → E) →L[ℝ] (X → E)} {a : ℝ}
    (ha : ∀ ν, ‖(translateCLM (e ν) - 1) * L‖ ≤ a) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(translateCLM l.sum - 1) * L‖ ≤ l.length * a := by
  have h0 : 0 ≤ (l.length : ℝ) * a := by
    rcases l with _ | ⟨v, l⟩
    · simp
    · obtain ⟨ν, -⟩ := hl v List.mem_cons_self
      exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (ha ν))
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun f ↦ ?_
  rw [mul_apply_eq_comp, mul_assoc]
  refine norm_translateCLM_sum_sub_one_apply_le e (fun ν ↦ ?_) hl
  rw [← mul_apply_eq_comp]
  exact (((translateCLM (e ν) - 1) * L).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (ha ν) (norm_nonneg f))

/-! ### The resolvent as a Laplace transform of the semigroup -/

/-- The integrand `e^{-t/s²} e^{-tΔ_h}` of the Laplace transform is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_smul_exp_latticeLaplacianCLM (e : ι → X) (h : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(t * (s ^ 2)⁻¹)) •
      exp ((-t) • latticeLaplacianCLM E e h)) (Ioi 0) := by
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t * (s ^ 2)⁻¹))) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < (s ^ 2)⁻¹)).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi
  refine hexp.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
    fun t ht ↦ ?_))
  · exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).smul
      (exp_continuous.comp (continuous_id.neg.smul continuous_const))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (norm_exp_neg_smul_latticeLaplacianCLM_le_one e h (le_of_lt ht))

/-- **The resolvent is the Laplace transform of the heat semigroup**: for `h ≠ 0` and `s > 0`,
`(s⁻² + Δ_h)⁻¹ = ∫_0^∞ e^{-t/s²} e^{-tΔ_h} dt`, a Bochner integral in the operator algebra. With
`B = s⁻² + Δ_h`, `-e^{-tB}` has derivative `B e^{-tB}`, `e^{-tB} → 0`, so `B ∫ e^{-tB} = 1`. -/
theorem ringInverse_massiveLaplacian_eq_integral (e : ι → X) {h s : ℝ} (hh : h ≠ 0)
    (hs : 0 < s) :
    Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t * (s ^ 2)⁻¹)) •
        exp ((-t) • latticeLaplacianCLM E e h) := by
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  set L := latticeLaplacianCLM E e h
  set B := (s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + L with hB
  have hF : ∀ t : ℝ, exp (t • (-B)) = Real.exp (-(t * (s ^ 2)⁻¹)) • exp ((-t) • L) := by
    intro t
    rw [show t • (-B) = (-t) • L + (-(t * (s ^ 2)⁻¹)) • (1 : (X → E) →L[ℝ] (X → E)) by
      rw [hB]; module, exp_add_smul_one]
  have hFint : IntegrableOn (fun t : ℝ ↦ exp (t • (-B))) (Ioi 0) := by
    simp_rw [hF]
    exact integrableOn_exp_smul_exp_latticeLaplacianCLM e h hs
  have hFle : ∀ t : ℝ, 0 ≤ t → ‖exp (t • (-B))‖ ≤ Real.exp (-(t * (s ^ 2)⁻¹)) := fun t ht ↦ by
    rw [hF, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (norm_exp_neg_smul_latticeLaplacianCLM_le_one e h ht)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -exp (t • (-B))) (B * exp (t • (-B))) t := fun t _ ↦ by
    exact (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-B) t).neg.congr_deriv
      ((congrArg Neg.neg (neg_mul B _)).trans (neg_neg _))
  have htend : Tendsto (fun t : ℝ ↦ -exp (t • (-B))) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht ↦ hFle t ht) ?_
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (by positivity)))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto
    (exp_continuous.comp (continuous_id.smul continuous_const)).neg.continuousWithinAt
    hderiv (hFint.const_mul B) htend
  simp only [zero_smul, exp_zero, zero_sub, neg_neg] at hint
  have hBJ : B * ∫ t in Ioi (0 : ℝ), exp (t • (-B)) = 1 := by
    rw [← hint]
    exact ((ContinuousLinearMap.mul ℝ _ B).integral_comp_comm hFint).symm
  obtain ⟨hu, -⟩ := isUnit_and_norm_ringInverse_massiveLaplacian_le (E := E) e hh hs
  have hinv : Ring.inverse B = ∫ t in Ioi (0 : ℝ), exp (t • (-B)) := by
    calc Ring.inverse B = Ring.inverse B * (B * ∫ t in Ioi (0 : ℝ), exp (t • (-B))) := by
          rw [hBJ, mul_one]
      _ = ∫ t in Ioi (0 : ℝ), exp (t • (-B)) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel B hu, one_mul]
  rw [hinv]
  simp_rw [hF]

/-- **rs17 (15.3), second line**: `‖D_μ R_s f‖_∞ ≤ 6 s ‖f‖_∞` for `h, s > 0`, uniformly in `h`,
the volume and `E`. From the Laplace transform and `‖D_μ e^{-tΔ_h}‖ ≤ t^{-1/2}`:
`‖D_μ R_s‖ ≤ ∫_0^∞ e^{-t/s²} t^{-1/2} dt = Γ(1/2) s = √π s`. -/
theorem norm_latticeDerivCLM_mul_ringInverse_le (e : ι → X) {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (μ : ι) :
    ‖latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
      latticeLaplacianCLM E e h)‖ ≤ 6 * s := by
  set D := latticeDerivCLM E e h μ
  have hint := integrableOn_exp_smul_exp_latticeLaplacianCLM (E := E) e h hs
  have hcomm := ((ContinuousLinearMap.mul ℝ _ D).integral_comp_comm hint).symm
  simp only [ContinuousLinearMap.mul_apply'] at hcomm
  rw [ringInverse_massiveLaplacian_eq_integral e hh.ne' hs, hcomm]
  have hg : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((s ^ 2)⁻¹ * t)))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1 / 2 - 1) one_pos
      (by positivity : 0 < (s ^ 2)⁻¹)).congr_fun
      (fun t _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun t ht ↦ ?_))).trans ?_
  · rw [mul_smul_comm, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp _), mul_comm t]
    gcongr
    refine (norm_latticeDerivCLM_mul_exp_le e hh ht μ).trans (le_of_eq ?_)
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg (le_of_lt ht),
      Real.sqrt_eq_rpow]
  · rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity),
      Real.Gamma_one_half_eq,
      one_div, inv_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
    have hπ : √Real.pi ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_le_four]
    nlinarith [Real.sqrt_nonneg Real.pi]

/-! ### The Hölder line -/

/-- **rs17 (15.3), third line**, in operator form: for `h, s > 0`, `0 ≤ α < 1` and a path `l` of
lattice steps `± e ν` (physical length `h |l|`),
`‖(T_{Σ l} - 1) D_μ R_s‖ ≤ 32 / (1 - α) · s^{1-α} (h |l|)^α`, uniformly in `h`, the volume and
`E`. Pointwise this is the Hölder bound `latticeDerivCLM_ringInverse_holder`. From the Laplace
transform, `‖(T_{Σ l} - 1) D_μ e^{-tΔ}‖ ≤ min (2 t^{-1/2}, 2 r / t)` (`r = h |l|`), integrated on
`(0, r²]`, `(r², s²]`, `(s², ∞)`; for `r ≥ s`, `2 ‖D_μ R_s‖ ≤ 12 s`. -/
theorem norm_translateCLM_sub_one_mul_latticeDerivCLM_mul_ringInverse_le (e : ι → X)
    {h s α : ℝ} (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) (μ : ι) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(translateCLM l.sum - 1) * (latticeDerivCLM E e h μ *
      Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h))‖ ≤
      32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α := by
  set r := h * (l.length : ℝ) with hr
  set T : (X → E) →L[ℝ] (X → E) := translateCLM l.sum - 1 with hTdef
  set D := latticeDerivCLM E e h μ
  set L := latticeLaplacianCLM E e h
  have hq : 0 < 1 - α := by linarith
  have hRHS : 0 ≤ 32 / (1 - α) * s ^ (1 - α) * r ^ α :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hq.le) (Real.rpow_nonneg hs.le _))
      (Real.rpow_nonneg (by positivity) _)
  rcases eq_or_ne l.length 0 with hl0 | hl0
  · have hT0 : T = 0 := by simp [hTdef, List.length_eq_zero_iff.1 hl0]
    rw [hT0, zero_mul, norm_zero]
    exact hRHS
  have hr0 : 0 < r := mul_pos hh (Nat.cast_pos.2 (Nat.pos_of_ne_zero hl0))
  have hT : ‖T‖ ≤ 2 := by
    have h₁ := norm_translateCLM_le (E := E) l.sum
    have h₂ : ‖(1 : (X → E) →L[ℝ] (X → E))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (by linarith)
  rcases le_or_gt s r with hsr | hrs
  · have h1 : s ≤ s ^ (1 - α) * r ^ α := by
      calc s = s ^ (1 - α) * s ^ α := by
            rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
        _ ≤ s ^ (1 - α) * r ^ α := by gcongr
    have h2 : 32 ≤ 32 / (1 - α) := by rw [le_div_iff₀ hq]; linarith
    have hP : 0 ≤ s ^ (1 - α) * r ^ α := by positivity
    calc ‖T * (D * Ring.inverse ((s ^ 2)⁻¹ • 1 + L))‖
        ≤ ‖T‖ * ‖D * Ring.inverse ((s ^ 2)⁻¹ • 1 + L)‖ := norm_mul_le _ _
      _ ≤ 2 * (6 * s) := mul_le_mul hT (norm_latticeDerivCLM_mul_ringInverse_le e hh hs μ)
          (norm_nonneg _) (by norm_num)
      _ ≤ 32 / (1 - α) * s ^ (1 - α) * r ^ α := by nlinarith
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  have hint := integrableOn_exp_smul_exp_latticeLaplacianCLM (E := E) e h hs
  have hcomm := ((ContinuousLinearMap.mul ℝ _ (T * D)).integral_comp_comm hint).symm
  simp only [ContinuousLinearMap.mul_apply'] at hcomm
  rw [ringInverse_massiveLaplacian_eq_integral e hh.ne' hs, ← mul_assoc, hcomm]
  have hD2 : ∀ t : ℝ, 0 < t → ∀ ν,
      ‖(translateCLM (e ν) - 1) * (D * exp ((-t) • L))‖ ≤ h * (2 * t⁻¹) := by
    intro t ht ν
    have hTν : (translateCLM (e ν) - 1 : (X → E) →L[ℝ] (X → E)) =
        h • latticeDerivCLM E e h ν := by
      rw [latticeDerivCLM, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rw [hTν, smul_mul_assoc, norm_smul, Real.norm_of_nonneg hh.le, ← mul_assoc]
    gcongr
    exact norm_latticeDerivCLM_mul_latticeDerivCLM_mul_exp_le e hh ht ν μ
  have hbound : ∀ t : ℝ, 0 < t → ‖T * (D * exp ((-t) • L))‖ ≤ 2 * (√t)⁻¹ ∧
      ‖T * (D * exp ((-t) • L))‖ ≤ 2 * r * t⁻¹ := by
    intro t ht
    refine ⟨(norm_mul_le _ _).trans (mul_le_mul hT (norm_latticeDerivCLM_mul_exp_le e hh ht μ)
      (norm_nonneg _) (by norm_num)), ?_⟩
    refine (norm_translateCLM_sum_sub_one_mul_le e (hD2 t ht) hl).trans (le_of_eq ?_)
    rw [hr]
    ring
  have hFt : ∀ t : ℝ, ‖T * D * (Real.exp (-(t * (s ^ 2)⁻¹)) • exp ((-t) • L))‖ =
      Real.exp (-(t * (s ^ 2)⁻¹)) * ‖T * (D * exp ((-t) • L))‖ := fun t ↦ by
    rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  have hexp1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-(t * (s ^ 2)⁻¹)) ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hFint : IntegrableOn (fun t : ℝ ↦ T * D * (Real.exp (-(t * (s ^ 2)⁻¹)) •
      exp ((-t) • L))) (Ioi 0) := Integrable.const_mul hint (T * D)
  have hs2 : 0 < s ^ 2 := by positivity
  have hr2p : 0 < r ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr0.le hrs.le 2
  rw [← Ioc_union_Ioi_eq_Ioi hr2p.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hFint.mono_set Ioc_subset_Ioi_self)
      (hFint.mono_set (Ioi_subset_Ioi hr2p.le)),
    ← Ioc_union_Ioi_eq_Ioi hr2, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hFint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hr2p.le)))
      (hFint.mono_set (Ioi_subset_Ioi (hr2p.le.trans hr2)))]
  have b1 : ‖∫ t in Ioc 0 (r ^ 2), T * D * (Real.exp (-(t * (s ^ 2)⁻¹)) •
      exp ((-t) • L))‖ ≤ 4 * r := by
    have hgi : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-(1 / 2 : ℝ))) (Ioc 0 (r ^ 2)) :=
      Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr2p.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))) 2
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t ht ↦ ?_))).trans (le_of_eq ?_)
    · rw [hFt, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hexp1 t ht.1.le)).trans (hbound t ht.1).1
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hr2p.le,
        integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr0.le]
      ring
  have b2 : ‖∫ t in Ioc (r ^ 2) (s ^ 2), T * D * (Real.exp (-(t * (s ^ 2)⁻¹)) •
      exp ((-t) • L))‖ ≤ 4 * r * Real.log (s / r) := by
    have hgi : IntegrableOn (fun t : ℝ ↦ 2 * r * t⁻¹) (Ioc (r ^ 2) (s ^ 2)) := by
      refine Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr2).1
        (intervalIntegral.intervalIntegrable_inv (f := fun x ↦ x) (fun x hx ↦ ?_)
          continuousOn_id)) (2 * r)
      rw [Set.uIcc_of_le hr2] at hx
      exact (hr2p.trans_le hx.1).ne'
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t ht ↦ ?_))).trans (le_of_eq ?_)
    · have ht0 : 0 < t := hr2p.trans ht.1
      rw [hFt]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hexp1 t ht0.le)).trans (hbound t ht0).2
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hr2,
        integral_inv_of_pos hr2p hs2, ← div_pow, Real.log_pow]
      push_cast
      ring
  have b3 : ‖∫ t in Ioi (s ^ 2), T * D * (Real.exp (-(t * (s ^ 2)⁻¹)) •
      exp ((-t) • L))‖ ≤ 2 * r := by
    have hgi : IntegrableOn (fun t : ℝ ↦ 2 * r * (s ^ 2)⁻¹ * Real.exp (-(s ^ 2)⁻¹ * t))
        (Ioi (s ^ 2)) :=
      Integrable.const_mul (exp_neg_integrableOn_Ioi (s ^ 2) (inv_pos.2 hs2)) _
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht ↦ ?_))).trans ?_
    · have hst : s ^ 2 ≤ t := le_of_lt ht
      have ht0 : 0 < t := hs2.trans ht
      rw [hFt]
      calc Real.exp (-(t * (s ^ 2)⁻¹)) * ‖T * (D * exp ((-t) • L))‖
          ≤ Real.exp (-(t * (s ^ 2)⁻¹)) * (2 * r * t⁻¹) := by
            gcongr
            exact (hbound t ht0).2
        _ ≤ Real.exp (-(t * (s ^ 2)⁻¹)) * (2 * r * (s ^ 2)⁻¹) := by gcongr
        _ = 2 * r * (s ^ 2)⁻¹ * Real.exp (-(s ^ 2)⁻¹ * t) := by
            rw [show -(s ^ 2)⁻¹ * t = -(t * (s ^ 2)⁻¹) by ring]
            ring
    · rw [integral_const_mul, integral_exp_mul_Ioi (by simpa using inv_pos.2 hs2)]
      have hval : 2 * r * (s ^ 2)⁻¹ * (-Real.exp (-(s ^ 2)⁻¹ * s ^ 2) / -(s ^ 2)⁻¹) =
          2 * r * Real.exp (-1) := by
        rw [neg_mul, inv_mul_cancel₀ hs2.ne']
        field_simp
      rw [hval]
      have := Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)
      nlinarith
  have key := Real.mul_one_add_log_div_le hr0 hrs.le hα0 hα1
  have hlog0 : 0 ≤ r * Real.log (s / r) :=
    mul_nonneg hr0.le (Real.log_nonneg ((one_le_div hr0).2 hrs.le))
  have hP : 0 ≤ 2 / (1 - α) * s ^ (1 - α) * r ^ α :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hq.le) (Real.rpow_nonneg hs.le _))
      (Real.rpow_nonneg hr0.le _)
  refine (norm_add_le _ _).trans ((add_le_add b1 ((norm_add_le _ _).trans
    (add_le_add b2 b3))).trans ?_)
  have h16 : 32 / (1 - α) * s ^ (1 - α) * r ^ α = 16 * (2 / (1 - α) * s ^ (1 - α) * r ^ α) := by
    ring
  rw [h16]
  nlinarith

/-- **rs17 (15.3), third line**: the Hölder bound of `D_μ R_s f` in the graph distance. For a path
`l` of lattice steps `± e ν` from `x` to `x + Σ l` (physical length `h |l|`), `h, s > 0` and
`0 ≤ α < 1`, `‖D_μ R_s f (x + Σ l) - D_μ R_s f (x)‖ ≤ 32 / (1 - α) · s^{1-α} (h |l|)^α ‖f‖_∞`,
uniformly in `h`, the volume and `E`. -/
theorem norm_latticeDerivCLM_mul_ringInverse_apply_sub_le (e : ι → X) {h s α : ℝ} (hh : 0 < h)
    (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) (μ : ι) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) (f : X → E) (x : X) :
    ‖(latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h)) f (x + l.sum) -
      (latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h)) f x‖ ≤
      32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α * ‖f‖ := by
  set G := latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
    latticeLaplacianCLM E e h)
  have heq : G f (x + l.sum) - G f x =
      (((translateCLM l.sum : (X → E) →L[ℝ] (X → E)) - 1) * G) f x := by
    simp
  rw [heq]
  exact (norm_le_pi_norm _ x).trans
    ((((translateCLM l.sum : (X → E) →L[ℝ] (X → E)) - 1) * G).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right
      (norm_translateCLM_sub_one_mul_latticeDerivCLM_mul_ringInverse_le e hh hs hα0 hα1 μ hl)
      (norm_nonneg f)))

/-! ### Hölder inputs: the mixed Schauder bound (rs17 §24) -/

omit [Fintype X] [Fintype ι] [CompleteSpace E] in
/-- Powers of the translation unit are translations: `T_v^n = T_{n • v}`. -/
theorem translateUnit_zpow (v : X) (n : ℤ) :
    ((translateUnit E v ^ n : ((X → E) →L[ℝ] (X → E))ˣ) : (X → E) →L[ℝ] (X → E)) =
      translateCLM (n • v) := by
  induction n using Int.induction_on with
  | zero => simp [translateUnit]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, add_smul, one_smul, translateCLM_add]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_smul, one_smul, sub_eq_add_neg, translateCLM_add]
    rfl

omit [Fintype X] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- `n • e μ` is the end of a path of `|n|` lattice steps `± e μ`. -/
theorem exists_path_zsmul (e : ι → X) (μ : ι) (n : ℤ) :
    ∃ l : List X, (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) ∧ l.sum = n • e μ ∧
      l.length = n.natAbs := by
  rcases le_or_gt 0 n with hn | hn
  · refine ⟨List.replicate n.natAbs (e μ), fun v hv ↦ ⟨μ, Or.inl (List.eq_of_mem_replicate hv)⟩,
      ?_, List.length_replicate⟩
    rw [List.sum_replicate, ← natCast_zsmul, Int.natAbs_of_nonneg hn]
  · refine ⟨List.replicate n.natAbs (-e μ), fun v hv ↦ ⟨μ, Or.inr (List.eq_of_mem_replicate hv)⟩,
      ?_, List.length_replicate⟩
    rw [List.sum_replicate, smul_neg, ← natCast_zsmul, Int.ofNat_natAbs_of_nonpos hn.le,
      neg_smul, neg_neg]

omit [Fintype X] [Fintype ι] [NormedSpace ℝ E] [CompleteSpace E] in
/-- A Hölder constant along paths is nonnegative (one step `e μ`, `h > 0`). -/
theorem nonneg_of_norm_apply_add_sum_sub_le (e : ι → X) {h β F : ℝ} (hh : 0 < h) (μ : ι)
    {f : X → E} (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) : 0 ≤ F := by
  have h1 := (norm_nonneg _).trans (hf 0 [e μ] fun v hv ↦ ⟨μ, Or.inl (List.mem_singleton.1 hv)⟩)
  simp only [List.length_singleton, Nat.cast_one, mul_one] at h1
  exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hh β)

omit [Fintype ι] [CompleteSpace E] in
/-- **Operators commuting with translations preserve Hölder bounds along paths**: if
`‖f(x + Σ l) - f(x)‖ ≤ F (h |l|)^β` for every path `l` of steps `± e ν`, then
`‖B f(x + Σ l) - B f(x)‖ ≤ ‖B‖ F (h |l|)^β`. -/
theorem norm_apply_add_sum_sub_le_of_commute (e : ι → X) {B : (X → E) →L[ℝ] (X → E)}
    (hB : ∀ v, Commute (translateCLM v) B) {h β F : ℝ} (hh : 0 ≤ h) (hF : 0 ≤ F) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β)
    (x : X) {l : List X} (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖B f (x + l.sum) - B f x‖ ≤ ‖B‖ * F * (h * l.length) ^ β := by
  have hT : ‖translateCLM l.sum f - f‖ ≤ F * (h * l.length) ^ β :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y ↦ by
      simpa [translateCLM_apply] using hf y l hl
  have heq : B f (x + l.sum) - B f x = B (translateCLM l.sum f - f) x := by
    rw [map_sub, ← translateCLM_apply (E := E) l.sum (B f), ← mul_apply_eq_comp,
      (hB l.sum).eq, mul_apply_eq_comp, Pi.sub_apply]
  rw [heq, mul_assoc]
  exact (norm_le_pi_norm _ x).trans ((B.le_opNorm _).trans (by gcongr))

/-- **The gradient of the heat semigroup on Hölder functions** (rs17 (24.1)–(24.4), one
difference, in the sharp form): for `h, t > 0`, `0 ≤ β ≤ 1` and `f` with
`‖f(x + Σ l) - f(x)‖ ≤ F (h |l|)^β` along every path `l` of steps `± e ν`,
`‖D_μ e^{-tΔ_h} f‖_∞ ≤ F t^{-(1-β)/2}`, uniformly in `h`, the volume, `E` and the dimension
(`NormedSpace.norm_sub_one_mul_exp_smul_add_inv_sub_two_apply_le` in the direction `μ`; the other
directions are a translation-invariant contraction). -/
theorem norm_latticeDerivCLM_mul_exp_apply_le (e : ι → X) {h t β F : ℝ} (hh : 0 < h)
    (ht : 0 < t) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (μ : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) :
    ‖(latticeDerivCLM E e h μ * exp ((-t) • latticeLaplacianCLM E e h)) f‖ ≤
      F * t ^ (-(1 - β) / 2) := by
  obtain ⟨P, hP, hPc, hexp⟩ := exists_exp_neg_smul_latticeLaplacianCLM_eq_mul (E := E) e h ht.le μ
  set τ := t * (h ^ 2)⁻¹ with hτ
  have hτ0 : 0 < τ := by positivity
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  set u := translateUnit E (e μ)
  have hg : ∀ n : ℤ, ‖((u ^ n : ((X → E) →L[ℝ] (X → E))ˣ) : (X → E) →L[ℝ] (X → E)) (P f) - P f‖ ≤
      (F * h ^ β) * |(n : ℝ)| ^ β := by
    intro n
    obtain ⟨l, hl, hsum, hlen⟩ := exists_path_zsmul e μ n
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
    have h1 := norm_apply_add_sum_sub_le_of_commute e hPc hh.le hF hf x hl
    rw [hsum, hlen] at h1
    rw [Pi.sub_apply, translateUnit_zpow, translateCLM_apply]
    refine h1.trans ?_
    rw [Real.mul_rpow hh.le (Nat.cast_nonneg _), Nat.cast_natAbs, Int.cast_abs]
    calc ‖P‖ * F * (h ^ β * |(n : ℝ)| ^ β) ≤ 1 * F * (h ^ β * |(n : ℝ)| ^ β) := by gcongr
      _ = F * h ^ β * |(n : ℝ)| ^ β := by ring
  have hmain := NormedSpace.norm_sub_one_mul_exp_smul_add_inv_sub_two_apply_le u hτ0 hβ0 hβ1 hg
  have heq : (latticeDerivCLM E e h μ * exp ((-t) • latticeLaplacianCLM E e h)) f =
      h⁻¹ • ((((u : (X → E) →L[ℝ] (X → E)) - 1) *
        exp (τ • ((u : (X → E) →L[ℝ] (X → E)) + ↑u⁻¹ - 2))) (P f)) := by
    rw [hexp, latticeDerivCLM]
    rfl
  have hkey : h⁻¹ * (h ^ β * τ ^ (-(1 - β) / 2)) = t ^ (-(1 - β) / 2) := by
    have e1 : (h ^ 2)⁻¹ = h ^ (-2 : ℝ) := by rw [Real.rpow_neg hh.le, Real.rpow_two]
    rw [hτ, e1, ← Real.rpow_neg_one h, Real.mul_rpow ht.le (by positivity),
      ← Real.rpow_mul hh.le]
    calc h ^ (-1 : ℝ) * (h ^ β * (t ^ (-(1 - β) / 2) * h ^ (-2 * (-(1 - β) / 2))))
        = t ^ (-(1 - β) / 2) * (h ^ (-1 : ℝ) * h ^ β * h ^ (-2 * (-(1 - β) / 2))) := by ring
      _ = t ^ (-(1 - β) / 2) := by
        rw [← Real.rpow_add hh, ← Real.rpow_add hh,
          show (-1 : ℝ) + β + -2 * (-(1 - β) / 2) = 0 by ring, Real.rpow_zero, mul_one]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le]
  calc h⁻¹ * ‖(((u : (X → E) →L[ℝ] (X → E)) - 1) *
        exp (τ • ((u : (X → E) →L[ℝ] (X → E)) + ↑u⁻¹ - 2))) (P f)‖
      ≤ h⁻¹ * (F * h ^ β * τ ^ (-(1 - β) / 2)) := by gcongr
    _ = F * (h⁻¹ * (h ^ β * τ ^ (-(1 - β) / 2))) := by ring
    _ = F * t ^ (-(1 - β) / 2) := by rw [hkey]

omit [Fintype X] [Fintype ι] [CompleteSpace E] in
theorem commute_translateCLM_latticeDerivCLM (v : X) (e : ι → X) (h : ℝ) (ν : ι) :
    Commute (translateCLM v) (latticeDerivCLM E e h ν) :=
  ((commute_translateCLM _ _).sub_right (Commute.one_right _)).smul_right _

omit [Fintype X] [Fintype ι] [CompleteSpace E] in
/-- **The backward difference** `D_ν^* f(x) = h⁻¹ (f(x - e ν) - f(x))` (rs17 §24.3) is the
difference along the reversed steps `-e`, and `D_ν^* = -T_{-e ν} D_ν`. -/
theorem latticeDerivCLM_neg_eq (e : ι → X) (h : ℝ) (ν : ι) :
    latticeDerivCLM E (-e) h ν = -(translateCLM (-e ν) * latticeDerivCLM E e h ν) := by
  rw [latticeDerivCLM, latticeDerivCLM, Pi.neg_apply, mul_smul_comm, mul_sub,
    ← translateCLM_add, neg_add_cancel, translateCLM_zero, mul_one, smul_sub, smul_sub, neg_sub]

/-- `‖D_ν^* e^{-tΔ_h}‖ ≤ t^{-1/2}` for `h, t > 0` (`norm_latticeDerivCLM_mul_exp_le`). -/
theorem norm_latticeDerivCLM_neg_mul_exp_le (e : ι → X) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (ν : ι) :
    ‖latticeDerivCLM E (-e) h ν * exp ((-t) • latticeLaplacianCLM E e h)‖ ≤ (√t)⁻¹ := by
  have heq : -(translateCLM (-e ν) * latticeDerivCLM E e h ν) *
      exp ((-t) • latticeLaplacianCLM E e h) = -(translateCLM (-e ν) *
        (latticeDerivCLM E e h ν * exp ((-t) • latticeLaplacianCLM E e h))) :=
    (neg_mul (translateCLM (-e ν) * latticeDerivCLM E e h ν)
      (exp ((-t) • latticeLaplacianCLM E e h))).trans (congrArg _ (mul_assoc _ _ _))
  rw [latticeDerivCLM_neg_eq, heq, norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_translateCLM_le _)
    (norm_latticeDerivCLM_mul_exp_le e hh ht ν) (norm_nonneg _) zero_le_one).trans
    (one_mul _).le)

/-- **`e^{-tΔ_h} D_ν^*` carries Hölder bounds with a factor `t^{-1/2}`**: for `h, t > 0`, `f`
Hölder along paths with constant `F` and a path `l` of steps `± e ν`,
`‖(T_{Σ l} - 1) (e^{-tΔ_h} D_ν^*) f‖_∞ ≤ t^{-1/2} F (h |l|)^β` (the operator commutes with
translations, and `‖e^{-tΔ_h} D_ν^*‖ ≤ t^{-1/2}`). -/
theorem norm_translateCLM_sum_sub_one_exp_mul_latticeDerivCLM_neg_apply_le (e : ι → X)
    {h t β F : ℝ} (hh : 0 < h) (ht : 0 < t) (ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(translateCLM l.sum - 1 : (X → E) →L[ℝ] (X → E))
      ((exp ((-t) • latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f)‖ ≤
      (√t)⁻¹ * F * (h * l.length) ^ β := by
  set L := latticeLaplacianCLM E e h
  set D' := latticeDerivCLM E (-e) h ν
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh ν hf
  have hc : ∀ v, Commute (translateCLM v) (exp ((-t) • L) * D') := fun v ↦
    (((commute_translateCLM_latticeLaplacianCLM v e h).smul_right _).exp_right).mul_right
      (commute_translateCLM_latticeDerivCLM v (-e) h ν)
  have hnorm : ‖exp ((-t) • L) * D'‖ ≤ (√t)⁻¹ := by
    have hDL : Commute D' L :=
      ((commute_translateCLM_latticeLaplacianCLM ((-e) ν) e h).sub_left
        (Commute.one_left _)).smul_left _
    rw [← ((hDL.smul_right (-t)).exp_right).eq]
    exact norm_latticeDerivCLM_neg_mul_exp_le e hh ht ν
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hF)
    (Real.rpow_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) _))).2 fun x ↦ ?_
  rw [sub_apply, one_apply_eq_self, Pi.sub_apply, translateCLM_apply]
  refine (norm_apply_add_sum_sub_le_of_commute e hc hh.le hF hf x hl).trans ?_
  gcongr

/-- **The integrand of the mixed Schauder bound**: for `h, t > 0`, `0 ≤ β ≤ 1` and `f` Hölder
along paths with constant `F`, `‖D_μ e^{-tΔ_h} D_ν^* f‖_∞ ≤ F 2^{1-β/2} t^{β/2-1}`. The heat time
splits in halves: `D_ν^* e^{-tΔ/2}` has norm `≤ (t/2)^{-1/2}` and commutes with translations,
and `D_μ e^{-tΔ/2}` gains `(t/2)^{-(1-β)/2}` on Hölder inputs
(`norm_latticeDerivCLM_mul_exp_apply_le`). -/
theorem norm_latticeDerivCLM_mul_exp_mul_apply_le (e : ι → X) {h t β F : ℝ} (hh : 0 < h)
    (ht : 0 < t) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (μ ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) :
    ‖(latticeDerivCLM E e h μ * exp ((-t) • latticeLaplacianCLM E e h) *
      latticeDerivCLM E (-e) h ν) f‖ ≤ F * 2 ^ (1 - β / 2) * t ^ (β / 2 - 1) := by
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  have ht2 : 0 < t / 2 := half_pos ht
  set L := latticeLaplacianCLM E e h
  set E₂ := exp ((-(t / 2)) • L)
  have hsplit : exp ((-t) • L) = E₂ * E₂ := by
    rw [← exp_add_of_commute (((Commute.refl L).smul_left (-(t / 2))).smul_right (-(t / 2))),
      ← add_smul]
    congr 2
    ring
  have hmain := norm_latticeDerivCLM_mul_exp_apply_le e hh ht2 hβ0 hβ1 μ
    (f := (E₂ * latticeDerivCLM E (-e) h ν) f) (F := (√(t / 2))⁻¹ * F)
    (fun x l hl ↦ by
      simpa only [sub_apply, one_apply_eq_self, Pi.sub_apply, translateCLM_apply] using
        (norm_le_pi_norm _ x).trans
          (norm_translateCLM_sum_sub_one_exp_mul_latticeDerivCLM_neg_apply_le e hh ht2 ν hf hl))
  have heq : (latticeDerivCLM E e h μ * exp ((-t) • L) * latticeDerivCLM E (-e) h ν) f =
      (latticeDerivCLM E e h μ * E₂) ((E₂ * latticeDerivCLM E (-e) h ν) f) := by
    rw [hsplit]
    rfl
  rw [heq]
  refine hmain.trans (le_of_eq ?_)
  have hsq : (√(t / 2))⁻¹ = (t / 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht2.le]
  calc (√(t / 2))⁻¹ * F * (t / 2) ^ (-(1 - β) / 2) = F * (t / 2) ^ (β / 2 - 1) := by
        rw [hsq, mul_comm _ F, mul_assoc, ← Real.rpow_add ht2]
        ring_nf
    _ = F * 2 ^ (1 - β / 2) * t ^ (β / 2 - 1) := by
        rw [Real.div_rpow ht.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          neg_sub]
        ring

/-- **The mixed Schauder bound** (rs17 (24.5), in the sharp form `4/β`; rs17 states `72d/β`,
`norm_latticeDerivCLM_mul_ringInverse_mul_apply_le_rs17`): for `h, s > 0`, `0 < β ≤ 1` and `f`
with `‖f(x + Σ l) - f(x)‖ ≤ F (h |l|)^β` along every path `l` of steps `± e ν`,
`‖D_μ R_s D_ν^* f‖_∞ ≤ 4/β · s^β F`, `R_s = (s⁻² + Δ_h)⁻¹`, uniformly in `h`, the volume, `E` and
the dimension: the Laplace transform of `norm_latticeDerivCLM_mul_exp_mul_apply_le`, with
`∫_0^∞ e^{-t/s²} t^{β/2-1} dt = s^β Γ(β/2)` and `Γ(β/2) ≤ 2/β`. -/
theorem norm_latticeDerivCLM_mul_ringInverse_mul_apply_le (e : ι → X) {h s β F : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (μ ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) :
    ‖(latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
      latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f‖ ≤ 4 / β * s ^ β * F := by
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  set D := latticeDerivCLM E e h μ
  set D' := latticeDerivCLM E (-e) h ν
  set L := latticeLaplacianCLM E e h
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  have hbound : ∀ t : ℝ, 0 < t → ‖(D * exp ((-t) • L) * D') f‖ ≤
      F * 2 ^ (1 - β / 2) * t ^ (β / 2 - 1) := fun t ht ↦
    norm_latticeDerivCLM_mul_exp_mul_apply_le e hh ht hβ0.le hβ1 μ ν hf
  have hint := integrableOn_exp_smul_exp_latticeLaplacianCLM (E := E) e h hs
  set Φ : ((X → E) →L[ℝ] (X → E)) →L[ℝ] (X → E) :=
    (ContinuousLinearMap.apply ℝ (X → E) (D' f)).comp (ContinuousLinearMap.mul ℝ _ D)
  have hΦ : ∀ A, Φ A = (D * A * D') f := fun A ↦ rfl
  rw [ringInverse_massiveLaplacian_eq_integral e hh.ne' hs, ← hΦ, ← Φ.integral_comp_comm hint]
  have hg : IntegrableOn (fun t : ℝ ↦ F * 2 ^ (1 - β / 2) *
      (t ^ (β / 2 - 1) * Real.exp (-((s ^ 2)⁻¹ * t)))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < β / 2 - 1) one_pos
      (by positivity : 0 < (s ^ 2)⁻¹)).congr_fun
      (fun t _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul _
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun t ht ↦ ?_))).trans ?_
  · rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hΦ]
    calc Real.exp (-(t * (s ^ 2)⁻¹)) * ‖(D * exp ((-t) • L) * D') f‖
        ≤ Real.exp (-(t * (s ^ 2)⁻¹)) * (F * 2 ^ (1 - β / 2) * t ^ (β / 2 - 1)) := by
          gcongr
          exact hbound t ht
      _ = _ := by rw [show -((s ^ 2)⁻¹ * t) = -(t * (s ^ 2)⁻¹) by ring]; ring
  · rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity)
      (by positivity), one_div, inv_inv]
    have hsβ : (s ^ 2) ^ (β / 2) = s ^ β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      push_cast
      ring
    rw [hsβ]
    have hΓ := Real.Gamma_le_inv_of_le_one (by positivity : 0 < β / 2) (by linarith)
    have hΓ0 := (Real.Gamma_pos_of_pos (by positivity : 0 < β / 2)).le
    have h2 : (2 : ℝ) ^ (1 - β / 2) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - β / 2) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hsβ0 : 0 ≤ s ^ β := Real.rpow_nonneg hs.le β
    calc F * 2 ^ (1 - β / 2) * (s ^ β * Real.Gamma (β / 2))
        ≤ F * 2 * (s ^ β * (β / 2)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hF) (mul_le_mul_of_nonneg_left hΓ hsβ0)
            (mul_nonneg hsβ0 hΓ0) (by positivity)
      _ = 4 / β * s ^ β * F := by field_simp; ring

/-- **rs17 (24.5)** as stated: `‖D_μ R_s D_ν^* f‖_∞ ≤ 72 d / β · s^β F` for `0 < β < 1`,
`d = card ι` (`norm_latticeDerivCLM_mul_ringInverse_mul_apply_le` has `4/β`). -/
theorem norm_latticeDerivCLM_mul_ringInverse_mul_apply_le_rs17 (e : ι → X) {h s β F : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) (μ ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) :
    ‖(latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
      latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f‖ ≤
      72 * Fintype.card ι / β * s ^ β * F := by
  refine (norm_latticeDerivCLM_mul_ringInverse_mul_apply_le e hh hs hβ0 hβ1.le μ ν hf).trans ?_
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ⟩
  have hsβ0 : 0 ≤ s ^ β := Real.rpow_nonneg hs.le β
  gcongr
  linarith

/-- **The third-order integrand**: for `h, t > 0`, `0 ≤ β ≤ 1` and `f` Hölder along paths with
constant `F`, `‖D_κ D_μ e^{-tΔ_h} D_ν^* f‖_∞ ≤ F (t/3)^{-(3-β)/2}` (rs17 (24.1) with `r = 3`, in
operator form): the heat time splits in thirds. -/
theorem norm_latticeDerivCLM_mul_latticeDerivCLM_mul_exp_mul_apply_le (e : ι → X)
    {h t β F : ℝ} (hh : 0 < h) (ht : 0 < t) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (κ μ ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) :
    ‖(latticeDerivCLM E e h κ * latticeDerivCLM E e h μ *
      exp ((-t) • latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f‖ ≤
      F * (t / 3) ^ (-(3 - β) / 2) := by
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  have ht3 : 0 < t / 3 := by positivity
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  set L := latticeLaplacianCLM E e h
  set E₃ := exp ((-(t / 3)) • L)
  set Dκ := latticeDerivCLM E e h κ
  set Dμ := latticeDerivCLM E e h μ
  set D' := latticeDerivCLM E (-e) h ν
  have hc3 : Commute ((-(t / 3)) • L) ((-(t / 3)) • L) :=
    ((Commute.refl L).smul_left _).smul_right _
  have hsplit : exp ((-t) • L) = E₃ * E₃ * E₃ := by
    rw [← exp_add_of_commute hc3, ← exp_add_of_commute (hc3.add_left hc3), ← add_smul,
      ← add_smul]
    congr 2
    ring
  have hcμ : Commute Dμ E₃ :=
    ((commute_latticeDerivCLM_latticeLaplacianCLM e h μ).smul_right _).exp_right
  have heq : Dκ * Dμ * exp ((-t) • L) * D' = (Dκ * E₃) * (Dμ * E₃) * (E₃ * D') := by
    rw [hsplit]
    calc Dκ * Dμ * (E₃ * E₃ * E₃) * D' = Dκ * ((Dμ * E₃) * (E₃ * (E₃ * D'))) := by
          simp only [mul_assoc]
      _ = Dκ * ((E₃ * Dμ) * (E₃ * (E₃ * D'))) := by rw [hcμ.eq]
      _ = (Dκ * E₃) * (Dμ * E₃) * (E₃ * D') := by simp only [mul_assoc]
  have hmain := norm_latticeDerivCLM_mul_exp_apply_le e hh ht3 hβ0 hβ1 μ
    (f := (E₃ * D') f) (F := (√(t / 3))⁻¹ * F)
    (fun x l hl ↦ by
      simpa only [sub_apply, one_apply_eq_self, Pi.sub_apply, translateCLM_apply] using
        (norm_le_pi_norm _ x).trans
          (norm_translateCLM_sum_sub_one_exp_mul_latticeDerivCLM_neg_apply_le e hh ht3 ν hf hl))
  have hsq : (√(t / 3))⁻¹ = (t / 3) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht3.le]
  rw [heq]
  calc ‖((Dκ * E₃) * (Dμ * E₃) * (E₃ * D')) f‖ = ‖(Dκ * E₃) ((Dμ * E₃) ((E₃ * D') f))‖ := rfl
    _ ≤ ‖Dκ * E₃‖ * ‖(Dμ * E₃) ((E₃ * D') f)‖ := (Dκ * E₃).le_opNorm _
    _ ≤ (√(t / 3))⁻¹ * ((√(t / 3))⁻¹ * F * (t / 3) ^ (-(1 - β) / 2)) :=
        mul_le_mul (norm_latticeDerivCLM_mul_exp_le e hh ht3 κ) hmain (norm_nonneg _)
          (by positivity)
    _ = F * (t / 3) ^ (-(3 - β) / 2) := by
        rw [hsq, show (t / 3) ^ (-(1 / 2 : ℝ)) * ((t / 3) ^ (-(1 / 2 : ℝ)) * F *
            (t / 3) ^ (-(1 - β) / 2)) = F * ((t / 3) ^ (-(1 / 2 : ℝ)) *
            (t / 3) ^ (-(1 / 2 : ℝ)) * (t / 3) ^ (-(1 - β) / 2)) by ring,
          ← Real.rpow_add ht3, ← Real.rpow_add ht3]
        congr 2
        ring

omit [Fintype X] in
/-- **The mixed Schauder bound, Hölder line** (rs17 (24.6), in the sharp form; rs17 states
`96d/β + 288d/(1-β)`, `norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le_rs17`): for
`h, s > 0`, `0 < β < 1`, `f` Hölder along paths with constant `F`, and a path `l` of steps `± e ν`
(physical length `h |l|`), `‖G f(x + Σ l) - G f(x)‖ ≤ (8/β + 11/(1-β)) (h |l|)^β F`,
`G = D_μ R_s D_ν^*`, uniformly in `s`, `h`, the volume, `E` and the dimension. The heat-time
integral splits at `(h |l|)²`: below, twice `norm_latticeDerivCLM_mul_exp_mul_apply_le`; above,
telescoping along `l` and `norm_latticeDerivCLM_mul_latticeDerivCLM_mul_exp_mul_apply_le`. -/
theorem norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le [Finite X] (e : ι → X)
    {h s β F : ℝ} (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) (μ ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) (x : X) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f (x + l.sum) -
      (latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f x‖ ≤
      (8 / β + 11 / (1 - β)) * (h * l.length) ^ β * F := by
  have := Fintype.ofFinite X
  set D := latticeDerivCLM E e h μ
  set D' := latticeDerivCLM E (-e) h ν
  set L := latticeLaplacianCLM E e h
  set r := h * (l.length : ℝ) with hr
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  have hq : 0 < 1 - β := by linarith
  have hC : 0 ≤ 8 / β + 11 / (1 - β) := by positivity
  rcases eq_or_ne l.length 0 with hl0 | hl0
  · rw [List.length_eq_zero_iff.1 hl0, List.sum_nil, add_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (mul_nonneg hh.le (by simp)) _)) hF
  have hr0 : 0 < r := mul_pos hh (Nat.cast_pos.2 (Nat.pos_of_ne_zero hl0))
  set T : (X → E) →L[ℝ] (X → E) := translateCLM l.sum - 1 with hT
  set G := D * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + L) * D'
  have heq : G f (x + l.sum) - G f x = T (G f) x := by
    rw [hT, sub_apply, one_apply_eq_self, Pi.sub_apply, translateCLM_apply]
  rw [heq]
  refine (norm_le_pi_norm _ x).trans ?_
  let +nondep : NormedAlgebra ℚ ((X → E) →L[ℝ] (X → E)) := .restrictScalars ℚ ℝ _
  have hint := integrableOn_exp_smul_exp_latticeLaplacianCLM (E := E) e h hs
  set Ψ : ((X → E) →L[ℝ] (X → E)) →L[ℝ] (X → E) :=
    (ContinuousLinearMap.apply ℝ (X → E) (D' f)).comp (ContinuousLinearMap.mul ℝ _ (T * D))
  have hTG : T (G f) = Ψ (Ring.inverse ((s ^ 2)⁻¹ • 1 + L)) := rfl
  rw [hTG, ringInverse_massiveLaplacian_eq_integral e hh.ne' hs, ← Ψ.integral_comp_comm hint]
  have hK1 : ∀ t : ℝ, 0 < t → ‖(T * D * exp ((-t) • L) * D') f‖ ≤
      2 * (F * 2 ^ (1 - β / 2) * t ^ (β / 2 - 1)) := by
    intro t ht
    have hTn : ‖T‖ ≤ 2 := by
      have h₁ := norm_translateCLM_le (E := E) l.sum
      have h₂ : ‖(1 : (X → E) →L[ℝ] (X → E))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact (norm_sub_le _ _).trans (by linarith)
    calc ‖(T * D * exp ((-t) • L) * D') f‖ = ‖T ((D * exp ((-t) • L) * D') f)‖ := rfl
      _ ≤ ‖T‖ * ‖(D * exp ((-t) • L) * D') f‖ := T.le_opNorm _
      _ ≤ 2 * (F * 2 ^ (1 - β / 2) * t ^ (β / 2 - 1)) :=
          mul_le_mul hTn (norm_latticeDerivCLM_mul_exp_mul_apply_le e hh ht hβ0.le hβ1.le μ ν hf)
            (norm_nonneg _) (by norm_num)
  have hK2 : ∀ t : ℝ, 0 < t → ‖(T * D * exp ((-t) • L) * D') f‖ ≤
      r * (F * (t / 3) ^ (-(3 - β) / 2)) := by
    intro t ht
    have hstep : ∀ κ, ‖(translateCLM (e κ) - 1 : (X → E) →L[ℝ] (X → E))
        ((D * exp ((-t) • L) * D') f)‖ ≤ h * (F * (t / 3) ^ (-(3 - β) / 2)) := by
      intro κ
      have hTκ : (translateCLM (e κ) - 1 : (X → E) →L[ℝ] (X → E)) =
          h • latticeDerivCLM E e h κ := by
        rw [latticeDerivCLM, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      rw [hTκ]
      calc ‖(h • latticeDerivCLM E e h κ) ((D * exp ((-t) • L) * D') f)‖
          = h * ‖(latticeDerivCLM E e h κ * D * exp ((-t) • L) * D') f‖ := by
            rw [smul_apply, norm_smul, Real.norm_of_nonneg hh.le]
            rfl
        _ ≤ h * (F * (t / 3) ^ (-(3 - β) / 2)) := by
            gcongr
            exact norm_latticeDerivCLM_mul_latticeDerivCLM_mul_exp_mul_apply_le e hh ht hβ0.le
              hβ1.le κ μ ν hf
    calc ‖(T * D * exp ((-t) • L) * D') f‖ = ‖T ((D * exp ((-t) • L) * D') f)‖ := rfl
      _ ≤ l.length * (h * (F * (t / 3) ^ (-(3 - β) / 2))) :=
          norm_translateCLM_sum_sub_one_apply_le e hstep hl
      _ = r * (F * (t / 3) ^ (-(3 - β) / 2)) := by rw [hr]; ring
  have hFt : ∀ t : ℝ, ‖Ψ (Real.exp (-(t * (s ^ 2)⁻¹)) • exp ((-t) • L))‖ =
      Real.exp (-(t * (s ^ 2)⁻¹)) * ‖(T * D * exp ((-t) • L) * D') f‖ := fun t ↦ by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rfl
  have hexp1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-(t * (s ^ 2)⁻¹)) ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hΨint : IntegrableOn (fun t : ℝ ↦ Ψ (Real.exp (-(t * (s ^ 2)⁻¹)) •
      exp ((-t) • L))) (Ioi 0) := Ψ.integrable_comp hint
  have hr2p : 0 < r ^ 2 := by positivity
  rw [← Ioc_union_Ioi_eq_Ioi hr2p.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hΨint.mono_set Ioc_subset_Ioi_self)
      (hΨint.mono_set (Ioi_subset_Ioi hr2p.le))]
  have hrβ : (r ^ 2) ^ (β / 2) = r ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  have b1 : ‖∫ t in Ioc 0 (r ^ 2), Ψ (Real.exp (-(t * (s ^ 2)⁻¹)) • exp ((-t) • L))‖ ≤
      8 / β * r ^ β * F := by
    have hgi : IntegrableOn (fun t : ℝ ↦ 2 * (F * 2 ^ (1 - β / 2)) * t ^ (β / 2 - 1))
        (Ioc 0 (r ^ 2)) :=
      Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr2p.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))) _
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t ht ↦ ?_))).trans ?_
    · rw [hFt]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hexp1 t ht.1.le)).trans
        ((hK1 t ht.1).trans (le_of_eq ?_))
      ring
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hr2p.le,
        integral_rpow (Or.inl (by linarith)), show β / 2 - 1 + 1 = β / 2 by ring,
        Real.zero_rpow (by positivity), sub_zero, hrβ]
      have h2 : (2 : ℝ) ^ (1 - β / 2) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - β / 2) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have hrβ0 : 0 ≤ r ^ β := Real.rpow_nonneg hr0.le β
      calc 2 * (F * 2 ^ (1 - β / 2)) * (r ^ β / (β / 2))
          ≤ 2 * (F * 2) * (r ^ β / (β / 2)) := by gcongr
        _ = 8 / β * r ^ β * F := by field_simp; ring
  have b2 : ‖∫ t in Ioi (r ^ 2), Ψ (Real.exp (-(t * (s ^ 2)⁻¹)) • exp ((-t) • L))‖ ≤
      11 / (1 - β) * r ^ β * F := by
    have ha : -(3 - β) / 2 < -1 := by linarith
    have hgi : IntegrableOn (fun t : ℝ ↦ r * (F * 3 ^ ((3 - β) / 2)) * t ^ (-(3 - β) / 2))
        (Ioi (r ^ 2)) := (integrableOn_Ioi_rpow_of_lt ha hr2p).const_mul _
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht ↦ ?_))).trans ?_
    · have ht0 : 0 < t := hr2p.trans ht
      rw [hFt]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hexp1 t ht0.le)).trans
        ((hK2 t ht0).trans (le_of_eq ?_))
      rw [Real.div_rpow ht0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      ring_nf
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hr2p]
      have hrβ' : (r ^ 2) ^ (-(3 - β) / 2 + 1) = r ^ (β - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 1
        push_cast
        ring
      have h3 : (3 : ℝ) ^ ((3 - β) / 2) ≤ 21 / 4 := by
        have hs3 : √3 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        calc (3 : ℝ) ^ ((3 - β) / 2) ≤ 3 ^ ((1 : ℝ) + 1 / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 * √3 := by rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
          _ ≤ 21 / 4 := by linarith
      have hrr : r * r ^ (β - 1) = r ^ β := by
        rw [← Real.rpow_one_add' hr0.le (by linarith), add_sub_cancel]
      rw [hrβ']
      have hrβ0 : 0 ≤ r ^ β := Real.rpow_nonneg hr0.le β
      have h3' : 0 ≤ (3 : ℝ) ^ ((3 - β) / 2) := by positivity
      calc r * (F * 3 ^ ((3 - β) / 2)) * (-r ^ (β - 1) / (-(3 - β) / 2 + 1))
          = 2 * 3 ^ ((3 - β) / 2) / (1 - β) * (r * r ^ (β - 1)) * F := by
            rw [show -(3 - β) / 2 + 1 = -((1 - β) / 2) by ring, neg_div_neg_eq]
            field_simp
        _ ≤ 2 * (21 / 4) / (1 - β) * r ^ β * F := by rw [hrr]; gcongr
        _ ≤ 11 / (1 - β) * r ^ β * F := by gcongr; norm_num
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 8 / β * r ^ β * F + 11 / (1 - β) * r ^ β * F := add_le_add b1 b2
    _ = (8 / β + 11 / (1 - β)) * r ^ β * F := by ring

omit [Fintype X] in
/-- **rs17 (24.6)** as stated: `‖G f(x + Σ l) - G f(x)‖ ≤ (96 d/β + 288 d/(1-β)) (h |l|)^β F`,
`G = D_μ R_s D_ν^*`, `d = card ι`, `0 < β < 1`
(`norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le` has `8/β + 11/(1-β)`). -/
theorem norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le_rs17 [Finite X]
    (e : ι → X) {h s β F : ℝ} (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) (μ ν : ι)
    {f : X → E} (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) (x : X) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f (x + l.sum) -
      (latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f x‖ ≤
      (96 * Fintype.card ι / β + 288 * Fintype.card ι / (1 - β)) * (h * l.length) ^ β * F := by
  refine (norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le e hh hs hβ0 hβ1 μ ν hf x
    hl).trans ?_
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ⟩
  have hq : 0 < 1 - β := by linarith
  have hr : 0 ≤ (h * l.length) ^ β := Real.rpow_nonneg (mul_nonneg hh.le (by simp)) _
  gcongr
  · linarith
  · linarith

omit [Fintype X] in
/-- **The mixed Schauder bound at a lower Hölder exponent** (rs17 (24.7), in the sharp form; rs17
states `144d/β + 288d/(1-β)`, `…_of_lt_rs17`): for `0 ≤ α < β < 1`,
`‖G f(x + Σ l) - G f(x)‖ ≤ (8/β + 11/(1-β)) s^{β-α} (h |l|)^α F`, `G = D_μ R_s D_ν^*`: below
`h |l| = s` from `norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le`, above it from
twice `norm_latticeDerivCLM_mul_ringInverse_mul_apply_le`. -/
theorem norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le_of_lt [Finite X]
    (e : ι → X) {h s α β F : ℝ} (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β < 1) (μ ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) (x : X) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f (x + l.sum) -
      (latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f x‖ ≤
      (8 / β + 11 / (1 - β)) * s ^ (β - α) * (h * l.length) ^ α * F := by
  have := Fintype.ofFinite X
  set G := latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ •
    (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν
  set r := h * (l.length : ℝ) with hr
  have hβ0 : 0 < β := hα0.trans_lt hαβ
  have hq : 0 < 1 - β := by linarith
  have hr0 : 0 ≤ r := mul_nonneg hh.le (Nat.cast_nonneg _)
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  have hsplit : ∀ y : ℝ, 0 ≤ y → y ^ β = y ^ α * y ^ (β - α) := fun y hy ↦ by
    rw [← Real.rpow_add' hy (by linarith), add_sub_cancel]
  rcases le_or_gt r s with hrs | hsr
  · refine (norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le e hh hs hβ0 hβ1 μ ν
      hf x hl).trans ?_
    rw [hsplit r hr0]
    have h1 : r ^ (β - α) ≤ s ^ (β - α) := Real.rpow_le_rpow hr0 hrs (by linarith)
    have hC : 0 ≤ 8 / β + 11 / (1 - β) := by positivity
    calc (8 / β + 11 / (1 - β)) * (r ^ α * r ^ (β - α)) * F
        ≤ (8 / β + 11 / (1 - β)) * (r ^ α * s ^ (β - α)) * F := by gcongr
      _ = _ := by ring
  · have hG := norm_latticeDerivCLM_mul_ringInverse_mul_apply_le e hh hs hβ0 hβ1.le μ ν hf
    have h1 : s ^ β ≤ s ^ (β - α) * r ^ α := by
      rw [hsplit s hs.le, mul_comm]
      gcongr
    calc ‖G f (x + l.sum) - G f x‖ ≤ ‖G f‖ + ‖G f‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
      _ ≤ 4 / β * s ^ β * F + 4 / β * s ^ β * F := add_le_add hG hG
      _ ≤ 8 / β * (s ^ (β - α) * r ^ α) * F := by
          rw [← two_mul]
          calc 2 * (4 / β * s ^ β * F) = 8 / β * s ^ β * F := by ring
            _ ≤ 8 / β * (s ^ (β - α) * r ^ α) * F := by gcongr
      _ ≤ (8 / β + 11 / (1 - β)) * s ^ (β - α) * r ^ α * F := by
          have hP : 0 ≤ s ^ (β - α) * r ^ α * F := by positivity
          calc 8 / β * (s ^ (β - α) * r ^ α) * F = 8 / β * (s ^ (β - α) * r ^ α * F) := by ring
            _ ≤ (8 / β + 11 / (1 - β)) * (s ^ (β - α) * r ^ α * F) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP
            _ = _ := by ring

omit [Fintype X] in
/-- **rs17 (24.7)** as stated: `(144 d/β + 288 d/(1-β)) s^{β-α} (h |l|)^α F`, `d = card ι`. -/
theorem norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le_of_lt_rs17 [Finite X]
    (e : ι → X) {h s α β F : ℝ} (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β < 1) (μ ν : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) (x : X) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f (x + l.sum) -
      (latticeDerivCLM E e h μ * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) * latticeDerivCLM E (-e) h ν) f x‖ ≤
      (144 * Fintype.card ι / β + 288 * Fintype.card ι / (1 - β)) * s ^ (β - α) *
        (h * l.length) ^ α * F := by
  refine (norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le_of_lt e hh hs hα0 hαβ
    hβ1 μ ν hf x hl).trans ?_
  have hF := nonneg_of_norm_apply_add_sum_sub_le e hh μ hf
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ⟩
  have hβ0 : 0 < β := hα0.trans_lt hαβ
  have hq : 0 < 1 - β := by linarith
  have hr : 0 ≤ (h * l.length) ^ α := Real.rpow_nonneg (mul_nonneg hh.le (by simp)) _
  have hsα : 0 ≤ s ^ (β - α) := Real.rpow_nonneg hs.le _
  gcongr
  · linarith
  · linarith

/-! ### The divergence-form equation and the local bounds (rs17 §24.3) -/

omit [Fintype X] [CompleteSpace E] in
/-- `Δ_h = ∑_ν D_ν^* D_ν`, pointwise. -/
theorem latticeLaplacianCLM_apply_eq_sum (e : ι → X) (h : ℝ) (f : X → E) (x : X) :
    latticeLaplacianCLM E e h f x =
      ∑ ν, latticeDerivCLM E (-e) h ν (latticeDerivCLM E e h ν f) x := by
  rw [latticeLaplacianCLM_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [latticeDerivCLM_apply, Pi.neg_apply, ← sub_eq_add_neg, sub_add_cancel]
  rw [show (h ^ 2)⁻¹ = h⁻¹ * h⁻¹ by rw [sq, mul_inv]]
  module

omit [Fintype X] [CompleteSpace E] in
/-- **The cutoff identity for the divergence-form equation** (rs17 (24.9)–(24.10)): if
`Δ_h u = ∑_ν D_ν^* J_ν + g` at `x` (needed only where `χ(x) ≠ 0`), then
`(s⁻² + Δ_h)(χ u)(x) = ∑_ν D_ν^* F_ν(x) + v(x)` with
`F_ν(y) = χ(y) J_ν(y) + D_νχ(y) (u(y + e ν) + u(y))` and
`v(x) = s⁻² χ(x) u(x) + χ(x) g(x) - Δ_hχ(x) u(x) + ∑_ν D_νχ(x - e ν) J_ν(x - e ν)`. -/
theorem massiveLaplacian_smul_apply_eq (e : ι → X) (h s : ℝ) (χ : X → ℝ) {u g : X → E}
    {J : ι → X → E} (x : X)
    (hu : χ x ≠ 0 → latticeLaplacianCLM E e h u x =
      ∑ ν, latticeDerivCLM E (-e) h ν (J ν) x + g x) :
    ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) (χ • u) x =
      ∑ ν, latticeDerivCLM E (-e) h ν
          (χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) x +
        ((s ^ 2)⁻¹ • (χ x • u x) + χ x • g x - latticeLaplacianCLM ℝ e h χ x • u x +
          ∑ ν, latticeDerivCLM ℝ e h ν χ (x - e ν) • J ν (x - e ν)) := by
  have hg : χ x • g x = ∑ ν, χ x • (latticeDerivCLM E (-e) h ν (latticeDerivCLM E e h ν u) x -
      latticeDerivCLM E (-e) h ν (J ν) x) := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← latticeLaplacianCLM_apply_eq_sum]
    by_cases hχ : χ x = 0
    · simp [hχ]
    · rw [hu hχ, add_sub_cancel_left]
  rw [hg, latticeLaplacianCLM_apply_eq_sum e h χ, Finset.sum_smul, add_apply, smul_apply,
    one_apply_eq_self, Pi.add_apply, latticeLaplacianCLM_apply_eq_sum, Pi.smul_apply,
    Pi.smul_apply', add_sub_assoc, ← Finset.sum_sub_distrib, add_assoc,
    ← Finset.sum_add_distrib, add_left_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [latticeDerivCLM_apply, Pi.neg_apply, ← sub_eq_add_neg, sub_add_cancel, Pi.add_apply,
    Pi.smul_apply', smul_eq_mul]
  module

/-- **Gradient bound for the massive divergence-form equation** (rs17 (24.11), sharp form, for the
solution): if `(s⁻² + Δ_h) w = ∑_ν D_ν^* F_ν + v` with every `F_ν` Hölder along paths with
constant `Φ_ν` (`0 < β ≤ 1`) and `‖v‖_∞ ≤ V`, then `‖D_μ w‖_∞ ≤ 4/β s^β ∑_ν Φ_ν + 6 s V`
(`norm_latticeDerivCLM_mul_ringInverse_mul_apply_le`, `norm_latticeDerivCLM_mul_ringInverse_le`). -/
theorem norm_latticeDerivCLM_apply_le_of_massiveLaplacian_eq (e : ι → X) {h s β V : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (μ : ι) {w v : X → E}
    {F : ι → X → E} {Φ : ι → ℝ}
    (hw : ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) w =
      ∑ ν, latticeDerivCLM E (-e) h ν (F ν) + v)
    (hF : ∀ ν (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖F ν (x + l.sum) - F ν x‖ ≤ Φ ν * (h * l.length) ^ β) (hv : ‖v‖ ≤ V) :
    ‖latticeDerivCLM E e h μ w‖ ≤ 4 / β * s ^ β * ∑ ν, Φ ν + 6 * s * V := by
  set B := (s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h
  obtain ⟨hu, -⟩ := isUnit_and_norm_ringInverse_massiveLaplacian_le (E := E) e hh.ne' hs
  have hw' : latticeDerivCLM E e h μ w = ∑ ν, (latticeDerivCLM E e h μ * Ring.inverse B *
      latticeDerivCLM E (-e) h ν) (F ν) + (latticeDerivCLM E e h μ * Ring.inverse B) v := by
    have : w = Ring.inverse B (B w) := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel B hu, one_apply_eq_self]
    rw [this, hw, map_add, map_sum, map_add, map_sum]
    rfl
  rw [hw', Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun ν _ ↦ norm_latticeDerivCLM_mul_ringInverse_mul_apply_le e hh hs hβ0
      hβ1 μ ν (hF ν))) ?_)
  calc ‖(latticeDerivCLM E e h μ * Ring.inverse B) v‖
      ≤ ‖latticeDerivCLM E e h μ * Ring.inverse B‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 6 * s * V := mul_le_mul (norm_latticeDerivCLM_mul_ringInverse_le e hh hs μ) hv
        (norm_nonneg _) (by positivity)

/-- **Hölder bound for the massive divergence-form equation** (rs17 (24.12), sharp form, for the
solution): under the hypotheses of `norm_latticeDerivCLM_apply_le_of_massiveLaplacian_eq` with
`0 ≤ α < β < 1`, along every path `l` of steps `± e ν`,
`‖D_μ w(x + Σ l) - D_μ w(x)‖ ≤ (8/β + 11/(1-β)) s^{β-α} (h |l|)^α ∑_ν Φ_ν
  + 32/(1-α) s^{1-α} (h |l|)^α V`. -/
theorem norm_latticeDerivCLM_apply_add_sum_sub_le_of_massiveLaplacian_eq (e : ι → X)
    {h s α β V : ℝ} (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β < 1)
    (μ : ι) {w v : X → E} {F : ι → X → E} {Φ : ι → ℝ}
    (hw : ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) w =
      ∑ ν, latticeDerivCLM E (-e) h ν (F ν) + v)
    (hF : ∀ ν (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖F ν (x + l.sum) - F ν x‖ ≤ Φ ν * (h * l.length) ^ β) (hv : ‖v‖ ≤ V) (x : X)
    {l : List X} (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖latticeDerivCLM E e h μ w (x + l.sum) - latticeDerivCLM E e h μ w x‖ ≤
      (8 / β + 11 / (1 - β)) * s ^ (β - α) * (h * l.length) ^ α * ∑ ν, Φ ν +
        32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α * V := by
  set B := (s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h
  obtain ⟨hu, -⟩ := isUnit_and_norm_ringInverse_massiveLaplacian_le (E := E) e hh.ne' hs
  have hw' : latticeDerivCLM E e h μ w = ∑ ν, (latticeDerivCLM E e h μ * Ring.inverse B *
      latticeDerivCLM E (-e) h ν) (F ν) + (latticeDerivCLM E e h μ * Ring.inverse B) v := by
    have : w = Ring.inverse B (B w) := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel B hu, one_apply_eq_self]
    rw [this, hw, map_add, map_sum, map_add, map_sum]
    rfl
  have hα1 : α < 1 := hαβ.trans hβ1
  rw [hw', Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, add_sub_add_comm,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun ν _ ↦
      norm_latticeDerivCLM_mul_ringInverse_mul_apply_add_sum_sub_le_of_lt e hh hs hα0 hαβ hβ1
        μ ν (hF ν) x hl)) ?_)
  have hqα : 0 < 1 - α := by linarith
  have hr : 0 ≤ (h * l.length) ^ α := Real.rpow_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) _
  exact (norm_latticeDerivCLM_mul_ringInverse_apply_sub_le e hh hs hα0 hα1 μ hl v x).trans
    (by gcongr)

omit [Fintype X] [CompleteSpace E] in
/-- `(s⁻² + Δ_h)(χ u) = ∑_ν D_ν^* F_ν + v` globally (rs17 (24.9)) when `Δ_h u = ∑_ν D_ν^* J_ν + g`
wherever `χ ≠ 0`; `F_ν`, `v` as in `massiveLaplacian_smul_apply_eq`. -/
theorem massiveLaplacian_smul_eq (e : ι → X) (h s : ℝ) (χ : X → ℝ) {u g : X → E}
    {J : ι → X → E}
    (hu : ∀ y, χ y ≠ 0 → latticeLaplacianCLM E e h u y =
      ∑ ν, latticeDerivCLM E (-e) h ν (J ν) y + g y) :
    ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) (χ • u) =
      ∑ ν, latticeDerivCLM E (-e) h ν
          (χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) +
        fun y ↦ (s ^ 2)⁻¹ • (χ y • u y) + χ y • g y - latticeLaplacianCLM ℝ e h χ y • u y +
          ∑ ν, latticeDerivCLM ℝ e h ν χ (y - e ν) • J ν (y - e ν) := by
  funext y
  rw [Pi.add_apply, Finset.sum_apply]
  exact massiveLaplacian_smul_apply_eq e h s χ y (hu y)

omit [Fintype X] in
/-- **rs17 (24.11)**, sharp form: if `Δ_h u = ∑_ν D_ν^* J_ν + g` wherever `χ ≠ 0`, the fields `F_ν`
of the cutoff identity (`massiveLaplacian_smul_apply_eq`) are Hölder along paths with constants
`Φ_ν`, its remainder `v` is bounded by `V`, and `χ = 1` at both ends of the observed difference,
then `‖D_μ u(x)‖ ≤ 4/β s^β ∑_ν Φ_ν + 6 s V`. Only local value and Hölder bounds of `u`, `J`, `g`
and the cutoff enter; no derivative of `u`. -/
theorem norm_latticeDerivCLM_apply_le_of_cutoff_eq [Finite X] (e : ι → X) {h s β V : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (μ : ι) (χ : X → ℝ) {u g : X → E}
    {J : ι → X → E} {Φ : ι → ℝ}
    (hu : ∀ y, χ y ≠ 0 → latticeLaplacianCLM E e h u y =
      ∑ ν, latticeDerivCLM E (-e) h ν (J ν) y + g y)
    (hF : ∀ ν (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖(χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) (x + l.sum) -
        (χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) x‖ ≤
        Φ ν * (h * l.length) ^ β)
    (hv : ∀ y, ‖(s ^ 2)⁻¹ • (χ y • u y) + χ y • g y - latticeLaplacianCLM ℝ e h χ y • u y +
      ∑ ν, latticeDerivCLM ℝ e h ν χ (y - e ν) • J ν (y - e ν)‖ ≤ V)
    {x : X} (hx : χ x = 1) (hx' : χ (x + e μ) = 1) :
    ‖latticeDerivCLM E e h μ u x‖ ≤ 4 / β * s ^ β * ∑ ν, Φ ν + 6 * s * V := by
  have := Fintype.ofFinite X
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv x)
  have hw := norm_latticeDerivCLM_apply_le_of_massiveLaplacian_eq e hh hs hβ0 hβ1 μ
    (massiveLaplacian_smul_eq e h s χ hu) hF ((pi_norm_le_iff_of_nonneg hV).2 hv)
  have heq : latticeDerivCLM E e h μ u x = latticeDerivCLM E e h μ (χ • u) x := by
    simp only [latticeDerivCLM_apply, Pi.smul_apply', hx, hx', one_smul]
  rw [heq]
  exact (norm_le_pi_norm _ x).trans hw

omit [Fintype X] in
/-- **rs17 (24.12)**, sharp form: under the hypotheses of
`norm_latticeDerivCLM_apply_le_of_cutoff_eq`, with `0 ≤ α < β < 1`, a path `l` of steps `± e ν`
and `χ = 1` at both ends of both observed differences,
`‖D_μ u(x + Σ l) - D_μ u(x)‖ ≤ (8/β + 11/(1-β)) s^{β-α} (h |l|)^α ∑_ν Φ_ν
  + 32/(1-α) s^{1-α} (h |l|)^α V`. -/
theorem norm_latticeDerivCLM_apply_add_sum_sub_le_of_cutoff_eq [Finite X] (e : ι → X)
    {h s α β V : ℝ} (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β < 1) (μ : ι)
    (χ : X → ℝ)
    {u g : X → E} {J : ι → X → E} {Φ : ι → ℝ}
    (hu : ∀ y, χ y ≠ 0 → latticeLaplacianCLM E e h u y =
      ∑ ν, latticeDerivCLM E (-e) h ν (J ν) y + g y)
    (hF : ∀ ν (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖(χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) (x + l.sum) -
        (χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) x‖ ≤
        Φ ν * (h * l.length) ^ β)
    (hv : ∀ y, ‖(s ^ 2)⁻¹ • (χ y • u y) + χ y • g y - latticeLaplacianCLM ℝ e h χ y • u y +
      ∑ ν, latticeDerivCLM ℝ e h ν χ (y - e ν) • J ν (y - e ν)‖ ≤ V)
    {x : X} {l : List X} (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) (hx : χ x = 1)
    (hx' : χ (x + e μ) = 1) (hy : χ (x + l.sum) = 1) (hy' : χ (x + l.sum + e μ) = 1) :
    ‖latticeDerivCLM E e h μ u (x + l.sum) - latticeDerivCLM E e h μ u x‖ ≤
      (8 / β + 11 / (1 - β)) * s ^ (β - α) * (h * l.length) ^ α * ∑ ν, Φ ν +
        32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α * V := by
  have := Fintype.ofFinite X
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv x)
  have hw := norm_latticeDerivCLM_apply_add_sum_sub_le_of_massiveLaplacian_eq e hh hs hα0 hαβ
    hβ1 μ (massiveLaplacian_smul_eq e h s χ hu) hF ((pi_norm_le_iff_of_nonneg hV).2 hv) x hl
  have heq : ∀ z, χ z = 1 → χ (z + e μ) = 1 →
      latticeDerivCLM E e h μ u z = latticeDerivCLM E e h μ (χ • u) z := fun z hz hz' ↦ by
    simp only [latticeDerivCLM_apply, Pi.smul_apply', hz, hz', one_smul]
  rw [heq x hx hx', heq _ hy hy']
  exact hw

/-! ### The local Hölder lemma -/

omit [Fintype X] [CompleteSpace E] in
/-- **The discrete product rule** for the lattice Laplacian: `Δ_h (χ u)(x) = χ(x) Δ_h u(x) +
Δ_h χ(x) u(x) - ∑_μ (D_μχ(x) D_μu(x) + D_μχ(x - e μ) D_μu(x - e μ))`. -/
theorem latticeLaplacianCLM_smul_apply (e : ι → X) (h : ℝ) (χ : X → ℝ)
    (u : X → E) (x : X) :
    latticeLaplacianCLM E e h (χ • u) x =
      χ x • latticeLaplacianCLM E e h u x + latticeLaplacianCLM ℝ e h χ x • u x -
        ∑ μ, (latticeDerivCLM ℝ e h μ χ x • latticeDerivCLM E e h μ u x +
          latticeDerivCLM ℝ e h μ χ (x - e μ) • latticeDerivCLM E e h μ u (x - e μ)) := by
  simp only [latticeLaplacianCLM_apply, latticeDerivCLM_apply, Pi.smul_apply', sub_add_cancel,
    Finset.smul_sum, Finset.sum_smul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [smul_eq_mul, sub_eq_add_neg]
  have hh2 : (h ^ 2)⁻¹ = h⁻¹ * h⁻¹ := by rw [sq, mul_inv]
  rw [hh2]
  module

omit [Fintype X] [CompleteSpace E] in
/-- **The derivative-free cutoff identity**: for every `χ : X → ℝ` and `u : X → E`,
`Δ_h (χ u) = χ Δ_h u + ∑_ν D_ν^* F_ν - (Δ_h χ) u` with the flux
`F_ν(y) = D_νχ(y) (u(y) + u(y + e ν))`. Unlike the product rule `latticeLaplacianCLM_smul_apply`, no
difference of `u` appears outside the divergence, so local values of `u` alone control the source of
`χ u` (the regrouping inside `massiveLaplacian_smul_apply_eq`). -/
theorem latticeLaplacian_smul_eq_codiff_add (e : ι → X) (h : ℝ) (χ : X → ℝ) (u : X → E) :
    latticeLaplacianCLM E e h (χ • u) =
      χ • latticeLaplacianCLM E e h u +
        ∑ ν, latticeDerivCLM E (-e) h ν
          (fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u y + u (y + e ν))) -
        latticeLaplacianCLM ℝ e h χ • u := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', Finset.sum_apply,
    latticeLaplacianCLM_apply, latticeDerivCLM_apply, Pi.neg_apply, neg_add_cancel_right,
    Finset.smul_sum, Finset.sum_smul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hh2 : (h ^ 2)⁻¹ = h⁻¹ * h⁻¹ := by rw [sq, mul_inv]
  rw [hh2]
  module

omit [Fintype X] [CompleteSpace E] in
/-- **The flat Hodge identity on the components of a link field**: for `B : ι → X → E` (the
component `B ν` along `ν`) and every spacing `h`,
`Δ_h B_ν = ∑_μ D_μ^* (D_μ B_ν - D_ν B_μ) + D_ν (∑_μ D_μ^* B_μ)`, with `D_μ^*` the backward
difference `latticeDerivCLM E (-e) h μ`: the curl `D_μ B_ν - D_ν B_μ` under the first divergence and
the divergence `∑_μ D_μ^* B_μ` under `D_ν`. It is the componentwise reading of `d* d + d d* = Δ` on
one-cochains (`CubicalCochain.hodgeLaplacian_succ`, `CubicalCochain.hodgeLaplacian_apply_nsmul`) in
the operators of the lattice resolvent; translations commute, nothing else is used. -/
theorem latticeLaplacianCLM_apply_eq_sum_latticeDerivCLM_neg_add (e : ι → X) (h : ℝ)
    (B : ι → X → E) (ν : ι) (x : X) :
    latticeLaplacianCLM E e h (B ν) x =
      ∑ μ, latticeDerivCLM E (-e) h μ
          (latticeDerivCLM E e h μ (B ν) - latticeDerivCLM E e h ν (B μ)) x +
        latticeDerivCLM E e h ν (∑ μ, latticeDerivCLM E (-e) h μ (B μ)) x := by
  simp only [latticeLaplacianCLM_apply, latticeDerivCLM_apply, Pi.sub_apply, Finset.sum_apply,
    Pi.neg_apply, neg_add_cancel_right, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [add_right_comm x (-e μ) (e ν)]
  have hh2 : (h ^ 2)⁻¹ = h⁻¹ * h⁻¹ := by rw [sq, mul_inv]
  rw [hh2]
  module

omit [Fintype X] [CompleteSpace E] in
/-- **rs17 (15.7)**: for a cutoff `χ` with `|χ| ≤ 1`, `|D_μ χ| ≤ A₁ / s`, `|Δ_h χ| ≤ A₂ / s²`,
and `u` with `‖u‖ ≤ U`, `‖D_μ u‖ ≤ V`, `‖Δ_h u‖ ≤ W` at the points read by the product rule
(where the factor of `χ` multiplying them is nonzero), the source `f = (s⁻² + Δ_h)(χ u)` has
`‖f‖ ≤ (1 + A₂) U / s² + 2 d A₁ V / s + W`. The bounds `U, V, W ≥ 0` are forced: for `χ = 0`,
`f = 0`. -/
theorem norm_massiveLaplacian_smul_apply_le (e : ι → X) {h s A₁ A₂ U V W : ℝ} (hs : 0 < s)
    (χ : X → ℝ) (u : X → E) (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ μ y, |latticeDerivCLM ℝ e h μ χ y| ≤ A₁ / s)
    (hΔχ : ∀ y, |latticeLaplacianCLM ℝ e h χ y| ≤ A₂ / s ^ 2) (hU0 : 0 ≤ U) (hV0 : 0 ≤ V)
    (hW0 : 0 ≤ W) (hu : ∀ y, χ y ≠ 0 ∨ latticeLaplacianCLM ℝ e h χ y ≠ 0 → ‖u y‖ ≤ U)
    (hDu : ∀ μ y, latticeDerivCLM ℝ e h μ χ y ≠ 0 → ‖latticeDerivCLM E e h μ u y‖ ≤ V)
    (hΔu : ∀ y, χ y ≠ 0 → ‖latticeLaplacianCLM E e h u y‖ ≤ W) (x : X) :
    ‖((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) (χ • u) x‖ ≤
      (1 + A₂) * U / s ^ 2 + 2 * Fintype.card ι * A₁ * V / s + W := by
  have key : ∀ (c : ℝ) (v : E) (a b : ℝ), |c| ≤ a → (c ≠ 0 → ‖v‖ ≤ b) → 0 ≤ b →
      ‖c • v‖ ≤ a * b := fun c v a b hc hv hb ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_smul, norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans hc) hb
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hc (hv hc0) (norm_nonneg _) ((abs_nonneg _).trans hc)
  have h1 : ‖(s ^ 2)⁻¹ • (χ x • u x)‖ ≤ U / s ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    gcongr
    simpa using key (χ x) (u x) 1 U (hχ x) (fun h0 ↦ hu x (Or.inl h0)) hU0
  have h2 : ‖χ x • latticeLaplacianCLM E e h u x‖ ≤ W := by
    simpa using key (χ x) _ 1 W (hχ x) (hΔu x) hW0
  have h3 : ‖latticeLaplacianCLM ℝ e h χ x • u x‖ ≤ A₂ / s ^ 2 * U :=
    key _ _ _ U (hΔχ x) (fun h0 ↦ hu x (Or.inr h0)) hU0
  have h4 : ‖∑ μ, (latticeDerivCLM ℝ e h μ χ x • latticeDerivCLM E e h μ u x +
      latticeDerivCLM ℝ e h μ χ (x - e μ) • latticeDerivCLM E e h μ u (x - e μ))‖ ≤
      ∑ _μ : ι, (A₁ / s * V + A₁ / s * V) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ (norm_add_le _ _).trans
      (add_le_add (key _ _ _ V (hDχ μ x) (hDu μ x) hV0)
        (key _ _ _ V (hDχ μ (x - e μ)) (hDu μ (x - e μ)) hV0)))
  have hB : ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) (χ • u) x =
      (s ^ 2)⁻¹ • (χ x • u x) + latticeLaplacianCLM E e h (χ • u) x := by
    simp
  rw [hB, latticeLaplacianCLM_smul_apply e h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  calc _ ≤ ‖(s ^ 2)⁻¹ • (χ x • u x)‖ + (‖χ x • latticeLaplacianCLM E e h u x‖ +
        ‖latticeLaplacianCLM ℝ e h χ x • u x‖ + ‖∑ μ, (latticeDerivCLM ℝ e h μ χ x •
          latticeDerivCLM E e h μ u x + latticeDerivCLM ℝ e h μ χ (x - e μ) •
            latticeDerivCLM E e h μ u (x - e μ))‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)))
    _ ≤ U / s ^ 2 + (W + A₂ / s ^ 2 * U + Fintype.card ι * (A₁ / s * V + A₁ / s * V)) := by
        gcongr
    _ = (1 + A₂) * U / s ^ 2 + 2 * Fintype.card ι * A₁ * V / s + W := by ring

omit [Fintype X] in
/-- **rs17 (15.8)**: the local Hölder lemma. Let `χ` be a cutoff and `u` a function as in
`norm_massiveLaplacian_smul_apply_le`, with `χ = 1` at `x`, `x + e μ`, `x' = x + Σ l` and
`x' + e μ`, `l` a path of lattice steps `± e ν`. Then for `h, s > 0`, `0 ≤ α < 1`,
`‖D_μ u(x') - D_μ u(x)‖ ≤ 32 / (1 - α) s^{1-α} (h |l|)^α ((1 + A₂) U / s² + 2 d A₁ V / s + W)`:
`χ u = R_s f` with `f = (s⁻² + Δ_h)(χ u)`, and (15.3) and (15.7). -/
theorem norm_latticeDerivCLM_apply_sub_le_of_cutoff [Finite X] (e : ι → X)
    {h s α A₁ A₂ U V W : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) (χ : X → ℝ) (u : X → E)
    (hχ : ∀ y, |χ y| ≤ 1) (hDχ : ∀ μ y, |latticeDerivCLM ℝ e h μ χ y| ≤ A₁ / s)
    (hΔχ : ∀ y, |latticeLaplacianCLM ℝ e h χ y| ≤ A₂ / s ^ 2) (hU0 : 0 ≤ U) (hV0 : 0 ≤ V)
    (hW0 : 0 ≤ W) (hu : ∀ y, χ y ≠ 0 ∨ latticeLaplacianCLM ℝ e h χ y ≠ 0 → ‖u y‖ ≤ U)
    (hDu : ∀ μ y, latticeDerivCLM ℝ e h μ χ y ≠ 0 → ‖latticeDerivCLM E e h μ u y‖ ≤ V)
    (hΔu : ∀ y, χ y ≠ 0 → ‖latticeLaplacianCLM E e h u y‖ ≤ W) (μ : ι) (x : X) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) (hχ₁ : χ x = 1) (hχ₂ : χ (x + e μ) = 1)
    (hχ₃ : χ (x + l.sum) = 1) (hχ₄ : χ (x + l.sum + e μ) = 1) :
    ‖latticeDerivCLM E e h μ u (x + l.sum) - latticeDerivCLM E e h μ u x‖ ≤
      32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α *
        ((1 + A₂) * U / s ^ 2 + 2 * Fintype.card ι * A₁ * V / s + W) := by
  have := Fintype.ofFinite X
  set B := (s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h with hBdef
  set K := (1 + A₂) * U / s ^ 2 + 2 * Fintype.card ι * A₁ * V / s + W
  have hf : ∀ y, ‖B (χ • u) y‖ ≤ K := norm_massiveLaplacian_smul_apply_le e hs χ u hχ
    hDχ hΔχ hU0 hV0 hW0 hu hDu hΔu
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf 0)
  have hfK : ‖B (χ • u)‖ ≤ K := (pi_norm_le_iff_of_nonneg hK).2 hf
  obtain ⟨hu', -⟩ := isUnit_and_norm_ringInverse_massiveLaplacian_le (E := E) e hh.ne' hs
  have hw : Ring.inverse B (B (χ • u)) = χ • u := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel B hu', one_apply_eq_self]
  have hD : ∀ y, χ y = 1 → χ (y + e μ) = 1 →
      latticeDerivCLM E e h μ (χ • u) y = latticeDerivCLM E e h μ u y := fun y h₁ h₂ ↦ by
    rw [latticeDerivCLM_apply, latticeDerivCLM_apply, Pi.smul_apply', Pi.smul_apply', h₁, h₂,
      one_smul, one_smul]
  have hH := norm_latticeDerivCLM_mul_ringInverse_apply_sub_le e hh hs hα0 hα1 μ hl (B (χ • u)) x
  rw [← hBdef] at hH
  simp only [mul_apply_eq_comp, hw] at hH
  rw [hD _ hχ₃ hχ₄, hD _ hχ₁ hχ₂] at hH
  exact hH.trans (mul_le_mul_of_nonneg_left hfK (by
    have hq : 0 < 1 - α := by linarith
    exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hq.le) (Real.rpow_nonneg hs.le _))
      (Real.rpow_nonneg (by positivity) _)))

end LatticeResolvent

/-- info:
'LatticeResolvent.latticeLaplacian_smul_eq_codiff_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeResolvent.latticeLaplacian_smul_eq_codiff_add

/-- info:
'LatticeResolvent.latticeLaplacianCLM_apply_eq_sum_latticeDerivCLM_neg_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeResolvent.latticeLaplacianCLM_apply_eq_sum_latticeDerivCLM_neg_add
