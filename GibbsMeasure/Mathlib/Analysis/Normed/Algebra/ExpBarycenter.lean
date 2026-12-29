/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The exponential barycenter of a finite family in a Banach algebra

Let `A` be a complete normed algebra over `𝕂 = ℝ` or `ℂ` (for a compact matrix group `G ⊆ U(N)`,
`A` is the matrix algebra and its group of units is the complexification `G^c`). An element `V`
is an **exponential barycenter** of a finite family `U : ι → A` within `r`
(`NormedSpace.IsExpBarycenter r U V`) if

  `U j = exp (X j) * V`, `‖X j‖ < r` for every `j`, and `∑ j, X j = 0`,

that is, `∑ j, log (U j V⁻¹) = 0` for the logarithm inverse to `exp` near `1`, the `U j` being
close to `V`. This is Federbush's group average, T. Bałaban, *Renormalization group approach to
lattice gauge field theories I*, Comm. Math. Phys. 109 (1987), (0.10), where its properties
(0.5)–(0.9) are quoted from Federbush's work [35 II] (not available here); the proofs below are
ours. Conjugating by `V`, `U j = V exp (V⁻¹ X j V)` with `∑ j, V⁻¹ X j V = 0`: the bi-invariant
mean of a Lie group.

`NormedSpace.expBarycenter r U` is a barycenter within `r` when one exists (Hilbert's `ε`).

## Main results

The local theory comes from the implicit function theorem applied to
`F (x, y) = ∑ j, log (x j * y⁻¹)` at `(1, 1)`, `log` the analytic local inverse of `exp`
(`NormedSpace.localLog`, `NormedSpace.localLog_spec`, `NormedSpace.exists_localLog`); the
partial derivative of `F` in `y` is `-(card ι) • id` (`NormedSpace.exists_expBarycenterChart`).
Every family close to the diagonal has a barycenter given by an analytic function `ψ` of the
family, unique among the barycenters of small radius.

* `NormedSpace.eventually_isExpBarycenter_unique`: for all small `r`, a family of units has at
  most one barycenter within `r`.
* `NormedSpace.exists_isExpBarycenter`: for every `r > 0` there is `ε > 0` such that every family
  with `‖U j * V₀⁻¹ - 1‖ < ε` for a unit `V₀` has a barycenter within `r`.
* `NormedSpace.eventually_analyticAt_expBarycenter`: the barycenter is an analytic function of
  the family near the diagonal.
* `NormedSpace.eventually_expBarycenter_exp`: (0.8), the first-order expansion
  `expBarycenter r (exp ∘ X) = exp Y`, `‖Y - (card ι)⁻¹ • ∑ j, X j‖ ≤ C ‖X‖ ^ 2`. With
  `X j = i A j`, `Y = i B` this is `(1/i) log M({exp i A j}) = n⁻¹ ∑ A j + O(‖A‖²)`.
* `NormedSpace.isExpBarycenter_comp_equiv`, `NormedSpace.expBarycenter_comp_equiv`: (0.7),
  invariance under permutations of the family.
* `NormedSpace.IsExpBarycenter.mul_right`: covariance under right multiplication by any element;
  `NormedSpace.IsExpBarycenter.units_conj`: conjugation by a unit `g`, within `(‖g‖ ‖g⁻¹‖ + 1) r`.
* In a C⋆-algebra, for families of unitaries (`U(N)`: the matrices with the `L²` operator norm):
  `NormedSpace.IsExpBarycenter.unitary_mul_mul` (0.6, `M({u U j v}) = u M({U j}) v`),
  `NormedSpace.eventually_isExpBarycenter_mem_unitary` (0.9),
  `NormedSpace.eventually_isExpBarycenter_star` (0.5; the inverse of a unitary is its adjoint;
  for units, `NormedSpace.IsExpBarycenter.star_ringInverse`: `(V⁻¹)⋆` is a barycenter of the
  `(U j⁻¹)⋆`),
  and `NormedSpace.eventually_expBarycenter_unitary` (the three for `expBarycenter`).
* `NormedSpace.unitaryExpBarycenter r ε U d`: the barycenter of a family of unitaries of diameter
  `< ε`, as a unitary, and the default `d` for larger families. For all small `r` and `ε` it is the
  unique barycenter and `expBarycenter r` is analytic there (`eventually_unitaryExpBarycenter`);
  it is two-sided covariant (`eventually_unitaryExpBarycenter_mul_mul`), commutes with adjoints
  (`eventually_unitaryExpBarycenter_star`), is continuous on the open set of families of diameter
  `< ε` (`eventually_continuousOn_unitaryExpBarycenter`) and measurable with a measurable default
  (`eventually_measurable_unitaryExpBarycenter`). It does not depend on the tolerances: on a set
  of pairs `(r, ε)` containing, for all small `r`, all small `ε`, any two pairs give the same
  barycenter (`exists_unitaryExpBarycenter_eq`, by uniqueness within the larger radius).
* The local logarithm near `1`: `log a⁻¹ = -log a` (`NormedSpace.eventually_localLog_inv`),
  `log a⋆ = (log a)⋆` (`NormedSpace.eventually_localLog_star`),
  `log (g a g⁻¹) = g (log a) g⁻¹` for a unit `g` (`NormedSpace.eventually_localLog_units_conj`),
  and on unitaries `log u = i arg u` (`NormedSpace.eventually_localLog_coe_unitary`, with
  Mathlib's `Unitary.argSelfAdjoint`).

The radius `r` of a barycenter is part of the data: "the `U j` are in a small neighbourhood of
`U`" in (0.10). The statements hold for every sufficiently small `r` (`∀ᶠ r in 𝓝[>] 0`); the
radii and the constant `C` come from the implicit function theorem and are not explicit.
For `G = SU(N)`, (0.9) is `Matrix.eventually_isExpBarycenter_mem_specialUnitaryGroup`, by
`det (exp X) = exp (tr X)` (`Matrix.det_exp`).
-/

@[expose] public section

open Filter Topology Metric
open scoped ContDiff

namespace NormedSpace

variable {𝕂 A ι : Type*}

section Def

variable [NormedRing A] [Fintype ι]

/-- `V` is an **exponential barycenter** of the family `U` within `r`: `U j = exp (X j) * V` with
`‖X j‖ < r` for every `j` and `∑ j, X j = 0`. -/
def IsExpBarycenter (r : ℝ) (U : ι → A) (V : A) : Prop :=
  ∃ X : ι → A, (∀ j, ‖X j‖ < r) ∧ (∀ j, U j = exp (X j) * V) ∧ ∑ j, X j = 0

/-- **The exponential barycenter** of the family `U` within `r` (Federbush's group average): an
exponential barycenter within `r` when one exists (Hilbert's `ε`; it is then unique for small
`r`, `eventually_isExpBarycenter_unique`). -/
noncomputable def expBarycenter (r : ℝ) (U : ι → A) : A :=
  Classical.epsilon (IsExpBarycenter r U)

variable {r r' : ℝ} {U : ι → A} {V : A}

theorem IsExpBarycenter.mono (h : IsExpBarycenter r U V) (hr : r ≤ r') :
    IsExpBarycenter r' U V := by
  obtain ⟨X, hX, hU, hs⟩ := h
  exact ⟨X, fun j ↦ (hX j).trans_le hr, hU, hs⟩

theorem isExpBarycenter_expBarycenter (h : ∃ V, IsExpBarycenter r U V) :
    IsExpBarycenter r U (expBarycenter r U) :=
  Classical.epsilon_spec h

/-- If the barycenters within `r` are unique, `expBarycenter r U` is the barycenter. -/
theorem IsExpBarycenter.expBarycenter_eq (h : IsExpBarycenter r U V)
    (huniq : ∀ V', IsExpBarycenter r U V' → V' = V) : expBarycenter r U = V :=
  huniq _ (isExpBarycenter_expBarycenter ⟨V, h⟩)

/-- **Permutation invariance** (0.7), and invariance under reindexing the family. -/
theorem isExpBarycenter_comp_equiv {κ : Type*} [Fintype κ] (σ : κ ≃ ι) :
    IsExpBarycenter r (U ∘ σ) V ↔ IsExpBarycenter r U V := by
  constructor
  · rintro ⟨X, hX, hU, hs⟩
    refine ⟨X ∘ σ.symm, fun j ↦ hX _, fun j ↦ by simpa using hU (σ.symm j), ?_⟩
    rw [← hs]
    exact Equiv.sum_comp σ.symm X
  · rintro ⟨X, hX, hU, hs⟩
    exact ⟨X ∘ σ, fun j ↦ hX _, fun j ↦ hU (σ j), by rw [← hs]; exact Equiv.sum_comp σ X⟩

/-- **Permutation invariance of the barycenter** (0.7), and invariance under reindexing. -/
theorem expBarycenter_comp_equiv {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (r : ℝ) (U : ι → A) :
    expBarycenter r (U ∘ σ) = expBarycenter r U := by
  have h : IsExpBarycenter r (U ∘ σ) = IsExpBarycenter r U :=
    funext fun _ ↦ propext (isExpBarycenter_comp_equiv σ)
  rw [expBarycenter, expBarycenter, h]

/-- **Right covariance**: multiplying the family on the right by `g` multiplies a barycenter on
the right by `g`. -/
theorem IsExpBarycenter.mul_right (h : IsExpBarycenter r U V) (g : A) :
    IsExpBarycenter r (fun j ↦ U j * g) (V * g) := by
  obtain ⟨X, hX, hU, hs⟩ := h
  exact ⟨X, hX, fun j ↦ by simp only [hU j, mul_assoc], hs⟩

end Def

section Banach

variable [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

variable (𝕂 A) in
theorem hasStrictFDerivAt_exp_zero_refl :
    HasStrictFDerivAt (exp : A → A) ((ContinuousLinearEquiv.refl 𝕂 A : A →L[𝕂] A)) 0 :=
  hasStrictFDerivAt_exp_zero

variable (𝕂 A) in
/-- **The local logarithm**: the analytic local inverse of `exp` near `1` given by the inverse
function theorem at `0`, where `exp` has derivative `id`. -/
noncomputable def localLog : A → A :=
  (hasStrictFDerivAt_exp_zero_refl 𝕂 A).localInverse exp _ 0

variable (𝕂 A) in
/-- **The local logarithm** is analytic at `1`, vanishes there with derivative `id`, and is
inverse to `exp` near `0` and near `1`. -/
theorem localLog_spec : AnalyticAt 𝕂 (localLog 𝕂 A) 1 ∧ localLog 𝕂 A 1 = 0 ∧
    HasFDerivAt (localLog 𝕂 A) (ContinuousLinearMap.id 𝕂 A) 1 ∧
      (∀ᶠ x in 𝓝 (0 : A), localLog 𝕂 A (exp x) = x) ∧
        ∀ᶠ a in 𝓝 (1 : A), exp (localLog 𝕂 A a) = a := by
  have hf := hasStrictFDerivAt_exp_zero_refl 𝕂 A
  have h1 : exp (0 : A) = 1 := exp_zero
  refine ⟨?_, ?_, ?_, hf.eventually_left_inverse, ?_⟩
  · rw [localLog, HasStrictFDerivAt.localInverse_def, ← h1]
    exact (hf.toOpenPartialHomeomorph exp).analyticAt_symm'
      hf.mem_toOpenPartialHomeomorph_source (exp_analytic 0) hf.hasFDerivAt.fderiv
  · rw [localLog, ← h1]
    exact hf.localInverse_apply_image
  · have h := hf.to_localInverse.hasFDerivAt
    rw [h1] at h
    exact h
  · rw [← h1]
    exact hf.eventually_right_inverse

variable (𝕂 A) in
/-- **The local logarithm of an inverse**: near `1`, `log u⁻¹ = -log u`. -/
theorem eventually_localLog_inv : ∀ᶠ a in 𝓝 (1 : A), ∀ u : Aˣ, (u : A) = a →
    localLog 𝕂 A ((u⁻¹ : Aˣ) : A) = -localLog 𝕂 A a := by
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec 𝕂 A
  have hneg : ∀ᶠ a in 𝓝 (1 : A), localLog 𝕂 A (exp (-localLog 𝕂 A a)) = -localLog 𝕂 A a := by
    have h : Tendsto (fun a ↦ -localLog 𝕂 A a) (𝓝 1) (𝓝 0) := by
      have := han.continuousAt.tendsto.neg
      rwa [h0, neg_zero] at this
    exact h.eventually hleft
  filter_upwards [hneg, hright] with a ha hr u hu
  have h1 : (u : A) * exp (-localLog 𝕂 A a) = 1 := by
    rw [hu]
    calc a * exp (-localLog 𝕂 A a) = exp (localLog 𝕂 A a) * exp (-localLog 𝕂 A a) := by
          rw [hr]
      _ = exp (localLog 𝕂 A a + -localLog 𝕂 A a) :=
          (exp_add_of_commute_of_mem_ball (𝕂 := 𝕂) (Commute.neg_right (Commute.refl _))
            ((expSeries_radius_eq_top 𝕂 A).symm ▸ edist_lt_top _ _)
            ((expSeries_radius_eq_top 𝕂 A).symm ▸ edist_lt_top _ _)).symm
      _ = 1 := by rw [add_neg_cancel, exp_zero]
  rw [Units.inv_eq_of_mul_eq_one_right h1, ha]

variable (𝕂 A) in
/-- **The local logarithm commutes with the adjoint** near `1`. -/
theorem eventually_localLog_star [StarRing A] [ContinuousStar A] :
    ∀ᶠ a in 𝓝 (1 : A), localLog 𝕂 A (star a) = star (localLog 𝕂 A a) := by
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec 𝕂 A
  have hst : ∀ᶠ a in 𝓝 (1 : A),
      localLog 𝕂 A (exp (star (localLog 𝕂 A a))) = star (localLog 𝕂 A a) := by
    have h : Tendsto (fun a ↦ star (localLog 𝕂 A a)) (𝓝 1) (𝓝 0) := by
      have := (continuous_star.continuousAt.comp han.continuousAt).tendsto
      rwa [Function.comp_apply, h0, star_zero] at this
    exact h.eventually hleft
  filter_upwards [hst, hright] with a ha hr
  conv_lhs => rw [← hr, star_exp]
  exact ha

variable (𝕂 A) in
/-- **The local logarithm commutes with conjugation by a unit** near `1`:
`log (g a g⁻¹) = g (log a) g⁻¹`. -/
theorem eventually_localLog_units_conj (g : Aˣ) :
    ∀ᶠ a in 𝓝 (1 : A), localLog 𝕂 A (g * a * ↑g⁻¹) = g * localLog 𝕂 A a * ↑g⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec 𝕂 A
  have hc : ∀ᶠ a in 𝓝 (1 : A),
      localLog 𝕂 A (exp ((g : A) * localLog 𝕂 A a * ↑g⁻¹)) = g * localLog 𝕂 A a * ↑g⁻¹ := by
    have h : Tendsto (fun a ↦ (g : A) * localLog 𝕂 A a * ↑g⁻¹) (𝓝 1) (𝓝 0) := by
      have h' : Tendsto (fun a ↦ (g : A) * localLog 𝕂 A a * ↑g⁻¹) (𝓝 1)
          (𝓝 ((g : A) * localLog 𝕂 A 1 * ↑g⁻¹)) :=
        (tendsto_const_nhds.mul han.continuousAt.tendsto).mul tendsto_const_nhds
      rwa [h0, mul_zero, zero_mul] at h'
    exact h.eventually hleft
  filter_upwards [hc, hright] with a ha hr
  rwa [exp_units_conj, hr] at ha

/-- **The local logarithm commutes with conjugation by a unit near `1`**, jointly in the unit
and the element: if `u → 1`, `u⁻¹ → 1` and `a → 1` along a filter, then eventually
`log (u a u⁻¹) = u (log a) u⁻¹`. -/
theorem eventually_localLog_units_conj_of_tendsto {α : Type*} {l : Filter α} {u : α → Aˣ}
    {a : α → A} (hu : Tendsto (fun x ↦ (u x : A)) l (𝓝 1))
    (hu' : Tendsto (fun x ↦ (((u x)⁻¹ : Aˣ) : A)) l (𝓝 1)) (ha : Tendsto a l (𝓝 1)) :
    ∀ᶠ x in l, localLog 𝕂 A (u x * a x * ↑(u x)⁻¹) = u x * localLog 𝕂 A (a x) * ↑(u x)⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec 𝕂 A
  have hL : Tendsto (fun x ↦ localLog 𝕂 A (a x)) l (𝓝 0) := by
    simpa [Function.comp_def, h0] using han.continuousAt.tendsto.comp ha
  have hc : Tendsto (fun x ↦ (u x : A) * localLog 𝕂 A (a x) * ↑(u x)⁻¹) l (𝓝 0) := by
    simpa using (hu.mul hL).mul hu'
  filter_upwards [hc.eventually hleft, ha.eventually hright] with x h₁ h₂
  conv_lhs => rw [← h₂, ← exp_units_conj]
  exact h₁

variable (𝕂 A) in
/-- **A local logarithm**: `exp` has derivative `id` at `0`, so it has an analytic local inverse
`log` near `1` with derivative `id` (inverse function theorem). -/
theorem exists_localLog : ∃ log : A → A, AnalyticAt 𝕂 log 1 ∧ log 1 = 0 ∧
    HasFDerivAt log (ContinuousLinearMap.id 𝕂 A) 1 ∧ (∀ᶠ x in 𝓝 (0 : A), log (exp x) = x) ∧
      ∀ᶠ a in 𝓝 (1 : A), exp (log a) = a :=
  ⟨localLog 𝕂 A, localLog_spec 𝕂 A⟩

variable [Fintype ι]

variable (𝕂 A ι) in
/-- **The barycenter chart.** There is a function `ψ` of the family, analytic at the constant
family `1` with `ψ 1 = 1` and derivative the average `x ↦ (card ι)⁻¹ • ∑ j, x j`, such that
* for every `r > 0`, every family `x` close to `1` has the barycenter `ψ x` within `r`, a unit;
* for some `r₀ > 0`, every barycenter within `r₀` of a family `exp ∘ X`, `‖X j‖ < r₀`, is
  `ψ (exp ∘ X)`.
It is the implicit function of `F (x, y) = ∑ j, log (x j * y⁻¹)` at `(1, 1)`. -/
theorem exists_expBarycenterChart [Nonempty ι] :
    ∃ ψ : (ι → A) → A, ψ 1 = 1 ∧ AnalyticAt 𝕂 ψ 1 ∧
      HasFDerivAt ψ ((Fintype.card ι : 𝕂)⁻¹ • ∑ j, ContinuousLinearMap.proj (R := 𝕂)
        (φ := fun _ : ι ↦ A) j) 1 ∧
      (∀ r > 0, ∀ᶠ x in 𝓝 (1 : ι → A), IsUnit (ψ x) ∧ IsExpBarycenter r x (ψ x)) ∧
      ∃ r₀ > 0, ∀ X X' : ι → A, (∀ j, ‖X j‖ < r₀) → (∀ j, ‖X' j‖ < r₀) → ∑ j, X' j = 0 →
        ∀ V, (∀ j, exp (X j) = exp (X' j) * V) → V = ψ fun j ↦ exp (X j) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨log, hlog_an, hlog1, hlog_d, hlog_exp, hexp_log⟩ := exists_localLog 𝕂 A
  set n := Fintype.card ι with hn_def
  have hn : (n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let f : (ι → A) × A → A := fun p ↦ ∑ j, log (p.1 j * Ring.inverse p.2)
  let u : (ι → A) × A := (1, 1)
  have hu1 (j : ι) : u.1 j * Ring.inverse u.2 = 1 := by simp [u]
  -- the inner maps and their derivatives
  let L : (ι → A) × A →L[𝕂] A := ∑ j, ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.fst 𝕂 (ι → A) A) - ContinuousLinearMap.snd 𝕂 (ι → A) A)
  have hg (j : ι) : HasFDerivAt (fun p : (ι → A) × A ↦ p.1 j * Ring.inverse p.2)
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A) -
        ContinuousLinearMap.snd 𝕂 (ι → A) A) u := by
    have h₁ : HasFDerivAt (fun p : (ι → A) × A ↦ p.1 j)
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)) u :=
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)).hasFDerivAt
    have h₂ : HasFDerivAt (Ring.inverse ∘ ContinuousLinearMap.snd 𝕂 (ι → A) A)
        ((-(ContinuousLinearMap.mulLeftRight 𝕂 A) ↑(1 : Aˣ)⁻¹ ↑(1 : Aˣ)⁻¹).comp
          (ContinuousLinearMap.snd 𝕂 (ι → A) A)) u :=
      HasFDerivAt.comp (g := Ring.inverse) u (hasFDerivAt_ringInverse (𝕜 := 𝕂) (1 : Aˣ))
        (ContinuousLinearMap.snd 𝕂 (ι → A) A).hasFDerivAt
    have hL : (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A) -
        ContinuousLinearMap.snd 𝕂 (ι → A) A = u.1 j • ((-(ContinuousLinearMap.mulLeftRight 𝕂 A)
          ↑(1 : Aˣ)⁻¹ ↑(1 : Aˣ)⁻¹).comp (ContinuousLinearMap.snd 𝕂 (ι → A) A)) +
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)).smulRight
          ((Ring.inverse ∘ ContinuousLinearMap.snd 𝕂 (ι → A) A) u) := by
      ext p <;> simp [u, sub_eq_add_neg]
    rw [hL]
    exact h₁.mul' h₂
  have hf_d : HasFDerivAt f L u := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hl : HasFDerivAt log (ContinuousLinearMap.id 𝕂 A) (u.1 j * Ring.inverse u.2) := by
      rw [hu1]
      exact hlog_d
    have h := hl.comp u (hg j)
    rwa [ContinuousLinearMap.id_comp] at h
  have hf_an : AnalyticAt 𝕂 f u := by
    refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    have hl : AnalyticAt 𝕂 log (u.1 j * Ring.inverse u.2) := by
      rw [hu1]
      exact hlog_an
    have hin : AnalyticAt 𝕂 (fun p : (ι → A) × A ↦ p.1 j * Ring.inverse p.2) u := by
      have h₂ : AnalyticAt 𝕂 Ring.inverse u.2 := by
        simpa [u] using analyticAt_inverse (𝕜 := 𝕂) (1 : Aˣ)
      exact (((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.fst 𝕂 (ι → A) A)).analyticAt u).mul (h₂.comp analyticAt_snd)
    exact AnalyticAt.comp (g := log) (f := fun p : (ι → A) × A ↦ p.1 j * Ring.inverse p.2) hl hin
  have hfu : f u = 0 := by simp [f, hu1, hlog1]
  have hLr : L ∘L ContinuousLinearMap.inr 𝕂 (ι → A) A = -(n : 𝕂) • ContinuousLinearMap.id 𝕂 A := by
    ext K
    simp [L, hn_def, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hLl : L ∘L ContinuousLinearMap.inl 𝕂 (ι → A) A =
      ∑ j, ContinuousLinearMap.proj (R := 𝕂) (φ := fun _ : ι ↦ A) j := by
    ext H
    simp [L]
  have hinvL : (-(n : 𝕂) • ContinuousLinearMap.id 𝕂 A) ∘L (-(n : 𝕂)⁻¹ • ContinuousLinearMap.id 𝕂 A)
      = ContinuousLinearMap.id 𝕂 A ∧ (-(n : 𝕂)⁻¹ • ContinuousLinearMap.id 𝕂 A) ∘L
        (-(n : 𝕂) • ContinuousLinearMap.id 𝕂 A) = ContinuousLinearMap.id 𝕂 A := by
    constructor <;> ext K <;> simp [smul_smul, hn]
  have hinv : (fderiv 𝕂 f u ∘L ContinuousLinearMap.inr 𝕂 (ι → A) A).IsInvertible := by
    rw [hf_d.fderiv, hLr]
    exact .of_inverse hinvL.1 hinvL.2
  have hcd : ContDiffAt 𝕂 ω f u := hf_an.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hcd.implicitFunction hω hinv with hψ_def
  have hψ1 : ψ 1 = 1 := hcd.implicitFunction_apply_self hω hinv
  have hψ_an : AnalyticAt 𝕂 ψ 1 := (hcd.contDiffAt_implicitFunction hω hinv).analyticAt
  have hψ_eq : ∀ᶠ x in 𝓝 (1 : ι → A), f (x, ψ x) = 0 := by
    simpa [hfu] using hcd.eventually_apply_implicitFunction hω hinv
  have hψ_iff : ∀ᶠ v in 𝓝 u, f v = 0 ↔ ψ v.1 = v.2 := by
    simpa [hfu] using hcd.eventually_apply_eq_iff_implicitFunction hω hinv
  refine ⟨ψ, hψ1, hψ_an, ?_, ?_, ?_⟩
  · -- the derivative of the implicit function
    have h := (hcd.hasStrictFDerivAt_implicitFunction hω hinv).hasFDerivAt
    rw [hf_d.fderiv, hLr, hLl, ContinuousLinearMap.inverse_eq hinvL.1 hinvL.2] at h
    convert h using 1
    ext H
    simp
  · -- existence
    intro r hr
    have hψc : ContinuousAt ψ 1 := hψ_an.continuousAt
    have hunit : ∀ᶠ x in 𝓝 (1 : ι → A), IsUnit (ψ x) :=
      hψc.eventually (Units.isOpen.mem_nhds (by rw [hψ1]; exact isUnit_one))
    have hinvψ : Tendsto (fun x ↦ Ring.inverse (ψ x)) (𝓝 1) (𝓝 1) := by
      have h := (NormedRing.inverse_continuousAt (1 : Aˣ)).tendsto.comp
        (show Tendsto ψ (𝓝 1) (𝓝 ((1 : Aˣ) : A)) by simpa [hψ1] using hψc.tendsto)
      rw [Units.val_one, Ring.inverse_one] at h
      exact h
    have hG (j : ι) : Tendsto (fun x : ι → A ↦ x j * Ring.inverse (ψ x)) (𝓝 1) (𝓝 1) := by
      have h₁ : Tendsto (fun x : ι → A ↦ x j) (𝓝 1) (𝓝 1) :=
        (continuous_apply j).tendsto' _ _ rfl
      simpa using h₁.mul hinvψ
    have hlog0 : Tendsto log (𝓝 1) (𝓝 0) := by
      simpa [hlog1] using hlog_an.continuousAt.tendsto
    have hsmall : ∀ᶠ a in 𝓝 (1 : A), ‖log a‖ < r ∧ exp (log a) = a :=
      (hlog0.eventually (ball_mem_nhds 0 hr)).mono (fun a ha ↦ by simpa using ha) |>.and
        hexp_log
    filter_upwards [hunit, hψ_eq, eventually_all.2 fun j ↦ (hG j).eventually hsmall] with
      x hxu hxf hxl
    refine ⟨hxu, fun j ↦ log (x j * Ring.inverse (ψ x)), fun j ↦ (hxl j).1, fun j ↦ ?_, hxf⟩
    rw [(hxl j).2, mul_assoc, Ring.inverse_mul_cancel _ hxu, mul_one]
  · -- uniqueness
    obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 hψ_iff
    obtain ⟨r₁, hr₁, hle⟩ := Metric.eventually_nhds_iff.1 hlog_exp
    have hc : Tendsto (fun p : A × A ↦ exp (-p.1) * exp p.2) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun p : A × A ↦ exp (-p.1) * exp p.2) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨r₂, hr₂, hc'⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (ball_mem_nhds 1 hδ))
    have he : Tendsto (fun x : A ↦ exp x) (𝓝 0) (𝓝 1) := by
      simpa using (exp_continuous (𝔸 := A)).tendsto 0
    obtain ⟨r₃, hr₃, he'⟩ := Metric.eventually_nhds_iff.1 (he.eventually (ball_mem_nhds 1 hδ))
    refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun X X' hX hX' hs V hV ↦ ?_⟩
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have hXr (Y : ι → A) (hY : ∀ j, ‖Y j‖ < min r₁ (min r₂ r₃)) (j : ι) :
        ‖Y j‖ < r₁ ∧ ‖Y j‖ < r₂ ∧ ‖Y j‖ < r₃ :=
      ⟨(hY j).trans_le (min_le_left _ _),
        (hY j).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        (hY j).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hinv_exp (Y : A) : exp (-Y) * exp Y = 1 := by
      rw [← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
    have hVeq : V = exp (-X' j₀) * exp (X j₀) := by
      rw [hV j₀, ← mul_assoc, hinv_exp, one_mul]
    have hVu : IsUnit V := hVeq ▸ (isUnit_exp _).mul (isUnit_exp _)
    have hdist : dist ((fun j ↦ exp (X j)), V) u < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨(dist_pi_lt_iff hδ).2 fun j ↦ ?_, ?_⟩
      · have := he' (y := X j) (by simpa using (hXr X hX j).2.2)
        simpa [u] using this
      · have := hc' (y := (X' j₀, X j₀)) (by
          rw [Prod.dist_eq, max_lt_iff]
          simpa using ⟨(hXr X' hX' j₀).2.1, (hXr X hX j₀).2.1⟩)
        simpa [u, hVeq] using this
    have hfV : f ((fun j ↦ exp (X j)), V) = 0 := by
      simp only [f]
      rw [← hs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hV j, mul_assoc, Ring.mul_inverse_cancel _ hVu, mul_one]
      exact hle (by simpa using (hXr X' hX' j).1)
    exact ((hδu hdist).1 hfV).symm

variable (𝕂) in
include 𝕂 in
/-- **Uniqueness of the barycenter.** For every sufficiently small `r`, a family of units has at
most one exponential barycenter within `r`. -/
theorem eventually_isExpBarycenter_unique [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → A) (V V' : A), (∀ j, IsUnit (U j)) →
      IsExpBarycenter r U V → IsExpBarycenter r U V' → V = V' := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨ψ, -, -, -, -, r₀, hr₀, huniq⟩ := exists_expBarycenterChart 𝕂 A ι
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr U V V' hU ⟨X, hX, hUV, hs⟩ ⟨X', hX', hUV', hs'⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hinv_exp (Y : A) : exp (-Y) * exp Y = 1 := by
    rw [← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
  have hVu : IsUnit V := by
    have : V = exp (-X j₀) * U j₀ := by rw [hUV j₀, ← mul_assoc, hinv_exp, one_mul]
    exact this ▸ (isUnit_exp _).mul (hU j₀)
  obtain ⟨W, rfl⟩ := hVu
  have hX₀ (j : ι) : ‖X j‖ < r₀ := (hX j).trans hr.2
  have h₁ := huniq X X hX₀ hX₀ hs 1 fun j ↦ by rw [mul_one]
  have h₂ := huniq X X' hX₀ (fun j ↦ (hX' j).trans hr.2) hs' (V' * ↑W⁻¹) fun j ↦ by
    rw [← mul_assoc, ← hUV' j, hUV j, mul_assoc, Units.mul_inv, mul_one]
  have h : V' * ↑W⁻¹ = 1 := h₂.trans h₁.symm
  calc (W : A) = V' * ↑W⁻¹ * W := by rw [h, one_mul]
    _ = V' := by rw [mul_assoc, Units.inv_mul, mul_one]

variable (𝕂) in
include 𝕂 in
/-- **Existence of the barycenter.** For every `r > 0` there is `ε > 0` such that every family
with `‖U j * V₀⁻¹ - 1‖ < ε` for a unit `V₀` has an exponential barycenter within `r`, a unit. -/
theorem exists_isExpBarycenter [Nonempty ι] {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ (U : ι → A) (V₀ : Aˣ), (∀ j, ‖U j * ↑V₀⁻¹ - 1‖ < ε) →
      ∃ V, IsUnit V ∧ IsExpBarycenter r U V := by
  obtain ⟨ψ, -, -, -, hex, -⟩ := exists_expBarycenterChart 𝕂 A ι
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hex r hr)
  refine ⟨ε, hε, fun U V₀ hU ↦ ?_⟩
  have hx : dist (fun j ↦ U j * ↑V₀⁻¹) 1 < ε :=
    (dist_pi_lt_iff hε).2 fun j ↦ by simpa [dist_eq_norm] using hU j
  obtain ⟨hu, hb⟩ := h hx
  refine ⟨ψ (fun j ↦ U j * ↑V₀⁻¹) * V₀, hu.mul V₀.isUnit, ?_⟩
  simpa [mul_assoc] using hb.mul_right (V₀ : A)

/-- **Analyticity of the barycenter.** For every sufficiently small `r` there is `ε > 0` such
that `expBarycenter r` is analytic at every family with `‖U j * V₀⁻¹ - 1‖ < ε` for a unit
`V₀`. -/
theorem eventually_analyticAt_expBarycenter [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ ε > 0, ∀ (U : ι → A) (V₀ : Aˣ), (∀ j, ‖U j * ↑V₀⁻¹ - 1‖ < ε) →
      AnalyticAt 𝕂 (expBarycenter r) U := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨ψ, -, hψ_an, -, hex, -⟩ := exists_expBarycenterChart 𝕂 A ι
  filter_upwards [eventually_isExpBarycenter_unique 𝕂 (A := A) (ι := ι), self_mem_nhdsWithin]
    with r huniq hr
  obtain ⟨ε, hε, h⟩ :=
    Metric.eventually_nhds_iff.1 ((hex r hr).and hψ_an.eventually_analyticAt)
  refine ⟨ε, hε, fun U V₀ hU ↦ ?_⟩
  let R : (ι → A) →L[𝕂] (ι → A) := ContinuousLinearMap.pi fun j ↦
    (ContinuousLinearMap.mul 𝕂 A).flip ↑V₀⁻¹ ∘L ContinuousLinearMap.proj j
  have hR (U' : ι → A) : R U' = fun j ↦ U' j * ↑V₀⁻¹ := rfl
  have hx : R U ∈ ball (1 : ι → A) ε :=
    (dist_pi_lt_iff hε).2 fun j ↦ by simpa [hR, dist_eq_norm] using hU j
  have hnear : ∀ᶠ U' in 𝓝 U, R U' ∈ ball (1 : ι → A) ε :=
    R.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx)
  have heq : (fun U' ↦ ψ (R U') * V₀) =ᶠ[𝓝 U] expBarycenter r := by
    filter_upwards [hnear] with U' hU'
    obtain ⟨⟨hu, hb⟩, -⟩ := h hU'
    have hb' : IsExpBarycenter r U' (ψ (R U') * V₀) := by
      simpa [hR, mul_assoc] using hb.mul_right (V₀ : A)
    refine (hb'.expBarycenter_eq fun V' hV' ↦ ?_).symm
    refine huniq U' V' _ (fun j ↦ ?_) hV' hb'
    obtain ⟨X, -, hX, -⟩ := hb'
    rw [hX j]
    exact (isUnit_exp _).mul (hu.mul V₀.isUnit)
  have han : AnalyticAt 𝕂 (fun U' ↦ ψ (R U') * V₀) U :=
    ((h hx).2.comp (R.analyticAt U)).mul analyticAt_const
  exact han.congr heq

/-- **First-order expansion of the barycenter** (0.8). For every sufficiently small `r` there
are `C` and `δ > 0` such that, for `‖X‖ < δ`, the barycenter of `exp ∘ X` is `exp Y` with
`‖Y - (card ι)⁻¹ • ∑ j, X j‖ ≤ C * ‖X‖ ^ 2`. With `X j = i A j` and `Y = i B`: the logarithm of
the average of `exp (i A j)` is `i` times the arithmetic mean of the `A j` up to `O(‖A‖²)`. -/
theorem eventually_expBarycenter_exp [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ι → A, ‖X‖ < δ →
      ∃ Y, expBarycenter r (fun j ↦ exp (X j)) = exp Y ∧
        ‖Y - (Fintype.card ι : 𝕂)⁻¹ • ∑ j, X j‖ ≤ C * ‖X‖ ^ 2 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨ψ, hψ1, hψ_an, hψ_d, hex, -⟩ := exists_expBarycenterChart 𝕂 A ι
  obtain ⟨log, hlog_an, hlog1, hlog_d, -, hexp_log⟩ := exists_localLog 𝕂 A
  set mean : (ι → A) →L[𝕂] A := (Fintype.card ι : 𝕂)⁻¹ • ∑ j, ContinuousLinearMap.proj (R := 𝕂)
    (φ := fun _ : ι ↦ A) j with hmean
  let E : (ι → A) → (ι → A) := fun X j ↦ exp (X j)
  have hE0 : E 0 = 1 := funext fun _ ↦ exp_zero
  have hE_an : AnalyticAt 𝕂 E 0 := AnalyticAt.pi fun j ↦
    AnalyticAt.comp (g := exp) (f := fun X : ι → A ↦ X j) (exp_analytic _)
      ((ContinuousLinearMap.proj (R := 𝕂) (φ := fun _ : ι ↦ A) j).analyticAt 0)
  have hE_d : HasFDerivAt E (ContinuousLinearMap.id 𝕂 (ι → A)) 0 := by
    refine hasFDerivAt_pi''  fun j ↦ ?_
    have h := (hasFDerivAt_exp_zero (𝕂 := 𝕂) (𝔸 := A)).comp (0 : ι → A)
      (hasFDerivAt_apply (𝕜 := 𝕂) j (0 : ι → A))
    rw [ContinuousLinearMap.comp_id]
    exact h
  have hψE_an : AnalyticAt 𝕂 (fun X ↦ ψ (E X)) 0 := by
    have h : AnalyticAt 𝕂 ψ (E 0) := by rw [hE0]; exact hψ_an
    exact AnalyticAt.comp (g := ψ) (f := E) h hE_an
  have hψE0 : ψ (E 0) = 1 := by rw [hE0, hψ1]
  let g : (ι → A) → A := fun X ↦ log (ψ (E X))
  have hg_an : AnalyticAt 𝕂 g 0 := by
    have h : AnalyticAt 𝕂 log (ψ (E 0)) := by rw [hψE0]; exact hlog_an
    exact AnalyticAt.comp (g := log) (f := fun X ↦ ψ (E X)) h hψE_an
  have hg0 : g 0 = 0 := by simp only [g, hψE0, hlog1]
  have hg_d : HasFDerivAt g mean 0 := by
    have h₁ : HasFDerivAt ψ mean (E 0) := by rw [hE0]; exact hψ_d
    have h₂ : HasFDerivAt log (ContinuousLinearMap.id 𝕂 A) (ψ (E 0)) := by
      rw [hψE0]; exact hlog_d
    have h := h₂.comp (0 : ι → A) (h₁.comp (0 : ι → A) hE_d)
    rwa [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h
  obtain ⟨p, hp⟩ := hg_an
  have hp1 (y : ι → A) : p 1 (fun _ ↦ y) = mean y := by
    rw [← hg_d.fderiv, hp.fderiv_eq, continuousMultilinearCurryFin1_apply]
    congr 1
  have hpart (y : ι → A) : p.partialSum 2 y = mean y := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp.coeff_zero, hg0, hp1]
  obtain ⟨c, hc⟩ := (hp.isBigO_sub_partialSum_pow 2).bound
  filter_upwards [eventually_isExpBarycenter_unique 𝕂 (A := A) (ι := ι), self_mem_nhdsWithin]
    with r huniq hr
  have hE_t : Tendsto E (𝓝 0) (𝓝 1) := by
    simpa [hE0] using hE_an.continuousAt.tendsto
  have hψE_t : Tendsto (fun X ↦ ψ (E X)) (𝓝 0) (𝓝 1) := by
    simpa [hψE0] using hψE_an.continuousAt.tendsto
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1
    ((hE_t.eventually (hex r hr)).and ((hψE_t.eventually hexp_log).and hc))
  refine ⟨c, δ, hδ, fun X hX ↦ ⟨g X, ?_, ?_⟩⟩
  · obtain ⟨⟨hu, hb⟩, hexp, -⟩ := hall (y := X) (by simpa using hX)
    rw [show exp (g X) = ψ (E X) from hexp]
    refine hb.expBarycenter_eq fun V' hV' ↦ huniq _ _ _ (fun j ↦ ?_) hV' hb
    obtain ⟨Y, -, hY, -⟩ := hb
    rw [hY j]
    exact (isUnit_exp _).mul hu
  · obtain ⟨-, -, hb⟩ := hall (y := X) (by simpa using hX)
    rw [zero_add, hpart, norm_pow, norm_norm] at hb
    simpa [hmean] using hb

end Banach

/-! ### Families of unitaries in a C⋆-algebra -/

section CStar

variable [CStarAlgebra A] [Fintype ι] {r : ℝ} {U : ι → A} {V : A}

variable (A) in
/-- **The local logarithm of a unitary near `1` is `i` times its argument**:
`log u = i arg u` (`Unitary.argSelfAdjoint`, the principal argument by the continuous functional
calculus). -/
theorem eventually_localLog_coe_unitary :
    ∀ᶠ a in 𝓝 (1 : A), ∀ u : unitary A, (u : A) = a →
      localLog ℂ A a = Complex.I • (Unitary.argSelfAdjoint u : A) := by
  obtain ⟨-, -, -, hleft, -⟩ := localLog_spec ℂ A
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hleft
  have hcont : Tendsto (fun a : A ↦ Real.arccos (1 - ‖a - 1‖ ^ 2 / 2)) (𝓝 1) (𝓝 0) := by
    have h : Continuous fun a : A ↦ Real.arccos (1 - ‖a - 1‖ ^ 2 / 2) := by fun_prop
    simpa using h.tendsto 1
  have h2 : ∀ᶠ a in 𝓝 (1 : A), ‖a - 1‖ < 2 := by
    have h : Tendsto (fun a : A ↦ ‖a - 1‖) (𝓝 1) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := (1 : A)))).norm.tendsto (1 : A))
    exact h.eventually (gt_mem_nhds two_pos)
  filter_upwards [hcont.eventually (gt_mem_nhds hρ), h2] with a ha ha2 u hu
  subst hu
  have hnorm : dist (Complex.I • (Unitary.argSelfAdjoint u : A)) 0 < ρ := by
    rw [dist_zero_right, norm_smul, Complex.norm_I, one_mul]
    change ‖Unitary.argSelfAdjoint u‖ < ρ
    rw [Unitary.norm_argSelfAdjoint ha2]
    exact ha
  have hexp : exp (Complex.I • (Unitary.argSelfAdjoint u : A)) = u := by
    have h := congrArg Subtype.val (_root_.expUnitary_argSelfAdjoint ha2)
    simpa [selfAdjoint.expUnitary_coe] using h
  conv_lhs => rw [← hexp]
  exact hball hnorm

/-- **Two-sided unitary covariance** (0.6): for unitaries `u`, `v`, a barycenter `V` of `U`
gives the barycenter `u V v` of `u U v`. -/
theorem IsExpBarycenter.unitary_mul_mul (h : IsExpBarycenter r U V) {u v : A}
    (hu : u ∈ unitary A) : IsExpBarycenter r (fun j ↦ u * U j * v) (u * V * v) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨X, hX, hUV, hs⟩ := h
  refine ⟨fun j ↦ u * X j * star u, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · change ‖u * X j * star u‖ < r
    rw [mul_assoc, CStarRing.norm_coe_unitary_mul ⟨u, hu⟩,
      CStarRing.norm_mul_coe_unitary _ ⟨star u, Unitary.star_mem hu⟩]
    exact hX j
  · have hsc : SemiconjBy u (X j) (u * X j * star u) := by
      change u * X j = u * X j * star u * u
      rw [mul_assoc (u * X j), Unitary.star_mul_self_of_mem hu, mul_one]
    change u * U j * v = exp (u * X j * star u) * (u * V * v)
    simp only [hUV j, ← mul_assoc]
    rw [hsc.exp_right]
  · simp only [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_zero, zero_mul]

/-- **Unitarity of the barycenter** (0.9): for every sufficiently small `r`, a barycenter within
`r` of a family of unitaries is unitary. It is the unique barycenter, and so is `(V⋆)⁻¹`. -/
theorem eventually_isExpBarycenter_mem_unitary [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → A) (V : A), (∀ j, U j ∈ unitary A) →
      IsExpBarycenter r U V → V ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  filter_upwards [eventually_isExpBarycenter_unique ℂ (A := A) (ι := ι)] with r huniq U V hU hV
  have hUu (j : ι) : IsUnit (U j) := Unitary.isUnit_coe (U := ⟨U j, hU j⟩)
  have hinv_exp (Y : A) : exp (-Y) * exp Y = 1 := by
    rw [← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
  obtain ⟨X, hX, hUV, hs⟩ := hV
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hVu : IsUnit V := by
    have : V = exp (-X j₀) * U j₀ := by rw [hUV j₀, ← mul_assoc, hinv_exp, one_mul]
    exact this ▸ (isUnit_exp _).mul (hUu j₀)
  obtain ⟨W, rfl⟩ := hVu
  have h₂ : IsExpBarycenter r U (star (↑W⁻¹ : A)) := by
    refine ⟨fun j ↦ -star (X j), fun j ↦ by rw [norm_neg, norm_star]; exact hX j,
      fun j ↦ ?_, by rw [Finset.sum_neg_distrib, ← star_sum, hs, star_zero, neg_zero]⟩
    have h₁ : star (U j) = star (W : A) * exp (star (X j)) := by
      rw [hUV j, star_mul, star_exp]
    symm
    calc exp (-star (X j)) * star (↑W⁻¹ : A)
        = exp (-star (X j)) * star (↑W⁻¹ : A) * (star (U j) * U j) := by
          rw [Unitary.star_mul_self_of_mem (hU j), mul_one]
      _ = exp (-star (X j)) * star ((W : A) * ↑W⁻¹) * exp (star (X j)) * U j := by
          rw [h₁, star_mul]; simp only [mul_assoc]
      _ = U j := by rw [Units.mul_inv, star_one, mul_one, hinv_exp, one_mul]
  have hW := huniq U W _ hUu ⟨X, hX, hUV, hs⟩ h₂
  have hWs : star (W : A) = ↑W⁻¹ := by rw [hW, star_star]
  exact W.isUnit.mem_unitary_of_star_mul_self (by rw [hWs, Units.inv_mul])

/-- **Adjoints** (0.5): for every sufficiently small `r`, if `V` is a barycenter within `r` of a
family of unitaries `U`, then `V⋆` is a barycenter of `U⋆`; for unitaries `U⋆ = U⁻¹`. -/
theorem eventually_isExpBarycenter_star [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → A) (V : A), (∀ j, U j ∈ unitary A) →
      IsExpBarycenter r U V → IsExpBarycenter r (fun j ↦ star (U j)) (star V) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  filter_upwards [eventually_isExpBarycenter_mem_unitary (A := A) (ι := ι)] with r hunit U V hU hV
  have hVu := hunit U V hU hV
  obtain ⟨X, hX, hUV, hs⟩ := hV
  refine ⟨fun j ↦ star V * star (X j) * V, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · change ‖star V * star (X j) * V‖ < r
    rw [mul_assoc, CStarRing.norm_coe_unitary_mul ⟨star V, Unitary.star_mem hVu⟩,
      CStarRing.norm_mul_coe_unitary _ ⟨V, hVu⟩, norm_star]
    exact hX j
  · have hsc : SemiconjBy (star V) (star (X j)) (star V * star (X j) * V) := by
      change star V * star (X j) = star V * star (X j) * V * star V
      rw [mul_assoc (star V * star (X j)), Unitary.mul_star_self_of_mem hVu, mul_one]
    change star (U j) = exp (star V * star (X j) * V) * star V
    rw [hUV j, star_mul, star_exp, hsc.exp_right]
  · simp only [← Finset.sum_mul, ← Finset.mul_sum, ← star_sum, hs, star_zero, mul_zero,
      zero_mul]

/-- **The barycenter of the adjoint inverses**: if `V` is a unit and a barycenter within `r` of
`U`, then `(V⁻¹)⋆` is a barycenter within `r` of the family `(U j⁻¹)⋆` (`Ring.inverse`), with
the exponents `-(X j)⋆`. On unitaries this is (0.5) (`eventually_isExpBarycenter_star`); for
`exp (i Z⋆) = (exp (i Z)⁻¹)⋆` it is the adjoint field. -/
theorem IsExpBarycenter.star_ringInverse (h : IsExpBarycenter r U V) (hV : IsUnit V) :
    IsExpBarycenter r (fun j ↦ star (Ring.inverse (U j))) (star (Ring.inverse V)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨X, hX, hUV, hs⟩ := h
  obtain ⟨v, rfl⟩ := hV
  refine ⟨fun j ↦ -star (X j), fun j ↦ by rw [norm_neg, norm_star]; exact hX j, fun j ↦ ?_, ?_⟩
  · have h1 : NormedSpace.exp (-X j) * NormedSpace.exp (X j) = 1 := by
      rw [← exp_add_of_commute (Commute.refl (X j)).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    obtain ⟨u, hu⟩ := isUnit_exp (X j)
    have hu' : ((u⁻¹ : Aˣ) : A) = NormedSpace.exp (-X j) :=
      Units.inv_eq_of_mul_eq_one_left (by rw [hu, h1])
    dsimp only
    rw [hUV j, ← hu, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
      Units.val_mul, star_mul, hu', star_exp, star_neg]
  · rw [Finset.sum_neg_distrib, ← star_sum, hs, star_zero, neg_zero]

/-- **Conjugation by a unit**: if `V` is a barycenter within `r` of `U`, then `g V g⁻¹` is a
barycenter of the `g U j g⁻¹` within `(‖g‖ ‖g⁻¹‖ + 1) r`, with the exponents `g X j g⁻¹`
(`exp_units_conj`). For a unitary `g` the radius is unchanged
(`IsExpBarycenter.unitary_mul_mul`). -/
theorem IsExpBarycenter.units_conj (h : IsExpBarycenter r U V) (g : Aˣ) :
    IsExpBarycenter ((‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1) * r) (fun j ↦ g * U j * ↑g⁻¹)
      (g * V * ↑g⁻¹) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨X, hX, hUV, hs⟩ := h
  refine ⟨fun j ↦ g * X j * ↑g⁻¹, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hr : 0 < r := (norm_nonneg _).trans_lt (hX j)
    have hC : 0 ≤ ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ := by positivity
    calc ‖g * X j * ↑g⁻¹‖ ≤ ‖(g : A)‖ * ‖X j‖ * ‖((g⁻¹ : Aˣ) : A)‖ := norm_mul₃_le
      _ = ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ * ‖X j‖ := by ring
      _ ≤ ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ * r := by gcongr; exact (hX j).le
      _ < (‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ + 1) * r := by nlinarith
  · change g * U j * ↑g⁻¹ = exp (g * X j * ↑g⁻¹) * (g * V * ↑g⁻¹)
    rw [exp_units_conj, hUV j]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  · simp only [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_zero, zero_mul]

/-- For every sufficiently small `r`, a family of unitaries with a barycenter within `r` has a
unique one; then `expBarycenter r` is **unitary** (0.9), commutes with **adjoints** (0.5) and is
**two-sided covariant** under unitaries (0.6). -/
theorem eventually_expBarycenter_unitary [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ U : ι → A, (∀ j, U j ∈ unitary A) → (∃ V, IsExpBarycenter r U V) →
      expBarycenter r U ∈ unitary A ∧
        expBarycenter r (fun j ↦ star (U j)) = star (expBarycenter r U) ∧
        ∀ u ∈ unitary A, ∀ v ∈ unitary A,
          expBarycenter r (fun j ↦ u * U j * v) = u * expBarycenter r U * v := by
  filter_upwards [eventually_isExpBarycenter_unique ℂ (A := A) (ι := ι),
    eventually_isExpBarycenter_mem_unitary (A := A) (ι := ι),
    eventually_isExpBarycenter_star (A := A) (ι := ι)] with r huniq hunit hstar U hU hex
  have hb := isExpBarycenter_expBarycenter hex
  have hUu (U : ι → A) (hU : ∀ j, U j ∈ unitary A) (j : ι) : IsUnit (U j) :=
    Unitary.isUnit_coe (U := ⟨U j, hU j⟩)
  refine ⟨hunit U _ hU hb, ?_, fun u hu v hv ↦ ?_⟩
  · have hU' (j : ι) : star (U j) ∈ unitary A := Unitary.star_mem (hU j)
    exact (hstar U _ hU hb).expBarycenter_eq fun V' hV' ↦
      huniq _ _ _ (hUu _ hU') hV' (hstar U _ hU hb)
  · have hU' (j : ι) : u * U j * v ∈ unitary A := mul_mem (mul_mem hu (hU j)) hv
    exact (hb.unitary_mul_mul hu).expBarycenter_eq fun V' hV' ↦
      huniq _ _ _ (hUu _ hU') hV' (hb.unitary_mul_mul hu)

/-! ### The barycenter of unitaries of small diameter, as a unitary -/

open scoped Classical in
/-- **The barycenter of a family of unitaries of small diameter**, as a unitary: the exponential
barycenter `expBarycenter r U` when any two members of the family are within `ε` of each other
and it is unitary, and the default `d` otherwise. For all small `r` and `ε` the first case is
every family of diameter `< ε` (`eventually_unitaryExpBarycenter`). -/
noncomputable def unitaryExpBarycenter (r ε : ℝ) (U : ι → unitary A) (d : unitary A) :
    unitary A :=
  if h : (∀ j k, ‖(U j : A) - U k‖ < ε) ∧ expBarycenter r (fun j ↦ (U j : A)) ∈ unitary A then
    ⟨_, h.2⟩ else d

theorem unitaryExpBarycenter_of_not {r ε : ℝ} {U : ι → unitary A} (d : unitary A)
    (h : ¬ ∀ j k, ‖(U j : A) - U k‖ < ε) : unitaryExpBarycenter r ε U d = d := by
  unfold unitaryExpBarycenter
  split_ifs with h'
  · exact absurd h'.1 h
  · rfl

/-- The unitary barycenter is invariant under reindexing the family. -/
theorem unitaryExpBarycenter_comp_equiv {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (r ε : ℝ)
    (U : ι → unitary A) (d : unitary A) :
    unitaryExpBarycenter r ε (U ∘ σ) d = unitaryExpBarycenter r ε U d := by
  have hd : (∀ j k, ‖((U ∘ σ) j : A) - (U ∘ σ) k‖ < ε) ↔ ∀ j k, ‖(U j : A) - U k‖ < ε :=
    ⟨fun h j k ↦ by simpa using h (σ.symm j) (σ.symm k), fun h j k ↦ h (σ j) (σ k)⟩
  have hb : expBarycenter r (fun j ↦ ((U ∘ σ) j : A)) = expBarycenter r (fun j ↦ (U j : A)) :=
    expBarycenter_comp_equiv σ r (fun j ↦ (U j : A))
  unfold unitaryExpBarycenter
  split_ifs with h₁ h₂ h₂
  · exact Subtype.ext hb
  · exact absurd (by rwa [hd, hb] at h₁) h₂
  · exact absurd (by rwa [hd, hb]) h₁
  · rfl

/-- **The local theory for unitaries.** For all small `r` and `ε`, a family of unitaries of
diameter `< ε` has the unique barycenter `unitaryExpBarycenter r ε U d` within `r`, and
`expBarycenter r` is analytic at the family. -/
theorem eventually_unitaryExpBarycenter [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : ι → unitary A) (d : unitary A),
      (∀ j k, ‖(U j : A) - U k‖ < ε) →
        IsExpBarycenter r (fun j ↦ (U j : A)) (unitaryExpBarycenter r ε U d) ∧
        (∀ V, IsExpBarycenter r (fun j ↦ (U j : A)) V → V = unitaryExpBarycenter r ε U d) ∧
        AnalyticAt ℂ (expBarycenter r) (fun j ↦ (U j : A)) ∧
        (unitaryExpBarycenter r ε U d : A) = expBarycenter r (fun j ↦ (U j : A)) := by
  filter_upwards [eventually_isExpBarycenter_unique ℂ (A := A) (ι := ι),
    eventually_isExpBarycenter_mem_unitary (A := A) (ι := ι),
    eventually_analyticAt_expBarycenter (𝕂 := ℂ) (A := A) (ι := ι), self_mem_nhdsWithin]
    with r huniq hunit han hr
  obtain ⟨ε₂, hε₂, han'⟩ := han
  obtain ⟨ε₁, hε₁, hex⟩ := exists_isExpBarycenter ℂ (A := A) (ι := ι) hr
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with ε hε U d hU
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  set V₀ : Aˣ := Unitary.toUnits (U j₀)
  have hV₀ (j : ι) : ‖(U j : A) * ↑V₀⁻¹ - 1‖ < ε := by
    have h : (U j : A) * ↑V₀⁻¹ - 1 = ((U j : A) - U j₀) * ((star (U j₀) : unitary A) : A) := by
      simp [V₀, sub_mul, Unitary.mul_star_self_of_mem (U j₀).prop, ← Unitary.star_eq_inv]
    rw [h, CStarRing.norm_mul_coe_unitary]
    exact hU j j₀
  have hV₀' (j : ι) (ε' : ℝ) (h : ε ≤ ε') : ‖(U j : A) * ↑V₀⁻¹ - 1‖ < ε' :=
    (hV₀ j).trans_le h
  obtain ⟨V, -, hV⟩ := hex _ V₀ fun j ↦ hV₀' j _ (hε.2.le.trans (min_le_left _ _))
  have hUu (j : ι) : IsUnit (U j : A) := Unitary.isUnit_coe
  have hb := isExpBarycenter_expBarycenter ⟨V, hV⟩
  have hmem := hunit _ _ (fun j ↦ (U j).prop) hb
  have heq : (unitaryExpBarycenter r ε U d : A) = expBarycenter r (fun j ↦ (U j : A)) := by
    unfold unitaryExpBarycenter
    split_ifs with h'
    · rfl
    · exact absurd ⟨hU, hmem⟩ h'
  refine ⟨heq ▸ hb, fun V' hV' ↦ heq ▸ huniq _ _ _ hUu hV' hb,
    han' _ V₀ fun j ↦ hV₀' j _ (hε.2.le.trans (min_le_right _ _)), heq⟩

/-- For all small `r` and `ε`, the unitary barycenter of a family of diameter `< ε` does not
depend on the default. -/
theorem eventually_unitaryExpBarycenter_default [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : ι → unitary A) (d d' : unitary A),
      (∀ j k, ‖(U j : A) - U k‖ < ε) →
        unitaryExpBarycenter r ε U d = unitaryExpBarycenter r ε U d' := by
  filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := ι)] with r h
  filter_upwards [h] with ε hε U d d' hU
  exact Subtype.ext ((hε U d hU).2.2.2.trans (hε U d' hU).2.2.2.symm)

/-- **The unitary barycenter does not depend on the tolerances.** There is a set `G` of pairs
`(r, ε)` containing, for all small `r`, all small `ε` (`G ∈ (𝓝[>] 0).curry (𝓝[>] 0)`,
`Filter.mem_curry_iff`), such that for any two pairs `(r, ε)`, `(r', ε')` of `G` the unitary
barycenters of a family of diameter `< ε` and `< ε'` agree, whatever the defaults: both are
barycenters within `max r r'`, where a family of units has at most one
(`eventually_isExpBarycenter_unique`). -/
theorem exists_unitaryExpBarycenter_eq [Nonempty ι] :
    ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)), ∀ p ∈ G, ∀ p' ∈ G,
      ∀ (U : ι → unitary A) (d d' : unitary A), (∀ j k, ‖(U j : A) - U k‖ < p.2) →
        (∀ j k, ‖(U j : A) - U k‖ < p'.2) →
          unitaryExpBarycenter p.1 p.2 U d = unitaryExpBarycenter p'.1 p'.2 U d' := by
  obtain ⟨r₀, hr₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_isExpBarycenter_unique ℂ (A := A) (ι := ι))
  refine ⟨{p | p.1 ∈ Set.Ioo 0 r₀ ∧ ∀ (U : ι → unitary A) (d : unitary A),
      (∀ j k, ‖(U j : A) - U k‖ < p.2) →
        IsExpBarycenter p.1 (fun j ↦ (U j : A)) (unitaryExpBarycenter p.1 p.2 U d)}, ?_, ?_⟩
  · refine Filter.mem_curry_iff.2 ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀, eventually_unitaryExpBarycenter (A := A) (ι := ι)]
      with r hr h
    filter_upwards [h] with ε hε
    exact ⟨hr, fun U d hU ↦ (hε U d hU).1⟩
  · rintro ⟨r, ε⟩ ⟨hr, hb⟩ ⟨r', ε'⟩ ⟨hr', hb'⟩ U d d' hU hU'
    have hmax : max r r' ∈ Set.Ioo 0 r₀ := ⟨lt_max_of_lt_left hr.1, max_lt hr.2 hr'.2⟩
    exact Subtype.ext (hsub hmax (fun j ↦ (U j : A)) _ _ (fun _ ↦ Unitary.isUnit_coe)
      ((hb U d hU).mono (le_max_left _ _)) ((hb' U d' hU').mono (le_max_right _ _)))

/-- **Two-sided covariance** of the unitary barycenter (0.6), with the default transformed. -/
theorem eventually_unitaryExpBarycenter_mul_mul [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : ι → unitary A) (d u v : unitary A),
      unitaryExpBarycenter r ε (fun j ↦ u * U j * v) (u * d * v) =
        u * unitaryExpBarycenter r ε U d * v := by
  filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := ι)] with r h
  filter_upwards [h] with ε hε U d u v
  by_cases hU : ∀ j k, ‖(U j : A) - U k‖ < ε
  · have hU' : ∀ j k, ‖((u * U j * v : unitary A) : A) - ((u * U k * v : unitary A) : A)‖ < ε :=
      fun j k ↦ by rw [CStarRing.norm_coe_unitary_mul_mul_sub]; exact hU j k
    obtain ⟨hb, -⟩ := hε U d hU
    obtain ⟨-, huniq', -⟩ := hε _ (u * d * v) hU'
    refine Subtype.ext (huniq' _ ?_).symm
    simpa [mul_assoc] using hb.unitary_mul_mul (u := u) (v := v) u.prop
  · have hU' : ¬ ∀ j k, ‖((u * U j * v : unitary A) : A) - ((u * U k * v : unitary A) : A)‖ < ε :=
      fun h' ↦ hU fun j k ↦ by rw [← CStarRing.norm_coe_unitary_mul_mul_sub u v]; exact h' j k
    rw [unitaryExpBarycenter_of_not _ hU, unitaryExpBarycenter_of_not _ hU']

/-- **Adjoints** (0.5): the unitary barycenter of the adjoints (inverses) is the adjoint. -/
theorem eventually_unitaryExpBarycenter_star [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : ι → unitary A) (d : unitary A),
      unitaryExpBarycenter r ε (fun j ↦ star (U j)) (star d) =
        star (unitaryExpBarycenter r ε U d) := by
  filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := ι),
    eventually_isExpBarycenter_star (A := A) (ι := ι)] with r h hstar
  filter_upwards [h] with ε hε U d
  have hnorm (j k : ι) : ‖((star (U j) : unitary A) : A) - ((star (U k) : unitary A) : A)‖ =
      ‖(U j : A) - U k‖ := by
    rw [Unitary.coe_star, Unitary.coe_star, ← star_sub, norm_star]
  by_cases hU : ∀ j k, ‖(U j : A) - U k‖ < ε
  · have hU' : ∀ j k, ‖((star (U j) : unitary A) : A) - ((star (U k) : unitary A) : A)‖ < ε :=
      fun j k ↦ by rw [hnorm]; exact hU j k
    obtain ⟨hb, -⟩ := hε U d hU
    obtain ⟨-, huniq', -⟩ := hε _ (star d) hU'
    refine Subtype.ext (huniq' _ ?_).symm
    simpa using hstar _ _ (fun j ↦ (U j).prop) hb
  · have hU' : ¬ ∀ j k, ‖((star (U j) : unitary A) : A) - ((star (U k) : unitary A) : A)‖ < ε :=
      fun h' ↦ hU fun j k ↦ by rw [← hnorm]; exact h' j k
    rw [unitaryExpBarycenter_of_not _ hU, unitaryExpBarycenter_of_not _ hU']

/-- **Continuity**: for all small `r` and `ε`, the unitary barycenter is continuous on the open
set of families of diameter `< ε`, whatever the default. -/
theorem eventually_continuousOn_unitaryExpBarycenter [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d : (ι → unitary A) → unitary A,
      ContinuousOn (fun U ↦ unitaryExpBarycenter r ε U (d U))
        {U | ∀ j k, ‖(U j : A) - U k‖ < ε} := by
  filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := ι)] with r h
  filter_upwards [h] with ε hε d
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hc : Continuous fun U : ι → unitary A ↦ fun j ↦ (U j : A) :=
    continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)
  refine fun U hU ↦ ?_
  refine ((hε U (d U) hU).2.2.1.continuousAt.comp hc.continuousAt).continuousWithinAt.congr
    (fun U' hU' ↦ ?_) ?_
  · exact (hε U' (d U') hU').2.2.2
  · exact (hε U (d U) hU).2.2.2

omit [Fintype ι] in
theorem isOpen_setOf_norm_sub_lt [Finite ι] (ε : ℝ) :
    IsOpen {U : ι → unitary A | ∀ j k, ‖(U j : A) - U k‖ < ε} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦ isOpen_lt
    (((continuous_subtype_val.comp (continuous_apply j)).sub
      (continuous_subtype_val.comp (continuous_apply k))).norm) continuous_const

/-- **Measurability**: for all small `r` and `ε`, the unitary barycenter with a measurable default
is a measurable function of the family. -/
theorem eventually_measurable_unitaryExpBarycenter [Nonempty ι] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d : (ι → unitary A) → unitary A,
      Measurable d → Measurable fun U ↦ unitaryExpBarycenter r ε U (d U) := by
  filter_upwards [eventually_continuousOn_unitaryExpBarycenter (A := A) (ι := ι)] with r h
  filter_upwards [h] with ε hε d hd
  set S := {U : ι → unitary A | ∀ j k, ‖(U j : A) - U k‖ < ε}
  have hS : IsOpen S := isOpen_setOf_norm_sub_lt ε
  refine measurable_of_isOpen fun t ht ↦ ?_
  have h : (fun U ↦ unitaryExpBarycenter r ε U (d U)) ⁻¹' t =
      (S ∩ (fun U ↦ unitaryExpBarycenter r ε U (d U)) ⁻¹' t) ∪ (Sᶜ ∩ d ⁻¹' t) := by
    ext U
    by_cases hU : U ∈ S
    · simp [hU]
    · rw [Set.mem_preimage, unitaryExpBarycenter_of_not _ (show ¬ _ from hU)]
      simp [hU]
  rw [h]
  exact ((hε d).isOpen_inter_preimage hS ht).measurableSet.union
    (hS.measurableSet.compl.inter (hd ht.measurableSet))

end CStar

end NormedSpace
