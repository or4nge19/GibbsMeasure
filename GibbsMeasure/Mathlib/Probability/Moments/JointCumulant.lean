/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import GibbsMeasure.Mathlib.Analysis.Calculus.ParametricIntegral
public import GibbsMeasure.Mathlib.Order.Partition.Mobius

/-!
# Joint cumulants and the moment–cumulant formula

For a family `X : ι → Ω → ℝ` of real random variables and a finset `s`, the **joint moment** is
`jointMoment X μ s = 𝔼[∏_{i ∈ s} X i]` and the **joint cumulant** is the Möbius inversion of the
joint moments on the partition lattice of `s`,

  `jointCumulant X μ s = ∑_P (-1) ^ (#P - 1) (#P - 1)! ∏_{B ∈ P} 𝔼[∏_{i ∈ B} X i]`,

the sum running over the set partitions `P` of `s` (`Finpartition s`); the coefficient is the
Möbius value `μ(P, ⊤)` of the partition lattice (`jointCumulant_eq_sum_mu`).

## Main results

* `integral_prod_eq_sum_prod_jointCumulant`: **the moment–cumulant formula**
  `𝔼[∏_{i ∈ s} X i] = ∑_P ∏_{B ∈ P} κ(X_B)`, for nonempty `s` and, under a probability measure,
  for every `s`; `jointCumulant_eq_of_forall_integral_prod_eq`: the joint cumulants are the only
  solution.
* `jointCumulant_singleton`, `jointCumulant_pair`, `jointCumulant_pair_eq_covariance`: the mean
  and the covariance.
* `jointCumulant_update_add`, `jointCumulant_update_smul`: multilinearity.
* `jointCumulant_eq_zero_of_indepFun`: the joint cumulant vanishes when `s` splits into two
  nonempty independent subfamilies.
* `jointCumulant_eq_iteratedFDeriv_log`: for a bounded measurable family `L : Ω → E →L[ℝ] ℝ` of
  linear forms, the joint cumulant of the variables `L · (v i)` is the mixed derivative at `0` of
  the log-mgf `w ↦ log 𝔼[exp (L · w)]` along `v i`, `i ∈ s`; in coordinates,
  `jointCumulant_eq_iteratedFDeriv_log_sum` (`z ↦ log 𝔼[exp (∑_{i ∈ s} z i X i)]`) and, for one
  variable repeated, `jointCumulant_const_eq_iteratedDeriv_cgf` (`κ_k(X) = cgf^{(k)}(0)`).
  The mixed moments are the mixed derivatives of the mgf (`integral_prod_eq_iteratedFDeriv`);
  `jointCumulant_comp_orderEmbOfFin` relabels the variables of `s` by `Fin #s`.

## Implementation notes

The joint cumulant is defined by the partition formula, for every family and every measure, so it
needs no moment hypothesis; the moment–cumulant formula is the algebraic inversion
`Finpartition.sum_prod_cumulant`, and multilinearity needs only the integrability that makes the
moments additive. The log-mgf characterisation is then a theorem, for bounded families, through
Faà di Bruno's formula for `exp` over set partitions. On the empty family the partition formula
gives `1`, not the value `log 𝔼[1] = 0` of the log-mgf, so the derivative characterisation is
stated for nonempty `s`.

## References

* V. P. Leonov, A. N. Shiryaev, *On a method of calculation of semi-invariants* (1959)
* T. P. Speed, *Cumulants and partition lattices*, Austral. J. Statist. 25 (1983)
-/

@[expose] public section

open MeasureTheory Finset
open scoped Nat

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

section Algebra

variable [DecidableEq ι]

/-- The **joint moment** `𝔼[∏_{i ∈ s} X i]` of the variables indexed by `s`. -/
noncomputable def jointMoment (X : ι → Ω → ℝ) (μ : Measure Ω) (s : Finset ι) : ℝ :=
  ∫ ω, ∏ i ∈ s, X i ω ∂μ

/-- The **joint cumulant** `κ(X_i : i ∈ s)`: the Möbius inversion of the joint moments on the
partition lattice of `s`, `∑_P (-1) ^ (#P - 1) (#P - 1)! ∏_{B ∈ P} 𝔼[∏_{i ∈ B} X i]`. -/
noncomputable def jointCumulant (X : ι → Ω → ℝ) (μ : Measure Ω) (s : Finset ι) : ℝ :=
  Finpartition.cumulant (jointMoment X μ) s

variable {X Y Z : ι → Ω → ℝ} {μ : Measure Ω} {s : Finset ι}

theorem jointCumulant_eq_sum :
    jointCumulant X μ s = ∑ P : Finpartition s,
      (-1) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ) * ∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, X i ω ∂μ :=
  rfl

/-- The coefficients of the joint cumulant are the Möbius values `μ(P, ⊤)` of the partition
lattice. -/
theorem jointCumulant_eq_sum_mu [LocallyFiniteOrder (Finpartition s)] :
    jointCumulant X μ s = ∑ P : Finpartition s,
      IncidenceAlgebra.mu ℝ P ⊤ * ∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, X i ω ∂μ :=
  Finpartition.cumulant_eq_sum_mu _

/-- **The moment–cumulant formula**: `𝔼[∏_{i ∈ s} X i] = ∑_P ∏_{B ∈ P} κ(X_B)` over the set
partitions of a nonempty `s`. -/
theorem integral_prod_eq_sum_prod_jointCumulant (hs : s.Nonempty) :
    ∫ ω, ∏ i ∈ s, X i ω ∂μ = ∑ P : Finpartition s, ∏ B ∈ P.parts, jointCumulant X μ B :=
  (Finpartition.sum_prod_cumulant (jointMoment X μ) hs).symm

/-- **The moment–cumulant formula** under a probability measure, for every `s`. -/
theorem integral_prod_eq_sum_prod_jointCumulant' [IsProbabilityMeasure μ] (s : Finset ι) :
    ∫ ω, ∏ i ∈ s, X i ω ∂μ = ∑ P : Finpartition s, ∏ B ∈ P.parts, jointCumulant X μ B := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have : Subsingleton (Finpartition (∅ : Finset ι)) := ⟨fun P Q ↦ Finpartition.ext (by
      rw [Finpartition.parts_eq_empty_iff.2 rfl, Finpartition.parts_eq_empty_iff.2 rfl])⟩
    rw [Fintype.sum_subsingleton _ ⊤, Finpartition.parts_eq_empty_iff.2 rfl]
    simp
  · exact integral_prod_eq_sum_prod_jointCumulant hs

/-- **Uniqueness**: a set function whose sums of products over partitions are the joint moments
on the nonempty subsets of `s` is the joint cumulant at `s`. -/
theorem jointCumulant_eq_of_forall_integral_prod_eq {κ : Finset ι → ℝ} (hs : s.Nonempty)
    (h : ∀ t ⊆ s, t.Nonempty →
      ∫ ω, ∏ i ∈ t, X i ω ∂μ = ∑ P : Finpartition t, ∏ B ∈ P.parts, κ B) :
    κ s = jointCumulant X μ s :=
  Finpartition.cumulant_eq_of_forall_eq_sum_prod hs h

/-- The joint cumulant of the variables indexed by `s` depends on them only. -/
theorem jointCumulant_congr (h : ∀ i ∈ s, X i = Y i) : jointCumulant X μ s = jointCumulant Y μ s :=
  Finpartition.cumulant_congr fun _ ht ↦
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      prod_congr rfl fun i hi ↦ congrFun (h i (ht hi)) ω)

/-- **Joint cumulants are functions of the joint moments**: a map `T` preserving the joint moments
of the variables of `s` preserves their joint cumulant. -/
theorem jointCumulant_comp_eq {T : Ω → Ω}
    (h : ∀ t ⊆ s, ∫ ω, ∏ i ∈ t, X i (T ω) ∂μ = ∫ ω, ∏ i ∈ t, X i ω ∂μ) :
    jointCumulant (fun i ω ↦ X i (T ω)) μ s = jointCumulant X μ s :=
  Finpartition.cumulant_congr fun t ht ↦ h t ht

/-- The first cumulant is the mean. -/
theorem jointCumulant_singleton (i : ι) : jointCumulant X μ {i} = μ[X i] := by
  rw [jointCumulant, Finpartition.cumulant_singleton, jointMoment]
  simp

/-- The second joint cumulant is `𝔼[X i X j] - 𝔼[X i] 𝔼[X j]`. -/
theorem jointCumulant_pair {i j : ι} (hij : i ≠ j) :
    jointCumulant X μ {i, j} = ∫ ω, X i ω * X j ω ∂μ - μ[X i] * μ[X j] := by
  rw [jointCumulant, Finpartition.cumulant_pair _ hij, jointMoment, jointMoment, jointMoment]
  simp [prod_pair hij]

/-- The second joint cumulant is the covariance. -/
theorem jointCumulant_pair_eq_covariance [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j)
    (hi : MemLp (X i) 2 μ) (hj : MemLp (X j) 2 μ) :
    jointCumulant X μ {i, j} = cov[X i, X j; μ] := by
  rw [covariance_eq_sub hi hj, jointCumulant_pair hij]
  rfl

/-! ### Multilinearity -/

theorem jointMoment_update_of_notMem {i : ι} {t : Finset ι} (hit : i ∉ t) (W : Ω → ℝ) :
    jointMoment (Function.update X i W) μ t = jointMoment X μ t := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ prod_congr rfl fun j hj ↦ ?_)
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hit)]

theorem prod_update_apply {i : ι} {t : Finset ι} (hit : i ∈ t) (W : Ω → ℝ) (ω : Ω) :
    ∏ j ∈ t, Function.update X i W j ω = W ω * ∏ j ∈ t.erase i, X j ω := by
  rw [← mul_prod_erase t _ hit, Function.update_self]
  exact congrArg _ (prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)])

/-- **Joint cumulants are additive in each variable**, when the moments involved are integrable. -/
theorem jointCumulant_update_add {i : ι} (hi : i ∈ s) (V W : Ω → ℝ)
    (hV : ∀ t ⊆ s, i ∈ t → Integrable (fun ω ↦ ∏ j ∈ t, Function.update X i V j ω) μ)
    (hW : ∀ t ⊆ s, i ∈ t → Integrable (fun ω ↦ ∏ j ∈ t, Function.update X i W j ω) μ) :
    jointCumulant (Function.update X i (V + W)) μ s =
      jointCumulant (Function.update X i V) μ s + jointCumulant (Function.update X i W) μ s := by
  have h := Finpartition.cumulant_linear (m := jointMoment (Function.update X i (V + W)) μ)
    (m₁ := jointMoment (Function.update X i V) μ) (m₂ := jointMoment (Function.update X i W) μ)
    hi 1 1
    (fun _ _ hit ↦ by rw [jointMoment_update_of_notMem hit, jointMoment_update_of_notMem hit])
    (fun _ _ hit ↦ by rw [jointMoment_update_of_notMem hit, jointMoment_update_of_notMem hit])
    (fun t ht hit ↦ by
      rw [one_mul, one_mul, jointMoment, jointMoment, jointMoment, ← integral_add (hV t ht hit)
        (hW t ht hit)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [prod_update_apply hit, Pi.add_apply]
      ring)
  rw [one_mul, one_mul] at h
  exact h

/-- **Joint cumulants are homogeneous in each variable.** -/
theorem jointCumulant_update_smul {i : ι} (hi : i ∈ s) (c : ℝ) (V : Ω → ℝ) :
    jointCumulant (Function.update X i (c • V)) μ s =
      c * jointCumulant (Function.update X i V) μ s := by
  have h := Finpartition.cumulant_linear (m := jointMoment (Function.update X i (c • V)) μ)
    (m₁ := jointMoment (Function.update X i V) μ) (m₂ := jointMoment (Function.update X i V) μ)
    hi c 0
    (fun _ _ hit ↦ by rw [jointMoment_update_of_notMem hit, jointMoment_update_of_notMem hit])
    (fun _ _ hit ↦ by rw [jointMoment_update_of_notMem hit, jointMoment_update_of_notMem hit])
    (fun t _ hit ↦ by
      rw [zero_mul, add_zero, jointMoment, jointMoment, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [prod_update_apply hit, Pi.smul_apply, smul_eq_mul]
      ring)
  rw [zero_mul, add_zero] at h
  exact h

/-! ### Independence -/

theorem prod_univ_filter_coe_mem {M : Type*} [CommMonoid M] (r t : Finset ι) (f : ι → M) :
    ∏ i ∈ (univ : Finset r).filter (fun i : r ↦ i.1 ∈ t), f i = ∏ i ∈ r ∩ t, f i := by
  have : ((univ : Finset r).filter (fun i : r ↦ i.1 ∈ t)).map (Function.Embedding.subtype _) =
      r ∩ t := by
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.2, hi⟩
    · rintro ⟨har, hat⟩
      exact ⟨⟨a, har⟩, hat, rfl⟩
  rw [← this, prod_map]
  rfl

/-- **The joint cumulant of two independent subfamilies vanishes**: if `u` cuts `s` into two
nonempty pieces `s ∩ u`, `s \ u` whose families of variables are independent, then `κ(X_s) = 0`. -/
theorem jointCumulant_eq_zero_of_indepFun [IsProbabilityMeasure μ] {u : Finset ι}
    (hsu : (s ∩ u).Nonempty) (hsu' : (s \ u).Nonempty)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hind : IndepFun (fun ω (i : (s ∩ u : Finset ι)) ↦ X i ω)
      (fun ω (i : (s \ u : Finset ι)) ↦ X i ω) μ) :
    jointCumulant X μ s = 0 := by
  refine Finpartition.cumulant_eq_zero_of_forall_eq_mul hsu hsu' fun t ht ↦ ?_
  let F₁ : ((s ∩ u : Finset ι) → ℝ) → ℝ := fun y ↦
    ∏ i ∈ (univ : Finset (s ∩ u : Finset ι)).filter (fun i : (s ∩ u : Finset ι) ↦ i.1 ∈ t), y i
  let F₂ : ((s \ u : Finset ι) → ℝ) → ℝ := fun y ↦
    ∏ i ∈ (univ : Finset (s \ u : Finset ι)).filter (fun i : (s \ u : Finset ι) ↦ i.1 ∈ t), y i
  have hF₁ : Measurable F₁ := Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i
  have hF₂ : Measurable F₂ := Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i
  have e₁ : s ∩ u ∩ t = t ∩ u := by
    ext a
    simp only [mem_inter]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ht h.1, h.2⟩, h.1⟩⟩
  have e₂ : s \ u ∩ t = t \ u := by
    ext a
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ht h.1, h.2⟩, h.1⟩⟩
  have h₁ : (F₁ ∘ fun ω i ↦ X i ω) = fun ω ↦ ∏ i ∈ t ∩ u, X i ω := funext fun ω ↦
    (prod_univ_filter_coe_mem (s ∩ u) t fun i ↦ X i ω).trans (by rw [e₁])
  have h₂ : (F₂ ∘ fun ω i ↦ X i ω) = fun ω ↦ ∏ i ∈ t \ u, X i ω := funext fun ω ↦
    (prod_univ_filter_coe_mem (s \ u) t fun i ↦ X i ω).trans (by rw [e₂])
  have hm₁ : AEStronglyMeasurable (fun ω ↦ ∏ i ∈ t ∩ u, X i ω) μ :=
    Finset.aestronglyMeasurable_fun_prod _ fun i hi ↦ hX i (ht (mem_inter.1 hi).1)
  have hm₂ : AEStronglyMeasurable (fun ω ↦ ∏ i ∈ t \ u, X i ω) μ :=
    Finset.aestronglyMeasurable_fun_prod _ fun i hi ↦ hX i (ht (mem_sdiff.1 hi).1)
  have hind' := hind.comp hF₁ hF₂
  rw [h₁, h₂] at hind'
  calc jointMoment X μ t = ∫ ω, (∏ i ∈ t ∩ u, X i ω) * ∏ i ∈ t \ u, X i ω ∂μ := by
        simp only [jointMoment, prod_inter_mul_prod_sdiff]
    _ = jointMoment X μ (t ∩ u) * jointMoment X μ (t \ u) :=
        hind'.integral_fun_mul_eq_mul_integral hm₁ hm₂

/-! ### Centred variables -/

omit [DecidableEq ι] in
/-- A finite product of bounded `AEStronglyMeasurable` variables is integrable under a finite
measure. -/
theorem integrable_prod_of_abs_le [IsFiniteMeasure μ] (t : Finset ι)
    (hX : ∀ i ∈ t, AEStronglyMeasurable (X i) μ) {C : ι → ℝ} (hC : ∀ i ∈ t, ∀ ω, |X i ω| ≤ C i) :
    Integrable (fun ω ↦ ∏ i ∈ t, X i ω) μ := by
  refine Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ hX) (∏ i ∈ t, C i)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_prod]
  exact prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ hC i hi ω

/-- **A cumulant of order at least two with a constant variable vanishes**: the constant is
independent of the other variables. -/
theorem jointCumulant_update_const [IsProbabilityMeasure μ] {i : ι} (hi : i ∈ s) (hs : 2 ≤ #s)
    (hX : ∀ j ∈ s, AEStronglyMeasurable (X j) μ) (c : ℝ) :
    jointCumulant (Function.update X i fun _ ↦ c) μ s = 0 := by
  obtain ⟨j, hj, hji⟩ := exists_mem_ne hs i
  refine jointCumulant_eq_zero_of_indepFun (u := {i}) ⟨i, mem_inter.2 ⟨hi, mem_singleton_self i⟩⟩
    ⟨j, mem_sdiff.2 ⟨hj, by simpa using hji⟩⟩ (fun l hl ↦ ?_) ?_
  · by_cases hli : l = i
    · subst hli
      simpa using aestronglyMeasurable_const
    · rw [Function.update_of_ne hli]
      exact hX l hl
  · have h : (fun ω (l : (s ∩ {i} : Finset ι)) ↦ Function.update X i (fun _ ↦ c) l ω) =
        fun _ _ ↦ c := by
      funext ω l
      rw [mem_singleton.1 (mem_inter.1 l.2).2, Function.update_self]
    rw [h]
    exact indepFun_const_left _ _

/-- **Cumulants of order at least two do not see constant shifts** of bounded variables. -/
theorem jointCumulant_update_sub_const [IsProbabilityMeasure μ] {i : ι} (hi : i ∈ s)
    (hs : 2 ≤ #s) (hX : ∀ j, AEStronglyMeasurable (X j) μ) {C : ι → ℝ}
    (hC : ∀ j ω, |X j ω| ≤ C j) (c : ℝ) :
    jointCumulant (Function.update X i fun ω ↦ X i ω - c) μ s = jointCumulant X μ s := by
  have hV : ∀ W : Ω → ℝ, AEStronglyMeasurable W μ → (∀ ω, |W ω| ≤ |X i ω| + |c|) →
      ∀ t ⊆ s, i ∈ t → Integrable (fun ω ↦ ∏ j ∈ t, Function.update X i W j ω) μ := by
    intro W hW hWb t _ _
    refine integrable_prod_of_abs_le (C := Function.update C i (C i + |c|)) t (fun j _ ↦ ?_)
      fun j _ ω ↦ ?_
    · by_cases hji : j = i
      · subst hji
        simpa using hW
      · rw [Function.update_of_ne hji]
        exact hX j
    · by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        linarith [hWb ω, hC j ω]
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hC j ω
  have hsum := jointCumulant_update_add (X := X) (μ := μ) hi (X i) (fun _ ↦ -c)
    (hV _ (hX i) fun ω ↦ le_add_of_nonneg_right (abs_nonneg c))
    (hV _ aestronglyMeasurable_const fun ω ↦ by
      simpa only [abs_neg] using le_add_of_nonneg_left (abs_nonneg (X i ω)))
  rw [jointCumulant_update_const hi hs (fun j _ ↦ hX j), add_zero, Function.update_eq_self]
    at hsum
  rw [← hsum]
  exact congrArg (fun W ↦ jointCumulant (Function.update X i W) μ s)
    (funext fun ω ↦ sub_eq_add_neg _ _)

/-- Shifting every variable of `t` by a constant leaves the cumulants of order at least two. -/
theorem jointCumulant_sub_const_of_two_le [IsProbabilityMeasure μ] (hs : 2 ≤ #s)
    (hX : ∀ j, AEStronglyMeasurable (X j) μ) {C : ι → ℝ} (hC : ∀ j ω, |X j ω| ≤ C j)
    (c : ι → ℝ) : jointCumulant (fun j ω ↦ X j ω - c j) μ s = jointCumulant X μ s := by
  classical
  suffices h : ∀ t : Finset ι,
      jointCumulant (fun j ω ↦ if j ∈ t then X j ω - c j else X j ω) μ s = jointCumulant X μ s by
    rw [← h s]
    exact jointCumulant_congr fun j hj ↦ funext fun ω ↦ by simp [hj]
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    set Y : ι → Ω → ℝ := fun j ω ↦ if j ∈ t then X j ω - c j else X j ω
    have hY : (fun j ω ↦ if j ∈ insert a t then X j ω - c j else X j ω) =
        Function.update Y a fun ω ↦ Y a ω - c a := by
      funext j ω
      by_cases hja : j = a
      · subst hja
        simp [Y, hat]
      · simp [Y, hja]
    rw [hY, ← ih]
    by_cases has : a ∈ s
    · refine jointCumulant_update_sub_const has hs (fun j ↦ ?_) (C := fun j ↦ C j + |c j|)
        (fun j ω ↦ ?_) (c a)
      · by_cases hjt : j ∈ t
        · simp only [Y, hjt, ite_true]
          exact (hX j).sub aestronglyMeasurable_const
        · simp only [Y, hjt, ite_false]
          exact hX j
      · by_cases hjt : j ∈ t
        · simp only [Y, hjt, ite_true]
          exact (abs_sub _ _).trans (add_le_add (hC j ω) le_rfl)
        · simp only [Y, hjt, ite_false]
          exact (hC j ω).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact jointCumulant_congr fun j hj ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj has)]

/-- **The centred moment–cumulant formula**: for bounded variables under a probability measure,
`𝔼[∏_{i ∈ s} (X i - 𝔼 X i)] = ∑_P ∏_{B ∈ P} κ(X_B)` over the set partitions of `s` into blocks
of at least two elements; blocks of one element drop out because the variables are centred. -/
theorem integral_prod_sub_integral_eq_sum_prod_jointCumulant [IsProbabilityMeasure μ]
    (s : Finset ι) (hX : ∀ j, AEStronglyMeasurable (X j) μ) {C : ι → ℝ}
    (hC : ∀ j ω, |X j ω| ≤ C j) :
    ∫ ω, ∏ i ∈ s, (X i ω - μ[X i]) ∂μ = ∑ P : Finpartition s,
      if ∀ B ∈ P.parts, 2 ≤ #B then ∏ B ∈ P.parts, jointCumulant X μ B else 0 := by
  classical
  rw [integral_prod_eq_sum_prod_jointCumulant' (X := fun j ω ↦ X j ω - μ[X j]) s]
  refine sum_congr rfl fun P _ ↦ ?_
  split_ifs with h
  · exact prod_congr rfl fun B hB ↦ jointCumulant_sub_const_of_two_le (h B hB) hX hC _
  · push Not at h
    obtain ⟨B, hB, hB2⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i, B = {i} := card_eq_one.1 (by
      have := card_pos.2 (P.nonempty_of_mem_parts hB)
      omega)
    refine prod_eq_zero hB ?_
    have hi : Integrable (X i) μ :=
      Integrable.of_bound (hX i) (C i) (Filter.Eventually.of_forall fun ω ↦ hC i ω)
    rw [jointCumulant_singleton, integral_sub hi (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]

end Algebra

/-! ### Joint cumulants as mixed derivatives of the log-mgf -/

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
  {L : Ω → E →L[ℝ] ℝ} {C : ℝ}

/-- **Relabelling**: the joint cumulant of the variables indexed by `s` is that of the family
`X ∘ s.orderEmbOfFin`, indexed by `Fin #s`. -/
theorem jointCumulant_comp_orderEmbOfFin [LinearOrder ι] (X : ι → Ω → ℝ) (μ : Measure Ω)
    (s : Finset ι) :
    jointCumulant (fun j ↦ X (s.orderEmbOfFin rfl j)) μ univ = jointCumulant X μ s := by
  refine Fintype.sum_equiv (Finpartition.equivFinUniv s) _ _ fun P ↦ ?_
  rw [Finpartition.parts_equivFinUniv, card_map, prod_map]
  refine congrArg _ (prod_congr rfl fun B _ ↦ ?_)
  simp only [jointMoment, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, prod_map]

/-- **Mixed moments are mixed derivatives of the mgf**: for a bounded measurable family `L` of
linear forms, `𝔼[∏ⱼ L · (m j)] = D^k (w ↦ 𝔼[exp (L · w)]) 0 m`. -/
theorem integral_prod_eq_iteratedFDeriv [IsFiniteMeasure μ] (hL : AEStronglyMeasurable L μ)
    (hC : ∀ ω, ‖L ω‖ ≤ C) {k : ℕ} (m : Fin k → E) :
    ∫ ω, ∏ j, L ω (m j) ∂μ = iteratedFDeriv ℝ k (fun w ↦ ∫ ω, Real.exp (L ω w) ∂μ) 0 m := by
  have h := iteratedFDeriv_integral_exp_mul hL hC k (G := fun _ ↦ 1) aestronglyMeasurable_const
    (K := 1) (fun _ ↦ by simp) 0 m
  simp only [mul_one, map_zero, Real.exp_zero, one_mul] at h
  exact h.symm

theorem integrable_exp_apply [IsFiniteMeasure μ] (hL : AEStronglyMeasurable L μ)
    (hC : ∀ ω, ‖L ω‖ ≤ C) (w : E) : Integrable (fun ω ↦ Real.exp (L ω w)) μ := by
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_aestronglyMeasurable hL))
    (Real.exp (C * ‖w‖)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact ((L ω).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _))

/-- **Joint cumulants are the mixed derivatives of the log-mgf**: for a bounded measurable family
`L` of linear forms on `E` under a probability measure, the joint cumulant of the variables
`L · (v i)`, `i ∈ s`, is the mixed derivative at `0` of `w ↦ log 𝔼[exp (L · w)]` along `v i`,
`i ∈ s` (in increasing order; the derivative is symmetric). -/
theorem jointCumulant_eq_iteratedFDeriv_log [LinearOrder ι] [IsProbabilityMeasure μ]
    (hL : AEStronglyMeasurable L μ) (hC : ∀ ω, ‖L ω‖ ≤ C) (v : ι → E) {s : Finset ι}
    (hs : s.Nonempty) :
    jointCumulant (fun i ω ↦ L ω (v i)) μ s =
      iteratedFDeriv ℝ #s (fun w ↦ Real.log (∫ ω, Real.exp (L ω w) ∂μ)) 0
        (v ∘ s.orderEmbOfFin rfl) := by
  set M : E → ℝ := fun w ↦ ∫ ω, Real.exp (L ω w) ∂μ with hMdef
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M := by
    have h := contDiff_integral_exp_mul hL hC (G := fun _ ↦ 1) aestronglyMeasurable_const
      (K := 1) (fun _ ↦ by simp)
    rwa [show (fun w ↦ ∫ ω, Real.exp (L ω w) * 1 ∂μ) = M by simp [hMdef]] at h
  have hpos (w : E) : 0 < M w := integral_exp_pos (integrable_exp_apply hL hC w)
  have hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w ↦ Real.log (M w) :=
    ContDiff.log hM fun w ↦ (hpos w).ne'
  have hMK : M = fun w ↦ Real.exp (Real.log (M w)) :=
    funext fun w ↦ (Real.exp_log (hpos w)).symm
  have hM0 : M 0 = 1 := by simp [hMdef]
  refine (jointCumulant_eq_of_forall_integral_prod_eq (κ := fun B ↦
    iteratedFDeriv ℝ #B (fun w ↦ Real.log (M w)) 0 (v ∘ B.orderEmbOfFin rfl)) hs
    fun t _ _ ↦ ?_).symm
  have hprod (ω : Ω) : ∏ j, L ω ((v ∘ t.orderEmbOfFin rfl) j) = ∏ i ∈ t, L ω (v i) := by
    rw [show ∏ i ∈ t, L ω (v i) = ∏ i ∈ univ.map (t.orderEmbOfFin rfl).toEmbedding, L ω (v i) by
      rw [map_orderEmbOfFin_univ], prod_map]
    rfl
  calc ∫ ω, ∏ i ∈ t, L ω (v i) ∂μ = ∫ ω, ∏ j, L ω ((v ∘ t.orderEmbOfFin rfl) j) ∂μ := by
        simp only [hprod]
    _ = iteratedFDeriv ℝ #t M 0 (v ∘ t.orderEmbOfFin rfl) :=
        integral_prod_eq_iteratedFDeriv hL hC _
    _ = iteratedFDeriv ℝ #t (fun w ↦ Real.exp (Real.log (M w))) 0 (v ∘ t.orderEmbOfFin rfl) := by
        rw [← hMK]
    _ = _ := by
        rw [iteratedFDeriv_exp_comp_eq_sum_finpartition hK.contDiffAt t
          (WithTop.coe_le_coe.2 le_top) v, hM0, Real.log_one, Real.exp_zero, one_mul]

/-- **Joint cumulants of `L · (v 0), …, L · (v (k - 1))` are the `k`-th derivative of the log-mgf**
at `0` along `v`. -/
theorem jointCumulant_eq_iteratedFDeriv_log_fin [IsProbabilityMeasure μ]
    (hL : AEStronglyMeasurable L μ) (hC : ∀ ω, ‖L ω‖ ≤ C) {k : ℕ} (hk : k ≠ 0) (v : Fin k → E) :
    jointCumulant (fun i ω ↦ L ω (v i)) μ univ =
      iteratedFDeriv ℝ k (fun w ↦ Real.log (∫ ω, Real.exp (L ω w) ∂μ)) 0 v := by
  have hk' : #(univ : Finset (Fin k)) = k := card_fin k
  have hid : ((univ : Finset (Fin k)).orderEmbOfFin hk' : Fin k → Fin k) = id :=
    (orderEmbOfFin_unique hk' (fun _ ↦ mem_univ _) strictMono_id).symm
  rw [jointCumulant_eq_iteratedFDeriv_log hL hC v (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩),
    ← iteratedFDeriv_comp_orderEmbOfFin (𝕜 := ℝ) v hk', hid, Function.comp_id]

/-- **Joint cumulants in coordinates**: for bounded measurable `X i`, `i ∈ s`, the joint cumulant
is the mixed derivative at `0` of `z ↦ log 𝔼[exp (∑_{i ∈ s} z i X i)]` along the coordinates of
`s`. -/
theorem jointCumulant_eq_iteratedFDeriv_log_sum [Fintype ι] [LinearOrder ι] [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {s : Finset ι} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hC : ∀ i ∈ s, ∀ ω, |X i ω| ≤ C) (hs : s.Nonempty) :
    jointCumulant X μ s =
      iteratedFDeriv ℝ #s (fun z : ι → ℝ ↦ Real.log (∫ ω, Real.exp (∑ i ∈ s, z i * X i ω) ∂μ)) 0
        (fun j ↦ Pi.single (s.orderEmbOfFin rfl j) 1) := by
  let L : Ω → (ι → ℝ) →L[ℝ] ℝ := fun ω ↦ ∑ i ∈ s, X i ω • ContinuousLinearMap.proj i
  have hLapp (ω : Ω) (z : ι → ℝ) : L ω z = ∑ i ∈ s, z i * X i ω := by
    simp [L, mul_comm]
  have hLm : AEStronglyMeasurable L μ :=
    Finset.aestronglyMeasurable_fun_sum s fun i hi ↦ (hX i hi).smul_const _
  have hLC (ω : Ω) : ‖L ω‖ ≤ #s * C := by
    have hC0 : 0 ≤ C := by
      obtain ⟨i, hi⟩ := hs
      exact (abs_nonneg _).trans (hC i hi ω)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    rw [hLapp, Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ s, |z i * X i ω| ≤ ∑ _i ∈ s, C * ‖z‖ := sum_le_sum fun i hi ↦ by
          rw [abs_mul, mul_comm, ← Real.norm_eq_abs (z i)]
          exact mul_le_mul (hC i hi ω) (norm_le_pi_norm z i) (norm_nonneg _) hC0
      _ = #s * C * ‖z‖ := by rw [sum_const, nsmul_eq_mul, mul_assoc]
  have hv (i : ι) (hi : i ∈ s) : X i = fun ω ↦ L ω (Pi.single i 1) := funext fun ω ↦ by
    rw [hLapp]
    simp [Pi.single_apply, hi]
  rw [jointCumulant_congr hv, jointCumulant_eq_iteratedFDeriv_log hLm hLC _ hs]
  simp only [hLapp]
  rfl

/-- **Cumulants of one variable are the derivatives of its cumulant-generating function**: for a
bounded measurable `X` under a probability measure and `k ≠ 0`, the joint cumulant of `k` copies of
`X` is `cgf^{(k)}(0)`. -/
theorem jointCumulant_const_eq_iteratedDeriv_cgf [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hC : ∀ ω, |X ω| ≤ C) {k : ℕ} (hk : k ≠ 0) :
    jointCumulant (fun _ : Fin k ↦ X) μ univ = iteratedDeriv k (cgf X μ) 0 := by
  let L : Ω → ℝ →L[ℝ] ℝ := fun ω ↦ X ω • ContinuousLinearMap.id ℝ ℝ
  have hLm : AEStronglyMeasurable L μ := hX.smul_const _
  have hLC (ω : Ω) : ‖L ω‖ ≤ C := by
    refine (norm_smul_le (X ω) (ContinuousLinearMap.id ℝ ℝ)).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC ω)
  have h := jointCumulant_eq_iteratedFDeriv_log_fin hLm hLC hk fun _ ↦ (1 : ℝ)
  have hL1 : (fun (_ : Fin k) ω ↦ L ω 1) = fun _ ↦ X := by
    funext _ ω
    simp [L]
  rw [hL1] at h
  rw [h, iteratedDeriv_eq_iteratedFDeriv]
  congr 2
  funext t
  simp [cgf, mgf, L, mul_comm]

end Derivative

end ProbabilityTheory
