/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepTheorem

/-!
# The reference laws of the operation `ℝ` and the iterated step

T. Bałaban, CMP 122 (1989) 175, (1.100)–(1.102). On a component `X_i` of the large-field region
the operation `ℝ′` replaces the law of the new field variables `V′` on the domain `Λ_i` by the
**reference law**
`δ_{G_i}(V′) χ(Λ_i) exp [-g_k⁻² A(ζ_i, U_{k,X_i}(V′ V_{Λ_i}))] / ∫ dV′ (the same)`, with
`χ(Λ_i) = χ(|(1/i) log V′(b)| < M₀ ε_k, b ∈ Λ_i)` (1.101) and `G_i` a graph in `Λ_i` fixing the
axial gauge; the operation preserves the integral (1.102). The island action
`S(V′) = g_k⁻² A(ζ_i, U_{k,X_i}(V′ V_{Λ_i}))` enters as data: its background `U_{k,X_i}` is the
localised minimiser of CMP 102b Theorem 1 (W94), and its exterior variables `V_{Λ_i}` are the
coarse field being resampled.

* `islandSlice ν Λ T`: the law `ν` on the links of `Λ ∖ T`, the unit on the other links (the delta
  `δ_T` of the gauge-fixing graph `T`, and the exterior, which the step places back);
* `referenceWeight Λ C S`: `χ(V′(b) ∈ C for b ∈ Λ) e^{-S(V′)}`; for `SU(n)` the set
  `C = argBall c` is `|(1/i) log V′(b)| < c`, (1.101), open for `c ≤ π` (`isOpen_argBall`);
* `referenceNormalizer`, `referenceLaw`: the normaliser `∫ (weight) d(slice)` and the normalised
  law;
* `referenceNormalizer_pos`, `referenceNormalizer_le_one`, `isProbabilityMeasure_referenceLaw`:
  **(h8) of [CA] Thm 4.33** for these laws. For `ν` positive on open sets, `C` open containing
  `1` and `S ≥ 0` measurable, the normaliser lies in `(0, 1]` and the reference law is a
  probability measure.
* `referenceStep`: the complete step `𝐑 𝐓` (`largeFieldStep`) with the outcomes `E_o` of the
  decompositions of unity (tests on the fine field), the block average `M` and, on outcome `o`,
  the resampling of the island `Λ_o` by its reference law. `referenceStep_apply_univ` (CMP 122
  (1.102), (h7), (h8), (h11)): if the outcomes partition the fine fields, it preserves the mass.
* `effectiveMeasure`: the iterated steps `ρ_m = (𝐑 𝐓)^k ρ_{m+k}` down a tower of levels;
  `effectiveMeasure_apply_univ` is clause (i-c) for it.

**Owed for Bałaban's step** (register rows W118-12): the outcomes of the physical decompositions
of unity (`largeFieldEvent` on the cubes of the step of the sets of
`GibbsMeasure.Model.LatticeGauge.LargeField.StepOutcomes`, CMP 119 (3.2), (3.3), (3.16); the
outcome of (3.2) is the factor `χ_{k+1}` of (2.17)–(2.18) one level down), the islands and
graphs of CMP 122 (1.100), and the island actions, which read W94's localised minimisers
`U_{k,X}`. The average over the `2^d d!` graphs in (1.100) only restores Euclidean invariance;
each graph gives a normalised law.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LatticeGauge.LargeField

/-! ### The cutoff of (1.101) -/

section ArgBall

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- **The cutoff of (1.101)**: the elements `V` of `SU(n)` with `|(1/i) log V| < c`. -/
def argBall (c : ℝ) : Set (Matrix.specialUnitaryGroup n ℂ) :=
  {g | ‖Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)‖ < c}

/-- A unitary matrix whose argument has norm `< π` is within `2` of `1`: an eigenvalue `-1` would
give the eigenvalue `π` of the argument. -/
theorem norm_sub_one_lt_two_of_norm_argSelfAdjoint_lt_pi {u : unitary (Matrix n n ℂ)}
    (hu : ‖Unitary.argSelfAdjoint u‖ < Real.pi) : ‖(u : Matrix n n ℂ) - 1‖ < 2 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim ((u : Matrix n n ℂ) - 1) 0, norm_zero]
    norm_num
  rw [← Unitary.spectrum_subset_slitPlane_iff_norm_lt_two u.2]
  intro z hz
  have hz1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hz
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun hπ ↦ ?_, fun h0 ↦ by simp [h0] at hz1⟩
  have hmem : ((Complex.arg z : ℝ) : ℂ) ∈
      spectrum ℂ ((Unitary.argSelfAdjoint u : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) := by
    rw [Unitary.argSelfAdjoint_coe,
      cfc_map_spectrum (fun w : ℂ ↦ (Complex.arg w : ℂ)) (u : Matrix n n ℂ)
        (hf := (Matrix.finite_spectrum _).continuousOn _)]
    exact ⟨z, hz, rfl⟩
  have h := spectrum.norm_le_norm_of_mem hmem
  rw [hπ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  exact (lt_irrefl _ (hu.trans_le' h))

/-- **The cutoff of (1.101) is open** for `c ≤ π`: inside it the argument is continuous. -/
theorem isOpen_argBall {c : ℝ} (hc : c ≤ Real.pi) : IsOpen (argBall (n := n) c) := by
  have he : argBall (n := n) c = Matrix.specialUnitaryGroup.toUnitary ⁻¹'
      (Metric.ball (1 : unitary (Matrix n n ℂ)) 2 ∩
        Unitary.argSelfAdjoint ⁻¹' {x | ‖x‖ < c}) := by
    refine Set.ext fun g ↦ ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    change dist (Matrix.specialUnitaryGroup.toUnitary g) 1 < 2
    rw [Subtype.dist_eq, dist_eq_norm]
    exact norm_sub_one_lt_two_of_norm_argSelfAdjoint_lt_pi (lt_of_lt_of_le h hc)
  have hopen : IsOpen {x : selfAdjoint (Matrix n n ℂ) | ‖x‖ < c} :=
    isOpen_lt continuous_norm continuous_const
  have h1 : IsOpen (Metric.ball (1 : unitary (Matrix n n ℂ)) 2 ∩
      Unitary.argSelfAdjoint ⁻¹' {x : selfAdjoint (Matrix n n ℂ) | ‖x‖ < c}) :=
    Unitary.continuousOn_argSelfAdjoint.isOpen_inter_preimage Metric.isOpen_ball hopen
  rw [he]
  exact h1.preimage Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous

/-- The unit lies in the cutoff of (1.101) for `c > 0`. -/
theorem one_mem_argBall {c : ℝ} (hc : 0 < c) :
    (1 : Matrix.specialUnitaryGroup n ℂ) ∈ argBall c := by
  simp [argBall, hc]

end ArgBall

/-! ### The reference law of an island -/

section Reference

variable {G : Type*} [One G] [MeasurableSpace G] {K : Type*} [Fintype K] [DecidableEq K]

/-- The factor of the island slice at the link `b`: `ν` on the links of `Λ ∖ T`, the unit
elsewhere. -/
noncomputable def sliceFactor (ν : Measure G) (Λ T : Finset K) (b : K) : Measure G :=
  if b ∈ Λ ∧ b ∉ T then ν else Measure.dirac 1

instance (ν : Measure G) [IsProbabilityMeasure ν] (Λ T : Finset K) (b : K) :
    IsProbabilityMeasure (sliceFactor ν Λ T b) := by
  unfold sliceFactor
  split_ifs <;> infer_instance

/-- **The island slice** (CMP 122 (1989) 175, (1.100)): the law `ν` on the links of the island
`Λ` off the gauge-fixing graph `T`, the unit on `T` (the delta `δ_T`) and off the island. -/
noncomputable def islandSlice (ν : Measure G) (Λ T : Finset K) : Measure (K → G) :=
  Measure.pi (sliceFactor ν Λ T)

instance (ν : Measure G) [IsProbabilityMeasure ν] (Λ T : Finset K) :
    IsProbabilityMeasure (islandSlice ν Λ T) := by
  unfold islandSlice
  infer_instance

/-- **The reference weight** (CMP 122 (1989) 175, (1.100)–(1.101)): `χ(V′(b) ∈ C, b ∈ Λ)` times
`e^{-S(V′)}`, `S` the island action. -/
noncomputable def referenceWeight (Λ : Finset K) (C : Set G) (S : (K → G) → ℝ) (ξ : K → G) :
    ℝ≥0∞ :=
  {ξ : K → G | ∀ b ∈ Λ, ξ b ∈ C}.indicator (fun ξ ↦ ENNReal.ofReal (Real.exp (-S ξ))) ξ

/-- **The normaliser of the reference law**: the integral of the reference weight over the
island slice. -/
noncomputable def referenceNormalizer (ν : Measure G) (Λ T : Finset K) (C : Set G)
    (S : (K → G) → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, referenceWeight Λ C S ξ ∂islandSlice ν Λ T

/-- **The reference law** (CMP 122 (1989) 175, (1.100)): the reference weight on the island slice,
normalised. -/
noncomputable def referenceLaw (ν : Measure G) (Λ T : Finset K) (C : Set G) (S : (K → G) → ℝ) :
    Measure (K → G) :=
  (referenceNormalizer ν Λ T C S)⁻¹ • (islandSlice ν Λ T).withDensity (referenceWeight Λ C S)

omit [One G] [MeasurableSpace G] [Fintype K] [DecidableEq K] in
theorem referenceWeight_le_one {Λ : Finset K} {C : Set G} {S : (K → G) → ℝ}
    (hS : ∀ ξ, 0 ≤ S ξ) (ξ : K → G) : referenceWeight Λ C S ξ ≤ 1 := by
  unfold referenceWeight
  rcases em (ξ ∈ {ξ : K → G | ∀ b ∈ Λ, ξ b ∈ C}) with h | h
  · rw [indicator_of_mem h, ENNReal.ofReal_le_one]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hS ξ))
  · rw [indicator_of_notMem h]
    exact zero_le_one

/-- **The normaliser is at most `1`** for a nonnegative island action and a probability law. -/
theorem referenceNormalizer_le_one (ν : Measure G) [IsProbabilityMeasure ν] (Λ T : Finset K)
    (C : Set G) {S : (K → G) → ℝ} (hS : ∀ ξ, 0 ≤ S ξ) : referenceNormalizer ν Λ T C S ≤ 1 :=
  (lintegral_mono (referenceWeight_le_one hS)).trans_eq (by simp)

omit [One G] [Fintype K] [DecidableEq K] in
/-- The cutoff set `{V′(b) ∈ C, b ∈ Λ}` of an open `C` is measurable. -/
theorem measurableSet_islandCutoff [TopologicalSpace G] [OpensMeasurableSpace G] (Λ : Finset K)
    {C : Set G} (hC : IsOpen C) : MeasurableSet {ξ : K → G | ∀ b ∈ Λ, ξ b ∈ C} := by
  have : {ξ : K → G | ∀ b ∈ Λ, ξ b ∈ C} = ⋂ b ∈ Λ, (fun ξ : K → G ↦ ξ b) ⁻¹' C := by
    ext ξ
    simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun b _ ↦ hC.measurableSet.preimage (measurable_pi_apply b)

omit [One G] [Fintype K] [DecidableEq K] in
theorem measurable_referenceWeight [TopologicalSpace G] [OpensMeasurableSpace G]
    {Λ : Finset K} {C : Set G} (hC : IsOpen C) {S : (K → G) → ℝ} (hSm : Measurable S) :
    Measurable (referenceWeight Λ C S) :=
  Measurable.indicator (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hSm.neg))
    (measurableSet_islandCutoff Λ hC)

/-- **The normaliser is positive** for `ν` positive on open sets and `C` an open set containing
`1`: the reference weight is positive on the island slice of `{V′(b) ∈ C, b ∈ Λ}`, which has
positive measure. -/
theorem referenceNormalizer_pos [TopologicalSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] (Λ T : Finset K) {C : Set G}
    (hC : IsOpen C) (h1 : (1 : G) ∈ C) {S : (K → G) → ℝ} (hSm : Measurable S) :
    0 < referenceNormalizer ν Λ T C S := by
  unfold referenceNormalizer
  rw [lintegral_pos_iff_support (measurable_referenceWeight hC hSm)]
  have hsupp : (Set.univ : Set K).pi (fun b ↦ if b ∈ Λ then C else Set.univ) ⊆
      Function.support (referenceWeight Λ C S) := by
    intro ξ hξ
    have hmem : ξ ∈ {ξ : K → G | ∀ b ∈ Λ, ξ b ∈ C} := fun b hb ↦ by
      simpa [hb] using hξ b (mem_univ b)
    simp only [Function.mem_support, referenceWeight, indicator_of_mem hmem]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  unfold islandSlice
  rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro b _
  unfold sliceFactor
  by_cases hb : b ∈ Λ ∧ b ∉ T
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hb.1)]
    exact (hC.measure_pos ν ⟨1, h1⟩).ne'
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    split_ifs
    · rw [Measure.dirac_apply_of_mem h1]
      exact one_ne_zero
    · rw [measure_univ]
      exact one_ne_zero

/-- **(h8) for the reference laws** ([CA] Thm 4.33 (h8); CMP 122 (1989) 175, (1.100)): for `ν` a
probability law positive on open sets, `C` an open set containing `1` and a measurable
nonnegative island action, the reference law is a probability measure. -/
theorem isProbabilityMeasure_referenceLaw [TopologicalSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] (Λ T : Finset K) {C : Set G}
    (hC : IsOpen C) (h1 : (1 : G) ∈ C) {S : (K → G) → ℝ} (hSm : Measurable S)
    (hS : ∀ ξ, 0 ≤ S ξ) : IsProbabilityMeasure (referenceLaw ν Λ T C S) := by
  constructor
  rw [referenceLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (referenceNormalizer_pos ν Λ T hC h1 hSm).ne'
    ((referenceNormalizer_le_one ν Λ T C hS).trans_lt ENNReal.one_lt_top).ne

end Reference

/-! ### The step with the reference laws -/

section Step

variable {G : Type*} [One G] [MeasurableSpace G] {K : Type*} [Fintype K] [DecidableEq K]
  {Y O : Type*} [MeasurableSpace Y]

/-- **The placement of the island variables**: the coarse field `x` with its links in `Λ` replaced
by those of `ξ`. -/
def islandPlace (Λ : Finset K) (x ξ : K → G) : K → G :=
  fun b ↦ if b ∈ Λ then ξ b else x b

omit [One G] [Fintype K] in
theorem measurable_islandPlace (Λ : Finset K) :
    Measurable (Function.uncurry (islandPlace (G := G) Λ)) := by
  refine Measurable.of_eval fun b ↦ ?_
  by_cases hb : b ∈ Λ
  · simp only [Function.uncurry, islandPlace, hb, ↓reduceIte]
    exact (measurable_pi_apply b).comp measurable_snd
  · simp only [Function.uncurry, islandPlace, hb, ↓reduceIte]
    exact (measurable_pi_apply b).comp measurable_fst

omit [One G] [Fintype K] [DecidableEq K] in
/-- Joint measurability of the reference weight for a measurable cutoff. -/
theorem measurable_referenceWeight_uncurry_of_measurableSet
    {Λ : Finset K} {C : Set G} (hC : MeasurableSet C)
    {S : (K → G) → (K → G) → ℝ} (hS : Measurable (Function.uncurry S)) :
    Measurable (Function.uncurry fun x ξ ↦ referenceWeight Λ C (S x) ξ) := by
  classical
  have hcut : MeasurableSet {ξ : K → G | ∀ b ∈ Λ, ξ b ∈ C} := by
    have he : {ξ : K → G | ∀ b ∈ Λ, ξ b ∈ C} =
        ⋂ b ∈ Λ, (fun ξ : K → G ↦ ξ b) ⁻¹' C := by ext ξ; simp
    rw [he]
    exact Finset.measurableSet_biInter _ fun b _ ↦ hC.preimage (measurable_pi_apply b)
  exact Measurable.indicator
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hS.neg))
    (hcut.preimage measurable_snd)

/-- Joint measurability of a reference density with a measurable cutoff. -/
theorem measurable_referenceWeight_div_of_measurableSet
    (ν : Measure G) {Λ T : Finset K} [SFinite (islandSlice ν Λ T)] {C : Set G}
    (hC : MeasurableSet C) {S : (K → G) → (K → G) → ℝ}
    (hS : Measurable (Function.uncurry S)) :
    Measurable (Function.uncurry fun x ξ ↦
      referenceWeight Λ C (S x) ξ / referenceNormalizer ν Λ T C (S x)) := by
  have hw := measurable_referenceWeight_uncurry_of_measurableSet (Λ := Λ) hC hS
  exact hw.div (hw.lintegral_prod_right.comp measurable_fst)

/-- A positive finite reference normalizer gives unit fibre mass, regardless of the sign
of the action. -/
theorem lintegral_referenceWeight_div_of_normalizer
    (ν : Measure G) (Λ T : Finset K) (C : Set G)
    (S : (K → G) → ℝ) (hZ0 : referenceNormalizer ν Λ T C S ≠ 0)
    (hZt : referenceNormalizer ν Λ T C S ≠ ∞) :
    (∫⁻ ξ, referenceWeight Λ C S ξ / referenceNormalizer ν Λ T C S
      ∂islandSlice ν Λ T) = 1 := by
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0)]
  exact ENNReal.inv_mul_cancel hZ0 hZt

omit [One G] [Fintype K] [DecidableEq K] in
/-- Joint measurability of the reference weight, including its exterior field argument. -/
theorem measurable_referenceWeight_uncurry [TopologicalSpace G] [OpensMeasurableSpace G]
    {Λ : Finset K} {C : Set G} (hC : IsOpen C)
    {S : (K → G) → (K → G) → ℝ} (hS : Measurable (Function.uncurry S)) :
    Measurable (Function.uncurry fun x ξ ↦ referenceWeight Λ C (S x) ξ) :=
  measurable_referenceWeight_uncurry_of_measurableSet hC.measurableSet hS

/-- The normalized reference density is jointly measurable in both fields. -/
theorem measurable_referenceWeight_div [TopologicalSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] {Λ T : Finset K} {C : Set G} (hC : IsOpen C)
    {S : (K → G) → (K → G) → ℝ} (hS : Measurable (Function.uncurry S)) :
    Measurable (Function.uncurry fun x ξ ↦
      referenceWeight Λ C (S x) ξ / referenceNormalizer ν Λ T C (S x)) :=
  measurable_referenceWeight_div_of_measurableSet ν hC.measurableSet hS

/-- Unit fibre mass for the reference density of a measurable nonnegative island action. -/
theorem lintegral_referenceWeight_div [TopologicalSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] (Λ T : Finset K)
    {C : Set G} (hC : IsOpen C) (h1 : (1 : G) ∈ C) {S : (K → G) → ℝ}
    (hSm : Measurable S) (hS : ∀ ξ, 0 ≤ S ξ) :
    (∫⁻ ξ, referenceWeight Λ C S ξ / referenceNormalizer ν Λ T C S
      ∂islandSlice ν Λ T) = 1 :=
  lintegral_referenceWeight_div_of_normalizer ν Λ T C S
    (referenceNormalizer_pos ν Λ T hC h1 hSm).ne'
    ((referenceNormalizer_le_one ν Λ T C hS).trans_lt ENNReal.one_lt_top).ne

/-- **The complete step with the reference laws** (CMP 119 (1988) 243, (0.1); CMP 122 (1989) 175,
(1.100)): the split by the outcomes `E_o` of the decompositions of unity (tests on the fine
field), the block average `M`, and on outcome `o` the resampling of the island `Λ_o`
(gauge-fixing graph `T_o`) by the reference law of the island action `S_o x`, `x` the coarse
field. -/
noncomputable def referenceStep (ν : Measure G) [IsProbabilityMeasure ν] (M : Y → (K → G))
    (os : Finset O) (E : O → Set Y) (Λ T : O → Finset K) (C : Set G)
    (S : O → (K → G) → (K → G) → ℝ) (μ : Measure Y) : Measure (K → G) :=
  largeFieldStep M os E (fun o ↦ islandSlice ν (Λ o) (T o))
    (fun o x ξ ↦ referenceWeight (Λ o) C (S o x) ξ / referenceNormalizer ν (Λ o) (T o) C (S o x))
    (fun o ↦ islandPlace (Λ o)) μ

/-- **The step preserves the mass** (CMP 122 (1989) 175, (1.102); [CA] Thm 4.33 (h7), (h8),
(h11)): for a measurable block average, outcomes partitioning the fine fields, `ν` a probability
law positive on open sets, `C` an open set containing `1` and measurable nonnegative island
actions, `(𝐑 𝐓 μ)(univ) = μ(univ)`. -/
theorem referenceStep_apply_univ [TopologicalSpace G] [OpensMeasurableSpace G] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] {M : Y → (K → G)} (hM : Measurable M)
    {os : Finset O} {E : O → Set Y} (hE : ∀ o ∈ os, MeasurableSet (E o))
    (hdisj : (os : Set O).PairwiseDisjoint E) (hcover : ∀ y, ∃ o ∈ os, y ∈ E o)
    (Λ T : O → Finset K) {C : Set G} (hC : IsOpen C) (h1 : (1 : G) ∈ C)
    {S : O → (K → G) → (K → G) → ℝ} (hSm : ∀ o, Measurable (Function.uncurry (S o)))
    (hS : ∀ o x ξ, 0 ≤ S o x ξ) (μ : Measure Y) :
    referenceStep ν M os E Λ T C S μ univ = μ univ := by
  have hw (o : O) : Measurable (Function.uncurry fun x ξ ↦ referenceWeight (Λ o) C (S o x) ξ) := by
    have he : (Function.uncurry fun x ξ ↦ referenceWeight (Λ o) C (S o x) ξ) =
        (Prod.snd ⁻¹' {ξ : K → G | ∀ b ∈ Λ o, ξ b ∈ C}).indicator
          (fun p ↦ ENNReal.ofReal (Real.exp (-Function.uncurry (S o) p))) := by
      funext p
      rfl
    rw [he]
    exact Measurable.indicator (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (hSm o).neg))
      ((measurableSet_islandCutoff (Λ o) hC).preimage measurable_snd)
  have hSx (o : O) (x : K → G) : Measurable (S o x) :=
    (hSm o).comp (measurable_const.prodMk measurable_id)
  refine largeFieldStep_apply_univ hM hE hdisj hcover _ (fun o ↦ ?_)
    (fun o ↦ measurable_islandPlace (Λ o)) (fun o _ x ↦ ?_) μ
  · exact (hw o).div ((hw o).lintegral_prod_right.comp measurable_fst)
  · have hZ0 := (referenceNormalizer_pos ν (Λ o) (T o) hC h1 (hSx o x)).ne'
    have hZt := ((referenceNormalizer_le_one ν (Λ o) (T o) C (hS o x)).trans_lt
      ENNReal.one_lt_top).ne
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0)]
    exact ENNReal.inv_mul_cancel hZ0 hZt

end Step

/-! ### The iterated steps and the effective action -/

section Iterate

variable {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)]

/-- **The effective measures down a tower of levels**: for steps `step j` from level `j + 1` to
level `j` (`𝐑 𝐓`), `effectiveMeasure step m k ρ = step_m (step_{m+1} (⋯ step_{m+k-1} ρ))`, the
measure of level `m` obtained from a measure `ρ` of level `m + k` (CMP 119 (1988) 243, (0.1)–(0.2),
`ρ_m = (𝐑 𝐓)^k ρ_{m+k}`). -/
noncomputable def effectiveMeasure (step : ∀ j, Measure (Y (j + 1)) → Measure (Y j)) (m : ℕ) :
    (k : ℕ) → Measure (Y (m + k)) → Measure (Y m)
  | 0 => id
  | k + 1 => fun μ ↦ effectiveMeasure step m k (step (m + k) μ)

/-- **Clause (i-c) for the effective measures**: if every step preserves the mass, so do the
iterated steps. -/
theorem effectiveMeasure_apply_univ {step : ∀ j, Measure (Y (j + 1)) → Measure (Y j)}
    (hstep : ∀ j μ, step j μ univ = μ univ) (m : ℕ) :
    ∀ (k : ℕ) (μ : Measure (Y (m + k))), effectiveMeasure step m k μ univ = μ univ
  | 0, _ => rfl
  | k + 1, μ => (effectiveMeasure_apply_univ hstep m k _).trans (hstep _ μ)

/-- **The effective action** of level `m` (the action of the construction `𝒮₀` of CMP 119 on the
whole lattice, [CA] I L9788, with the remainders of `𝐑` merged as on CMP 119 p. 271): the
log-density of the effective measure of level `m` with respect to the reference measure `λ_m`
(the product Haar measure of the fields of level `m`). -/
noncomputable def effectiveAction (step : ∀ j, Measure (Y (j + 1)) → Measure (Y j))
    (lam : ∀ j, Measure (Y j)) (m k : ℕ) (ρ : Measure (Y (m + k))) (V : Y m) : EReal :=
  ENNReal.log ((effectiveMeasure step m k ρ).rnDeriv (lam m) V)

end Iterate

end LatticeGauge.LargeField
