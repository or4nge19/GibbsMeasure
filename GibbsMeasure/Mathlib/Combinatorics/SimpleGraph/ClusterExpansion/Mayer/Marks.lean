/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Product bounds for the Mayer weights from ordinary and heavy marks

The variables `ω x` of a configuration are indexed by sites `x : V`, each with an *ordinary* set
`O x`; a site is *heavy* when `ω x ∉ O x`. Let terms `f t` read the sites `S t`, and suppose

* (ordinary) `‖f t‖ ≤ ε t` whenever all the sites of `S t` are ordinary;
* (heavy) for every family `C` of terms and every set `H` of sites read by `C`, the integral of
  `∏_{t ∈ C, S t ∩ H ≠ ∅} ‖f t‖` over the event that the sites of `H` are heavy and the other sites
  read by `C` ordinary is at most `θ ^ #H`;
* every site is read by at most `k` terms of `C`.

Then `‖∫ ∏_{t ∈ C} f t‖ ≤ ∏_{t ∈ C} (1 + √θ) ^ #S t (ε t + θ ^ (1 / (2k)) #S t)`
(`MeasureTheory.norm_integral_prod_le_marks`), with no pointwise bound on any factor; the products
are integrable (`MeasureTheory.integrable_prod_of_marks`). The heavy smallness `θ` is spread over
the at most `k` terms reading a heavy site (`MeasureTheory.sum_marks_le`, the combinatorial part).
This is the product bound consumed by `SimpleGraph.norm_integral_mayerActivity_le`.

The event of the marks `H` among the sites `W` is
`(H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O`; for each configuration
exactly one of these events, `H = {x ∈ W | ω x ∉ O x}`, occurs
(`MeasureTheory.sum_indicator_marks_eq`).

## Provenance

Ported from scottnarmstrong/balaban-lean `ed64dadd`, `Balaban/Polymer/MarkBound.lean`. The
origin's predicate `MarkEvent O W H` is the set `H.pi (O ·)ᶜ ∩ (W \ H).pi O` and its heavy
hypothesis is a set integral; the product measure `Measure.pi μ` of the origin is generalized to
an arbitrary measure on the configurations (no product structure is used), and the sites need
not be finite. `sum_markEvent_indicator` ↦ `sum_indicator_marks_eq`.
-/

@[expose] public section

noncomputable section

open Finset

namespace MeasureTheory

section Comb

variable {T V : Type*} [DecidableEq V]

/-- **The combinatorial part of the marks bound**: for `0 < θ ≤ 1`, `a = θ ^ (1 / (2k))` and
every site read by at most `k` terms of `C`, the sum
`∑_{H ⊆ ⋃_{t ∈ C} S t} θ ^ #H ∏_{t ∈ C, S t ∩ H = ∅} ε t` is at most
`∏_{t ∈ C} (1 + √θ) ^ #S t (ε t + a #S t)`. -/
theorem sum_marks_le (C : Finset T) (S : T → Finset V) (ε : T → ℝ) (hε : ∀ t, 0 ≤ ε t)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hmult : ∀ x, #(C.filter fun t => x ∈ S t) ≤ k) :
    ∑ H ∈ (C.biUnion S).powerset, θ ^ #H * ∏ t ∈ C with Disjoint (S t) H, ε t ≤
      ∏ t ∈ C, ((1 + Real.sqrt θ) ^ #(S t) *
        (ε t + θ ^ ((1 : ℝ) / (2 * k)) * #(S t))) := by
  classical
  set a : ℝ := θ ^ ((1 : ℝ) / (2 * k)) with ha
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ha0 : 0 < a := Real.rpow_pos_of_pos hθ0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one hθ0.le hθ1 (by positivity)
  have hak : a ^ k = Real.sqrt θ := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le, Real.sqrt_eq_rpow]
    congr 1; field_simp
  have hs0 : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ0
  have hεa : ∀ t, 0 ≤ ε t + a * #(S t) := fun t =>
    add_nonneg (hε t) (mul_nonneg ha0.le (Nat.cast_nonneg _))
  -- the bound for one set `H`
  have hH : ∀ H : Finset V, θ ^ #H * ∏ t ∈ C with Disjoint (S t) H, ε t ≤
      Real.sqrt θ ^ #H * ∏ t ∈ C, (ε t + a * #(S t)) := by
    intro H
    have hpt : ∀ t ∈ C, (if Disjoint (S t) H then ε t else 1) ≤
        (ε t + a * #(S t)) * (if Disjoint (S t) H then 1 else a⁻¹) := by
      intro t _
      split_ifs with hd
      · simp only [mul_one]
        nlinarith [hε t, ha0.le, (Nat.cast_nonneg #(S t) : (0 : ℝ) ≤ _)]
      · have hne : (S t).Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          exact hd (h0 ▸ Finset.disjoint_empty_left H)
        have hc : (1 : ℝ) ≤ #(S t) := by exact_mod_cast hne.card_pos
        have hca : a * (#(S t) * a⁻¹) = #(S t) := by field_simp
        rw [add_mul, mul_assoc, hca]
        nlinarith [mul_nonneg (hε t) (inv_nonneg.2 ha0.le)]
    have h1 : ∏ t ∈ C with Disjoint (S t) H, ε t =
        ∏ t ∈ C, (if Disjoint (S t) H then ε t else 1) := by
      rw [prod_ite, prod_const_one, mul_one]
    have h2 : ∏ t ∈ C, (if Disjoint (S t) H then ε t else 1) ≤
        ∏ t ∈ C, ((ε t + a * #(S t)) * (if Disjoint (S t) H then 1 else a⁻¹)) :=
      prod_le_prod₀ (fun t _ => by split_ifs <;> [exact hε t; exact zero_le_one]) hpt
    have hcard : #(C.filter fun t => ¬ Disjoint (S t) H) ≤ k * #H := by
      have hsub : C.filter (fun t => ¬ Disjoint (S t) H) ⊆
          H.biUnion (fun x => C.filter (fun t => x ∈ S t)) := by
        intro t ht
        rw [mem_filter, Finset.not_disjoint_iff] at ht
        obtain ⟨htC, x, hxS, hxH⟩ := ht
        exact mem_biUnion.2 ⟨x, hxH, mem_filter.2 ⟨htC, hxS⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ x ∈ H, #(C.filter fun t => x ∈ S t) ≤ ∑ _x ∈ H, k :=
            sum_le_sum fun x _ => hmult x
        _ = k * #H := by rw [sum_const, smul_eq_mul, mul_comm]
    have h3 : ∏ t ∈ C, (if Disjoint (S t) H then (1 : ℝ) else a⁻¹) ≤ (a⁻¹) ^ (k * #H) := by
      rw [prod_ite, prod_const_one, one_mul, prod_const]
      exact pow_le_pow_right₀ ((one_le_inv₀ ha0).2 ha1) hcard
    have h4 : θ ^ #H * (a⁻¹) ^ (k * #H) = Real.sqrt θ ^ #H := by
      rw [pow_mul, inv_pow, hak, show θ ^ #H = Real.sqrt θ ^ #H * Real.sqrt θ ^ #H by
        rw [← mul_pow, Real.mul_self_sqrt hθ0.le]]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, mul_one]
    rw [h1]
    calc θ ^ #H * ∏ t ∈ C, (if Disjoint (S t) H then ε t else 1)
        ≤ θ ^ #H * ∏ t ∈ C, ((ε t + a * #(S t)) * (if Disjoint (S t) H then 1 else a⁻¹)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = θ ^ #H * (∏ t ∈ C, (if Disjoint (S t) H then (1 : ℝ) else a⁻¹)) *
            ∏ t ∈ C, (ε t + a * #(S t)) := by
          rw [prod_mul_distrib, mul_comm (∏ t ∈ C, (ε t + a * #(S t))), ← mul_assoc]
      _ ≤ θ ^ #H * (a⁻¹) ^ (k * #H) * ∏ t ∈ C, (ε t + a * #(S t)) := by
          gcongr
          exact prod_nonneg fun t _ => hεa t
      _ = Real.sqrt θ ^ #H * ∏ t ∈ C, (ε t + a * #(S t)) := by rw [h4]
  have hsum : ∑ H ∈ (C.biUnion S).powerset, Real.sqrt θ ^ #H =
      (1 + Real.sqrt θ) ^ #(C.biUnion S) := by
    have := prod_one_add (f := fun _ : V => Real.sqrt θ) (C.biUnion S)
    simp only [prod_const] at this
    rw [← this]
  calc ∑ H ∈ (C.biUnion S).powerset, θ ^ #H * ∏ t ∈ C with Disjoint (S t) H, ε t
      ≤ ∑ H ∈ (C.biUnion S).powerset, Real.sqrt θ ^ #H * ∏ t ∈ C, (ε t + a * #(S t)) :=
        sum_le_sum fun H _ => hH H
    _ = (1 + Real.sqrt θ) ^ #(C.biUnion S) * ∏ t ∈ C, (ε t + a * #(S t)) := by
        rw [← sum_mul, hsum]
    _ ≤ (1 + Real.sqrt θ) ^ (∑ t ∈ C, #(S t)) * ∏ t ∈ C, (ε t + a * #(S t)) := by
        gcongr
        · exact prod_nonneg fun t _ => hεa t
        · linarith
        · exact card_biUnion_le
    _ = ∏ t ∈ C, ((1 + Real.sqrt θ) ^ #(S t) * (ε t + a * #(S t))) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]

end Comb

section Measure

variable {V : Type*} [DecidableEq V] {Ω : V → Type*} [∀ x, MeasurableSpace (Ω x)]
  {T : Type*}

theorem measurableSet_marks {O : ∀ x, Set (Ω x)} (hO : ∀ x, MeasurableSet (O x))
    (W H : Finset V) :
    MeasurableSet ((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O) :=
  (MeasurableSet.pi H.countable_toSet fun x _ => (hO x).compl).inter
    (MeasurableSet.pi (W \ H).countable_toSet fun x _ => hO x)

omit [∀ x, MeasurableSpace (Ω x)] in
/-- Every configuration lies in exactly one of the events of the marks `H ⊆ W`: the one of its
heavy sites. -/
theorem sum_indicator_marks_eq {M : Type*} [AddCommMonoid M] (O : ∀ x, Set (Ω x)) (W : Finset V)
    (g : (∀ x, Ω x) → M) (ω : ∀ x, Ω x) :
    ∑ H ∈ W.powerset,
      ((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O).indicator g ω =
        g ω := by
  classical
  set H₀ := W.filter fun x => ω x ∉ O x
  have hmem : ∀ H ∈ W.powerset, ω ∈ (H : Set V).pi (fun x => (O x)ᶜ) ∩
      ((W \ H : Finset V) : Set V).pi O ↔ H = H₀ := by
    intro H hH
    rw [mem_powerset] at hH
    simp only [Set.mem_inter_iff, Set.mem_pi, mem_coe, Set.mem_compl_iff, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      simp only [H₀, mem_filter]
      exact ⟨fun hx => ⟨hH hx, h1 x hx⟩, fun hx => by_contra fun hxH => hx.2 (h2 x ⟨hx.1, hxH⟩)⟩
    · rintro rfl
      exact ⟨fun x hx => (mem_filter.1 hx).2, fun x hx => by
        by_contra hxO
        exact hx.2 (mem_filter.2 ⟨hx.1, hxO⟩)⟩
  rw [sum_eq_single H₀ (fun H hH hne => Set.indicator_of_notMem
      (fun h => hne ((hmem H hH).1 h)) _)
    (fun h => absurd (mem_powerset.2 (filter_subset _ _)) h),
    Set.indicator_of_mem ((hmem H₀ (mem_powerset.2 (filter_subset _ _))).2 rfl)]

omit [∀ x, MeasurableSpace (Ω x)] in
/-- On the event of the marks `H`, the product of the terms is at most the product of the
ordinary bounds of the terms not reading `H` times the product of the terms reading `H`. -/
theorem enorm_indicator_prod_le_marks (O : ∀ x, Set (Ω x)) (S : T → Finset V)
    (f : T → (∀ x, Ω x) → ℂ) (C : Finset T) (ε : T → ℝ) (hε0 : ∀ t, 0 ≤ ε t)
    (hord : ∀ t ω, (∀ x ∈ S t, ω x ∈ O x) → ‖f t ω‖ ≤ ε t) (H : Finset V) (ω : ∀ x, Ω x) :
    ‖((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((C.biUnion S \ H : Finset V) : Set V).pi O).indicator
        (fun ω => ∏ t ∈ C, f t ω) ω‖ₑ ≤
      ENNReal.ofReal (∏ t ∈ C with Disjoint (S t) H, ε t) *
        ((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((C.biUnion S \ H : Finset V) : Set V).pi O).indicator
          (fun ω => ∏ t ∈ C with ¬ Disjoint (S t) H, ‖f t ω‖ₑ) ω := by
  classical
  by_cases hm : ω ∈ (H : Set V).pi (fun x => (O x)ᶜ) ∩ ((C.biUnion S \ H : Finset V) : Set V).pi O
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    have henorm : ‖∏ t ∈ C, f t ω‖ₑ = ∏ t ∈ C, ‖f t ω‖ₑ := by
      rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _]
      simp only [ofReal_norm]
    rw [henorm, ← prod_filter_mul_prod_filter_not C fun t => Disjoint (S t) H]
    refine mul_le_mul' ?_ le_rfl
    rw [ENNReal.ofReal_prod_of_nonneg fun t _ => hε0 t]
    refine prod_le_prod fun t ht => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (hord t ω fun x hx => ?_)
    obtain ⟨htC, hdisj⟩ := mem_filter.1 ht
    refine hm.2 x (mem_coe.2 (mem_sdiff.2 ⟨mem_biUnion.2 ⟨t, htC, hx⟩, fun hxH => ?_⟩))
    exact Finset.disjoint_left.1 hdisj hx hxH
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, eNorm_zero]
    exact zero_le

variable (ν : Measure (∀ x, Ω x))

/-- **Integrability from ordinary and heavy marks.** -/
theorem integrable_prod_of_marks (O : ∀ x, Set (Ω x)) (hO : ∀ x, MeasurableSet (O x))
    (S : T → Finset V) (f : T → (∀ x, Ω x) → ℂ) (hfm : ∀ t, Measurable (f t)) (C : Finset T)
    (ε : T → ℝ) (hε0 : ∀ t, 0 ≤ ε t)
    (hord : ∀ t ω, (∀ x ∈ S t, ω x ∈ O x) → ‖f t ω‖ ≤ ε t) {θ : ℝ}
    (hheavy : ∀ H ⊆ C.biUnion S, ∫⁻ ω in (H : Set V).pi (fun x => (O x)ᶜ) ∩
        ((C.biUnion S \ H : Finset V) : Set V).pi O,
        ∏ t ∈ C with ¬ Disjoint (S t) H, ‖f t ω‖ₑ ∂ν ≤ ENNReal.ofReal (θ ^ #H)) :
    Integrable (fun ω => ∏ t ∈ C, f t ω) ν := by
  classical
  set W := C.biUnion S
  have hFm : Measurable fun ω => ∏ t ∈ C, f t ω := Finset.measurable_prod _ fun t _ => hfm t
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpt : ∀ ω, ‖∏ t ∈ C, f t ω‖ₑ ≤ ∑ H ∈ W.powerset,
      ‖((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O).indicator
        (fun ω => ∏ t ∈ C, f t ω) ω‖ₑ := fun ω => by
    conv_lhs => rw [← sum_indicator_marks_eq O W (fun ω => ∏ t ∈ C, f t ω) ω]
    exact eNorm_sum_le _ _
  have hm : ∀ H : Finset V, Measurable fun ω =>
      ‖((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O).indicator
        (fun ω => ∏ t ∈ C, f t ω) ω‖ₑ := fun H =>
    (hFm.indicator (measurableSet_marks hO W H)).eNorm
  calc ∫⁻ ω, ‖∏ t ∈ C, f t ω‖ₑ ∂ν
      ≤ ∫⁻ ω, ∑ H ∈ W.powerset,
          ‖((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O).indicator
            (fun ω => ∏ t ∈ C, f t ω) ω‖ₑ ∂ν := lintegral_mono hpt
    _ = ∑ H ∈ W.powerset, ∫⁻ ω,
          ‖((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O).indicator
            (fun ω => ∏ t ∈ C, f t ω) ω‖ₑ ∂ν := lintegral_finsetSum _ fun H _ => hm H
    _ ≤ ∑ H ∈ W.powerset, ENNReal.ofReal (∏ t ∈ C with Disjoint (S t) H, ε t) *
          ENNReal.ofReal (θ ^ #H) := sum_le_sum fun H hH => by
        refine (lintegral_mono fun ω =>
          enorm_indicator_prod_le_marks O S f C ε hε0 hord H ω).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator (measurableSet_marks hO W H)]
        exact mul_le_mul' le_rfl (hheavy H (mem_powerset.1 hH))
    _ < ⊤ := ENNReal.sum_lt_top.2 fun H _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **The product bound from ordinary and heavy marks**: under (ordinary), (heavy) and the
multiplicity bound `k`,
`‖∫ ∏_{t ∈ C} f t‖ ≤ ∏_{t ∈ C} (1 + √θ) ^ #S t (ε t + θ ^ (1/(2k)) #S t)`. -/
theorem norm_integral_prod_le_marks (O : ∀ x, Set (Ω x)) (hO : ∀ x, MeasurableSet (O x))
    (S : T → Finset V) (f : T → (∀ x, Ω x) → ℂ) (hfm : ∀ t, Measurable (f t)) (C : Finset T)
    (ε : T → ℝ) (hε0 : ∀ t, 0 ≤ ε t)
    (hord : ∀ t ω, (∀ x ∈ S t, ω x ∈ O x) → ‖f t ω‖ ≤ ε t)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hmult : ∀ x, #(C.filter fun t => x ∈ S t) ≤ k)
    (hheavy : ∀ H ⊆ C.biUnion S, ∫⁻ ω in (H : Set V).pi (fun x => (O x)ᶜ) ∩
        ((C.biUnion S \ H : Finset V) : Set V).pi O,
        ∏ t ∈ C with ¬ Disjoint (S t) H, ‖f t ω‖ₑ ∂ν ≤ ENNReal.ofReal (θ ^ #H)) :
    ‖∫ ω, ∏ t ∈ C, f t ω ∂ν‖ ≤
      ∏ t ∈ C, ((1 + Real.sqrt θ) ^ #(S t) *
        (ε t + θ ^ ((1 : ℝ) / (2 * k)) * #(S t))) := by
  classical
  have hint := integrable_prod_of_marks ν O hO S f hfm C ε hε0 hord hheavy
  set W := C.biUnion S
  have hFm : Measurable fun ω => ∏ t ∈ C, f t ω := Finset.measurable_prod _ fun t _ => hfm t
  have hsplit : ∫ ω, ∏ t ∈ C, f t ω ∂ν = ∑ H ∈ W.powerset, ∫ ω,
      ((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O).indicator
        (fun ω => ∏ t ∈ C, f t ω) ω ∂ν := by
    rw [← integral_finsetSum _ fun H _ =>
      Integrable.indicator hint (measurableSet_marks hO W H)]
    exact integral_congr_ae (ae_of_all _ fun ω =>
      (sum_indicator_marks_eq O W (fun ω => ∏ t ∈ C, f t ω) ω).symm)
  have hterm : ∀ H ∈ W.powerset, ‖∫ ω,
      ((H : Set V).pi (fun x => (O x)ᶜ) ∩ ((W \ H : Finset V) : Set V).pi O).indicator
        (fun ω => ∏ t ∈ C, f t ω) ω ∂ν‖ ≤
      θ ^ #H * ∏ t ∈ C with Disjoint (S t) H, ε t := by
    intro H hH
    rw [mem_powerset] at hH
    have hle : ‖∫ ω, ((H : Set V).pi (fun x => (O x)ᶜ) ∩
        ((W \ H : Finset V) : Set V).pi O).indicator (fun ω => ∏ t ∈ C, f t ω) ω ∂ν‖ₑ ≤
        ENNReal.ofReal (∏ t ∈ C with Disjoint (S t) H, ε t) * ENNReal.ofReal (θ ^ #H) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ω =>
        enorm_indicator_prod_le_marks O S f C ε hε0 hord H ω).trans ?_)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator (measurableSet_marks hO W H)]
      exact mul_le_mul' le_rfl (hheavy H hH)
    rw [← ENNReal.ofReal_mul (prod_nonneg fun t _ => hε0 t)] at hle
    have := (ENNReal.toReal_le_toReal eNorm_ne_top ENNReal.ofReal_ne_top).2 hle
    rw [toReal_eNorm, ENNReal.toReal_ofReal (mul_nonneg (prod_nonneg fun t _ => hε0 t)
      (pow_nonneg hθ0.le _))] at this
    linarith
  rw [hsplit]
  exact (norm_sum_le _ _).trans ((sum_le_sum hterm).trans
    (sum_marks_le C S ε hε0 hθ0 hθ1 hk hmult))

end Measure

end MeasureTheory
