/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Dynamics.Ergodic.MaximalInequality
public import GibbsMeasure.Mathlib.Dynamics.Ergodic.MeanErgodic
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Correlations at distinct points bound the invariant conditional expectation

Let a group `G` act on a finite measure space `(Ω, μ)` by measure-preserving maps and let
`𝓘 = MeasurableSpace.smulInvariants G Ω` be the σ-algebra of invariant events. This file shows
that the correlations of a real function `f` at *distinct* points of `G` control its conditional
expectation onto `𝓘`: if `f` lies in every `L^n`, `n : ℕ`, `u ≥ 0`, and

`∫ ∏_{a < J} f (y a • ω) dμ(ω) ≤ u ^ J` for every even `J ≥ 2` and every injective `y : Fin J → G`,

then `|μ[f | 𝓘]| ≤ u` almost everywhere. Only correlations at pairwise distinct points enter;
coinciding points are never assumed to be controlled.

## Main statements

* `MeasureTheory.ae_abs_condExp_smulInvariants_le_of_integral_prod_le`: the statement for a group
  acting by `•` along a Følner sequence `F` with `|F n| → ∞`;
* `MeasureTheory.ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le`: the same for an
  additive group acting by `+ᵥ`, with `𝓘 = MeasurableSpace.smulInvariants (Multiplicative G) Ω`;
* `MeasureTheory.ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le_pi_int`: the case
  `G = ℤ^d = (ι → ℤ)`, `d ≥ 1`, with no Følner hypothesis: the cubes `{0, …, n - 1}^d` are used;
* `MeasureTheory.ae_le_of_frequently_lintegral_pow_le`: if `∫⁻ f ^ n ≤ c ^ n` for infinitely
  many `n`, then `f ≤ c` almost everywhere;
* `MeasureTheory.integral_sum_smul_pow_le`: the `J`-th moment bound for a sum of translates;
* `Fintype.card_filter_injective_piFinset_const`: there are `|s|.descFactorial J` injective
  tuples `Fin J → s`.

## Proof

Put `A_n = |F n|⁻¹ ∑_{i ∈ F n} f (i • ·)` and `g = μ[f | 𝓘]`.

1. `A_n → g` in `L²` (`MeasureTheory.tendsto_eLpNorm_inv_card_smul_sum_sub_condExp_two`), hence
   almost everywhere along a subsequence.
2. For even `J`, expand `(∑_{i ∈ F n} f (i • ω)) ^ J` over the `|F n| ^ J` tuples
   `y : Fin J → F n` (`Finset.prod_univ_sum`). Each injective tuple contributes at most `u ^ J`.
   All but at most `|F n| ^ J - |F n|.descFactorial J` tuples are injective, and each of the
   others contributes at most `J ∫ |f| ^ J` (`MeasureTheory.integral_prod_smul_le`: the pointwise
   bound `Finset.abs_prod_le_sum_abs_pow_card` and the invariance of `μ`). Hence
   `∫ A_n ^ J ≤ u ^ J + (1 - |F n|.descFactorial J / |F n| ^ J) · J ∫ |f| ^ J`, and the error
   tends to `0` since `n.descFactorial J ~ n ^ J` (`isEquivalent_descFactorial`).
3. Fatou's lemma along the subsequence: `∫⁻ ‖g‖ₑ ^ J ≤ u ^ J` for every even `J ≥ 2`.
4. Markov's inequality: `μ(t ≤ |g|) ≤ (u / t) ^ J → 0` for every `t > u`.

## Hypotheses actually used

* `|F n| → ∞`: it makes the non-injective tuples a vanishing fraction. Some such hypothesis is
  necessary: for `G = ℤ/2` swapping two points of mass `1/2`, `f` the indicator of one of them
  and `u = 0`, the only correlations at distinct points are `∫ f · f ∘ (s • ·) = 0`, while
  `μ[f | 𝓘] = 1/2`. Likewise the `ℤ^d` statement needs `d ≥ 1`: `ℤ^0` is trivial, there is no
  injective `y : Fin J → ℤ^0` with `J ≥ 2`, and the conclusion fails for `f = 1`, `u = 0`.
* `Even J`: so that `A_n ^ J = |A_n| ^ J` and the moment controls `∫⁻ ‖A_n‖ₑ ^ J`.
* Only the upper bound `∫ ∏ f (y a • ·) ≤ u ^ J` is used, not a bound on its absolute value.
* `0 ≤ u`: the hypothesis only sees `u ^ J = |u| ^ J`; for `u < 0` it holds for `f = 0`, while
  the conclusion fails.
* `f ∈ L^n` for every `n`: `L²` for step 1 and `L^J` for the `J`-th moment.
* `IsFiniteMeasure μ`, `Countable G` and the Følner property enter only through the mean ergodic
  theorem; see the module documentation of `GibbsMeasure.Mathlib.Dynamics.Ergodic.MeanErgodic`.
-/

@[expose] public section

open Filter Finset
open scoped Topology Pointwise symmDiff ENNReal

namespace Finset

/-- A product of real numbers over a non-empty finite set is bounded in absolute value by the sum
of the `|s|`-th powers of their absolute values: the product is at most the largest factor to the
power `|s|`. -/
lemma abs_prod_le_sum_abs_pow_card {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    |∏ a ∈ s, x a| ≤ ∑ a ∈ s, |x a| ^ s.card := by
  obtain ⟨b, hb, hmax⟩ := s.exists_max_image (fun a ↦ |x a|) hs
  calc |∏ a ∈ s, x a| = ∏ a ∈ s, |x a| := abs_prod s x
    _ ≤ ∏ _a ∈ s, |x b| := prod_le_prod₀ (fun a _ ↦ abs_nonneg _) hmax
    _ = |x b| ^ s.card := prod_const _
    _ ≤ ∑ a ∈ s, |x a| ^ s.card :=
        single_le_sum (f := fun a ↦ |x a| ^ s.card) (fun a _ ↦ by positivity) hb

end Finset

/-- The number of injective tuples `y : Fin J → α` with values in a finite set `s` is
`|s|.descFactorial J`; compare `Fintype.card_piFinset_const` for all tuples and
`Fintype.card_embedding_eq` for embeddings. -/
theorem Fintype.card_filter_injective_piFinset_const {α : Type*} [DecidableEq α] (s : Finset α)
    (J : ℕ) :
    ((Fintype.piFinset fun _ : Fin J ↦ s).filter Function.Injective).card =
      s.card.descFactorial J := by
  have h := Fintype.card_embedding_eq (α := Fin J) (β := s)
  rw [Fintype.card_fin, Fintype.card_coe] at h
  rw [← h, ← Finset.card_univ]
  symm
  refine card_bij (fun (e : Fin J ↪ s) _ ↦ fun a ↦ (e a : α)) (fun e _ ↦ ?_)
    (fun e₁ _ e₂ _ h ↦ DFunLike.ext _ _ fun a ↦ Subtype.ext (congrFun h a)) fun y hy ↦ ?_
  · exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a ↦ (e a).2,
      Subtype.val_injective.comp e.injective⟩
  · obtain ⟨hyP, hyi⟩ := mem_filter.1 hy
    exact ⟨⟨fun a ↦ ⟨y a, Fintype.mem_piFinset.1 hyP a⟩,
      fun a b hab ↦ hyi (congrArg Subtype.val hab)⟩, mem_univ _, rfl⟩

namespace MeasureTheory

/-- **Moments control the essential supremum.** If `∫⁻ f ^ n ≤ c ^ n` for infinitely many `n`,
then `f ≤ c` almost everywhere. By Markov's inequality, `μ(t ≤ f) ≤ (c / t) ^ n` for `t > c`;
no finiteness of `μ` is needed. -/
theorem ae_le_of_frequently_lintegral_pow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {c : ℝ≥0∞}
    (h : ∃ᶠ n : ℕ in atTop, ∫⁻ a, f a ^ n ∂μ ≤ c ^ n) : ∀ᵐ a ∂μ, f a ≤ c := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact ae_of_all _ fun _ ↦ le_top
  have hk : ∀ k : ℕ, ∀ᵐ a ∂μ, f a < c + ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    set t := c + ((k : ℝ≥0∞) + 1)⁻¹ with ht
    have hinv0 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
    have ht0 : t ≠ 0 := by simp [ht, hinv0]
    have httop : t ≠ ⊤ := by simp [ht, hc]
    have hct : c < t := ENNReal.lt_add_right hc hinv0
    have hlt : c / t < 1 :=
      (ENNReal.div_lt_iff (Or.inl ht0) (Or.inl httop)).2 (by rwa [one_mul])
    have hle : ∃ᶠ n : ℕ in atTop, μ {a | t ≤ f a} ≤ (c / t) ^ n := by
      refine h.mono fun n hn ↦ ?_
      have hsub : {a | t ≤ f a} ⊆ {a | t ^ n ≤ f a ^ n} :=
        Set.ofPred_subset_ofPred.2 fun a ha ↦ pow_le_pow_left' ha n
      have hmarkov := mul_meas_ge_le_lintegral₀ (hf.pow_const n) (t ^ n)
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero n ht0))
          (Or.inl (ENNReal.pow_ne_top httop)), mul_comm]
      exact (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hn)
    have h0 : μ {a | t ≤ f a} ≤ 0 :=
      ge_of_tendsto_of_frequently (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle
    rw [ae_iff]
    simpa only [not_lt, nonpos_iff_eq_zero] using h0
  filter_upwards [ae_all_iff.2 hk] with a ha
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
  refine (ha k).le.trans ?_
  gcongr
  exact le_trans (ENNReal.inv_le_inv.2 le_self_add) hk.le

section Moment

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Group G] [MulAction G Ω]
  [MeasurableConstSMul G Ω] [SMulInvariantMeasure G Ω μ] {f : Ω → ℝ} {J : ℕ}

/-- For `f ∈ L^J`, the product `ω ↦ ∏_a f (y a • ω)` of `J` translates of `f` is integrable: it is
dominated by `∑_a |f (y a • ω)| ^ J` (`Finset.abs_prod_le_sum_abs_pow_card`). -/
lemma integrable_prod_smul (hJ : J ≠ 0) (hf : MemLp f J μ) (y : Fin J → G) :
    Integrable (fun ω ↦ ∏ a, f (y a • ω)) μ := by
  have hne : (univ : Finset (Fin J)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hJ⟩⟩
  refine Integrable.mono' (g := fun ω ↦ ∑ a, |f (y a • ω)| ^ J) ?_ ?_ (ae_of_all _ fun ω ↦ ?_)
  · refine integrable_finsetSum _ fun a _ ↦ ?_
    simpa [Function.comp_def, Real.norm_eq_abs] using
      (measurePreserving_smul (y a) μ).integrable_comp_of_integrable (hf.integrable_norm_pow hJ)
  · exact Finset.aestronglyMeasurable_fun_prod _ fun a _ ↦
      hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul (y a) μ)
  · have := abs_prod_le_sum_abs_pow_card hne fun a ↦ f (y a • ω)
    rw [card_univ, Fintype.card_fin] at this
    simpa only [Real.norm_eq_abs] using this

/-- The correlation of `f ∈ L^J` at any `J` points, distinct or not, is at most
`J ∫ |f| ^ J`: integrate `Finset.abs_prod_le_sum_abs_pow_card` and use the invariance of `μ`. -/
lemma integral_prod_smul_le (hJ : J ≠ 0) (hf : MemLp f J μ) (y : Fin J → G) :
    ∫ ω, ∏ a, f (y a • ω) ∂μ ≤ J * ∫ ω, |f ω| ^ J ∂μ := by
  have hne : (univ : Finset (Fin J)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hJ⟩⟩
  have hint : ∀ a, Integrable (fun ω ↦ |f (y a • ω)| ^ J) μ := fun a ↦ by
    simpa [Function.comp_def, Real.norm_eq_abs] using
      (measurePreserving_smul (y a) μ).integrable_comp_of_integrable (hf.integrable_norm_pow hJ)
  calc ∫ ω, ∏ a, f (y a • ω) ∂μ ≤ ∫ ω, ∑ a, |f (y a • ω)| ^ J ∂μ := by
        refine integral_mono (integrable_prod_smul hJ hf y)
          (integrable_finsetSum _ fun a _ ↦ hint a) fun ω ↦ ?_
        have := abs_prod_le_sum_abs_pow_card hne fun a ↦ f (y a • ω)
        rw [card_univ, Fintype.card_fin] at this
        exact (le_abs_self _).trans this
    _ = ∑ _a : Fin J, ∫ ω, |f ω| ^ J ∂μ := by
        rw [integral_finsetSum _ fun a _ ↦ hint a]
        exact sum_congr rfl fun a _ ↦ integral_smul_eq_self (fun ω ↦ |f ω| ^ J)
    _ = J * ∫ ω, |f ω| ^ J ∂μ := by simp

/-- **The `J`-th moment of a translate sum.** Expanding `(∑_{i ∈ s} f (i • ω)) ^ J` over the
`|s| ^ J` tuples `y : Fin J → s`, the injective tuples contribute at most `v` each and the others
at most `J ∫ |f| ^ J` each (`integral_prod_smul_le`); at most `|s| ^ J - |s|.descFactorial J`
tuples are not injective. -/
lemma integral_sum_smul_pow_le (hJ : J ≠ 0) (hf : MemLp f J μ) (s : Finset G)
    {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ y : Fin J → G, Function.Injective y → (∀ a, y a ∈ s) →
      ∫ ω, ∏ a, f (y a • ω) ∂μ ≤ v) :
    ∫ ω, (∑ i ∈ s, f (i • ω)) ^ J ∂μ ≤
      s.card ^ J * v + ((s.card : ℝ) ^ J - s.card.descFactorial J) * (J * ∫ ω, |f ω| ^ J ∂μ) := by
  classical
  have hexp : (fun ω ↦ (∑ i ∈ s, f (i • ω)) ^ J) =
      fun ω ↦ ∑ y ∈ Fintype.piFinset (fun _ : Fin J ↦ s), ∏ a, f (y a • ω) := by
    funext ω
    rw [← Fin.prod_const, prod_univ_sum]
  rw [hexp, integral_finsetSum _ fun y _ ↦ integrable_prod_smul hJ hf y,
    ← sum_filter_add_sum_filter_not _ Function.Injective]
  set P := Fintype.piFinset fun _ : Fin J ↦ s with hP
  set K := (J : ℝ) * ∫ ω, |f ω| ^ J ∂μ
  have h1 : ∑ y ∈ P with Function.Injective y, ∫ ω, ∏ a, f (y a • ω) ∂μ ≤
      (P.filter Function.Injective).card * v := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy ↦ ?_
    obtain ⟨hyP, hyi⟩ := mem_filter.1 hy
    exact h y hyi (Fintype.mem_piFinset.1 hyP)
  have h2 : ∑ y ∈ P with ¬Function.Injective y, ∫ ω, ∏ a, f (y a • ω) ∂μ ≤
      (P.filter fun y ↦ ¬Function.Injective y).card * K := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y _ ↦ integral_prod_smul_le hJ hf y
  have hsplit : ((P.filter Function.Injective).card : ℝ) +
      (P.filter fun y ↦ ¬Function.Injective y).card = (s.card : ℝ) ^ J := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not, hP,
      Fintype.card_piFinset_const, Nat.cast_pow]
  have hD : (s.card.descFactorial J : ℝ) ≤ (P.filter Function.Injective).card := by
    exact_mod_cast (Fintype.card_filter_injective_piFinset_const s J).ge
  have hK0 : 0 ≤ K := by positivity
  have h3 : ((P.filter fun y ↦ ¬Function.Injective y).card : ℝ) * K ≤
      ((s.card : ℝ) ^ J - s.card.descFactorial J) * K :=
    mul_le_mul_of_nonneg_right (by linarith) hK0
  have h4 : ((P.filter Function.Injective).card : ℝ) * v ≤ (s.card : ℝ) ^ J * v :=
    mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg _ :
      (0 : ℝ) ≤ (P.filter fun y ↦ ¬Function.Injective y).card)]) hv
  linarith

end Moment

section DistinctProducts

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {u : ℝ}

/-- **Correlations at distinct points bound the invariant conditional expectation.** Let a group
`G` act on a finite measure space `(Ω, μ)` by measure-preserving maps, let `F` be a Følner
sequence of finite subsets of `G` with `|F n| → ∞`, and let `f` lie in every `L^n`, `n : ℕ`. If
`∫ ∏_a f (y a • ω) dμ ≤ u ^ J` for every even `J ≥ 2` and every injective `y : Fin J → G`, then
`|μ[f | 𝓘]| ≤ u` almost everywhere, where `𝓘 = MeasurableSpace.smulInvariants G Ω`. -/
theorem ae_abs_condExp_smulInvariants_le_of_integral_prod_le {G : Type*} [Group G]
    [MulAction G Ω] [MeasurableConstSMul G Ω] [SMulInvariantMeasure G Ω μ] [Countable G]
    [DecidableEq G] {F : ℕ → Finset G}
    (hF : ∀ g : G, Tendsto (fun n ↦ (((g • F n) ∆ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) (hf : ∀ n : ℕ, MemLp f n μ)
    (hu : 0 ≤ u)
    (h : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → G, Function.Injective y →
      ∫ ω, ∏ a, f (y a • ω) ∂μ ≤ u ^ J) :
    ∀ᵐ ω ∂μ, |μ[f | MeasurableSpace.smulInvariants G Ω] ω| ≤ u := by
  set g := μ[f | MeasurableSpace.smulInvariants G Ω]
  set A : ℕ → Ω → ℝ := fun n ω ↦ ((F n).card : ℝ)⁻¹ • ∑ i ∈ F n, f (i • ω) with hA
  have hne : ∀ᶠ n in atTop, (F n).Nonempty :=
    (hcard.eventually_ge_atTop 1).mono fun n hn ↦ card_pos.1 hn
  have hf2 : MemLp f 2 μ := by simpa using hf 2
  have hAmem : ∀ n p : ℕ, MemLp (A n) p μ := fun n p ↦
    (memLp_finsetSum (F n) fun i _ ↦
      (hf p).comp_measurePreserving (measurePreserving_smul i μ)).const_smul ((F n).card : ℝ)⁻¹
  -- Step 1: along a subsequence, the averages converge to `g` almost everywhere.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := A) (g := g) two_ne_zero
    (tendsto_eLpNorm_inv_card_smul_sum_sub_condExp_two hne hF hf2)).exists_seq_tendsto_ae
  -- Step 2: the even moments of the averages.
  have hmom : ∀ J : ℕ, Even J → 2 ≤ J → ∀ n, (F n).Nonempty →
      ∫ ω, A n ω ^ J ∂μ ≤ u ^ J + (1 - ((F n).card.descFactorial J : ℝ) / (F n).card ^ J) *
        (J * ∫ ω, |f ω| ^ J ∂μ) := by
    intro J hJ hJ2 n hn
    have hc : (0 : ℝ) < (F n).card := by exact_mod_cast hn.card_pos
    have hb := integral_sum_smul_pow_le (by omega) (hf J) (F n) (pow_nonneg hu J)
      fun y hy _ ↦ h J hJ hJ2 y hy
    calc ∫ ω, A n ω ^ J ∂μ =
        (((F n).card : ℝ) ^ J)⁻¹ * ∫ ω, (∑ i ∈ F n, f (i • ω)) ^ J ∂μ := by
          simp only [hA, smul_eq_mul, mul_pow, inv_pow, integral_const_mul]
      _ ≤ (((F n).card : ℝ) ^ J)⁻¹ * (((F n).card : ℝ) ^ J * u ^ J +
          (((F n).card : ℝ) ^ J - (F n).card.descFactorial J) * (J * ∫ ω, |f ω| ^ J ∂μ)) := by
          gcongr
      _ = _ := by field_simp
  have hε : ∀ J : ℕ, Tendsto (fun n ↦ (1 - ((F n).card.descFactorial J : ℝ) / (F n).card ^ J) *
      (J * ∫ ω, |f ω| ^ J ∂μ)) atTop (𝓝 0) := by
    intro J
    have hz : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ J ≠ 0 :=
      (eventually_ge_atTop 1).mono fun m hm ↦ pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hz).1
      (isEquivalent_descFactorial J)).comp hcard
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h1).mul_const (J * ∫ ω, |f ω| ^ J ∂μ)
  -- Step 3: Fatou along the subsequence.
  have hlint : ∀ J : ℕ, Even J → 2 ≤ J → ∫⁻ ω, ‖g ω‖ₑ ^ J ∂μ ≤ ENNReal.ofReal u ^ J := by
    intro J hJ hJ2
    set ε : ℕ → ℝ := fun n ↦ (1 - ((F n).card.descFactorial J : ℝ) / (F n).card ^ J) *
      (J * ∫ ω, |f ω| ^ J ∂μ)
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖A (ns k) ω‖ₑ ^ J) atTop (𝓝 (‖g ω‖ₑ ^ J)) :=
      hae.mono fun ω hω ↦
        ((ENNReal.continuous_pow J).tendsto _).comp ((continuous_enorm.tendsto _).comp hω)
    have hbd : ∀ᶠ k in atTop,
        ∫⁻ ω, ‖A (ns k) ω‖ₑ ^ J ∂μ ≤ ENNReal.ofReal (u ^ J + ε (ns k)) := by
      filter_upwards [hns.tendsto_atTop.eventually hne] with k hk
      have hint : Integrable (fun ω ↦ A (ns k) ω ^ J) μ :=
        ((hAmem (ns k) J).integrable_norm_pow (by omega)).congr
          (ae_of_all _ fun ω ↦ by simp only [Real.norm_eq_abs, hJ.pow_abs])
      calc ∫⁻ ω, ‖A (ns k) ω‖ₑ ^ J ∂μ = ∫⁻ ω, ‖A (ns k) ω ^ J‖ₑ ∂μ := by simp only [enorm_pow]
        _ = ENNReal.ofReal (∫ ω, ‖A (ns k) ω ^ J‖ ∂μ) :=
            (ofReal_integral_norm_eq_lintegral_enorm hint).symm
        _ = ENNReal.ofReal (∫ ω, A (ns k) ω ^ J ∂μ) := by
            simp only [Real.norm_eq_abs, abs_pow, hJ.pow_abs]
        _ ≤ ENNReal.ofReal (u ^ J + ε (ns k)) := ENNReal.ofReal_le_ofReal (hmom J hJ hJ2 _ hk)
    have hεk : Tendsto (fun k ↦ ENNReal.ofReal (u ^ J + ε (ns k))) atTop
        (𝓝 (ENNReal.ofReal (u ^ J))) := by
      have := ((hε J).comp hns.tendsto_atTop).const_add (u ^ J)
      rw [add_zero] at this
      exact ENNReal.tendsto_ofReal this
    calc ∫⁻ ω, ‖g ω‖ₑ ^ J ∂μ = ∫⁻ ω, liminf (fun k ↦ ‖A (ns k) ω‖ₑ ^ J) atTop ∂μ :=
          lintegral_congr_ae (hlim.mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ ω, ‖A (ns k) ω‖ₑ ^ J ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦
            (hAmem (ns k) 1).aestronglyMeasurable.aemeasurable.enorm.pow_const J
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (u ^ J + ε (ns k))) atTop := liminf_le_liminf hbd
      _ = ENNReal.ofReal (u ^ J) := hεk.liminf_eq
      _ = ENNReal.ofReal u ^ J := ENNReal.ofReal_pow hu J
  -- Step 4: from moments to an almost sure bound.
  have hfreq : ∃ᶠ J : ℕ in atTop, ∫⁻ ω, ‖g ω‖ₑ ^ J ∂μ ≤ ENNReal.ofReal u ^ J :=
    frequently_atTop.2 fun N ↦ ⟨2 * N + 2, by omega, hlint _ ⟨N + 1, by ring⟩ (by omega)⟩
  filter_upwards [ae_le_of_frequently_lintegral_pow_le
    integrable_condExp.aestronglyMeasurable.aemeasurable.enorm hfreq] with ω hω
  rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hu] at hω

/-- **Correlations at distinct points bound the invariant conditional expectation**, for an
additive group acting by `+ᵥ`: `ae_abs_condExp_smulInvariants_le_of_integral_prod_le` with the
hypothesis `∫ ∏_a f (y a +ᵥ ω) dμ ≤ u ^ J` for injective `y : Fin J → G`, a Følner sequence
`|(g +ᵥ F n) ∆ F n| / |F n| → 0` with `|F n| → ∞`, and the invariant σ-algebra
`MeasurableSpace.smulInvariants (Multiplicative G) Ω`. -/
theorem ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le {G : Type*} [AddGroup G]
    [AddAction G Ω] [MeasurableConstVAdd G Ω] [VAddInvariantMeasure G Ω μ] [Countable G]
    [DecidableEq G] {F : ℕ → Finset G}
    (hF : ∀ g : G, Tendsto (fun n ↦ (((g +ᵥ F n) ∆ F n).card : ℝ) / (F n).card) atTop (𝓝 0))
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) (hf : ∀ n : ℕ, MemLp f n μ)
    (hu : 0 ≤ u)
    (h : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → G, Function.Injective y →
      ∫ ω, ∏ a, f (y a +ᵥ ω) ∂μ ≤ u ^ J) :
    ∀ᵐ ω ∂μ, |μ[f | MeasurableSpace.smulInvariants (Multiplicative G) Ω] ω| ≤ u := by
  have : MeasurableConstSMul (Multiplicative G) Ω :=
    ⟨fun c ↦ measurable_const_vadd (Multiplicative.toAdd c)⟩
  have : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    ⟨fun c _ hs ↦ VAddInvariantMeasure.measure_preimage_vadd (Multiplicative.toAdd c) hs⟩
  have : Countable (Multiplicative G) := ‹Countable G›
  exact ae_abs_condExp_smulInvariants_le_of_integral_prod_le
    (F := fun n ↦ (F n).map Multiplicative.ofAdd.toEmbedding)
    (tendsto_card_smul_map_ofAdd_symmDiff_div_card hF) (by simpa only [card_map] using hcard) hf hu
    fun J hJ hJ2 y hy ↦ h J hJ hJ2 (fun a ↦ Multiplicative.toAdd (y a))
      (Multiplicative.toAdd.injective.comp hy)

/-- **Correlations at distinct points bound the invariant conditional expectation, on `ℤ^d`.**
Let `ℤ^d = ι → ℤ`, `d = |ι| ≥ 1`, act on a finite measure space `(Ω, μ)` by measure-preserving
translations, and let `f` lie in every `L^n`, `n : ℕ`. If for every even `J ≥ 2` and all distinct
`y₁, …, y_J ∈ ℤ^d`, `∫ ∏_a f (y_a +ᵥ ω) dμ ≤ u ^ J`, then `|μ[f | 𝓘]| ≤ u` almost everywhere,
where `𝓘` is the invariant σ-algebra `MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω`.
The averages are taken over the cubes `{0, …, n - 1}^d`
(`tendsto_card_vadd_cube_symmDiff_div_card`). The hypothesis `Nonempty ι` cannot be dropped: for
`d = 0` there are no distinct pairs, the hypothesis is vacuous, and the conclusion fails for
`f = 1`, `u = 0`. -/
theorem ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le_pi_int {ι : Type*} [Finite ι]
    [Nonempty ι] [AddAction (ι → ℤ) Ω] [MeasurableConstVAdd (ι → ℤ) Ω]
    [VAddInvariantMeasure (ι → ℤ) Ω μ] (hf : ∀ n : ℕ, MemLp f n μ) (hu : 0 ≤ u)
    (h : ∀ J : ℕ, Even J → 2 ≤ J → ∀ y : Fin J → ι → ℤ, Function.Injective y →
      ∫ ω, ∏ a, f (y a +ᵥ ω) ∂μ ≤ u ^ J) :
    ∀ᵐ ω ∂μ, |μ[f | MeasurableSpace.smulInvariants (Multiplicative (ι → ℤ)) Ω] ω| ≤ u := by
  classical
  have := Fintype.ofFinite ι
  refine ae_abs_condExp_smulInvariants_le_of_integral_prod_vadd_le
    (F := fun n : ℕ ↦ Fintype.piFinset fun _ : ι ↦ Finset.Ico (0 : ℤ) n) (fun g ↦ ?_) ?_ hf hu h
  · simpa only [zero_vadd, id_eq] using
      tendsto_card_vadd_cube_symmDiff_div_card (fun _ ↦ 0) tendsto_id g
  · have hc : (fun n : ℕ ↦ (Fintype.piFinset fun _ : ι ↦ Finset.Ico (0 : ℤ) n).card) =
        fun n ↦ n ^ Fintype.card ι := by
      funext n
      simp [Int.card_Ico]
    rw [hc]
    exact tendsto_pow_atTop Fintype.card_ne_zero

end DistinctProducts

end MeasureTheory
