/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpDerivTrace
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import GibbsMeasure.Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Closed Lie subalgebras are closed under the logarithm of a product of exponentials

For a closed complex Lie subalgebra `𝔥` of a complex Banach algebra `A` (commutator bracket
`a b - b a`, `LieRing.ofAssociativeRing`), `log (e^y e^x) ∈ 𝔥` for `x, y ∈ 𝔥` of norm less than a
radius depending on `A` only (`NormedSpace.exists_localLog_exp_mul_exp_mem`). This is the
membership half of the Baker–Campbell–Hausdorff theorem, proved without the series:

* `Submodule.mem_of_hasDerivWithinAt_infDist_le`: a curve that starts in a closed subspace `S` and
  whose velocity is Lipschitz modulo `S` (`dist (f′ t, S) ≤ K ‖f t - g‖` for `g ∈ S`) stays in `S`
  (Grönwall in the quotient `E ⧸ S`);
* `NormedSpace.exp_mul_mul_exp_neg_mem`: `e^a V e^{-a} ∈ 𝔥` for `a, V ∈ 𝔥`
  (the curve `t ↦ e^{t a} V e^{-t a}` has velocity `[a, ·]`);
* `NormedSpace.expDeriv_mul_exp_neg_mem`, `NormedSpace.norm_expDeriv_mul_exp_neg_sub_le`,
  `NormedSpace.norm_expDeriv_mul_exp_neg_sub_expDeriv_mul_exp_neg_le`: the left-normalised Dyson
  map `Ψ_Z V = D exp(Z)[V] e^{-Z} = ∫₀¹ e^{s Z} V e^{-s Z} ds` maps `𝔥` to `𝔥`, is within
  `6 ‖Z‖` of the identity and is `8`-Lipschitz in `Z`, for `‖Z‖ ≤ 1/2`;
* `Z(t) = log (e^{t y} e^x)` has velocity `Z′` with `Ψ_Z (Z′) = y`, so `Z′` is Lipschitz modulo `𝔥`.

The sharp constants (research note rs19 (R5-11), the operator `E` of the Wilson-action force at one
link: `E = Ψ_X`, `X = -i η A(l)`, `E₁ = ½ [X, ·]`), at every `X`:
`‖Ψ_X V - V‖ ≤ ‖X‖ e^{2‖X‖} ‖V‖` (`NormedSpace.norm_expDeriv_mul_exp_neg_sub_le_mul_exp`) and
`‖Ψ_X V - V - ½ [X, V]‖ ≤ (2/3) ‖X‖² e^{2‖X‖} ‖V‖`
(`NormedSpace.norm_expDeriv_mul_exp_neg_sub_sub_le_mul_exp`), hence `2 ‖X‖ ‖V‖` and
`(4/3) ‖X‖² ‖V‖` for `‖X‖ ≤ 1/4` (`NormedSpace.norm_expDeriv_mul_exp_neg_sub_le_of_le`,
`e^{1/2} < 2`), from the conjugation bounds `‖e^{ta} V e^{-ta} - V‖ ≤ 2 t ‖a‖ e^{2t‖a‖} ‖V‖` and
`‖e^{ta} V e^{-ta} - V - t [a, V]‖ ≤ 2 t² ‖a‖² e^{2t‖a‖} ‖V‖` (velocity `[a, ·]`, fencing by the
derivative of the bound). Hence `(X, V) ↦ Ψ_X V` is differentiable at `(0, V₀)` with derivative
`(X, W) ↦ W + ½ [X, V₀]` (`NormedSpace.hasFDerivAt_expDeriv_mul_exp_neg_zero`, rs19 (R5-4)'s
`E₁`).

Searched (pin `d13f23b7`): Mathlib has neither the Baker–Campbell–Hausdorff formula nor the Lie
correspondence for closed subgroups of Banach algebras.
-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing

open Filter Metric Set Topology
open scoped Interval

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A curve whose velocity is Lipschitz modulo a closed subspace stays in it**: if `f a ∈ S`,
`S` closed, and `dist (f′ t, S) ≤ K ‖f t - g‖` for every `g ∈ S` on `[a, b)`, then `f t ∈ S` on
`[a, b]` (Grönwall for `t ↦ f t mod S`). -/
theorem mem_of_hasDerivWithinAt_infDist_le (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {f f' : ℝ → E} {K a b : ℝ} (hK : 0 ≤ K) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t) (ha : f a ∈ S)
    (bound : ∀ t ∈ Ico a b, ∀ g ∈ S, infDist (f' t) S ≤ K * dist (f t) g) :
    ∀ t ∈ Icc a b, f t ∈ S := by
  have : IsClosed (S : Set E) := hS
  have hn (m : E) : ‖S.mkQL m‖ = infDist m S := QuotientAddGroup.norm_mk (S := S.toAddSubgroup) m
  have hz (m : E) : S.mkQL m = 0 ↔ m ∈ S := by simp [mkQL_apply, Submodule.Quotient.mk_eq_zero]
  intro t ht
  refine (hz _).1 (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f := fun t ↦ S.mkQL (f t)) (f' := fun t ↦ S.mkQL (f' t))
    (S.mkQL.continuous.comp_continuousOn hf)
    (fun t ht ↦ S.mkQL.hasFDerivAt.comp_hasDerivWithinAt t (hf' t ht)) ((hz _).2 ha)
    (fun t ht ↦ ?_) t ht)
  rw [hn, hn]
  rcases hK.eq_or_lt with hK0 | hKpos
  · have h := bound t ht 0 S.zero_mem
    rw [← hK0, zero_mul] at h ⊢
    exact h
  · have h : infDist (f' t) S / K ≤ infDist (f t) S :=
      (le_infDist ⟨0, S.zero_mem⟩).2 fun g hg ↦ by
        rw [div_le_iff₀ hKpos, mul_comm]
        exact bound t ht g hg
    rwa [div_le_iff₀ hKpos, mul_comm] at h

end Submodule

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The velocity of `t ↦ e^{ta} V e^{-ta}` is `[a, e^{ta} V e^{-ta}]`. -/
theorem hasDerivAt_exp_smul_mul_mul_exp_neg_smul (a V : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • a) * V * exp (-(s • a)))
      (a * (exp (t • a) * V * exp (-(t • a))) - exp (t • a) * V * exp (-(t • a)) * a) t := by
  have h₁ := hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t
  have h₂ := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a) t
  simp only [smul_neg] at h₂
  have := (h₁.mul_const V).mul h₂
  convert this using 1
  · simp only [mul_neg]; noncomm_ring

/-- **Closed Lie subalgebras are invariant under `Ad (e^a)`**: if the Lie subalgebra `𝔥` is
closed, then `e^a V e^{-a} ∈ 𝔥` for `a, V ∈ 𝔥`. -/
theorem exp_mul_mul_exp_neg_mem {𝔥 : LieSubalgebra ℂ A} (h𝔥 : IsClosed (𝔥 : Set A)) {a V : A}
    (ha : a ∈ 𝔥) (hV : V ∈ 𝔥) : exp a * V * exp (-a) ∈ 𝔥 := by
  set S : Submodule ℝ A := 𝔥.toSubmodule.restrictScalars ℝ with hS_def
  have hS : IsClosed (S : Set A) := h𝔥
  have hmem (z : A) : z ∈ S ↔ z ∈ 𝔥 := Iff.rfl
  set f : ℝ → A := fun t ↦ exp (t • a) * V * exp (t • -a) with hf_def
  have hd (t : ℝ) : HasDerivAt f (a * f t - f t * a) t := by
    have h := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t).mul_const V).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a) t)
    convert h using 1
    simp only [hf_def]
    noncomm_ring
  have h1 := Submodule.mem_of_hasDerivWithinAt_infDist_le S hS (K := 2 * ‖a‖) (by positivity)
    (f := f) (a := 0) (b := 1) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt) ((hmem _).2 (by simpa [hf_def] using hV))
    (fun t _ g hg ↦ ?_) 1 ⟨zero_le_one, le_rfl⟩
  · simpa [hf_def] using (hmem _).1 h1
  · have hg' : a * g - g * a ∈ S := 𝔥.mul_sub_mul_mem ha ((hmem g).1 hg)
    calc infDist (a * f t - f t * a) S ≤ dist (a * f t - f t * a) (a * g - g * a) :=
          infDist_le_dist_of_mem hg'
      _ = ‖a * (f t - g) - (f t - g) * a‖ := by rw [dist_eq_norm]; congr 1; noncomm_ring
      _ ≤ ‖a‖ * ‖f t - g‖ + ‖f t - g‖ * ‖a‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖a‖ * dist (f t) g := by rw [dist_eq_norm]; ring

section Dyson

variable [NormOneClass A]

theorem norm_exp_le_two {a : A} (ha : ‖a‖ ≤ 1 / 2) : ‖exp a‖ ≤ 2 := by
  have h := norm_exp_sub_one_le_two_mul (x := a) (by linarith)
  calc ‖exp a‖ = ‖(exp a - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp a - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

/-- **Conjugation by `e^a` is close to the identity**: `‖e^a V e^{-a} - V‖ ≤ 6 ‖a‖ ‖V‖` for
`‖a‖ ≤ 1/2`. -/
theorem norm_exp_mul_mul_exp_neg_sub_le {a : A} (ha : ‖a‖ ≤ 1 / 2) (V : A) :
    ‖exp a * V * exp (-a) - V‖ ≤ 6 * ‖a‖ * ‖V‖ := by
  have h1 := norm_exp_sub_one_le_two_mul (x := a) (by linarith)
  have h2 := norm_exp_sub_one_le_two_mul (x := -a) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h2
  have h3 : ‖exp (-a)‖ ≤ 2 := norm_exp_le_two (by rwa [norm_neg])
  calc ‖exp a * V * exp (-a) - V‖ = ‖(exp a - 1) * V * exp (-a) + V * (exp (-a) - 1)‖ := by
        congr 1; noncomm_ring
    _ ≤ ‖exp a - 1‖ * ‖V‖ * ‖exp (-a)‖ + ‖V‖ * ‖exp (-a) - 1‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _))
    _ ≤ (2 * ‖a‖) * ‖V‖ * 2 + ‖V‖ * (2 * ‖a‖) := by gcongr
    _ = 6 * ‖a‖ * ‖V‖ := by ring

/-- **Conjugation by `e^a` is Lipschitz in `a`**: for `‖a‖, ‖b‖ ≤ 1/2`,
`‖e^a V e^{-a} - e^b V e^{-b}‖ ≤ 8 ‖a - b‖ ‖V‖`. -/
theorem norm_exp_mul_mul_exp_neg_sub_exp_mul_mul_exp_neg_le {a b : A} (ha : ‖a‖ ≤ 1 / 2)
    (hb : ‖b‖ ≤ 1 / 2) (V : A) :
    ‖exp a * V * exp (-a) - exp b * V * exp (-b)‖ ≤ 8 * ‖a - b‖ * ‖V‖ := by
  have hL (x y : A) (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) : ‖exp x - exp y‖ ≤ 2 * ‖x - y‖ := by
    have hm : max ‖y‖ ‖x‖ ≤ 1 / 2 := max_le hy hx
    have hm0 : 0 ≤ max ‖y‖ ‖x‖ := le_max_of_le_left (norm_nonneg _)
    have he := Real.abs_exp_sub_one_le (x := max ‖y‖ ‖x‖) (by rw [abs_of_nonneg hm0]; linarith)
    rw [abs_of_nonneg hm0] at he
    have he2 : Real.exp (max ‖y‖ ‖x‖) ≤ 2 := by linarith [le_abs_self (Real.exp (max ‖y‖ ‖x‖) - 1)]
    exact (norm_exp_sub_exp_le y x).trans (mul_le_mul_of_nonneg_right he2 (norm_nonneg _))
  have hn : ‖-a - -b‖ = ‖a - b‖ := by rw [← norm_neg]; congr 1; abel
  have h1 := hL a b ha hb
  have h2 := hL (-a) (-b) (by rwa [norm_neg]) (by rwa [norm_neg])
  rw [hn] at h2
  have h3 : ‖exp (-a)‖ ≤ 2 := norm_exp_le_two (by rwa [norm_neg])
  have h4 : ‖exp b‖ ≤ 2 := norm_exp_le_two hb
  calc ‖exp a * V * exp (-a) - exp b * V * exp (-b)‖ =
        ‖(exp a - exp b) * V * exp (-a) + exp b * V * (exp (-a) - exp (-b))‖ := by
        congr 1; noncomm_ring
    _ ≤ ‖exp a - exp b‖ * ‖V‖ * ‖exp (-a)‖ + ‖exp b‖ * ‖V‖ * ‖exp (-a) - exp (-b)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))))
    _ ≤ (2 * ‖a - b‖) * ‖V‖ * 2 + 2 * ‖V‖ * (2 * ‖a - b‖) := by gcongr
    _ = 8 * ‖a - b‖ * ‖V‖ := by ring

omit [NormOneClass A] in
theorem continuous_exp_smul_mul_mul_exp_neg_smul (Z V : A) :
    Continuous fun s : ℝ ↦ exp (s • Z) * V * exp (-(s • Z)) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
    (exp_continuous.comp (continuous_id.smul continuous_const).neg)

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_smul_le_of_mem_uIoc {s : ℝ} (hs : s ∈ Ι (0 : ℝ) 1) (Z : A) : ‖s • Z‖ ≤ ‖Z‖ := by
  rw [Set.uIoc_of_le zero_le_one] at hs
  rw [norm_smul, Real.norm_of_nonneg hs.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- **The left-normalised Dyson map is close to the identity**: for `‖Z‖ ≤ 1/2`,
`‖D exp(Z)[V] e^{-Z} - V‖ ≤ 6 ‖Z‖ ‖V‖`. -/
theorem norm_expDeriv_mul_exp_neg_sub_le {Z : A} (hZ : ‖Z‖ ≤ 1 / 2) (V : A) :
    ‖expDeriv Z V * exp (-Z) - V‖ ≤ 6 * ‖Z‖ * ‖V‖ := by
  have hint := (continuous_exp_smul_mul_mul_exp_neg_smul Z V).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have e : (∫ s in (0 : ℝ)..1, exp (s • Z) * V * exp (-(s • Z))) - V =
      ∫ s in (0 : ℝ)..1, (exp (s • Z) * V * exp (-(s • Z)) - V) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  rw [expDeriv_mul_exp_neg, e]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 * ‖Z‖ * ‖V‖)
    fun s hs ↦ ?_).trans (le_of_eq (by simp))
  have h := norm_smul_le_of_mem_uIoc hs Z
  calc ‖exp (s • Z) * V * exp (-(s • Z)) - V‖ ≤ 6 * ‖s • Z‖ * ‖V‖ :=
        norm_exp_mul_mul_exp_neg_sub_le (h.trans hZ) V
    _ ≤ 6 * ‖Z‖ * ‖V‖ := by gcongr

/-- **The left-normalised Dyson map is Lipschitz**: for `‖Z‖, ‖g‖ ≤ 1/2`,
`‖D exp(Z)[V] e^{-Z} - D exp(g)[V] e^{-g}‖ ≤ 8 ‖Z - g‖ ‖V‖`. -/
theorem norm_expDeriv_mul_exp_neg_sub_expDeriv_mul_exp_neg_le {Z g : A} (hZ : ‖Z‖ ≤ 1 / 2)
    (hg : ‖g‖ ≤ 1 / 2) (V : A) :
    ‖expDeriv Z V * exp (-Z) - expDeriv g V * exp (-g)‖ ≤ 8 * ‖Z - g‖ * ‖V‖ := by
  have hint (Y : A) := (continuous_exp_smul_mul_mul_exp_neg_smul Y V).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [expDeriv_mul_exp_neg, expDeriv_mul_exp_neg, ← intervalIntegral.integral_sub (hint Z) (hint g)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * ‖Z - g‖ * ‖V‖)
    fun s hs ↦ ?_).trans (le_of_eq (by simp))
  have e : s • Z - s • g = s • (Z - g) := (smul_sub s Z g).symm
  calc ‖exp (s • Z) * V * exp (-(s • Z)) - exp (s • g) * V * exp (-(s • g))‖ ≤
        8 * ‖s • Z - s • g‖ * ‖V‖ :=
        norm_exp_mul_mul_exp_neg_sub_exp_mul_mul_exp_neg_le
          ((norm_smul_le_of_mem_uIoc hs Z).trans hZ) ((norm_smul_le_of_mem_uIoc hs g).trans hg) V
    _ ≤ 8 * ‖Z - g‖ * ‖V‖ := by rw [e]; gcongr; exact norm_smul_le_of_mem_uIoc hs _

/-- `‖e^{ta} V e^{-ta}‖ ≤ e^{2 t ‖a‖} ‖V‖` for `t ≥ 0`. -/
theorem norm_exp_smul_mul_mul_exp_neg_smul_le (a V : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • a) * V * exp (-(t • a))‖ ≤ Real.exp (2 * t * ‖a‖) * ‖V‖ := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h₁ := norm_exp_le_exp_norm' (t • a)
  have h₂ := norm_exp_le_exp_norm' (-(t • a))
  rw [norm_neg, norm_smul, Real.norm_of_nonneg ht] at h₂
  rw [norm_smul, Real.norm_of_nonneg ht] at h₁
  calc ‖exp (t • a) * V * exp (-(t • a))‖ ≤ ‖exp (t • a)‖ * ‖V‖ * ‖exp (-(t • a))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (t * ‖a‖) * ‖V‖ * Real.exp (t * ‖a‖) := by gcongr
    _ = Real.exp (2 * t * ‖a‖) * ‖V‖ := by
        rw [mul_comm _ ‖V‖, mul_assoc, ← Real.exp_add]; ring_nf


/-- **Conjugation by `e^{ta}` moves by at most `2 t ‖a‖ e^{2 t ‖a‖}`**:
`‖e^{ta} V e^{-ta} - V‖ ≤ 2 t ‖a‖ e^{2 t ‖a‖} ‖V‖` for `t ≥ 0` (the velocity is `[a, ·]`). -/
theorem norm_exp_smul_mul_mul_exp_neg_smul_sub_le (a V : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • a) * V * exp (-(t • a)) - V‖ ≤ 2 * t * ‖a‖ * Real.exp (2 * t * ‖a‖) * ‖V‖ := by
  have hcomm (x : A) : ‖a * x - x * a‖ ≤ 2 * ‖a‖ * ‖x‖ := by
    have := norm_sub_le (a * x) (x * a)
    linarith [norm_mul_le a x, norm_mul_le x a, mul_comm ‖x‖ ‖a‖]
  set c := fun s : ℝ ↦ exp (s • a) * V * exp (-(s • a))
  have hc (s : ℝ) := hasDerivAt_exp_smul_mul_mul_exp_neg_smul a V s
  have hB (s : ℝ) : HasDerivAt (fun s ↦ 2 * s * ‖a‖ * Real.exp (2 * s * ‖a‖) * ‖V‖)
      ((2 * ‖a‖ * Real.exp (2 * s * ‖a‖) +
        2 * s * ‖a‖ * (Real.exp (2 * s * ‖a‖) * (2 * ‖a‖))) * ‖V‖) s := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ 2 * s * ‖a‖) (2 * ‖a‖) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).mul_const ‖a‖
    exact ((h₁.mul (h₁.exp)).mul_const ‖V‖)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s ↦ c s - V)
    (fun s _ ↦ ((hc s).sub_const V).continuousAt.continuousWithinAt)
    (fun s _ ↦ ((hc s).sub_const V).hasDerivWithinAt) (by simp [c]) hB ?_ ⟨ht, le_rfl⟩
  · exact key
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  refine (hcomm (c s)).trans ?_
  have h₁ := norm_exp_smul_mul_mul_exp_neg_smul_le a V hs0
  have h₂ : 0 ≤ 2 * s * ‖a‖ * (Real.exp (2 * s * ‖a‖) * (2 * ‖a‖)) * ‖V‖ := by positivity
  nlinarith [norm_nonneg a]

/-- **Second order**: `‖e^{ta} V e^{-ta} - V - t [a, V]‖ ≤ 2 t² ‖a‖² e^{2 t ‖a‖} ‖V‖`, `t ≥ 0`. -/
theorem norm_exp_smul_mul_mul_exp_neg_smul_sub_sub_le (a V : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • a) * V * exp (-(t • a)) - V - t • (a * V - V * a)‖ ≤
      2 * t ^ 2 * ‖a‖ ^ 2 * Real.exp (2 * t * ‖a‖) * ‖V‖ := by
  have hcomm (x : A) : ‖a * x - x * a‖ ≤ 2 * ‖a‖ * ‖x‖ := by
    have := norm_sub_le (a * x) (x * a)
    linarith [norm_mul_le a x, norm_mul_le x a, mul_comm ‖x‖ ‖a‖]
  set c := fun s : ℝ ↦ exp (s • a) * V * exp (-(s • a))
  have hc (s : ℝ) := hasDerivAt_exp_smul_mul_mul_exp_neg_smul a V s
  have hl (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s • (a * V - V * a)) (a * V - V * a) s := by
    simpa using (hasDerivAt_id s).smul_const (a * V - V * a)
  have hB (s : ℝ) : HasDerivAt (fun s ↦ 2 * s ^ 2 * ‖a‖ ^ 2 * Real.exp (2 * s * ‖a‖) * ‖V‖)
      ((2 * (2 * s) * ‖a‖ ^ 2 * Real.exp (2 * s * ‖a‖) +
        2 * s ^ 2 * ‖a‖ ^ 2 * (Real.exp (2 * s * ‖a‖) * (2 * ‖a‖))) * ‖V‖) s := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ 2 * s * ‖a‖) (2 * ‖a‖) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).mul_const ‖a‖
    have h₂ : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 * ‖a‖ ^ 2) (2 * (2 * s) * ‖a‖ ^ 2) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul 2).mul_const (‖a‖ ^ 2)
    exact ((h₂.mul (h₁.exp)).mul_const ‖V‖)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun s ↦ c s - V - s • (a * V - V * a))
    (fun s _ ↦ (((hc s).sub_const V).sub (hl s)).continuousAt.continuousWithinAt)
    (fun s _ ↦ (((hc s).sub_const V).sub (hl s)).hasDerivWithinAt) (by simp [c]) hB ?_
    ⟨ht, le_rfl⟩
  · exact key
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  have e : a * c s - c s * a - (a * V - V * a) = a * (c s - V) - (c s - V) * a := by noncomm_ring
  rw [e]
  refine (hcomm (c s - V)).trans ?_
  have h₁ := norm_exp_smul_mul_mul_exp_neg_smul_sub_le a V hs0
  have h₂ : 0 ≤ 2 * s ^ 2 * ‖a‖ ^ 2 * (Real.exp (2 * s * ‖a‖) * (2 * ‖a‖)) * ‖V‖ := by
    positivity
  nlinarith [norm_nonneg a]


/-- **The left-normalised Dyson map is within `‖X‖ e^{2‖X‖}` of the identity** (rs19 (R5-11),
first bound): `‖D exp(X)[V] e^{-X} - V‖ ≤ ‖X‖ e^{2 ‖X‖} ‖V‖`. -/
theorem norm_expDeriv_mul_exp_neg_sub_le_mul_exp (X V : A) :
    ‖expDeriv X V * exp (-X) - V‖ ≤ ‖X‖ * Real.exp (2 * ‖X‖) * ‖V‖ := by
  have hint := (continuous_exp_smul_mul_mul_exp_neg_smul X V).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have e : (∫ s in (0 : ℝ)..1, exp (s • X) * V * exp (-(s • X))) - V =
      ∫ s in (0 : ℝ)..1, (exp (s • X) * V * exp (-(s • X)) - V) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  rw [expDeriv_mul_exp_neg, e]
  set C := 2 * ‖X‖ * Real.exp (2 * ‖X‖) * ‖V‖
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun s ↦ C * s) (Filter.Eventually.of_forall fun s hs ↦ ?_)
    ((continuous_const.mul continuous_id : Continuous fun s : ℝ ↦ C * s).intervalIntegrable
      0 1)).trans (le_of_eq ?_)
  · have hs0 : 0 ≤ s := hs.1.le
    refine (norm_exp_smul_mul_mul_exp_neg_smul_sub_le X V hs0).trans ?_
    have : Real.exp (2 * s * ‖X‖) ≤ Real.exp (2 * ‖X‖) :=
      Real.exp_le_exp.2 (by nlinarith [norm_nonneg X, hs.2])
    have h0 : 0 ≤ 2 * s * ‖X‖ * ‖V‖ := by positivity
    calc 2 * s * ‖X‖ * Real.exp (2 * s * ‖X‖) * ‖V‖ =
          (2 * s * ‖X‖ * ‖V‖) * Real.exp (2 * s * ‖X‖) := by ring
      _ ≤ (2 * s * ‖X‖ * ‖V‖) * Real.exp (2 * ‖X‖) := mul_le_mul_of_nonneg_left this h0
      _ = C * s := by ring
  · rw [intervalIntegral.integral_const_mul, integral_id]
    ring

/-- **The left-normalised Dyson map to second order** (rs19 (R5-11), second bound):
`‖D exp(X)[V] e^{-X} - V - ½ [X, V]‖ ≤ (2/3) ‖X‖² e^{2 ‖X‖} ‖V‖`. -/
theorem norm_expDeriv_mul_exp_neg_sub_sub_le_mul_exp (X V : A) :
    ‖expDeriv X V * exp (-X) - V - (2⁻¹ : ℝ) • (X * V - V * X)‖ ≤
      2 / 3 * ‖X‖ ^ 2 * Real.exp (2 * ‖X‖) * ‖V‖ := by
  have hint := (continuous_exp_smul_mul_mul_exp_neg_smul X V).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have hlin : IntervalIntegrable (fun s : ℝ ↦ s • (X * V - V * X)) MeasureTheory.volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 1
  have e : (∫ s in (0 : ℝ)..1, exp (s • X) * V * exp (-(s • X))) - V -
      (2⁻¹ : ℝ) • (X * V - V * X) =
      ∫ s in (0 : ℝ)..1, (exp (s • X) * V * exp (-(s • X)) - V - s • (X * V - V * X)) := by
    rw [intervalIntegral.integral_sub (hint.sub intervalIntegrable_const) hlin,
      intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_smul_const, integral_id]
    norm_num
  rw [expDeriv_mul_exp_neg, e]
  set C := 2 * ‖X‖ ^ 2 * Real.exp (2 * ‖X‖) * ‖V‖
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun s ↦ C * s ^ 2) (Filter.Eventually.of_forall fun s hs ↦ ?_)
    ((continuous_const.mul (continuous_pow 2) : Continuous fun s : ℝ ↦ C * s ^ 2).intervalIntegrable
      0 1)).trans (le_of_eq ?_)
  · have hs0 : 0 ≤ s := hs.1.le
    refine (norm_exp_smul_mul_mul_exp_neg_smul_sub_sub_le X V hs0).trans ?_
    have : Real.exp (2 * s * ‖X‖) ≤ Real.exp (2 * ‖X‖) :=
      Real.exp_le_exp.2 (by nlinarith [norm_nonneg X, hs.2])
    have h0 : 0 ≤ 2 * s ^ 2 * ‖X‖ ^ 2 * ‖V‖ := by positivity
    calc 2 * s ^ 2 * ‖X‖ ^ 2 * Real.exp (2 * s * ‖X‖) * ‖V‖ =
          (2 * s ^ 2 * ‖X‖ ^ 2 * ‖V‖) * Real.exp (2 * s * ‖X‖) := by ring
      _ ≤ (2 * s ^ 2 * ‖X‖ ^ 2 * ‖V‖) * Real.exp (2 * ‖X‖) := mul_le_mul_of_nonneg_left this h0
      _ = C * s ^ 2 := by ring
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    ring

/-- **(R5-11) at small norm**: for `‖X‖ ≤ 1/4`, `‖D exp(X)[V] e^{-X} - V‖ ≤ 2 ‖X‖ ‖V‖` and
`‖D exp(X)[V] e^{-X} - V - ½ [X, V]‖ ≤ (4/3) ‖X‖² ‖V‖` (`e^{1/2} < 2`). -/
theorem norm_expDeriv_mul_exp_neg_sub_le_of_le {X : A} (hX : ‖X‖ ≤ 1 / 4) (V : A) :
    ‖expDeriv X V * exp (-X) - V‖ ≤ 2 * ‖X‖ * ‖V‖ ∧
      ‖expDeriv X V * exp (-X) - V - (2⁻¹ : ℝ) • (X * V - V * X)‖ ≤
        4 / 3 * ‖X‖ ^ 2 * ‖V‖ := by
  have hhalf : Real.exp (1 / 2) < 2 := by
    have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
  have he : Real.exp (2 * ‖X‖) ≤ 2 := (Real.exp_le_exp.2 (by linarith)).trans hhalf.le
  have h0 : 0 ≤ ‖X‖ * ‖V‖ := by positivity
  refine ⟨(norm_expDeriv_mul_exp_neg_sub_le_mul_exp X V).trans ?_,
    (norm_expDeriv_mul_exp_neg_sub_sub_le_mul_exp X V).trans ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg (norm_nonneg X) h0]

/-- **The left-normalised Dyson map is differentiable at `X = 0`** (rs19 (R5-4)'s `E_{1,A}`),
jointly in `(X, V)`: `(X, V) ↦ D exp(X)[V] e^{-X}` has derivative `(X, W) ↦ W + ½ (X V₀ - V₀ X)`
at `(0, V₀)`, from the second-order bound (`norm_expDeriv_mul_exp_neg_sub_sub_le_mul_exp`). -/
theorem hasFDerivAt_expDeriv_mul_exp_neg_zero (V₀ : A) :
    HasFDerivAt (fun p : A × A ↦ expDeriv p.1 p.2 * exp (-p.1))
      (ContinuousLinearMap.snd ℂ A A + (2⁻¹ : ℂ) •
        (((ContinuousLinearMap.mul ℂ A).flip V₀ - ContinuousLinearMap.mul ℂ A V₀) ∘L
          ContinuousLinearMap.fst ℂ A A)) (0, V₀) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun q : A × A ↦ ‖q‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound ((2 / 3 * ‖V₀‖ + 1) * Real.exp 2) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : A × A) one_pos] with q hq
  rw [Metric.mem_closedBall, dist_zero_right] at hq
  obtain ⟨X, W⟩ := q
  have hX : ‖X‖ ≤ ‖(X, W)‖ := norm_fst_le (X, W)
  have hW : ‖W‖ ≤ ‖(X, W)‖ := norm_snd_le (X, W)
  have he : Real.exp (2 * ‖X‖) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
  have hc : (2⁻¹ : ℂ) • (X * V₀ - V₀ * X) = (2⁻¹ : ℝ) • (X * V₀ - V₀ * X) := by
    rw [← Complex.coe_smul]; norm_num
  have e : expDeriv ((0, V₀) + (X, W) : A × A).1 ((0, V₀) + (X, W) : A × A).2 *
      exp (-((0, V₀) + (X, W) : A × A).1) - expDeriv (0, V₀).1 (0, V₀).2 * exp (-(0, V₀).1) -
      (ContinuousLinearMap.snd ℂ A A + (2⁻¹ : ℂ) •
        (((ContinuousLinearMap.mul ℂ A).flip V₀ - ContinuousLinearMap.mul ℂ A V₀) ∘L
          ContinuousLinearMap.fst ℂ A A)) (X, W) =
      (expDeriv X V₀ * exp (-X) - V₀ - (2⁻¹ : ℝ) • (X * V₀ - V₀ * X)) +
        (expDeriv X W * exp (-X) - W) := by
    simp only [Prod.mk_add_mk, zero_add, map_add, add_mul, neg_zero, exp_zero, mul_one,
      expDeriv_zero_apply, add_apply, ContinuousLinearMap.coe_snd', FunLike.coe_smul,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      Pi.smul_apply, sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', hc]
    abel
  rw [e, Real.norm_of_nonneg (by positivity)]
  refine (norm_add_le _ _).trans ?_
  have h₁ := norm_expDeriv_mul_exp_neg_sub_sub_le_mul_exp X V₀
  have h₂ := norm_expDeriv_mul_exp_neg_sub_le_mul_exp X W
  have hq0 : 0 ≤ ‖(X, W)‖ := norm_nonneg _
  have k₁ : 2 / 3 * ‖X‖ ^ 2 * Real.exp (2 * ‖X‖) * ‖V₀‖ ≤
      2 / 3 * ‖(X, W)‖ ^ 2 * Real.exp 2 * ‖V₀‖ := by gcongr
  have k₂ : ‖X‖ * Real.exp (2 * ‖X‖) * ‖W‖ ≤ ‖(X, W)‖ * Real.exp 2 * ‖(X, W)‖ := by gcongr
  nlinarith [Real.exp_pos 2, norm_nonneg V₀]

/-- **The left-normalised Dyson map preserves closed Lie subalgebras**: if the Lie subalgebra `𝔥`
is closed, `D exp(Z)[V] e^{-Z} = ∫₀¹ e^{s Z} V e^{-s Z} ds ∈ 𝔥` for `Z, V ∈ 𝔥`. -/
theorem expDeriv_mul_exp_neg_mem {𝔥 : LieSubalgebra ℂ A} (h𝔥 : IsClosed (𝔥 : Set A)) {Z V : A}
    (hZ : Z ∈ 𝔥) (hV : V ∈ 𝔥) : expDeriv Z V * exp (-Z) ∈ 𝔥 := by
  set S : Submodule ℝ A := 𝔥.toSubmodule.restrictScalars ℝ with hS_def
  have : IsClosed (S : Set A) := h𝔥
  have hz (m : A) : S.mkQL m = 0 ↔ m ∈ S := by
    simp [Submodule.mkQL_apply, Submodule.Quotient.mk_eq_zero]
  have hint := (continuous_exp_smul_mul_mul_exp_neg_smul Z V).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [expDeriv_mul_exp_neg]
  refine (hz _).1 ?_
  rw [← S.mkQL.intervalIntegral_comp_comm hint]
  have h0 (s : ℝ) : S.mkQL (exp (s • Z) * V * exp (-(s • Z))) = 0 :=
    (hz _).2 (exp_mul_mul_exp_neg_mem h𝔥 (S.smul_mem s hZ) hV)
  simp [h0]

end Dyson

section BCH

variable [NormOneClass A]

/-- **The logarithm of a product of exponentials stays in a closed Lie subalgebra** (the
membership half of the Baker–Campbell–Hausdorff theorem): there is `ρ > 0`, depending on `A`
only, such that for every closed Lie subalgebra `𝔥` and `x, y ∈ 𝔥` with
`‖x‖, ‖y‖ < ρ`, `log (e^y e^x) ∈ 𝔥`. Proof: `Z(t) = log (e^{t y} e^x)` starts at `x`, and its
velocity solves `D exp(Z)[Z′] e^{-Z} = y`; for `g ∈ 𝔥` near `Z` and `w ∈ 𝔥`,
`y - (D exp(g)[w] e^{-g} - w) ∈ 𝔥` is within `16 ‖y‖ ‖Z - g‖ + ‖Z′ - w‖ / 2` of `Z′`, so
`Z′` is Lipschitz modulo `𝔥` (`Submodule.mem_of_hasDerivWithinAt_infDist_le`). -/
theorem exists_localLog_exp_mul_exp_mem : ∃ ρ > 0, ∀ {𝔥 : LieSubalgebra ℂ A},
    IsClosed (𝔥 : Set A) →
      ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, ‖x‖ < ρ → ‖y‖ < ρ → localLog ℂ A (exp y * exp x) ∈ 𝔥 := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec ℂ A
  obtain ⟨r₁, hr₁, han₁⟩ := han.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hright₂⟩ := Metric.eventually_nhds_iff_ball.1 hright
  obtain ⟨r₃, hr₃, hleft₃⟩ := Metric.eventually_nhds_iff_ball.1 hleft
  have hc : ∀ᶠ a in 𝓝 (1 : A), ‖localLog ℂ A a‖ < 1 / 24 := by
    have h := han.continuousAt.tendsto
    rw [h0] at h
    have h' : ∀ᶠ a in 𝓝 (1 : A), localLog ℂ A a ∈ ball (0 : A) (1 / 24) :=
      h (Metric.ball_mem_nhds 0 (by norm_num))
    exact h'.mono fun a ha ↦ by simpa using ha
  obtain ⟨r₄, hr₄, hc₄⟩ := Metric.eventually_nhds_iff_ball.1 hc
  set r := min (min r₁ r₂) r₄ with hr_def
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hr₄
  have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  refine ⟨min r₃ (Real.log (1 + r) / 2), lt_min hr₃ (by positivity), ?_⟩
  intro 𝔥 h𝔥 x hx y hy hxρ hyρ
  set S : Submodule ℝ A := 𝔥.toSubmodule.restrictScalars ℝ with hS_def
  have hS : IsClosed (S : Set A) := h𝔥
  have hmem (z : A) : z ∈ S ↔ z ∈ 𝔥 := Iff.rfl
  set c : ℝ → A := fun t ↦ exp (t • y) * exp x with hc_def
  have hcd (t : ℝ) : HasDerivAt c (y * c t) t := by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) y t).mul_const (exp x)
    simpa [hc_def, mul_assoc] using h
  have hccont : Continuous c := continuous_iff_continuousAt.2 fun t ↦ (hcd t).continuousAt
  set U : Set ℝ := {t | ‖c t - 1‖ < r} with hU_def
  have hUo : IsOpen U := isOpen_lt (hccont.sub continuous_const).norm continuous_const
  have hIU : Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦ by
    have h1 := norm_exp_mul_exp_sub_one_le (t • y) x
    have h2 : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h3 : ‖t • y‖ + ‖x‖ < Real.log (1 + r) := by
      have := min_le_right r₃ (Real.log (1 + r) / 2)
      linarith
    have h4 : Real.exp (‖t • y‖ + ‖x‖) < 1 + r :=
      (Real.exp_lt_exp.2 h3).trans_eq (Real.exp_log (by linarith))
    simp only [hU_def, hc_def, mem_ofPred_eq]
    linarith
  have hball (t : ℝ) (ht : t ∈ U) : c t ∈ ball (1 : A) r := by
    rw [mem_ball, dist_eq_norm]
    exact ht
  set Z : ℝ → A := fun t ↦ localLog ℂ A (c t) with hZ_def
  set Z' : ℝ → A := fun t ↦ fderiv ℂ (localLog ℂ A) (c t) (y * c t) with hZ'_def
  have hZd (t : ℝ) (ht : t ∈ U) : HasDerivAt Z (Z' t) t := by
    have ha : AnalyticAt ℂ (localLog ℂ A) (c t) :=
      han₁ (c t) (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hball t ht))
    exact (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hcd t)
  have hexpZ (t : ℝ) (ht : t ∈ U) : exp (Z t) = c t :=
    hright₂ (c t) (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hball t ht))
  have hZn (t : ℝ) (ht : t ∈ U) : ‖Z t‖ < 1 / 24 :=
    hc₄ (c t) (ball_subset_ball (min_le_right _ _) (hball t ht))
  have hrel (t : ℝ) (ht : t ∈ U) : expDeriv (Z t) (Z' t) * exp (-Z t) = y := by
    have h1 : HasDerivAt (fun s ↦ exp (Z s)) (expDeriv (Z t) (Z' t)) t :=
      (hasFDerivAt_exp_expDeriv (Z t)).comp_hasDerivAt t (hZd t ht)
    have h2 : HasDerivAt (fun s ↦ exp (Z s)) (y * c t) t :=
      (hcd t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds ht) fun s hs ↦ hexpZ s hs)
    rw [h1.unique h2, ← hexpZ t ht, mul_assoc,
      ← exp_add_of_commute ((Commute.refl _).neg_right), add_neg_cancel, exp_zero, mul_one]
  have hZ'n (t : ℝ) (ht : t ∈ U) : ‖Z' t‖ ≤ 2 * ‖y‖ := by
    have h := norm_expDeriv_mul_exp_neg_sub_le (Z := Z t) (by linarith [hZn t ht]) (Z' t)
    rw [hrel t ht, norm_sub_rev] at h
    have h6 : 6 * ‖Z t‖ * ‖Z' t‖ ≤ 6 * (1 / 24) * ‖Z' t‖ := by gcongr; exact (hZn t ht).le
    linarith [norm_sub_norm_le (Z' t) y, norm_nonneg y]
  have hmain := Submodule.mem_of_hasDerivWithinAt_infDist_le S hS (K := 48 * ‖y‖)
    (by positivity) (f := Z) (f' := Z') (a := 0) (b := 1)
    (fun t ht ↦ (hZd t (hIU ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hZd t (hIU (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    ((hmem _).2 ?_) (fun t ht g hg ↦ ?_) 1 ⟨zero_le_one, le_rfl⟩
  · simpa [hZ_def, hc_def] using (hmem _).1 hmain
  · have h : Z 0 = x := by
      simp only [hZ_def, hc_def, zero_smul, exp_zero, one_mul]
      exact hleft₃ x (mem_ball_zero_iff.2 (hxρ.trans_le (min_le_left _ _)))
    rw [h]
    exact hx
  · have htU := hIU (Ico_subset_Icc_self ht)
    have hZt := hZn t htU
    have hZ't := hZ'n t htU
    by_cases hgn : ‖g‖ ≤ 1 / 12
    · have key (w : A) (hw : w ∈ S) :
          infDist (Z' t) S ≤ 16 * ‖y‖ * dist (Z t) g + 2⁻¹ * dist (Z' t) w := by
        have hg' : y - (expDeriv g w * exp (-g) - w) ∈ S :=
          S.sub_mem hy (S.sub_mem (expDeriv_mul_exp_neg_mem h𝔥 hg hw) hw)
        refine (infDist_le_dist_of_mem hg').trans ?_
        have e : dist (Z' t) (y - (expDeriv g w * exp (-g) - w)) =
            ‖-(expDeriv (Z t) (Z' t) * exp (-Z t) - expDeriv g (Z' t) * exp (-g)) -
              (expDeriv g (Z' t - w) * exp (-g) - (Z' t - w))‖ := by
          rw [dist_eq_norm, ← hrel t htU, map_sub, sub_mul]
          congr 1
          abel
        have h1 := norm_expDeriv_mul_exp_neg_sub_expDeriv_mul_exp_neg_le (Z := Z t) (g := g)
          (by linarith) (by linarith) (Z' t)
        have h2 := norm_expDeriv_mul_exp_neg_sub_le (Z := g) (by linarith) (Z' t - w)
        have h3 : 8 * ‖Z t - g‖ * ‖Z' t‖ ≤ 8 * ‖Z t - g‖ * (2 * ‖y‖) := by gcongr
        have h4 : 6 * ‖g‖ * ‖Z' t - w‖ ≤ 6 * (1 / 12) * ‖Z' t - w‖ := by gcongr
        rw [e, dist_eq_norm, dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        linarith
      have h2 : 2 * (infDist (Z' t) S - 16 * ‖y‖ * dist (Z t) g) ≤ infDist (Z' t) S :=
        (le_infDist ⟨0, S.zero_mem⟩).2 fun w hw ↦ by linarith [key w hw]
      have hd : 0 ≤ ‖y‖ * dist (Z t) g := by positivity
      linarith
    · rw [not_le] at hgn
      have hd : 1 / 24 ≤ dist (Z t) g := by
        rw [dist_comm, dist_eq_norm]
        linarith [norm_sub_norm_le g (Z t)]
      calc infDist (Z' t) S ≤ dist (Z' t) 0 := infDist_le_dist_of_mem S.zero_mem
        _ = ‖Z' t‖ := dist_zero_right _
        _ ≤ 48 * ‖y‖ * (1 / 24) := by linarith
        _ ≤ 48 * ‖y‖ * dist (Z t) g := by gcongr

end BCH

end NormedSpace
