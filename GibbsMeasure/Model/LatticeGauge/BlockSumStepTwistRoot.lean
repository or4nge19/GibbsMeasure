/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwistLink
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare

/-!
# CMP 99b (3.79) at two backgrounds: the root part of the one-step block-sum average

Said first: an INGREDIENT of CMP 99b (1985), (3.79) (extract B.md:319–327), not (3.79): the root
part `q(V)` of the carrier's one-step block-sum average `Q^B(V) = q(V) - D(V̄) Λ(V)`
(`stepBlockSumAverage`, a READING of the print's `Q(V)` over the block average (0.4) of
T. Bałaban, CMP 109 (1987)) is compared at two backgrounds whose loops of the double-contour
average of the coarse link `c` are within `r` of `1`, on Hermitian fields. The bound is LINEAR in
the move `β` of the links of the two blocks of `c`; the constants depend on `d`, `L` and the
colour algebra (a READING of "depends only on `d` and `L`", B.md:329) and are chosen before the
torus, the backgrounds, `c`, `β`, `η` and the field. The print obtains (3.79) from the analyticity
of `Q(exp (i B) V)` in `B` (B.md:317) and a Cauchy estimate; here (ALTERNATIVE PROOF)
`q(W) Y (c)` is the explicit derivative of the coordinate of `c`
(`hasDerivAt_argSelfAdjoint_blockAverage_twistField`, the carrier's form of CMP 98 (124)), and
each of its factors moves linearly with the background:
the transports and the linearised transports, the generator and the averaged link of `c`, and the
derivatives of the local logarithm near `1` and of the exponential near `0`, which are locally
Lipschitz as derivatives of analytic maps.

* `norm_mul_sub_mul_le_of_norm_sub_le`, `norm_apply_sub_apply_le_of_norm_sub_le`: a product and
  the value of an operator move by the moves of their factors;
* `AnalyticAt.exists_norm_fderiv_sub_fderiv_le`: the derivative of an analytic map is Lipschitz
  near the point;
* `norm_argDerivFormula_sub_le`: the derivative formula moves linearly with its inputs;
* `norm_blockAverageGenerator_le_of_arg`, `norm_blockAverageGenerator_sub_le_of_arg`: the
  generator of the double-contour average of `c` is small and moves linearly with the background;
* `coe_stepAverageDeriv_apply_eq_of_loops`: `q(W) Y (c)` is the derivative formula when the loops
  of `c` are near `1`;
* `exists_norm_stepAverageDeriv_sub_le`: THE ROOT PART, `‖q(V₁) Y (c) - q(V₀) Y (c)‖ ≤ C β η`.
-/

@[expose] public section

open Finset Complex
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-- Said first: algebra in a normed ring (no printed counterpart).

**A product moves by the moves of its factors**: `‖a₁ b₁ - a₀ b₀‖ ≤ α B + A β` when
`‖a₁ - a₀‖ ≤ α`, `‖b₁ - b₀‖ ≤ β`, `‖b₁‖ ≤ B` and `‖a₀‖ ≤ A`. -/
theorem norm_mul_sub_mul_le_of_norm_sub_le {R : Type*} [NonUnitalSeminormedRing R] {a₀ a₁ b₀ b₁ : R}
    {α β B A' : ℝ} (hα : ‖a₁ - a₀‖ ≤ α) (hβ : ‖b₁ - b₀‖ ≤ β) (hB : ‖b₁‖ ≤ B) (hA : ‖a₀‖ ≤ A') :
    ‖a₁ * b₁ - a₀ * b₀‖ ≤ α * B + A' * β := by
  have e : a₁ * b₁ - a₀ * b₀ = (a₁ - a₀) * b₁ + a₀ * (b₁ - b₀) := by
    rw [sub_mul, mul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
    ((norm_mul_le _ _).trans ?_))
  · exact mul_le_mul hα hB (norm_nonneg _) ((norm_nonneg _).trans hα)
  · exact mul_le_mul hA hβ (norm_nonneg _) ((norm_nonneg _).trans hA)

/-- Said first: linear algebra (no printed counterpart).

**The value of an operator moves by the moves of the operator and of the vector**:
`‖T₁ x₁ - T₀ x₀‖ ≤ α B + A β` when `‖T₁ - T₀‖ ≤ α`, `‖x₁ - x₀‖ ≤ β`, `‖x₁‖ ≤ B`, `‖T₀‖ ≤ A`. -/
theorem norm_apply_sub_apply_le_of_norm_sub_le {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {T₀ T₁ : E →L[ℝ] F} {x₀ x₁ : E}
    {α β B A' : ℝ} (hα : ‖T₁ - T₀‖ ≤ α) (hβ : ‖x₁ - x₀‖ ≤ β) (hB : ‖x₁‖ ≤ B) (hA : ‖T₀‖ ≤ A') :
    ‖T₁ x₁ - T₀ x₀‖ ≤ α * B + A' * β := by
  have e : T₁ x₁ - T₀ x₀ = (T₁ - T₀) x₁ + T₀ (x₁ - x₀) := by
    rw [_root_.sub_apply, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (((T₁ - T₀).le_opNorm _).trans ?_)
    ((T₀.le_opNorm _).trans ?_))
  · exact mul_le_mul hα hB (norm_nonneg _) ((norm_nonneg _).trans hα)
  · exact mul_le_mul hA hβ (norm_nonneg _) ((norm_nonneg _).trans hA)

omit [CStarAlgebra A] in
/-- Said first: a fact of analytic maps between real normed spaces (no printed counterpart); the
radius and the constant are not explicit.

**The derivative of an analytic map is Lipschitz near the point**: there are `ρ > 0` and `K ≥ 0`
with `‖f′(x) - f′(y)‖ ≤ K ‖x - y‖` for `x`, `y` within `ρ` of `x₀`. -/
theorem _root_.AnalyticAt.exists_norm_fderiv_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ x y : E, ‖x - x₀‖ < ρ → ‖y - x₀‖ < ρ →
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, s, hs, hK⟩ := hf.fderiv.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨ρ, K, hρ, K.2, fun x y hx hy ↦ ?_⟩
  have h := hK.dist_le_mul x (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
    y (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
  rwa [dist_eq_norm, dist_eq_norm] at h

/-- Said first: algebra in a C⋆-algebra (no printed counterpart); the shape is that of the
derivative of the coordinate of a coarse link (`coe_stepAverageDeriv_apply_eq_of_loops`).

**The derivative formula moves linearly with its inputs**: for weights `w ≥ 0` of sum `1`, if the
loops `u`, the vectors `a`, the derivatives `Dℓ(u)` and `De(z)`, the exponential `E(z)`, the
straight transport `S`, the vector `s` and the average `M` at two backgrounds satisfy the bounds
below, then the two values of `(De(z) (∑ₜ wₜ Dℓ(uₜ)(aₜ uₜ)) S + E(z) (s S)) M⋆` are within `K β η`,
`K` an explicit polynomial in the constants. -/
theorem norm_argDerivFormula_sub_le {τ : Type*} (T : Finset τ) (w : τ → ℝ)
    (hw : ∀ t ∈ T, 0 ≤ w t) (hw1 : ∑ t ∈ T, w t = 1) (Dℓ De : A → A →L[ℝ] A) (E : A → A)
    {z₀ z₁ S₀ S₁ s₀ s₁ M₀ M₁ : A} {u₀ u₁ a₀ a₁ : τ → A}
    {m L' Bℓ Kℓ Be Ke Cg CM β η : ℝ} (hm : 0 ≤ m) (hL' : 0 ≤ L') (hBℓ : 0 ≤ Bℓ) (hBe : 0 ≤ Be)
    (hη : 0 ≤ η) (hu₀ : ∀ t ∈ T, ‖u₀ t‖ ≤ 1) (hu₁ : ∀ t ∈ T, ‖u₁ t‖ ≤ 1)
    (hdu : ∀ t ∈ T, ‖u₁ t - u₀ t‖ ≤ m * β)
    (ha₀ : ∀ t ∈ T, ‖a₀ t‖ ≤ m * η) (ha₁ : ∀ t ∈ T, ‖a₁ t‖ ≤ m * η)
    (hda : ∀ t ∈ T, ‖a₁ t - a₀ t‖ ≤ m * (m + 1) * β * η)
    (hD₀ : ∀ t ∈ T, ‖Dℓ (u₀ t)‖ ≤ Bℓ) (hD₁ : ∀ t ∈ T, ‖Dℓ (u₁ t)‖ ≤ Bℓ)
    (hdD : ∀ t ∈ T, ‖Dℓ (u₁ t) - Dℓ (u₀ t)‖ ≤ Kℓ * (m * β))
    (hDe₀ : ‖De z₀‖ ≤ Be) (hdDe : ‖De z₁ - De z₀‖ ≤ Ke * β)
    (hE₀ : ‖E z₀‖ ≤ 1) (hdE : ‖E z₁ - E z₀‖ ≤ Cg * β)
    (hS₀ : ‖S₀‖ ≤ 1) (hS₁ : ‖S₁‖ ≤ 1) (hdS : ‖S₁ - S₀‖ ≤ L' * β)
    (hs₀ : ‖s₀‖ ≤ L' * η) (hs₁ : ‖s₁‖ ≤ L' * η) (hds : ‖s₁ - s₀‖ ≤ L' * (L' + 1) * β * η)
    (hM₁ : ‖M₁‖ ≤ 1) (hdM : ‖M₁ - M₀‖ ≤ CM * β) :
    ‖(De z₁ (∑ t ∈ T, w t • Dℓ (u₁ t) (a₁ t * u₁ t)) * S₁ + E z₁ * (s₁ * S₁)) * star M₁ -
        (De z₀ (∑ t ∈ T, w t • Dℓ (u₀ t) (a₀ t * u₀ t)) * S₀ + E z₀ * (s₀ * S₀)) * star M₀‖ ≤
      (Ke * (Bℓ * m) + Be * (Kℓ * m * m + Bℓ * (m * (m + 1) + m * m)) + Be * Bℓ * m * L' +
        Cg * L' + (L' * (L' + 1) + L' * L') + (Be * Bℓ * m + L') * CM) * β * η := by
  have hmη : 0 ≤ m * η := mul_nonneg hm hη
  have hx : ∀ (u a : τ → A), (∀ t ∈ T, ‖u t‖ ≤ 1) → (∀ t ∈ T, ‖a t‖ ≤ m * η) →
      ∀ t ∈ T, ‖a t * u t‖ ≤ m * η := fun u a hu ha t ht ↦
    (norm_mul_le _ _).trans ((mul_le_mul (ha t ht) (hu t ht) (norm_nonneg _) hmη).trans_eq
      (mul_one _))
  have hy : ∀ t ∈ T, ‖Dℓ (u₁ t) (a₁ t * u₁ t) - Dℓ (u₀ t) (a₀ t * u₀ t)‖ ≤
      (Kℓ * m * m + Bℓ * (m * (m + 1) + m * m)) * β * η := by
    intro t ht
    have h₁ := norm_mul_sub_mul_le_of_norm_sub_le (hda t ht) (hdu t ht) (hu₁ t ht) (ha₀ t ht)
    refine (norm_apply_sub_apply_le_of_norm_sub_le (hdD t ht) h₁ (hx u₁ a₁ hu₁ ha₁ t ht)
      (hD₀ t ht)).trans_eq ?_
    ring
  have hX : ∀ (u a : τ → A), (∀ t ∈ T, ‖u t‖ ≤ 1) → (∀ t ∈ T, ‖a t‖ ≤ m * η) →
      (∀ t ∈ T, ‖Dℓ (u t)‖ ≤ Bℓ) → ‖∑ t ∈ T, w t • Dℓ (u t) (a t * u t)‖ ≤ Bℓ * (m * η) := by
    intro u a hu ha hD
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ T, ‖w t • Dℓ (u t) (a t * u t)‖ ≤ ∑ t ∈ T, w t * (Bℓ * (m * η)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw t ht)]
          exact mul_le_mul_of_nonneg_left (((Dℓ (u t)).le_opNorm _).trans
            (mul_le_mul (hD t ht) (hx u a hu ha t ht) (norm_nonneg _) hBℓ)) (hw t ht)
      _ = Bℓ * (m * η) := by rw [← Finset.sum_mul, hw1, one_mul]
  have hX₁ := hX u₁ a₁ hu₁ ha₁ hD₁
  have hX₀ := hX u₀ a₀ hu₀ ha₀ hD₀
  have hdX : ‖∑ t ∈ T, w t • Dℓ (u₁ t) (a₁ t * u₁ t) - ∑ t ∈ T, w t • Dℓ (u₀ t) (a₀ t * u₀ t)‖ ≤
      (Kℓ * m * m + Bℓ * (m * (m + 1) + m * m)) * β * η := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ T, ‖w t • Dℓ (u₁ t) (a₁ t * u₁ t) - w t • Dℓ (u₀ t) (a₀ t * u₀ t)‖
        ≤ ∑ t ∈ T, w t * ((Kℓ * m * m + Bℓ * (m * (m + 1) + m * m)) * β * η) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw t ht)]
          exact mul_le_mul_of_nonneg_left (hy t ht) (hw t ht)
      _ = (Kℓ * m * m + Bℓ * (m * (m + 1) + m * m)) * β * η := by
          rw [← Finset.sum_mul, hw1, one_mul]
  have hP := norm_apply_sub_apply_le_of_norm_sub_le hdDe hdX hX₁ hDe₀
  have hP₀ : ‖De z₀ (∑ t ∈ T, w t • Dℓ (u₀ t) (a₀ t * u₀ t))‖ ≤ Be * (Bℓ * (m * η)) :=
    ((De z₀).le_opNorm _).trans (mul_le_mul hDe₀ hX₀ (norm_nonneg _) hBe)
  have hT₁ := norm_mul_sub_mul_le_of_norm_sub_le hP hdS hS₁ hP₀
  have hQ := norm_mul_sub_mul_le_of_norm_sub_le hds hdS hS₁ hs₀
  have hQ₁ : ‖s₁ * S₁‖ ≤ L' * η :=
    (norm_mul_le _ _).trans ((mul_le_mul hs₁ hS₁ (norm_nonneg _) (mul_nonneg hL' hη)).trans_eq
      (mul_one _))
  have hT₂ := norm_mul_sub_mul_le_of_norm_sub_le hdE hQ hQ₁ hE₀
  have hT₀ : ‖De z₀ (∑ t ∈ T, w t • Dℓ (u₀ t) (a₀ t * u₀ t)) * S₀ + E z₀ * (s₀ * S₀)‖ ≤
      Be * (Bℓ * (m * η)) + L' * η := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · exact (mul_le_mul hP₀ hS₀ (norm_nonneg _) (mul_nonneg hBe (mul_nonneg hBℓ hmη))).trans_eq
        (mul_one _)
    · refine (mul_le_mul hE₀ ((norm_mul_le _ _).trans ?_) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
      exact (mul_le_mul hs₀ hS₀ (norm_nonneg _) (mul_nonneg hL' hη)).trans_eq (mul_one _)
  have hT : ‖(De z₁ (∑ t ∈ T, w t • Dℓ (u₁ t) (a₁ t * u₁ t)) * S₁ + E z₁ * (s₁ * S₁)) -
      (De z₀ (∑ t ∈ T, w t • Dℓ (u₀ t) (a₀ t * u₀ t)) * S₀ + E z₀ * (s₀ * S₀))‖ ≤
      ((Ke * β) * (Bℓ * (m * η)) + Be * ((Kℓ * m * m + Bℓ * (m * (m + 1) + m * m)) * β * η)) *
          1 + Be * (Bℓ * (m * η)) * (L' * β) +
        (Cg * β * (L' * η) + 1 * (L' * (L' + 1) * β * η * 1 + L' * η * (L' * β))) := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hT₁ hT₂)
  have hstar₁ : ‖star M₁‖ ≤ 1 := by rwa [norm_star]
  have hstar : ‖star M₁ - star M₀‖ ≤ CM * β := by rwa [← star_sub, norm_star]
  refine (norm_mul_sub_mul_le_of_norm_sub_le hT hstar hstar₁ hT₀).trans_eq ?_
  ring

variable [Fintype ι] [LinearOrder ι]

/-- Said first: about the generator of the carrier's double-contour average (the block average
(0.4) of CMP 109), at a background whose loops of `c` are within `r` of `1`; `Ca` is a Lipschitz
constant of the argument near `1` (`exists_norm_argSelfAdjoint_sub_le`).

**The generator of the double-contour average is small**: if the argument is `Ca`-Lipschitz on
the unitaries within `r` of `1` and the loops of the double-contour average of `c` are within `r`
of `1`, the generator of the average of `c` has norm at most `Ca r`. -/
theorem norm_blockAverageGenerator_le_of_arg {L M : ℕ} [NeZero L] [NeZero M] {r Ca : ℝ}
    (hr : 0 ≤ r) (hCa : 0 ≤ Ca)
    (harg : ∀ u v : unitary A, ‖(u : A) - 1‖ ≤ r → ‖(v : A) - 1‖ ≤ r →
      ‖(Unitary.argSelfAdjoint u : A) - Unitary.argSelfAdjoint v‖ ≤ Ca * ‖(u : A) - v‖)
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (h : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) :
    ‖blockAverageGenerator (Pi.single · 1) L V (torusBlockCenter L M c.site) c.dir‖ ≤ Ca * r := by
  have hL : 0 < L := NeZero.pos L
  have h1 : (Unitary.argSelfAdjoint (1 : unitary A) : A) = 0 := by
    have h := argSelfAdjoint_expUnitary (A := A) (x := 0) (by simpa using Real.pi_pos)
    rw [selfAdjoint.expUnitary_zero] at h
    rw [h]
    rfl
  have hone : ‖((1 : unitary A) : A) - 1‖ ≤ r := by simpa using hr
  rw [blockAverageGenerator_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t ∈ loopIndex L, ‖loopWeight L t • (Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1)
        V (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) : A)‖
      ≤ ∑ t ∈ loopIndex L, loopWeight L t * (Ca * r) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
        refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos hL t).le
        have h2 := harg _ 1 (h t ht) hone
        rw [h1, sub_zero] at h2
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hCa)
        exact h t ht
    _ = Ca * r := by rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]

/-- Said first: about the generator of the carrier's double-contour average (the block average
(0.4) of CMP 109), at two backgrounds whose loops of `c` are within `r` of `1`; `Ca` is a
Lipschitz constant of the argument near `1`.

**The generator of the double-contour average moves linearly with the background**: if the
argument is `Ca`-Lipschitz on the unitaries within `r` of `1`, the loops of `c` are within `r` of
`1` at `V₀` and at `V₁`, and the links with both ends in the two blocks of `c` move by at most `β`,
the generators of the averages of `c` differ by at most `Ca · 2 (d + 1) L · β`. -/
theorem norm_blockAverageGenerator_sub_le_of_arg {L M : ℕ} [NeZero L] [NeZero M] {r Ca : ℝ}
    (hCa : 0 ≤ Ca)
    (harg : ∀ u v : unitary A, ‖(u : A) - 1‖ ≤ r → ‖(v : A) - 1‖ ≤ r →
      ‖(Unitary.argSelfAdjoint u : A) - Unitary.argSelfAdjoint v‖ ≤ Ca * ‖(u : A) - v‖)
    (V₀ V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    {β : ℝ} (hβ : 0 ≤ β)
    (h₀ : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r)
    (h₁ : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r)
    (hR : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) :
    ‖blockAverageGenerator (Pi.single · 1) L V₁ (torusBlockCenter L M c.site) c.dir -
        blockAverageGenerator (Pi.single · 1) L V₀ (torusBlockCenter L M c.site) c.dir‖ ≤
      Ca * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * β := by
  have hL : 0 < L := NeZero.pos L
  set m : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hm
  set y := torusBlockCenter L M c.site with hy
  rw [blockAverageGenerator_eq_sum, blockAverageGenerator_eq_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ t ∈ loopIndex (ι := ι) L,
      ‖loopWeight L t • (Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1) V₁ y
          (blockLoopWord L c.dir t.2.1 t.2.2)) : A) -
        loopWeight L t • (Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1) V₀ y
          (blockLoopWord L c.dir t.2.1 t.2.2)) : A)‖ ≤ loopWeight L t * (Ca * m * β) := by
    intro t ht
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
    refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos hL t).le
    refine (harg _ _ (h₁ t ht) (h₀ t ht)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCa
    refine (norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1) fun l hl ↦
      hR l (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).1
        (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).2).trans ?_
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have h₁' := length_le_of_mem_contourFamily hn hΓ
    have h₂' := length_le_of_mem_contourFamily hn hΓ'
    have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤ m := by
      rw [length_blockLoopWord, hm]
      exact_mod_cast (by nlinarith :
        t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L)
    exact mul_le_mul_of_nonneg_right hlen hβ
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]

/-- Said first: about the carrier's linearised average `stepAverageDeriv` (the root part `q(W)` of
the one-step block-sum average over the block average (0.4) of CMP 109), on Hermitian fields; `ℓ`
is any local logarithm with the properties of `exists_log_fderiv`.

**The root part is the derivative formula**: where the coordinate of `c` is differentiable at `0`
and the loops of the double-contour average of `c` are within `r` of `1`, with `uₜ` the loops,
`Y₀` the generator and `S` the straight transport,
`q(W) Y (c) = -i (D exp (i Y₀) (∑ₜ wₜ Dℓ(uₜ) (i hₜ(Y) uₜ)) S + e^{i Y₀} (i h_S(Y)) S) W̄(c)⋆`. -/
theorem coe_stepAverageDeriv_apply_eq_of_loops {ℓ : A → A} {r Cℓ : ℝ}
    (hℓ : ∀ a : A, ‖a - 1‖ < r →
      AnalyticAt ℝ ℓ a ∧ ‖fderiv ℝ ℓ a - ContinuousLinearMap.id ℝ A‖ ≤ Cℓ * ‖a - 1‖)
    (hℓ1 : fderiv ℝ ℓ 1 = ContinuousLinearMap.id ℝ A)
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < r → (Unitary.argSelfAdjoint u : A) = -(I • ℓ u))
    (hr : 0 < r) {L M : ℕ} [NeZero L] [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hW : DifferentiableAt ℝ (fun Y ↦ stepCoord L M W Y c) 0)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    (stepAverageDeriv L M W Y c : A) =
      -(I • ((fderiv ℝ NormedSpace.exp
            (I • blockAverageGenerator (Pi.single · 1) L W (torusBlockCenter L M c.site) c.dir)
            (∑ t ∈ loopIndex L, loopWeight L t •
              fderiv ℝ ℓ ((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
                (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A)
                ((I • pathHolonomyDeriv W (Pi.single · 1) Y (torusBlockCenter L M c.site)
                    (blockLoopWord L c.dir t.2.1 t.2.2)) *
                  ((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
                    (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A))) *
            ((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
              (List.replicate L (c.dir, true)) : unitary A) : A) +
          NormedSpace.exp
              (I • blockAverageGenerator (Pi.single · 1) L W (torusBlockCenter L M c.site) c.dir) *
            ((I • pathHolonomyDeriv W (Pi.single · 1) Y (torusBlockCenter L M c.site)
                (List.replicate L (c.dir, true))) *
              ((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
                (List.replicate L (c.dir, true)) : unitary A) : A))) *
          star ((torusBlockAverageMap L M W c : unitary A) : A))) :=
  (hasDerivAt_coe_stepCoord_smul W c hW Y).unique
    (hasDerivAt_argSelfAdjoint_blockAverage_twistField (Pi.single · 1) W hℓ hℓ1 harg hr L
      (torusBlockCenter L M c.site) c.dir Y hloops)

/-- Said first: about the carrier's linearised average `stepAverageDeriv` (the root part `q(V)` of
the one-step block-sum average `Q^B(V) = q(V) - D(V̄) Λ(V)`, a READING of the print's `Q(V)` over
the block average (0.4) of CMP 109), on Hermitian fields; the constants depend on `d`, `L` and the
colour algebra (a READING of "depends only on `d` and `L`", CMP 99b extract B.md:329) and are
chosen BEFORE the torus, the backgrounds, `c`, `β`, `η` and `Y`; the hypothesis is on the loops
of the double-contour average of `c` at BOTH backgrounds (in the place of the domain (3.37)) and
on the move of the links of the two blocks of `c`; an INGREDIENT of CMP 99b (3.79) (extract
B.md:319–327), not (3.79); the route is not the print's (ALTERNATIVE PROOF: the explicit
derivative and Lipschitz factors, not analyticity in `B` and a Cauchy estimate, B.md:317).

**The root part of the one-step average moves linearly with the background**: there are `r > 0`
and `C ≥ 0` such that on every torus `(ℤ/LM)^ι`, if the loops of the double-contour average of
`c` are within `r` of `1` at `V₀` and at `V₁`, and the links with both ends in the two blocks of
`c` move by at most `β`, then for every `Y` with `‖Y‖ ≤ η`,
`‖q(V₁) Y (c) - q(V₀) Y (c)‖ ≤ C β η`. -/
theorem exists_norm_stepAverageDeriv_sub_le (L : ℕ) [NeZero L] :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M]
      (V₀ V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      {β η : ℝ} (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A), 0 ≤ β → 0 ≤ η →
      (∀ l, ‖Y l‖ ≤ η) →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ l : LatticeLink (ι → ZMod (L * M)) ι,
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) →
      ‖(stepAverageDeriv L M V₁ Y c : A) - stepAverageDeriv L M V₀ Y c‖ ≤ C * β * η := by
  have hL : 0 < L := NeZero.pos L
  obtain ⟨ℓ, rℓ, Cℓ, hrℓ, hℓ, hℓ1, hargℓ⟩ := exists_log_fderiv (A := A)
  obtain ⟨Ce, ρe, hρe, hexpD⟩ := exists_exp_fderiv (A := A)
  obtain ⟨ρℓ, Kℓ, hρℓ, hKℓ, hLipℓ⟩ :=
    (hℓ 1 (by simpa using hrℓ)).1.exists_norm_fderiv_sub_fderiv_le
  obtain ⟨ρx, Kx, hρx, hKx, hLipx⟩ :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := A) 0).exists_norm_fderiv_sub_fderiv_le
  obtain ⟨ra, Ca, hra, hCa, harg⟩ := exists_norm_argSelfAdjoint_sub_le A
  obtain ⟨rM, CM, hrM, hCM, hMb⟩ := exists_norm_torusBlockAverageMap_sub_le (ι := ι) (A := A) L
  obtain ⟨rA, hrA, HargA⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set m : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hρ0 : 0 < min ρe ρx := lt_min hρe hρx
  obtain ⟨R₀, hR₀⟩ : ∃ R : ℝ,
      R = min (min (min rℓ ρℓ) (min ra rM)) (min rA (min ρe ρx / (Ca + 1))) := ⟨_, rfl⟩
  have hR₀0 : 0 < R₀ := hR₀ ▸ lt_min (lt_min (lt_min hrℓ hρℓ) (lt_min hra hrM))
    (lt_min hrA (div_pos hρ0 (by linarith)))
  have h₁R : R₀ ≤ min (min rℓ ρℓ) (min ra rM) := hR₀ ▸ min_le_left _ _
  have h₂R : R₀ ≤ min rA (min ρe ρx / (Ca + 1)) := hR₀ ▸ min_le_right _ _
  have hr0 : 0 < R₀ / 2 := half_pos hR₀0
  have hrR : R₀ / 2 < R₀ := half_lt_self hR₀0
  have hrℓ' : R₀ / 2 < rℓ := hrR.trans_le (h₁R.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρℓ' : R₀ / 2 < ρℓ := hrR.trans_le (h₁R.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hra' : R₀ / 2 ≤ ra := hrR.le.trans (h₁R.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrM' : R₀ / 2 ≤ rM := hrR.le.trans (h₁R.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrA' : R₀ / 2 < rA := hrR.trans_le (h₂R.trans (min_le_left _ _))
  have hrg : Ca * (R₀ / 2) < min ρe ρx := by
    have h3 : R₀ / 2 < min ρe ρx / (Ca + 1) := hrR.trans_le (h₂R.trans (min_le_right _ _))
    rw [lt_div_iff₀ (by linarith)] at h3
    nlinarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Kx * (Ca * m) * ((1 + |Cℓ| * |rℓ|) * m) +
      (1 + |Ce| * |ρe|) * (Kℓ * m * m + (1 + |Cℓ| * |rℓ|) * (m * (m + 1) + m * m)) +
      (1 + |Ce| * |ρe|) * (1 + |Cℓ| * |rℓ|) * m * L + Ca * m * L + (L * (L + 1) + L * L) +
      ((1 + |Ce| * |ρe|) * (1 + |Cℓ| * |rℓ|) * m + L) * CM := ⟨_, rfl⟩
  refine ⟨R₀ / 2, |K|, hr0, abs_nonneg _, fun M _ V₀ V₁ c β η Y hβ hη hY h₀ h₁ hR ↦ ?_⟩
  have hS : ∀ W : LatticeLink (ι → ZMod (L * M)) ι → unitary A,
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ R₀ / 2) →
      DifferentiableAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 := fun W hW ↦
    (analyticAt_stepCoord_apply hrA (fun hf h₀ ↦ HargA hf h₀) W c
      fun t ht ↦ (hW t ht).trans_lt hrA').differentiableAt
  rw [coe_stepAverageDeriv_apply_eq_of_loops hℓ hℓ1 hargℓ hrℓ V₁ c (hS V₁ h₁) Y
      fun t ht ↦ (h₁ t ht).trans_lt hrℓ',
    coe_stepAverageDeriv_apply_eq_of_loops hℓ hℓ1 hargℓ hrℓ V₀ c (hS V₀ h₀) Y
      fun t ht ↦ (h₀ t ht).trans_lt hrℓ',
    neg_sub_neg, ← smul_sub, norm_smul, Complex.norm_I, one_mul, norm_sub_rev]
  set y := torusBlockCenter L M c.site with hy
  have hU : ∀ u : unitary A, ‖(u : A)‖ ≤ 1 := fun u ↦ by
    rcases subsingleton_or_nontrivial A with h | h
    · simp [Subsingleton.elim (u : A) 0]
    · exact (CStarRing.norm_coe_unitary u).le
  have hlen : ∀ t ∈ loopIndex (ι := ι) L,
      ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤ m := fun t ht ↦ by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have h₁' := length_le_of_mem_contourFamily hn hΓ
    have h₂' := length_le_of_mem_contourFamily hn hΓ'
    rw [length_blockLoopWord, hm]
    exact_mod_cast (by nlinarith :
      t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L)
  have hRl : ∀ t ∈ loopIndex (ι := ι) L, ∀ l ∈ pathLinks (Pi.single · 1) y
      (blockLoopWord L c.dir t.2.1 t.2.2), ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β :=
    fun t ht l hl ↦ hR l (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).1
      (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).2
  have hRs : ∀ l ∈ pathLinks (Pi.single · 1) y (List.replicate L (c.dir, true)),
      ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β :=
    fun l hl ↦ hR l (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).1
      (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).2
  -- the loops
  have hdu : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) V₁ y (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) :
        A) - pathHolonomy (Pi.single · 1) V₀ y (blockLoopWord L c.dir t.2.1 t.2.2)‖ ≤ m * β :=
    fun t ht ↦ (norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1) (hRl t ht)).trans
      (mul_le_mul_of_nonneg_right (hlen t ht) hβ)
  have ha : ∀ W : LatticeLink (ι → ZMod (L * M)) ι → unitary A, ∀ t ∈ loopIndex (ι := ι) L,
      ‖I • pathHolonomyDeriv W (Pi.single · 1) Y y (blockLoopWord L c.dir t.2.1 t.2.2)‖ ≤
        m * η := fun W t ht ↦ by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_pathHolonomyDeriv_le W (Pi.single · 1) Y hY y _).trans
      (mul_le_mul_of_nonneg_right (hlen t ht) hη)
  have hda : ∀ t ∈ loopIndex (ι := ι) L,
      ‖I • pathHolonomyDeriv V₁ (Pi.single · 1) Y y (blockLoopWord L c.dir t.2.1 t.2.2) -
        I • pathHolonomyDeriv V₀ (Pi.single · 1) Y y (blockLoopWord L c.dir t.2.1 t.2.2)‖ ≤
        m * (m + 1) * β * η := fun t ht ↦ by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
    refine (norm_pathHolonomyDeriv_sub_le_of_pathLinks (Pi.single · 1) Y hβ hY
      (hRl t ht)).trans ?_
    have h0 : (0 : ℝ) ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (hlen t ht) (by linarith [hlen t ht]) (by linarith) hm0) hβ) hη
  -- the derivative of the local logarithm
  have hDℓb : ∀ a : A, ‖a - 1‖ < rℓ → ‖fderiv ℝ ℓ a‖ ≤ 1 + |Cℓ| * |rℓ| := fun a ha ↦ by
    refine (norm_le_insert' _ (ContinuousLinearMap.id ℝ A)).trans
      (add_le_add ContinuousLinearMap.norm_id_le ?_)
    exact (hℓ a ha).2.trans (mul_le_mul (le_abs_self _) (ha.le.trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _))
  have hdD : ∀ t ∈ loopIndex (ι := ι) L,
      ‖fderiv ℝ ℓ ((pathHolonomy (Pi.single · 1) V₁ y (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) -
        fderiv ℝ ℓ ((pathHolonomy (Pi.single · 1) V₀ y (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A)‖ ≤ Kℓ * (m * β) := fun t ht ↦
    (hLipℓ _ _ ((h₁ t ht).trans_lt hρℓ') ((h₀ t ht).trans_lt hρℓ')).trans
      (mul_le_mul_of_nonneg_left (hdu t ht) hKℓ)
  -- the generators and the exponential
  have hargr : ∀ u v : unitary A, ‖(u : A) - 1‖ ≤ R₀ / 2 → ‖(v : A) - 1‖ ≤ R₀ / 2 →
      ‖(Unitary.argSelfAdjoint u : A) - Unitary.argSelfAdjoint v‖ ≤ Ca * ‖(u : A) - v‖ :=
    fun u v hu hv ↦ harg u v (hu.trans hra') (hv.trans hra')
  have hg₀ := norm_blockAverageGenerator_le_of_arg hr0.le hCa hargr V₀ c h₀
  have hg₁ := norm_blockAverageGenerator_le_of_arg hr0.le hCa hargr V₁ c h₁
  have hgd := norm_blockAverageGenerator_sub_le_of_arg hCa hargr V₀ V₁ c hβ h₀ h₁ hR
  have hz : ∀ g : A, ‖g‖ ≤ Ca * (R₀ / 2) → ‖I • g‖ < ρe ∧ ‖I • g - 0‖ < ρx := fun g hg ↦ by
    rw [sub_zero, norm_smul, Complex.norm_I, one_mul]
    exact ⟨(hg.trans_lt hrg).trans_le (min_le_left _ _),
      (hg.trans_lt hrg).trans_le (min_le_right _ _)⟩
  have hDe₀ : ‖fderiv ℝ NormedSpace.exp
      (I • blockAverageGenerator (Pi.single · 1) L V₀ y c.dir)‖ ≤ 1 + |Ce| * |ρe| := by
    refine (norm_le_insert' _ (ContinuousLinearMap.id ℝ A)).trans
      (add_le_add ContinuousLinearMap.norm_id_le ?_)
    exact (hexpD _ (hz _ hg₀).1).trans (mul_le_mul (le_abs_self _) ((hz _ hg₀).1.le.trans
      (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
  have hdDe : ‖fderiv ℝ NormedSpace.exp (I • blockAverageGenerator (Pi.single · 1) L V₁ y c.dir) -
      fderiv ℝ NormedSpace.exp (I • blockAverageGenerator (Pi.single · 1) L V₀ y c.dir)‖ ≤
      Kx * (Ca * m) * β := by
    refine (hLipx _ _ (hz _ hg₁).2 (hz _ hg₀).2).trans ?_
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
    calc Kx * ‖blockAverageGenerator (Pi.single · 1) L V₁ y c.dir -
          blockAverageGenerator (Pi.single · 1) L V₀ y c.dir‖ ≤ Kx * (Ca * m * β) :=
          mul_le_mul_of_nonneg_left hgd hKx
      _ = Kx * (Ca * m) * β := by ring
  have hE₀ : ‖NormedSpace.exp (I • blockAverageGenerator (Pi.single · 1) L V₀ y c.dir)‖ ≤ 1 := by
    have h := hU (selfAdjoint.expUnitary
      ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V₀ y c.dir⟩)
    rwa [selfAdjoint.expUnitary_coe] at h
  have hdE : ‖NormedSpace.exp (I • blockAverageGenerator (Pi.single · 1) L V₁ y c.dir) -
      NormedSpace.exp (I • blockAverageGenerator (Pi.single · 1) L V₀ y c.dir)‖ ≤ Ca * m * β := by
    have h := selfAdjoint.lipschitzWith_expUnitary.dist_le_mul
      (⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V₁ y c.dir⟩ : selfAdjoint A)
      ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V₀ y c.dir⟩
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe] at h
    exact h.trans hgd
  -- the straight transports
  have hdS : ‖((pathHolonomy (Pi.single · 1) V₁ y (List.replicate L (c.dir, true)) : unitary A) :
      A) - pathHolonomy (Pi.single · 1) V₀ y (List.replicate L (c.dir, true))‖ ≤ L * β := by
    have h := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1) hRs
    rwa [List.length_replicate] at h
  have hs : ∀ W : LatticeLink (ι → ZMod (L * M)) ι → unitary A,
      ‖I • pathHolonomyDeriv W (Pi.single · 1) Y y (List.replicate L (c.dir, true))‖ ≤ L * η :=
    fun W ↦ by
      rw [norm_smul, Complex.norm_I, one_mul]
      have h := norm_pathHolonomyDeriv_le W (Pi.single · 1) Y hY y (List.replicate L (c.dir, true))
      rwa [List.length_replicate] at h
  have hds : ‖I • pathHolonomyDeriv V₁ (Pi.single · 1) Y y (List.replicate L (c.dir, true)) -
      I • pathHolonomyDeriv V₀ (Pi.single · 1) Y y (List.replicate L (c.dir, true))‖ ≤
      L * (L + 1) * β * η := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
    have h := norm_pathHolonomyDeriv_sub_le_of_pathLinks (Pi.single · 1) Y hβ hY hRs
    rwa [List.length_replicate] at h
  -- the averaged link
  have hdM : ‖((torusBlockAverageMap L M V₁ c : unitary A) : A) - torusBlockAverageMap L M V₀ c‖ ≤
      CM * β :=
    hMb M V₀ V₁ c hβ (fun t ht ↦ (h₀ t ht).trans hrM') (fun t ht ↦ (h₁ t ht).trans hrM') hR
  have hB1 : (0 : ℝ) ≤ 1 + |Cℓ| * |rℓ| := by positivity
  have hB2 : (0 : ℝ) ≤ 1 + |Ce| * |ρe| := by positivity
  refine (norm_argDerivFormula_sub_le (loopIndex L) (loopWeight L)
    (fun t _ ↦ (loopWeight_pos hL t).le) (sum_loopWeight hL) (fderiv ℝ ℓ)
    (fderiv ℝ NormedSpace.exp) NormedSpace.exp
    (z₀ := I • blockAverageGenerator (Pi.single · 1) L V₀ y c.dir)
    (z₁ := I • blockAverageGenerator (Pi.single · 1) L V₁ y c.dir)
    (S₀ := ((pathHolonomy (Pi.single · 1) V₀ y (List.replicate L (c.dir, true)) : unitary A) : A))
    (S₁ := ((pathHolonomy (Pi.single · 1) V₁ y (List.replicate L (c.dir, true)) : unitary A) : A))
    (s₀ := I • pathHolonomyDeriv V₀ (Pi.single · 1) Y y (List.replicate L (c.dir, true)))
    (s₁ := I • pathHolonomyDeriv V₁ (Pi.single · 1) Y y (List.replicate L (c.dir, true)))
    (M₀ := ((torusBlockAverageMap L M V₀ c : unitary A) : A))
    (M₁ := ((torusBlockAverageMap L M V₁ c : unitary A) : A))
    (u₀ := fun t ↦ ((pathHolonomy (Pi.single · 1) V₀ y (blockLoopWord L c.dir t.2.1 t.2.2) :
      unitary A) : A))
    (u₁ := fun t ↦ ((pathHolonomy (Pi.single · 1) V₁ y (blockLoopWord L c.dir t.2.1 t.2.2) :
      unitary A) : A))
    (a₀ := fun t ↦ I • pathHolonomyDeriv V₀ (Pi.single · 1) Y y (blockLoopWord L c.dir t.2.1 t.2.2))
    (a₁ := fun t ↦ I • pathHolonomyDeriv V₁ (Pi.single · 1) Y y (blockLoopWord L c.dir t.2.1 t.2.2))
    (Ke := Kx * (Ca * m)) (Cg := Ca * m)
    hm0 (Nat.cast_nonneg L) hB1 hB2 hη (fun _ _ ↦ hU _) (fun _ _ ↦ hU _) hdu (ha V₀) (ha V₁) hda
    (fun t ht ↦ hDℓb _ ((h₀ t ht).trans_lt hrℓ')) (fun t ht ↦ hDℓb _ ((h₁ t ht).trans_lt hrℓ'))
    hdD hDe₀ hdDe hE₀ hdE (hU _) (hU _) hdS (hs V₀) (hs V₁) hds (hU _) hdM).trans ?_
  rw [hK]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hβ) hη

end LatticeGauge
