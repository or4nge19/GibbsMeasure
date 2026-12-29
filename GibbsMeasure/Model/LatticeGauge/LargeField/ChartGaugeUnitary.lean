/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransformOf
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# The levels of the formula CMP 98 (106) are unitary in the ball of the local logarithm

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99 (1985), 75 (CMP 99a), the proof of Theorem 4, PDF p. 88:
"`|u₁(x) − 1| ≦ Σ_{n=j−1}^{0} (|(R̄ⁿ_{0,x_{n+1}}Ū̄₁ⁿ)‾ − 1|
+ |(R̄ⁿ_{0,x_{n+1}}Ū̄₁ⁿ)(Γ_{x_{n+1},x_n}) − 1|)
≦ 2 Σ_{n=0}^{j−1} max_{x∈B(x_{n+1})} |(1/i) log(R̄ⁿ_{0,x_{n+1}}Ū̄₁ⁿ)(Γ_{x_{n+1},x})|` (1.70)".
Both inequalities use that the factors of the gauge of CMP 98 (106) are unitary: the first is the
triangle inequality for products of unitaries, the second `|e^{iθ} − 1| ≦ |θ|`. This file proves
that unitarity, together with the linear bounds of one bracket and of the levels.

When the relative contour variables `r` lie in the ball of the local logarithm — `exp (log r) = r`
and `‖log r‖ ≤ λ < δ`, `δ` a radius on which the local logarithm inverts the exponential — the
logarithms are skew-adjoint, the exponential of their average (105) is unitary and within `λ` of
`1`, the bracket of (106) is unitary and within `2λ` of `1`, and the levels (107) are unitary and
within `2 Σ_{m<i} λₘ` of `1`: the second line of (1.70) in the print's linear form.

**Weaker than the print, said first.** The radius `δ` is a binder with the hypothesis that the local
logarithm inverts the exponential on the `δ`-ball (the carrier gives such a `δ > 0`,
`exists_localLog_exp_eq_of_norm_lt`, a constant of the algebra only); the print has no such radius,
its logarithm is the principal one near `1`. The smallness `λ < δ` is asked of the bounds of the
logarithms. The whole torus; one bound per level (the print: the maximum over the block of the
ancestor of `x`); no average of fields enters (`W₀`, `W` are arbitrary families of level fields,
standing for the backgrounds and the double-bar averages of CMP 98 (90)–(91)). Over a transport `T`
the values of `φ : G →* Aˣ` are assumed unitary; the levels over a transport are then a unit-valued
family, unitary here, not shown to be a gauge transformation of the `G`-valued fields. No statement
here has flatness as a hypothesis: each holds at every family `W₀` of level fields; the tier names
its use. (1.71) is not here.

* Lemmas of the C⋆-algebra: `exp_mem_unitary_and_norm_exp_sub_one_le` (`star a = −a` gives a
  unitary `exp a` within `‖a‖` of `1`, from `Unitary.norm_expUnitary_sub_one_le`),
  `mem_skewAdjoint_of_exp_mem_unitary`, `mem_skewAdjoint_localLog_and_norm_sub_one_le`,
  `sum_smul_localLog_mem_skewAdjoint_and_norm_le`, `exp_neg_mul_mem_unitary_and_norm_sub_one_le`,
  `mem_unitary_and_norm_sub_one_le_sum_of_recursion` (the recursion (107) in the abstract).
* Over a transport: `relativeLogAverageOf_mem_skewAdjoint_and_norm_le`,
  `mem_unitary_and_norm_chartGaugeFactorOf_sub_one_le`,
  `mem_unitary_and_norm_chartGaugeLevelOf_sub_one_le`.
* At the axial word, in the objects of `ChartGaugeTransform` only:
  `relativeLogAverage_mem_skewAdjoint_and_norm_le`,
  `mem_unitary_and_norm_chartGaugeFactor_sub_one_le`,
  `mem_unitary_and_norm_chartGaugeLevel_sub_one_le`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Lemmas of the C⋆-algebra -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the C⋆-algebra (home: Mathlib `Analysis/CStarAlgebra/Exponential`). **A skew-adjoint
exponential is unitary and within the norm of its exponent of `1`**: `star a = −a` gives
`exp a ∈ unitary A` and `‖exp a − 1‖ ≤ ‖a‖` (`Unitary.norm_expUnitary_sub_one_le` at `x = −i a`). -/
theorem exp_mem_unitary_and_norm_exp_sub_one_le {a : A} (ha : a ∈ skewAdjoint A) :
    NormedSpace.exp a ∈ unitary A ∧ ‖NormedSpace.exp a - 1‖ ≤ ‖a‖ := by
  have hs : star a = -a := skewAdjoint.mem_iff.1 ha
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hx : -(Complex.I • a) ∈ selfAdjoint A := by
    rw [selfAdjoint.mem_iff, star_neg, star_smul, hs, hI, neg_smul, smul_neg, neg_neg]
  have hIx : Complex.I • (-(Complex.I • a)) = a := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have he : ((selfAdjoint.expUnitary ⟨-(Complex.I • a), hx⟩ : unitary A) : A) =
      NormedSpace.exp a := by
    rw [selfAdjoint.expUnitary_coe]
    exact congrArg NormedSpace.exp hIx
  have hn : ‖(⟨-(Complex.I • a), hx⟩ : selfAdjoint A)‖ = ‖a‖ := by
    change ‖-(Complex.I • a)‖ = ‖a‖
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact (selfAdjoint.expUnitary _).2
  · have h := Unitary.norm_expUnitary_sub_one_le (A := A) ⟨-(Complex.I • a), hx⟩
    rw [he, hn] at h
    exact h

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the C⋆-algebra. **An exponent in the ball of the local logarithm with a unitary
exponential is skew-adjoint**: if the local logarithm inverts the exponential on the ball of radius
`δ`, then `‖x‖ < δ` and `exp x ∈ unitary A` give `star x = −x` (both `star x` and `−x` are in the
ball and have the exponential `star (exp x) = (exp x)⁻¹`). -/
theorem mem_skewAdjoint_of_exp_mem_unitary {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) {x : A} (hx : ‖x‖ < δ)
    (hu : NormedSpace.exp x ∈ unitary A) : x ∈ skewAdjoint A := by
  rw [skewAdjoint.mem_iff]
  have hs : NormedSpace.exp (-x) = star (NormedSpace.exp x) :=
    left_inv_eq_right_inv (exp_neg_mul_exp_cstar x) (Unitary.mul_star_self_of_mem hu)
  calc star x = localLog ℂ A (NormedSpace.exp (star x)) := (hδ _ (by rwa [norm_star])).symm
    _ = localLog ℂ A (NormedSpace.exp (-x)) := by rw [hs, NormedSpace.star_exp]
    _ = -x := hδ _ (by rwa [norm_neg])

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the C⋆-algebra. **The logarithm of a unitary in the ball**: if the local logarithm
inverts the exponential on the ball of radius `δ`, a unitary `r` with `exp (log r) = r` and
`‖log r‖ < δ` has a skew-adjoint logarithm and `‖r − 1‖ ≤ ‖log r‖` (the print's
`|e^{iθ} − 1| ≦ |θ|`). -/
theorem mem_skewAdjoint_localLog_and_norm_sub_one_le {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) {r : A} (hr : r ∈ unitary A)
    (hexp : NormedSpace.exp (localLog ℂ A r) = r) (hlt : ‖localLog ℂ A r‖ < δ) :
    localLog ℂ A r ∈ skewAdjoint A ∧ ‖r - 1‖ ≤ ‖localLog ℂ A r‖ := by
  have hu : NormedSpace.exp (localLog ℂ A r) ∈ unitary A := by
    rw [hexp]
    exact hr
  have hsk := mem_skewAdjoint_of_exp_mem_unitary hδ hlt hu
  refine ⟨hsk, ?_⟩
  have h := (exp_mem_unitary_and_norm_exp_sub_one_le hsk).2
  rw [hexp] at h
  exact h

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the C⋆-algebra. **A skew-adjoint average and a unitary within `λ` give a bracket within
`2λ`**: if `a` is skew-adjoint with `‖a‖ ≤ λ` and `r` is unitary with `‖r − 1‖ ≤ λ`, then
`exp (−a) r` is unitary and `‖exp (−a) r − 1‖ ≤ 2λ`. -/
theorem exp_neg_mul_mem_unitary_and_norm_sub_one_le {lam : ℝ} {a r : A}
    (ha : a ∈ skewAdjoint A) (hna : ‖a‖ ≤ lam) (hr : r ∈ unitary A) (hr1 : ‖r - 1‖ ≤ lam) :
    NormedSpace.exp (-a) * r ∈ unitary A ∧ ‖NormedSpace.exp (-a) * r - 1‖ ≤ 2 * lam := by
  obtain ⟨hu, -⟩ := exp_mem_unitary_and_norm_exp_sub_one_le (neg_mem ha)
  obtain ⟨-, hn'⟩ := exp_mem_unitary_and_norm_exp_sub_one_le ha
  refine ⟨mul_mem hu hr, ?_⟩
  have h1 := exp_neg_mul_exp_cstar a
  have he : NormedSpace.exp (-a) * r - 1 =
      NormedSpace.exp (-a) * ((r - 1) - (NormedSpace.exp a - 1)) := by
    rw [mul_sub, mul_sub, mul_sub, h1, mul_one]
    abel
  rw [he, CStarRing.norm_mem_unitary_mul _ hu]
  calc ‖(r - 1) - (NormedSpace.exp a - 1)‖ ≤ ‖r - 1‖ + ‖NormedSpace.exp a - 1‖ :=
        norm_sub_le _ _
    _ ≤ lam + lam := add_le_add hr1 (hn'.trans hna)
    _ = 2 * lam := by ring

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the C⋆-algebra. **The recursion of CMP 98 (107) in the abstract, linear form**: if
`P 0 = 1`, `P (i + 1) x = t(x)⁻¹ (P i (b x) c(x)) t(x)` with `t`, `c` unitary and `‖c − 1‖ ≤ εᵢ`
on the levels `i < K`, then on every level `i ≤ K` the values of `P i` are unitary and within
`Σ_{m<i} εₘ` of `1`. -/
theorem mem_unitary_and_norm_sub_one_le_sum_of_recursion {X : ℕ → Type*}
    (P : (i : ℕ) → X i → Aˣ) (b : (i : ℕ) → X (i + 1) → X i) (t c : (i : ℕ) → X (i + 1) → Aˣ)
    (ε : ℕ → ℝ) (K : ℕ) (h0 : ∀ x, P 0 x = 1)
    (hP : ∀ i x, P (i + 1) x = (t i x)⁻¹ * (P i (b i x) * c i x) * t i x)
    (ht : ∀ i x, ((t i x : Aˣ) : A) ∈ unitary A)
    (hc : ∀ i < K, ∀ x, ((c i x : Aˣ) : A) ∈ unitary A ∧ ‖((c i x : Aˣ) : A) - 1‖ ≤ ε i) :
    ∀ i ≤ K, ∀ x, ((P i x : Aˣ) : A) ∈ unitary A ∧
      ‖((P i x : Aˣ) : A) - 1‖ ≤ ∑ m ∈ Finset.range i, ε m := by
  intro i
  induction i with
  | zero =>
    intro _ x
    rw [h0, Units.val_one]
    exact ⟨one_mem _, by simp⟩
  | succ i ih =>
    intro hi x
    obtain ⟨hp, hpn⟩ := ih (by omega) (b i x)
    obtain ⟨hcu, hcn⟩ := hc i (by omega) x
    have htu := ht i x
    have hti : (((t i x)⁻¹ : Aˣ) : A) ∈ unitary A := by
      rw [Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem htu)]
      exact Unitary.star_mem htu
    rw [hP, Units.val_mul, Units.val_mul, Units.val_mul]
    refine ⟨mul_mem (mul_mem hti (mul_mem hp hcu)) htu, ?_⟩
    have h1 : (((t i x)⁻¹ : Aˣ) : A) * ((t i x : Aˣ) : A) = 1 := Units.inv_mul (t i x)
    have he : (((t i x)⁻¹ : Aˣ) : A) * (((P i (b i x) : Aˣ) : A) * ((c i x : Aˣ) : A)) *
          ((t i x : Aˣ) : A) - 1 =
        (((t i x)⁻¹ : Aˣ) : A) * ((((P i (b i x) : Aˣ) : A) - 1) * ((c i x : Aˣ) : A) +
          (((c i x : Aˣ) : A) - 1)) * ((t i x : Aˣ) : A) := by
      calc _ = (((t i x)⁻¹ : Aˣ) : A) * (((P i (b i x) : Aˣ) : A) * ((c i x : Aˣ) : A)) *
              ((t i x : Aˣ) : A) - (((t i x)⁻¹ : Aˣ) : A) * ((t i x : Aˣ) : A) := by
            rw [h1]
        _ = _ := by noncomm_ring
    rw [he, CStarRing.norm_mul_mem_unitary _ htu, CStarRing.norm_mem_unitary_mul _ hti,
      Finset.sum_range_succ]
    calc ‖(((P i (b i x) : Aˣ) : A) - 1) * ((c i x : Aˣ) : A) + (((c i x : Aˣ) : A) - 1)‖
        ≤ ‖(((P i (b i x) : Aˣ) : A) - 1) * ((c i x : Aˣ) : A)‖ + ‖((c i x : Aˣ) : A) - 1‖ :=
          norm_add_le _ _
      _ = ‖((P i (b i x) : Aˣ) : A) - 1‖ + ‖((c i x : Aˣ) : A) - 1‖ := by
          rw [CStarRing.norm_mul_mem_unitary _ hcu]
      _ ≤ ∑ m ∈ Finset.range i, ε m + ε i := add_le_add hpn hcn

variable [Fintype ι] [LinearOrder ι]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the C⋆-algebra. **The average (105) of logarithms in the ball**: if the local logarithm
inverts the exponential on the ball of radius `δ` and the unitaries `r q` of the offsets of a block
have `exp (log r q) = r q` and `‖log r q‖ ≤ λ < δ`, then `∑_q L^{-d} log r q` is skew-adjoint and
within `λ` of `0`. -/
theorem sum_smul_localLog_mem_skewAdjoint_and_norm_le {L : ℕ} [NeZero L] {δ lam : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (hlamδ : lam < δ)
    (r : (ι → ℤ) → A) (hr : ∀ q ∈ blockOffsets (ι := ι) L, r q ∈ unitary A)
    (hexp : ∀ q ∈ blockOffsets (ι := ι) L, NormedSpace.exp (localLog ℂ A (r q)) = r q)
    (hlam : ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r q)‖ ≤ lam) :
    ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • localLog ℂ A (r q) ∈
        skewAdjoint A ∧
      ‖∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • localLog ℂ A (r q)‖ ≤
        lam := by
  refine ⟨sum_mem fun q hq ↦ skewAdjoint.smul_mem _
      (mem_skewAdjoint_localLog_and_norm_sub_one_le hδ (hr q hq) (hexp q hq)
        ((hlam q hq).trans_lt hlamδ)).1, ?_⟩
  refine (norm_sum_le _ _).trans ?_
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  calc ∑ q ∈ blockOffsets (ι := ι) L, ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • localLog ℂ A (r q)‖
      ≤ ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL)]
        exact mul_le_mul_of_nonneg_left (hlam q hq) (inv_pos.2 hL).le
    _ = lam := by
        rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
          mul_inv_cancel₀ hL.ne', one_mul]

/-! ### Over a transport -/

section Block

variable {G : Type*} [Group G] (L : ℕ) {M : ℕ} (φ : G →* Aˣ)

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The average (105) over a transport in the ball of the local logarithm**: if `φ` lands in the
unitaries and the relative contour variables `φ(T(V)(y) T(V₀)(y)⁻¹)` of the sites `y` of the block
`z` have `exp (log r) = r` and `‖log r‖ ≤ λ < δ` (`δ` a radius on which the local logarithm inverts
the exponential), then the average `relativeLogAverageOf L φ T V₀ V z` is skew-adjoint and within
`λ` of `0`. The print has no radius `δ`. -/
theorem relativeLogAverageOf_mem_skewAdjoint_and_norm_le [NeZero L] [NeZero M]
    (hφ : ∀ g, ((φ g : Aˣ) : A) ∈ unitary A) {δ lam : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (hlamδ : lam < δ)
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G) (z : ι → ZMod M)
    (hexp : ∀ y, torusBlockIndex L M y = z →
      NormedSpace.exp (localLog ℂ A ((φ (T V y * (T V₀ y)⁻¹) : Aˣ) : A)) =
        ((φ (T V y * (T V₀ y)⁻¹) : Aˣ) : A))
    (hlam : ∀ y, torusBlockIndex L M y = z →
      ‖localLog ℂ A ((φ (T V y * (T V₀ y)⁻¹) : Aˣ) : A)‖ ≤ lam) :
    relativeLogAverageOf L φ T V₀ V z ∈ skewAdjoint A ∧
      ‖relativeLogAverageOf L φ T V₀ V z‖ ≤ lam := by
  have hix : ∀ q ∈ blockOffsets (ι := ι) L,
      torusBlockIndex L M (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) = z :=
    fun q hq ↦ (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)).1
  simp only [relativeLogAverageOf_eq_sum]
  exact sum_smul_localLog_mem_skewAdjoint_and_norm_le hδ hlamδ
    (fun q ↦ ((φ (T V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
      (T V₀ (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹) : Aˣ) : A))
    (fun q _ ↦ hφ _) (fun q hq ↦ hexp _ (hix q hq)) (fun q hq ↦ hlam _ (hix q hq))

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The bracket of CMP 98 (106) over a transport is unitary and within `2λ` of `1`** (the second line
of CMP 99a (1.70), PDF p. 88, one bracket, in the print's linear form): if `φ` lands in the
unitaries and the relative contour variables `φ(T(V)(y) T(V₀)(y)⁻¹)` of the sites `y` of the block
of `x` have `exp (log r) = r` and `‖log r‖ ≤ λ < δ` (`δ` a radius on which the local logarithm
inverts the exponential; the print has none), then the exponential `g` of the average (105) is
unitary with `‖g − 1‖ ≤ λ`, and the bracket `g⁻¹ φ(T(V)(x) T(V₀)(x)⁻¹)` is unitary with
`‖c(x) − 1‖ ≤ 2λ`. -/
theorem mem_unitary_and_norm_chartGaugeFactorOf_sub_one_le [NeZero L] [NeZero M]
    (hφ : ∀ g, ((φ g : Aˣ) : A) ∈ unitary A) {δ lam : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (hlamδ : lam < δ)
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G) (x : ι → ZMod (L * M))
    (hexp : ∀ y, torusBlockIndex L M y = torusBlockIndex L M x →
      NormedSpace.exp (localLog ℂ A ((φ (T V y * (T V₀ y)⁻¹) : Aˣ) : A)) =
        ((φ (T V y * (T V₀ y)⁻¹) : Aˣ) : A))
    (hlam : ∀ y, torusBlockIndex L M y = torusBlockIndex L M x →
      ‖localLog ℂ A ((φ (T V y * (T V₀ y)⁻¹) : Aˣ) : A)‖ ≤ lam) :
    ((expUnit (relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)) : Aˣ) : A) ∈ unitary A ∧
      ‖((expUnit (relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)) : Aˣ) : A) - 1‖ ≤
        lam ∧
      ((chartGaugeFactorOf L φ T V₀ V x : Aˣ) : A) ∈ unitary A ∧
      ‖((chartGaugeFactorOf L φ T V₀ V x : Aˣ) : A) - 1‖ ≤ 2 * lam := by
  obtain ⟨ha, hna⟩ := relativeLogAverageOf_mem_skewAdjoint_and_norm_le L φ hφ hδ hlamδ T V₀ V
    (torusBlockIndex L M x) hexp hlam
  have hr := mem_skewAdjoint_localLog_and_norm_sub_one_le hδ (hφ (T V x * (T V₀ x)⁻¹))
    (hexp x rfl) ((hlam x rfl).trans_lt hlamδ)
  obtain ⟨hu1, hn1⟩ := exp_mem_unitary_and_norm_exp_sub_one_le ha
  obtain ⟨hu2, hn2⟩ := exp_neg_mul_mem_unitary_and_norm_sub_one_le ha hna
    (hφ (T V x * (T V₀ x)⁻¹)) (hr.2.trans (hlam x rfl))
  have hc : ((chartGaugeFactorOf L φ T V₀ V x : Aˣ) : A) =
      NormedSpace.exp (-relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)) *
        ((φ (T V x * (T V₀ x)⁻¹) : Aˣ) : A) := by
    rw [chartGaugeFactorOf, Units.val_mul, coe_expUnit_inv]
  rw [coe_expUnit, hc]
  exact ⟨hu1, hn1.trans hna, hu2, hn2⟩

end Block

section Tower

variable {G : Type*} [Group G] {L N : ℕ} (φ : G →* Aˣ)
  (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The levels (107) of the formula CMP 98 (106) over a transport are unitary and within
`2 Σ_{m<i} λₘ` of `1`** (a unit-valued family, unitary here; not shown to be a gauge transformation
of the `G`-valued fields) (the second line of CMP 99a (1.70), PDF p. 88, in the print's linear form,
on the levels `i ≤ K` of a tower of depth `K`): if `φ` lands in the unitaries and on every level
`m + 1 ≤ K` the relative contour variables `φ(T(W)(y) T(W₀)(y)⁻¹)` have `exp (log r) = r` and
`‖log r‖ ≤ λₘ < δ` (`δ` a radius on which the local logarithm inverts the exponential; the print has
none). One bound per level (the print: the maximum over the block of the ancestor of `x`). -/
theorem mem_unitary_and_norm_chartGaugeLevelOf_sub_one_le [NeZero L] [NeZero N]
    (hφ : ∀ g, ((φ g : Aˣ) : A) ∈ unitary A) {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (K : ℕ) (lam : ℕ → ℝ)
    (hlamδ : ∀ m < K, lam m < δ)
    (hexp : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      NormedSpace.exp (localLog ℂ A ((φ (T (towerSize L N m) (W (m + 1)) y *
          (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : Aˣ) : A)) =
        ((φ (T (towerSize L N m) (W (m + 1)) y * (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) :
          Aˣ) : A))
    (hlam : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      ‖localLog ℂ A ((φ (T (towerSize L N m) (W (m + 1)) y *
          (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : Aˣ) : A)‖ ≤ lam m) :
    ∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
      ((chartGaugeLevelOf L N φ T W₀ W i x : Aˣ) : A) ∈ unitary A ∧
        ‖((chartGaugeLevelOf L N φ T W₀ W i x : Aˣ) : A) - 1‖ ≤
          2 * ∑ m ∈ Finset.range i, lam m := by
  intro i hi x
  obtain ⟨hu, hn⟩ := mem_unitary_and_norm_sub_one_le_sum_of_recursion (A := A)
    (X := fun i ↦ ι → ZMod (towerSize L N i)) (chartGaugeLevelOf L N φ T W₀ W)
    (fun i x ↦ torusBlockIndex L (towerSize L N i) x)
    (fun i x ↦ φ (T (towerSize L N i) (W₀ (i + 1)) x))
    (fun i x ↦ chartGaugeFactorOf L φ (T (towerSize L N i)) (W₀ (i + 1)) (W (i + 1)) x)
    (fun m ↦ 2 * lam m) K (fun _ ↦ rfl) (fun i x ↦ chartGaugeLevelOf_succ φ T i x)
    (fun _ _ ↦ hφ _)
    (fun m hm y ↦ by
      obtain ⟨-, -, h1, h2⟩ := mem_unitary_and_norm_chartGaugeFactorOf_sub_one_le L φ hφ hδ
        (hlamδ m hm) (T (towerSize L N m)) (W₀ (m + 1)) (W (m + 1)) y
        (fun y' _ ↦ hexp m hm y') (fun y' _ ↦ hlam m hm y')
      exact ⟨h1, h2⟩) i hi x
  refine ⟨hu, hn.trans (le_of_eq ?_)⟩
  rw [Finset.mul_sum]

end Tower

/-! ### At the axial word, in the objects of `ChartGaugeTransform` -/

section Axial

variable (L : ℕ) (o : List ι) {M : ℕ}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **The
average (105) in the ball of the local logarithm**: if the relative contour variables `r(q)` from
the centre of the block of `x` along the axial words of the offsets have `exp (log r) = r` and
`‖log r‖ ≤ λ < δ` (`δ` a radius on which the local logarithm inverts the exponential; the print has
none), then `relativeLogAverage` is the sum `∑_q L^{-d} log r(q)`, skew-adjoint and within `λ` of
`0`. -/
theorem relativeLogAverage_mem_skewAdjoint_and_norm_le [NeZero L] {δ lam : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (hlamδ : lam < δ)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (x : ι → ZMod (L * M))
    (r : (ι → ℤ) → unitary A)
    (hr : ∀ q, r q = pathHolonomy (Pi.single · 1) V (torusBlockCenter L M (torusBlockIndex L M x))
        (axialWord o q) * (pathHolonomy (Pi.single · 1) V₀
          (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o q))⁻¹)
    (hexp : ∀ q ∈ blockOffsets (ι := ι) L, NormedSpace.exp (localLog ℂ A (r q : A)) = r q)
    (hlam : ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r q : A)‖ ≤ lam) :
    relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M (torusBlockIndex L M x)) =
      ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • localLog ℂ A (r q : A) ∧
    relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M (torusBlockIndex L M x)) ∈ skewAdjoint A ∧
      ‖relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M (torusBlockIndex L M x))‖ ≤ lam := by
  have havg : relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M (torusBlockIndex L M x)) =
      ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • localLog ℂ A (r q : A) := by
    unfold relativeLogAverage contourAverage
    refine Finset.sum_congr rfl fun q _ ↦ congrArg _ ?_
    rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_smul, hr q]
  obtain ⟨h1, h2⟩ := sum_smul_localLog_mem_skewAdjoint_and_norm_le hδ hlamδ
    (fun q ↦ (r q : A)) (fun q _ ↦ (r q).2) hexp hlam
  rw [havg]
  exact ⟨rfl, h1, h2⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **The
bracket of CMP 98 (106) is unitary and within `2λ` of `1`** (the second line of CMP 99a (1.70), PDF
p. 88, one bracket, in the print's linear form): if the relative contour variables `r(q)` from the
centre of the block of `x` along the axial words of the offsets have `exp (log r) = r` and
`‖log r‖ ≤ λ < δ` (`δ` a radius on which the local logarithm inverts the exponential; the print
has none), the exponential `g` of the average (105) is unitary with `‖g − 1‖ ≤ λ` and the bracket
`chartGaugeFactor L o V₀ V x` is unitary with `‖c(x) − 1‖ ≤ 2λ`. The hypotheses are those of
`norm_chartGaugeFactor_sub_one_le_of_localLog` (ChartGaugeLogBound:111) with `λ < δ`; the bound is
the print's `2λ` in place of `2 (e^λ − 1)`. -/
theorem mem_unitary_and_norm_chartGaugeFactor_sub_one_le [NeZero L] {δ lam : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (hlamδ : lam < δ)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (x : ι → ZMod (L * M))
    (r : (ι → ℤ) → unitary A)
    (hr : ∀ q, r q = pathHolonomy (Pi.single · 1) V (torusBlockCenter L M (torusBlockIndex L M x))
        (axialWord o q) * (pathHolonomy (Pi.single · 1) V₀
          (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o q))⁻¹)
    (hexp : ∀ q ∈ blockOffsets (ι := ι) L, NormedSpace.exp (localLog ℂ A (r q : A)) = r q)
    (hlam : ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r q : A)‖ ≤ lam) :
    ((expUnit (relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M (torusBlockIndex L M x))) : Aˣ) : A) ∈ unitary A ∧
      ‖((expUnit (relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M (torusBlockIndex L M x))) : Aˣ) : A) - 1‖ ≤ lam ∧
      ((chartGaugeFactor L o V₀ V x : Aˣ) : A) ∈ unitary A ∧
      ‖((chartGaugeFactor L o V₀ V x : Aˣ) : A) - 1‖ ≤ 2 * lam := by
  obtain ⟨-, ha, hna⟩ := relativeLogAverage_mem_skewAdjoint_and_norm_le L o hδ hlamδ V₀ V x r hr
    hexp hlam
  have hq0 : torusBlockOffset L M x ∈ blockOffsets (ι := ι) L :=
    mem_blockOffsets.2 (torusBlockOffset_mem_box x)
  have hr0 := mem_skewAdjoint_localLog_and_norm_sub_one_le hδ (r (torusBlockOffset L M x)).2
    (hexp _ hq0) ((hlam _ hq0).trans_lt hlamδ)
  obtain ⟨hu1, hn1⟩ := exp_mem_unitary_and_norm_exp_sub_one_le ha
  obtain ⟨hu2, hn2⟩ := exp_neg_mul_mem_unitary_and_norm_sub_one_le ha hna
    (r (torusBlockOffset L M x)).2 (hr0.2.trans (hlam _ hq0))
  have he : blockTransport L o V x * (blockTransport L o V₀ x)⁻¹ = r (torusBlockOffset L M x) := by
    rw [hr]
    rfl
  have hc : ((chartGaugeFactor L o V₀ V x : Aˣ) : A) =
      NormedSpace.exp (-relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M (torusBlockIndex L M x))) *
        ((r (torusBlockOffset L M x) : unitary A) : A) := by
    rw [chartGaugeFactor, Units.val_mul, coe_expUnit_inv, he, Unitary.val_toUnits_apply]
  rw [coe_expUnit, hc]
  exact ⟨hu1, hn1.trans hna, hu2, hn2⟩

end Axial

section AxialTower

variable {L N : ℕ} (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **The
levels (107) of the gauge of CMP 98 (106) are unitary and within `2 Σ_{m<i} λₘ` of `1`** (the
second line of CMP 99a (1.70), PDF p. 88, in the print's linear form, on the levels `i ≤ K` of a
tower of depth `K`; the finest level `K` is the gauge `u₁`): if on every level `m + 1 ≤ K` the
relative contour variables `r m z q` from the block centres along the axial words have
`exp (log r) = r` and `‖log r‖ ≤ λₘ < δ` (`δ` a radius on which the local logarithm inverts the
exponential; the print has none). The hypotheses are those of
`norm_chartGaugeLevel_sub_one_le_of_localLog` (ChartGaugeLogBound:175) on the levels below `K` with
`λₘ < δ`; the bound is the print's `2 Σ λₘ` in place of `∏ (1 + 2 (e^{λₘ} − 1)) − 1`. One bound per
level (the print: the maximum over the block of the ancestor of `x`). -/
theorem mem_unitary_and_norm_chartGaugeLevel_sub_one_le [NeZero L] {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (K : ℕ) (lam : ℕ → ℝ)
    (hlamδ : ∀ m < K, lam m < δ)
    (r : (m : ℕ) → (ι → ZMod (towerSize L N m)) → (ι → ℤ) → unitary A)
    (hr : ∀ m z q, r m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (hexp : ∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r m z q : A)) = r m z q)
    (hlam : ∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r m z q : A)‖ ≤ lam m) :
    ∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
      ((chartGaugeLevel A L N o W₀ W i x : Aˣ) : A) ∈ unitary A ∧
        ‖((chartGaugeLevel A L N o W₀ W i x : Aˣ) : A) - 1‖ ≤
          2 * ∑ m ∈ Finset.range i, lam m := by
  intro i hi x
  obtain ⟨hu, hn⟩ := mem_unitary_and_norm_sub_one_le_sum_of_recursion (A := A)
    (X := fun i ↦ ι → ZMod (towerSize L N i)) (chartGaugeLevel A L N o W₀ W)
    (fun i x ↦ torusBlockIndex L (towerSize L N i) x)
    (fun i x ↦ Unitary.toUnits (blockTransport L o (M := towerSize L N i) (W₀ (i + 1)) x))
    (fun i x ↦ chartGaugeFactor L o (M := towerSize L N i) (W₀ (i + 1)) (W (i + 1)) x)
    (fun m ↦ 2 * lam m) K (fun _ ↦ rfl) (fun i x ↦ chartGaugeLevel_succ o i x)
    (fun i x ↦ (blockTransport L o (M := towerSize L N i) (W₀ (i + 1)) x).2)
    (fun m hm y ↦ by
      obtain ⟨-, -, h1, h2⟩ := mem_unitary_and_norm_chartGaugeFactor_sub_one_le L o
        (M := towerSize L N m) hδ (hlamδ m hm) (W₀ (m + 1)) (W (m + 1)) y
        (r m (torusBlockIndex L (towerSize L N m) y)) (hr m _) (hexp m hm _) (hlam m hm _)
      exact ⟨h1, h2⟩) i hi x
  refine ⟨hu, hn.trans (le_of_eq ?_)⟩
  rw [Finset.mul_sum]

end AxialTower

end LatticeGauge
