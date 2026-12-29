/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLinearBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeProperties

/-!
# The premise of CMP 99a (1.76) by the reasoning of (1.70)–(1.72)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99 (1985), 75 (CMP 99a), §D, PDF p. 89: "We are looking for a configuration `u′`
such that `U₁^{u′⁻¹}` satisfies the conditions (1.37), (1.38), (1.62). … Reasoning as in
(1.70)–(1.72) we have `|u′u₁ − 1| < 16dB₁(α₀ + α₁)`. From the inequality (1.72) for `u₁` we get
`|u′ − 1| < 32dB₁(α₀ + α₁)` (1.76)", with "`R̄₀u′u₁ʲ = 1` on `Λⱼ`" (§C, PDF p. 89). The reasoning
is not written in the print. Written out: `u = u′u₁` satisfies (1.29) and takes `U′` to
`U″ = U₁^{u′⁻¹}`, which satisfies the axial conditions; as for `u₁` on PDF p. 88 ("`u₁` is
determined uniquely in terms of `U₁` and is given by (106)", from CMP 98 (64)–(87)), `u` is the
formula (106) at the averages of `U″`; (1.62) for `U″` has the constant `5dLB₀ = B₁`
(Proposition 3), so (1.71) holds for `U″` with the same right side through CMP 98 (130); and
(1.70)–(1.72) give the premise. This file compiles that composition with the step (1.76).

**Weaker than the print, said first.** A REDUCTION on (1.71) for the level fields `W` of `U₁` AND
for the level fields `W″` of `U″`: both are hypotheses, not proved here. The carrier's form of
"`U″` satisfies the axial conditions and `u = u′u₁` satisfies (1.29)" is the DETERMINATION system
of `existsUnique_determination_chartGaugeLevel` at `W″` ((81) on the coarsest level and (108) on
every level, CMP 98 PDF pp. 30, 33), in the place of the axial gauge (64), (66), (67) of `U″`; in
the print (108) is a consequence of (106). `≤` in the place of `<`; the whole torus (`j = k = K`);
the smallness "for `α₀ + α₁` sufficiently small" is asked as `4dB₁(α₀ + α₁) < δ`, `δ` a radius on
which the local logarithm inverts the exponential (the print has none); the unitary level fields
`W₀`, `W`, `W″` are arbitrary (the double-bar averages of CMP 98 (90)–(91) are not composed here).
No premise on the size of `u′u₁` remains. Not witnessed here.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

section AxialTower

variable {L N : ℕ} (o : List ι)
  {W₀ W W'' : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

RV157-i. A REDUCTION. COMPILED: for free reals `d, B₁, α₀, α₁ ≥ 0` (`d` is not tied to the number
of directions and `B₁` is not the print's constant), `L ≥ 2`, `4 d B₁ (α₀ + α₁) < δ`, the bound
`‖log r‖ ≤ 4 d B₁ (α₀ + α₁) L^{-m}` with `exp (log r) = r` on the levels `m < K` for BOTH families
`W` and `W″` (the right side of CMP 99a (1.71), PDF p. 88, at `j = K`, `n = K − 1 − m`), and the
two conditions on `u′u₁` written with `finestGaugeTransformAverage` at one axial word per offset
((81) on level `0`; the relative transports (108) at `W″` on the levels below `K`), every such
unit-valued `u′` has `‖u′u₁ − 1‖ ≤ 16 d B₁ (α₀ + α₁)` and `‖u′ − 1‖ ≤ 32 d B₁ (α₀ + α₁)`. The
print (PDF p. 89) has `<`, and gives the first bound by "Reasoning as in (1.70)–(1.72)" without
writing the reasoning; the reading that `u′u₁` is the formula (106) at the averages of
`U₁^{u′⁻¹}` is this file's. NOT here: (1.71) for either family; that `W″` are averages of
`U₁^{u′⁻¹}`; the axial gauge of that configuration. Not witnessed.

At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. A
REDUCTION, NOT counted as CMP 99a (1.76). Premises, named first: (1.71) (PDF p. 88) with its
printed constant and exponent for the relative contour variables `r` of the level fields `W` of
`U₁` AND for the relative contour variables `r″` of the level fields `W″` of the final
configuration `U″ = U₁^{u′⁻¹}`, together with `exp (log r) = r`; both are hypotheses, not proved
here. Weaker than the print, said first: the determination system ((81) on the coarsest level,
(108) at `W″` on every level, for `v = u′u₁`) in the place of the axial gauge (64), (66), (67) of
`U″` and the conditions (1.29) of `u′u₁`; `≤` in the place of `<`; the whole torus (`j = k = K`);
the smallness is `4dB₁(α₀ + α₁) < δ`, `δ` a radius on which the local logarithm inverts the
exponential (the print has none); the unitary level fields are arbitrary. **The premise of CMP 99a
(1.76) and (1.76) itself, with the print's letters** (PDF p. 89: "Reasoning as in (1.70)–(1.72) we
have `|u′u₁ − 1| < 16dB₁(α₀ + α₁)`. From the inequality (1.72) for `u₁` we get `|u′ − 1| <
32dB₁(α₀ + α₁)`"): for `d, B₁, α₀, α₁ ≥ 0` and `L ≥ 2`, every unit-valued `u′` such that `u′u₁`
(`u₁ = chartGaugeLevel A L N o W₀ W K`) solves the determination system at `W″` has
`‖u′u₁ − 1‖ ≤ 16dB₁(α₀ + α₁)` (by `eq_chartGaugeLevel_of_relTransport`, `u′u₁` is the formula
(106) at `W″`, and (1.72) holds for it) and `‖u′ − 1‖ ≤ 32dB₁(α₀ + α₁) = α₄`. No premise on the
size of `u′u₁`. -/
theorem norm_sub_one_le_thirtyTwo_mul_of_determination [NeZero L] [NeZero N] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (K : ℕ) {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) {d B₁ α₀ α₁ : ℝ}
    (hd : 0 ≤ d) (hB₁ : 0 ≤ B₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hL : 2 ≤ L)
    (hsmall : 4 * d * B₁ * (α₀ + α₁) < δ)
    (r r'' : (m : ℕ) → (ι → ZMod (towerSize L N m)) → (ι → ℤ) → unitary A)
    (hr : ∀ m z q, r m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (h171 : ∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r m z q : A)) = r m z q ∧
        ‖localLog ℂ A (r m z q : A)‖ ≤
          4 * d * B₁ * (α₀ + α₁) * (L : ℝ) ^ (((K - 1 - m : ℕ) : ℤ) + 1 - K))
    (hr'' : ∀ m z q, r'' m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W'' (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (h171'' : ∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r'' m z q : A)) = r'' m z q ∧
        ‖localLog ℂ A (r'' m z q : A)‖ ≤
          4 * d * B₁ * (α₀ + α₁) * (L : ℝ) ^ (((K - 1 - m : ℕ) : ℤ) + 1 - K))
    (u' : (ι → ZMod (towerSize L N K)) → Aˣ)
    (h81 : finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
      (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 (fun x ↦ u' x * chartGaugeLevel A L N o W₀ W K x) = 1)
    (h108 : ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
      relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
          (Unitary.toUnits ∘ W₀ (i + 1))
          (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1)
            (fun x ↦ u' x * chartGaugeLevel A L N o W₀ W K x))
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
        Unitary.toUnits
          (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W'' (i + 1))
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
            (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹)) :
    ∀ x, ‖((u' x * chartGaugeLevel A L N o W₀ W K x : Aˣ) : A) - 1‖ ≤
        16 * d * B₁ * (α₀ + α₁) ∧
      ‖((u' x : Aˣ) : A) - 1‖ ≤ 32 * d * B₁ * (α₀ + α₁) := by
  have hv : (fun x ↦ u' x * chartGaugeLevel A L N o W₀ W K x) =
      chartGaugeLevel A L N o W₀ W'' K :=
    eq_chartGaugeLevel_of_relTransport (W := W'') o ho ho' _ h81 h108
  obtain ⟨-, h72, h16, -, -, -⟩ := norm_chartGaugeLevel_sub_one_le_sixteen_mul (W₀ := W₀)
    (W := W'') o ho ho' K hδ hd hB₁ hα₀ hα₁ hL hsmall r'' hr'' h171''
  obtain ⟨-, -, -, -, -, h176⟩ := norm_chartGaugeLevel_sub_one_le_sixteen_mul (W₀ := W₀)
    (W := W) o ho ho' K hδ hd hB₁ hα₀ hα₁ hL hsmall r hr h171
  intro x
  have hx : u' x * chartGaugeLevel A L N o W₀ W K x = chartGaugeLevel A L N o W₀ W'' K x :=
    congrFun hv x
  have h1 : ‖((u' x * chartGaugeLevel A L N o W₀ W K x : Aˣ) : A) - 1‖ ≤
      16 * d * B₁ * (α₀ + α₁) := by
    rw [hx]
    exact (h72 x).trans h16
  exact ⟨h1, h176 u' x h1⟩

end AxialTower

end LatticeGauge
