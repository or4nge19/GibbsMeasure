/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeUnitary
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The linear form of CMP 99a (1.72)–(1.74) and the constants `α₃`, `α₄`

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99 (1985), 75 (CMP 99a), the proof of Theorem 4, PDF pp. 88–89: "Using (130) and
(1.69) we obtain `|(1/i) log(R̄ⁿ_{0,x_{n+1}}Ū̄₁ⁿ)(Γ_{x_{n+1},x})| ≦ … ≦ 4dB₁(α₀ + α₁)L^{n+1−j}`
(1.71) for `α₀ + α₁` sufficiently small, hence `|u₁(x) − 1| < 8dB₁(α₀ + α₁) 1/(1 − L⁻¹) ≦
16dB₁(α₀ + α₁)` (1.72)"; "`|(R̄₀u₁ⁿ)(xₙ) − 1| < 16dB₁(α₀ + α₁)` (1.73)" (PDF p. 88); "From (108)
and (1.71) we obtain also `|(R̄₀u₁ⁿ)⁻¹(x_{n+1})(R̄ⁿ_{0,x_{n+1}}R̄₀u₀ⁿ)(xₙ) − 1| <
4dB₁(α₀ + α₁)L^{n+1−j}` (1.74)" (PDF p. 89; the second factor is printed with `u₀ⁿ` and is read
as `u₁ⁿ`, the gauge of the first factor, as in CMP 98 (167)); "`|u′ − 1| < 32dB₁(α₀ + α₁)` (1.76)"
from "`|u′u₁ − 1| < 16dB₁(α₀ + α₁)`" and (1.72), "with `α₄ = 32dB₁(α₀ + α₁)`", and "`u₁`
satisfies (166), (167) [3] … with `α₃ = 16dB₁(α₀ + α₁)`" (PDF p. 89).

**Weaker than the print, said first.** (1.71) is NOT here: every bound of the levels below is a
REDUCTION on it, in the geometric form `λₘ ≤ a ρᵐ` or with the print's letters. `≤` in place of
`<`. The whole torus (`j = k`); one bound per level. The smallness "for `α₀ + α₁` sufficiently
small" is asked as `a < δ` (with the print's letters `4dB₁(α₀ + α₁) < δ`), `δ` a radius on which the
local logarithm inverts the exponential (the print has no such radius); it is used only for the
unitarity and for `|e^{iθ} − 1| ≦ |θ|` (`ChartGaugeUnitary`), not for (1.71), which is a premise.
CMP 98 (167) is not restated; (1.74) is stated with the print's right side. No statement here has
flatness as a hypothesis: each holds at every family `W₀` of level fields (unitary at the axial
word, `G`-valued over a transport), and the level fields `W₀`, `W` are arbitrary (the print's
backgrounds and double-bar averages of CMP 98 (90)–(91) are not composed here); the tier names its
use.

* `two_mul_sum_le_of_geometric`, `two_mul_div_one_sub_le_four_mul`: the sums of (1.72).
* `norm_sub_one_le_add_of_norm_mul_sub_one_le`: the step (1.76) (it needs `u₁` unitary).
* Over a transport: `norm_chartGaugeLevelOf_sub_one_le_two_mul_div_of_geometric`,
  `norm_chartGaugeLevelOf_sub_one_le_four_mul_of_geometric`, and (1.74)
  `norm_chartGaugeLevelOf_relative_sub_one_le`.
* At the axial word, in the objects of `ChartGaugeTransform` only:
  `norm_chartGaugeLevel_sub_one_le_two_mul_div_of_geometric`,
  `norm_chartGaugeLevel_sub_one_le_four_mul_of_geometric`, (1.74)
  `norm_relTransport_chartGaugeLevel_sub_one_le`, (1.73)
  `mem_unitary_and_norm_finestGaugeTransformAverage_chartGaugeLevel_sub_one_le`, and the statement
  with the print's letters `norm_chartGaugeLevel_sub_one_le_sixteen_mul`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The sums of (1.72) and the step (1.76) -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The sum of CMP 99a (1.72), linear and uniform in the depth**: if `λₘ ≤ a ρᵐ` on the levels
`m < K`, `0 ≤ ρ < 1` and `0 ≤ a`, then `2 Σ_{m<i} λₘ ≤ 2a/(1 − ρ)` for every `i ≤ K` (at
`ρ = L⁻¹`, `a = 4dB₁(α₀ + α₁)`: the print's `8dB₁(α₀ + α₁) 1/(1 − L⁻¹)`). -/
theorem two_mul_sum_le_of_geometric {lam : ℕ → ℝ} {a ρ : ℝ} {K : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ha : 0 ≤ a) (hlam : ∀ m < K, lam m ≤ a * ρ ^ m) {i : ℕ} (hi : i ≤ K) :
    2 * ∑ m ∈ Finset.range i, lam m ≤ 2 * a / (1 - ρ) := by
  have h1 : ∑ m ∈ Finset.range i, lam m ≤ a * ∑ m ∈ Finset.range i, ρ ^ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ hlam m (by rw [Finset.mem_range] at hm; omega)
  have h2 : ∑ m ∈ Finset.range i, ρ ^ m ≤ 1 / (1 - ρ) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := i) hρ0 hρ1
    rwa [pow_zero, ← Finset.range_eq_Ico] at h
  calc 2 * ∑ m ∈ Finset.range i, lam m ≤ 2 * (a * (1 / (1 - ρ))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 ha)
    _ = 2 * a / (1 - ρ) := by ring

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The last inequality of CMP 99a (1.72)**: `2a/(1 − ρ) ≤ 4a` for `0 ≤ a` and `ρ ≤ 1/2` (at
`ρ = L⁻¹`, `L ≥ 2`: `8dB₁(α₀ + α₁) 1/(1 − L⁻¹) ≦ 16dB₁(α₀ + α₁)`). -/
theorem two_mul_div_one_sub_le_four_mul {a ρ : ℝ} (ha : 0 ≤ a) (hρ : ρ ≤ 1 / 2) :
    2 * a / (1 - ρ) ≤ 4 * a := by
  have hρ' : 0 < 1 - ρ := by linarith
  rw [div_le_iff₀ hρ']
  nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 / 2 - ρ)]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the C⋆-algebra. **The step CMP 99a (1.76)** (PDF p. 89, "From the inequality (1.72) for
`u₁` we get `|u′ − 1| < 32dB₁(α₀ + α₁)`"): if `u₁` is unitary and within `α` of `1`, every `u′`
with `‖u′ u₁ − 1‖ ≤ β` is within `α + β` of `1`. The step uses that `u₁` is unitary. -/
theorem norm_sub_one_le_add_of_norm_mul_sub_one_le {α β : ℝ} {u₁ u' : A}
    (hu : u₁ ∈ unitary A) (h1 : ‖u₁ - 1‖ ≤ α) (h2 : ‖u' * u₁ - 1‖ ≤ β) : ‖u' - 1‖ ≤ α + β := by
  have hus := Unitary.mul_star_self_of_mem hu
  have he : u' - 1 = (u' * u₁ - 1) * star u₁ + (star u₁ - 1) := by
    calc u' - 1 = u' * (u₁ * star u₁) - 1 := by rw [hus, mul_one]
      _ = _ := by noncomm_ring
  have hs : ‖star u₁ - 1‖ = ‖u₁ - 1‖ := by
    rw [show star u₁ - 1 = star (u₁ - 1) by rw [star_sub, star_one], norm_star]
  rw [he]
  calc ‖(u' * u₁ - 1) * star u₁ + (star u₁ - 1)‖
      ≤ ‖(u' * u₁ - 1) * star u₁‖ + ‖star u₁ - 1‖ := norm_add_le _ _
    _ = ‖u' * u₁ - 1‖ + ‖u₁ - 1‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu), hs]
    _ ≤ β + α := add_le_add h2 h1
    _ = α + β := add_comm _ _

variable [Fintype ι] [LinearOrder ι]

/-! ### Over a transport -/

section Tower

variable {G : Type*} [Group G] {L N : ℕ} (φ : G →* Aˣ)
  (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION, NOT counted as CMP 99a (1.72). Premise, named first: (1.71) (PDF p. 88) in the form
`λₘ ≤ a ρᵐ` on the levels `m < K`, `0 ≤ ρ < 1`, `0 ≤ a`, for bounds `λₘ` of the logarithms of the
relative contour variables over the transport, with `exp (log r) = r`; the premise is a hypothesis,
it is not proved here. The smallness is `a < δ`, `δ` a radius on which the local logarithm inverts
the exponential (the print has none). **The levels (107) of the formula (106) over a transport are
unitary and within `2a/(1 − ρ)` of `1`**, uniformly in the level and the depth, if `φ` lands in the
unitaries (a unit-valued family, unitary here; not shown to be a gauge transformation of the
`G`-valued fields). -/
theorem norm_chartGaugeLevelOf_sub_one_le_two_mul_div_of_geometric [NeZero L] [NeZero N]
    (hφ : ∀ g, ((φ g : Aˣ) : A) ∈ unitary A) {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (K : ℕ) {lam : ℕ → ℝ}
    {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) (haδ : a < δ)
    (hlam171 : ∀ m < K, lam m ≤ a * ρ ^ m)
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
        ‖((chartGaugeLevelOf L N φ T W₀ W i x : Aˣ) : A) - 1‖ ≤ 2 * a / (1 - ρ) := by
  intro i hi x
  have hlamδ : ∀ m < K, lam m < δ := fun m hm ↦
    (hlam171 m hm).trans_lt ((mul_le_of_le_one_right ha (pow_le_one₀ hρ0 hρ1.le)).trans_lt haδ)
  obtain ⟨hu, hn⟩ := mem_unitary_and_norm_chartGaugeLevelOf_sub_one_le φ T hφ hδ K lam hlamδ
    hexp hlam i hi x
  exact ⟨hu, hn.trans (two_mul_sum_le_of_geometric hρ0 hρ1 ha hlam171 hi)⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION, NOT counted as CMP 99a (1.72). Premise, named first: (1.71) (PDF p. 88) in the form
`λₘ ≤ a ρᵐ` on the levels `m < K`, `0 ≤ ρ ≤ 1/2`, `0 ≤ a`, with `exp (log r) = r`; the premise is a
hypothesis, it is not proved here. The smallness is `a < δ` (the print has no radius `δ`). **At
`ρ ≤ 1/2` the levels (107) of the formula (106) over a transport are unitary and within `4a` of
`1`** (at `a = 4dB₁(α₀ + α₁)`, `ρ = L⁻¹`, `L ≥ 2`: the print's `16dB₁(α₀ + α₁)`); a unit-valued
family, unitary here, not shown to be a gauge transformation of the `G`-valued fields. -/
theorem norm_chartGaugeLevelOf_sub_one_le_four_mul_of_geometric [NeZero L] [NeZero N]
    (hφ : ∀ g, ((φ g : Aˣ) : A) ∈ unitary A) {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (K : ℕ) {lam : ℕ → ℝ}
    {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (ha : 0 ≤ a) (haδ : a < δ)
    (hlam171 : ∀ m < K, lam m ≤ a * ρ ^ m)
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
        ‖((chartGaugeLevelOf L N φ T W₀ W i x : Aˣ) : A) - 1‖ ≤ 4 * a := by
  intro i hi x
  obtain ⟨hu, hn⟩ := norm_chartGaugeLevelOf_sub_one_le_two_mul_div_of_geometric φ T hφ hδ K hρ0
    (by linarith) ha haδ hlam171 hexp hlam i hi x
  exact ⟨hu, hn.trans (two_mul_div_one_sub_le_four_mul ha hρ)⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION, NOT counted as CMP 99a (1.74): the bound `λ` of the logarithm of the relative contour
variable at `x` is a hypothesis ((1.71) is not here). The smallness is `λ < δ` (the print has no
radius `δ`). **CMP 99a (1.74) over a transport, from CMP 98 (108)** (PDF p. 89, "From (108) and
(1.71) we obtain also"): if the transport to a centre is `1` and `φ` lands in the unitaries, the
relative transport of `P_{i+1}` at the background from the centre of the block of `x`,
`P_{i+1}(x₁)⁻¹ φ(T₀(x)) P_{i+1}(x) φ(T₀(x))⁻¹`, is within `λ` of `1` when the relative contour
variable `r` at `x` has `exp (log r) = r` and `‖log r‖ ≤ λ < δ`. -/
theorem norm_chartGaugeLevelOf_relative_sub_one_le [NeZero L] [NeZero N]
    (hφ : ∀ g, ((φ g : Aˣ) : A) ∈ unitary A) {δ lam : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (hlamδ : lam < δ)
    (hT1 : ∀ (i : ℕ) (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → G)
      (z : ι → ZMod (towerSize L N i)), T (towerSize L N i) V (torusBlockCenter L _ z) = 1)
    (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1)))
    (hexp : NormedSpace.exp (localLog ℂ A ((φ (T (towerSize L N i) (W (i + 1)) x *
        (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹) : Aˣ) : A)) =
      ((φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹) :
        Aˣ) : A))
    (hlam : ‖localLog ℂ A ((φ (T (towerSize L N i) (W (i + 1)) x *
        (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹) : Aˣ) : A)‖ ≤ lam) :
    ‖(((chartGaugeLevelOf L N φ T W₀ W (i + 1)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
        φ (T (towerSize L N i) (W₀ (i + 1)) x) * chartGaugeLevelOf L N φ T W₀ W (i + 1) x *
        (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ : Aˣ) : A) - 1‖ ≤ lam := by
  rw [chartGaugeLevelOf_relative φ T hT1 i x]
  exact (mem_skewAdjoint_localLog_and_norm_sub_one_le hδ (hφ _) hexp
    (hlam.trans_lt hlamδ)).2.trans hlam

end Tower

/-! ### At the axial word, in the objects of `ChartGaugeTransform` -/

section AxialTower

variable {L N : ℕ} (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. A
REDUCTION, NOT counted as CMP 99a (1.72). Premise, named first: (1.71) (PDF p. 88) in the form
`λₘ ≤ a ρᵐ` on the levels `m < K` (`m = 0` the coarsest blocks; the print: `m = j − 1 − n`,
`ρ = L⁻¹`, `a = 4dB₁(α₀ + α₁)`), `0 ≤ ρ < 1`, `0 ≤ a`, with `exp (log r) = r`; the premise is a
hypothesis, it is not proved here. The smallness is `a < δ` (the print has no radius `δ`). **The
levels of the gauge of CMP 98 (106) are unitary and within `2a/(1 − ρ)` of `1`** (the print's
`8dB₁(α₀ + α₁) 1/(1 − L⁻¹)`; `existsUnique_determination_and_norm_le_of_geometric` has
`exp (2 e^a a/(1 − ρ)) − 1`). -/
theorem norm_chartGaugeLevel_sub_one_le_two_mul_div_of_geometric [NeZero L] {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (K : ℕ) {lam : ℕ → ℝ}
    {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) (haδ : a < δ)
    (hlam171 : ∀ m < K, lam m ≤ a * ρ ^ m)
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
        ‖((chartGaugeLevel A L N o W₀ W i x : Aˣ) : A) - 1‖ ≤ 2 * a / (1 - ρ) := by
  intro i hi x
  have hlamδ : ∀ m < K, lam m < δ := fun m hm ↦
    (hlam171 m hm).trans_lt ((mul_le_of_le_one_right ha (pow_le_one₀ hρ0 hρ1.le)).trans_lt haδ)
  obtain ⟨hu, hn⟩ := mem_unitary_and_norm_chartGaugeLevel_sub_one_le (W₀ := W₀) (W := W) o hδ K
    lam hlamδ r hr hexp hlam i hi x
  exact ⟨hu, hn.trans (two_mul_sum_le_of_geometric hρ0 hρ1 ha hlam171 hi)⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. A
REDUCTION, NOT counted as CMP 99a (1.72). Premise, named first: (1.71) (PDF p. 88) in the form
`λₘ ≤ a ρᵐ` on the levels `m < K`, `0 ≤ ρ ≤ 1/2`, `0 ≤ a`, with `exp (log r) = r`; the premise is a
hypothesis, it is not proved here. The smallness is `a < δ` (the print has no radius `δ`). **At
`ρ ≤ 1/2` the levels of the gauge of CMP 98 (106) are unitary and within `4a` of `1`** (at
`a = 4dB₁(α₀ + α₁)`, `ρ = L⁻¹`, `L ≥ 2`: the print's `16dB₁(α₀ + α₁)` of (1.72)). -/
theorem norm_chartGaugeLevel_sub_one_le_four_mul_of_geometric [NeZero L] {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (K : ℕ) {lam : ℕ → ℝ}
    {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (ha : 0 ≤ a) (haδ : a < δ)
    (hlam171 : ∀ m < K, lam m ≤ a * ρ ^ m)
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
        ‖((chartGaugeLevel A L N o W₀ W i x : Aˣ) : A) - 1‖ ≤ 4 * a := by
  intro i hi x
  obtain ⟨hu, hn⟩ := norm_chartGaugeLevel_sub_one_le_two_mul_div_of_geometric o hδ K hρ0
    (by linarith) ha haδ hlam171 r hr hexp hlam i hi x
  exact ⟨hu, hn.trans (two_mul_div_one_sub_le_four_mul ha hρ)⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. A
REDUCTION, NOT counted as CMP 99a (1.74): the bound `λ` of the logarithm of the relative contour
variable is a hypothesis ((1.71) is not here). The smallness is `λ < δ` (the print has no radius
`δ`). **CMP 99a (1.74) from CMP 98 (108)** (PDF p. 89): along the axial word of an offset `q` of a
block `z` of level `i`, the relative transport of `P_{i+1}` at the background is the relative
contour variable `r` (108), so if `exp (log r) = r` and `‖log r‖ ≤ λ < δ` it is within `λ` of `1`:
the print's `λ` in place of `e^λ − 1` (ChartGaugeLogBound:254). -/
theorem norm_relTransport_chartGaugeLevel_sub_one_le [NeZero L] [NeZero N] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {δ lam : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) (hlamδ : lam < δ) (i : ℕ)
    (z : ι → ZMod (towerSize L N i)) {q : ι → ℤ} (hq : q ∈ blockOffsets (ι := ι) L)
    (r : unitary A)
    (hr : r = pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹)
    (hexp : NormedSpace.exp (localLog ℂ A (r : A)) = r) (hlam : ‖localLog ℂ A (r : A)‖ ≤ lam) :
    ‖(relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
        (Unitary.toUnits ∘ W₀ (i + 1)) (chartGaugeLevel A L N o W₀ W (i + 1))
        (torusBlockCenter L (towerSize L N i) z) (axialWord o q) : A) - 1‖ ≤ lam := by
  rw [relTransport_chartGaugeLevel o ho ho' i z hq, ← hr, Unitary.val_toUnits_apply]
  exact (mem_skewAdjoint_localLog_and_norm_sub_one_le hδ r.2 hexp
    (hlam.trans_lt hlamδ)).2.trans hlam

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **The
averages of the gauge, CMP 99a (1.73) in linear form** (PDF p. 88, "The same argument can be
applied to the averages `R̄₀u₁ⁿ`"): with CMP 98 (107) the average on level `i ≤ K` of `u = P_K` is
`P_i`, so under the hypotheses of `mem_unitary_and_norm_chartGaugeLevel_sub_one_le` it is unitary
and within `2 Σ_{m<i} λₘ` of `1`. The bound of each logarithm is a hypothesis ((1.71) is not here);
the smallness `λₘ < δ` (the print has no radius `δ`). -/
theorem mem_unitary_and_norm_finestGaugeTransformAverage_chartGaugeLevel_sub_one_le [NeZero L]
    [NeZero N] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {δ : ℝ}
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
    (hlam : ∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r m z q : A)‖ ≤ lam m)
    {i : ℕ} (hi : i ≤ K) (x : ι → ZMod (towerSize L N i)) :
    ((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
        (fun j ↦ Unitary.toUnits ∘ W₀ j) i (chartGaugeLevel A L N o W₀ W K) x : Aˣ) : A) ∈
        unitary A ∧
      ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
        (fun j ↦ Unitary.toUnits ∘ W₀ j) i (chartGaugeLevel A L N o W₀ W K) x : Aˣ) : A) - 1‖ ≤
        2 * ∑ m ∈ Finset.range i, lam m := by
  rw [finestGaugeTransformAverage_chartGaugeLevel o ho ho' hi]
  exact mem_unitary_and_norm_chartGaugeLevel_sub_one_le o hδ K lam hlamδ r hr hexp hlam i hi x

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. A
REDUCTION, NOT counted as CMP 99a (1.72)–(1.74) or (1.76). Premise, named first: (1.71) (PDF p. 88)
with its printed constant and exponent, `‖log r‖ ≤ 4dB₁(α₀ + α₁) L^{n+1−j}` at the print's level
`n = K − 1 − m` and depth `j = K`, for the relative contour variables `r` of the levels `m + 1 ≤ K`,
together with `exp (log r) = r`; the premise is a hypothesis, it is not proved here. Weaker than the
print, said first: `≤` in place of `<`; the whole torus (`j = k = K`); one bound per level; the
smallness "for `α₀ + α₁` sufficiently small" is asked as `4dB₁(α₀ + α₁) < δ`, `δ` a radius on which
the local logarithm inverts the exponential (the print has no radius), and it is used only for the
unitarity and for `|e^{iθ} − 1| ≦ |θ|`; CMP 98 (167) is not restated; the second factor of (1.74) is
read as `R̄₀u₁ⁿ` (PDF p. 89 prints `R̄₀u₀ⁿ`); the unitary level fields `W₀`, `W` are arbitrary, so
`u₁` is the formula (106) at those fields (the print's double-bar averages of CMP 98 (90)–(91) and
the axial gauge of a field are not composed here). **CMP 99a (1.72)–(1.74) and the constants `α₃`,
`α₄` of PDF p. 89 with the print's letters**: for `d, B₁, α₀, α₁ ≥ 0` and `L ≥ 2`, the gauge
`u₁ = P_K` of CMP 98 (106) is unitary; (1.72)
`‖u₁(x) − 1‖ ≤ 8dB₁(α₀ + α₁) 1/(1 − L⁻¹) ≤ 16dB₁(α₀ + α₁)`; (1.73), the condition CMP 98 (166) with
`α₃ = 16dB₁(α₀ + α₁)`: the averages of `u₁` on every level `i ≤ K` are within `16dB₁(α₀ + α₁)` of
`1`; (1.74): the relative transports of the averages are within `4dB₁(α₀ + α₁) L^{n+1−j}` of `1`;
and (1.76), the constant `α₄ = 32dB₁(α₀ + α₁)`: every unit-valued `u′` with
`‖u′u₁ − 1‖ ≤ 16dB₁(α₀ + α₁)` is within `32dB₁(α₀ + α₁)` of `1`. By
`existsUnique_determination_chartGaugeLevel` `u₁` is the unique solution of (81), (108). -/
theorem norm_chartGaugeLevel_sub_one_le_sixteen_mul [NeZero L] [NeZero N] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (K : ℕ) {δ : ℝ}
    (hδ : ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y) {d B₁ α₀ α₁ : ℝ}
    (hd : 0 ≤ d) (hB₁ : 0 ≤ B₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hL : 2 ≤ L)
    (hsmall : 4 * d * B₁ * (α₀ + α₁) < δ)
    (r : (m : ℕ) → (ι → ZMod (towerSize L N m)) → (ι → ℤ) → unitary A)
    (hr : ∀ m z q, r m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (h171 : ∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r m z q : A)) = r m z q ∧
        ‖localLog ℂ A (r m z q : A)‖ ≤
          4 * d * B₁ * (α₀ + α₁) * (L : ℝ) ^ (((K - 1 - m : ℕ) : ℤ) + 1 - K)) :
    (∀ x, ((chartGaugeLevel A L N o W₀ W K x : Aˣ) : A) ∈ unitary A) ∧
    (∀ x, ‖((chartGaugeLevel A L N o W₀ W K x : Aˣ) : A) - 1‖ ≤
        8 * d * B₁ * (α₀ + α₁) * (1 / (1 - (L : ℝ)⁻¹))) ∧
    8 * d * B₁ * (α₀ + α₁) * (1 / (1 - (L : ℝ)⁻¹)) ≤ 16 * d * B₁ * (α₀ + α₁) ∧
    (∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
      ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun j ↦ Unitary.toUnits ∘ W₀ j) i (chartGaugeLevel A L N o W₀ W K) x : Aˣ) : A) - 1‖ ≤
        16 * d * B₁ * (α₀ + α₁)) ∧
    (∀ i < K, ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
      ‖(relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
          (Unitary.toUnits ∘ W₀ (i + 1))
          (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) (chartGaugeLevel A L N o W₀ W K))
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q) : A) - 1‖ ≤
        4 * d * B₁ * (α₀ + α₁) * (L : ℝ) ^ (((K - 1 - i : ℕ) : ℤ) + 1 - K)) ∧
    (∀ (u' : (ι → ZMod (towerSize L N K)) → Aˣ) (x : ι → ZMod (towerSize L N K)),
      ‖((u' x * chartGaugeLevel A L N o W₀ W K x : Aˣ) : A) - 1‖ ≤ 16 * d * B₁ * (α₀ + α₁) →
        ‖((u' x : Aˣ) : A) - 1‖ ≤ 32 * d * B₁ * (α₀ + α₁)) := by
  have hc0 : 0 ≤ 4 * d * B₁ * (α₀ + α₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hB₁) (add_nonneg hα₀ hα₁)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hρ0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have hρh : (L : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hL)
  have hρ1 : (L : ℝ)⁻¹ < 1 := by linarith
  have hexpo : ∀ m < K, (L : ℝ) ^ (((K - 1 - m : ℕ) : ℤ) + 1 - K) = (L : ℝ)⁻¹ ^ m := by
    intro m hm
    have h : (((K - 1 - m : ℕ) : ℤ) + 1 - K) = -(m : ℤ) := by omega
    rw [h, zpow_neg, zpow_natCast, inv_pow]
  have hsm : ∀ m, 4 * d * B₁ * (α₀ + α₁) * (L : ℝ)⁻¹ ^ m < δ := fun m ↦
    (mul_le_of_le_one_right hc0 (pow_le_one₀ hρ0 hρ1.le)).trans_lt hsmall
  have hlev := mem_unitary_and_norm_chartGaugeLevel_sub_one_le (W₀ := W₀) (W := W) o hδ K
    (fun m ↦ 4 * d * B₁ * (α₀ + α₁) * (L : ℝ)⁻¹ ^ m) (fun m _ ↦ hsm m) r hr
    (fun m hm z q hq ↦ (h171 m hm z q hq).1)
    (fun m hm z q hq ↦ (h171 m hm z q hq).2.trans_eq (by rw [hexpo m hm]))
  have hgeo : ∀ i ≤ K, 2 * ∑ m ∈ Finset.range i, 4 * d * B₁ * (α₀ + α₁) * (L : ℝ)⁻¹ ^ m ≤
      2 * (4 * d * B₁ * (α₀ + α₁)) / (1 - (L : ℝ)⁻¹) :=
    fun i hi ↦ two_mul_sum_le_of_geometric hρ0 hρ1 hc0 (fun m _ ↦ le_rfl) hi
  have h16 : 2 * (4 * d * B₁ * (α₀ + α₁)) / (1 - (L : ℝ)⁻¹) ≤ 4 * (4 * d * B₁ * (α₀ + α₁)) :=
    two_mul_div_one_sub_le_four_mul hc0 hρh
  have he8 : 8 * d * B₁ * (α₀ + α₁) * (1 / (1 - (L : ℝ)⁻¹)) =
      2 * (4 * d * B₁ * (α₀ + α₁)) / (1 - (L : ℝ)⁻¹) := by ring
  have he16 : 16 * d * B₁ * (α₀ + α₁) = 4 * (4 * d * B₁ * (α₀ + α₁)) := by ring
  have he32 : 32 * d * B₁ * (α₀ + α₁) =
      4 * (4 * d * B₁ * (α₀ + α₁)) + 4 * (4 * d * B₁ * (α₀ + α₁)) := by ring
  refine ⟨fun x ↦ (hlev K le_rfl x).1, fun x ↦ ?_, ?_, fun i hi x ↦ ?_, fun i hi z q hq ↦ ?_,
    fun u' x h ↦ ?_⟩
  · rw [he8]
    exact (hlev K le_rfl x).2.trans (hgeo K le_rfl)
  · rw [he8, he16]
    exact h16
  · rw [finestGaugeTransformAverage_chartGaugeLevel o ho ho' hi, he16]
    exact ((hlev i hi x).2.trans (hgeo i hi)).trans h16
  · rw [finestGaugeTransformAverage_chartGaugeLevel o ho ho' (show i + 1 ≤ K by omega)]
    refine norm_relTransport_chartGaugeLevel_sub_one_le o ho ho' hδ ?_ i z hq (r i z q)
      (hr i z q) (h171 i hi z q hq).1 (h171 i hi z q hq).2
    rw [hexpo i hi]
    exact hsm i
  · rw [Units.val_mul, he16] at h
    rw [he32]
    exact norm_sub_one_le_add_of_norm_mul_sub_one_le (hlev K le_rfl x).1
      (((hlev K le_rfl x).2.trans (hgeo K le_rfl)).trans h16) h

end AxialTower

end LatticeGauge
