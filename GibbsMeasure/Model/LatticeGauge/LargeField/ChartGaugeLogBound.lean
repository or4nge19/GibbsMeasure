/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeBound

/-!
# The gauge of CMP 98 (106) by the logarithms: CMP 99a (1.70), second line, and (1.72)–(1.74)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. The
bounds use no regularity of the backgrounds: they hold at every family `W₀` of unitary backgrounds
of the levels.

T. Bałaban, CMP 99 (1985), 75 (CMP 99a), the proof of Theorem 4, PDF pp. 88–89:
"`|u₁(x) − 1| ≦ Σ_{n=j−1}^{0} (|(R̄ⁿ_{0,x_{n+1}}Ū₁ⁿ)‾ − 1|
+ |(R̄ⁿ_{0,x_{n+1}}Ū₁ⁿ)(Γ_{x_{n+1},x_n}) − 1|)
≦ 2 Σ_{n=0}^{j−1} max_{x∈B(x_{n+1})} |(1/i) log(R̄ⁿ_{0,x_{n+1}}Ū₁ⁿ)(Γ_{x_{n+1},x})|`
(1.70)"; "Using (130) and (1.69) we obtain `|(1/i) log(R̄ⁿ_{0,x_{n+1}}Ū₁ⁿ)(Γ_{x_{n+1},x})| ≦ …
≦ 4dB₁(α₀ + α₁)L^{n+1−j}`   (1.71)" for `α₀ + α₁` sufficiently small, "hence
`|u₁(x) − 1| < 8dB₁(α₀ + α₁) 1/(1 − L⁻¹) ≦ 16dB₁(α₀ + α₁)` (1.72)"; "The same argument can
be applied to the averages `R̄₀u₁ⁿ`" (1.73); "From (108) and (1.71) we obtain also
`|(R̄₀u₁ⁿ)⁻¹(x_{n+1})(R̄ⁿ_{0,x_{n+1}}R̄₀u₁ⁿ)(x_n) − 1| < 4dB₁(α₀ + α₁)L^{n+1−j}` (1.74)"
(PDF p. 89). The fields `W` stand for the double-bar averages `Ū̄₁^j` of CMP 98 (90)–(91) (PDF
p. 31) and `W₀` for the backgrounds `Ū₀^j`.

On the carrier the gauge of CMP 98 (106) is `chartGaugeLevel` (levels `i = k − j`, `P_K = u`),
its brackets `c(x) = g(x₁)⁻¹ r(x)` (`chartGaugeFactor`), `g` the exponential of the (105) average
of the logarithms (`localLog`) of the relative contour variables `r` from the centre `x₁`.

**Weaker than the print, said first.** Every bound is in exponential and product form: the second
line of (1.70) is `‖c(x) − 1‖ ≤ 2 (e^λ − 1)` for a bound `λ` of the logarithms of the block (the
print's `2 λ` to first order), and `1 + ‖u − 1‖ ≤ ∏ (1 + 2 (e^{λₘ} − 1))`; the logarithm is the
carrier's local logarithm and the hypothesis `exp (log r) = r` is carried (it holds near `1`,
`exists_exp_localLog_eq_of_norm_sub_one_lt`); the bound of a level is uniform over its sites;
(1.71) — CMP 98 (130) with (1.69) — is NOT here: (1.72) and (1.73) are REDUCTIONS on it, in the
form `λₘ ≤ a rᵐ` (at `j = k`, the whole torus, `r = L⁻¹`, `a = 4dB₁(α₀ + α₁)`), with the constant
`exp (2 e^a a / (1 − r)) − 1` in place of `16dB₁(α₀ + α₁)`; (1.74) is `e^λ − 1` in place of `λ`.

* `norm_chartGaugeFactor_sub_one_le_of_localLog`: the second line of (1.70), one bracket.
* `norm_chartGaugeLevel_sub_one_le_of_localLog`: the second line of (1.70), all levels.
* `norm_finestGaugeTransformAverage_chartGaugeLevel_sub_one_le_of_localLog`: the same for the
  averages of `u` on the levels (with (107)), the bound of (1.73) from that of (1.70).
* `norm_relTransport_chartGaugeLevel_sub_one_le_of_localLog`: (1.74) from (108).
* `prod_one_add_two_mul_exp_sub_one_le_of_geometric`: the sum of (1.72), uniform in the depth.
* `norm_sub_one_le_of_le_prod_of_geometric`: **the argument of (1.71)–(1.73) over its two
  properties** — the bound (1.70) for a gauge and its averages, and the level bounds (1.71) — for
  any family of gauge averages.
* `norm_chartGaugeLevel_sub_one_le_of_geometric`: its instance at the gauge of (106), with the
  second line of (1.70) proved: (1.72) and (1.73) as REDUCTIONS on (1.71).
* Witnesses: `exists_exp_localLog_eq_of_norm_sub_one_lt` (the hypotheses on the logarithms hold
  for relative contour variables near `1`) and `chartGaugeLevel_localLog_hypotheses_self` (at
  `W = W₀` they hold with `λ = 0` and the bound `0` is attained).
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### The logarithms near `1` -/

variable (A) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A LEMMA on
the local logarithm, not a witness of a theorem: one unitary within an unquantified `δ` (of the
algebra only) of `1`. **Witness: the hypotheses on the logarithms hold near `1`**: there is `δ > 0`
such that every unitary `r` within `δ` of `1` has `exp (log r) = r` and `‖log r‖ ≤ 2 ‖r − 1‖` (the
local logarithm of the carrier). It does not show the size of `δ`. -/
theorem exists_exp_localLog_eq_of_norm_sub_one_lt :
    ∃ δ > 0, ∀ r : unitary A, ‖(r : A) - 1‖ < δ →
      NormedSpace.exp (localLog ℂ A (r : A)) = r ∧ ‖localLog ℂ A (r : A)‖ ≤ 2 * ‖(r : A) - 1‖ := by
  obtain ⟨δ, hδ, h⟩ := NormedSpace.exists_ball_norm_localLog_le_one_add ℂ A (ε := 1) one_pos
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h r hr
  refine ⟨h1, ?_⟩
  have e : (1 + 1 : ℝ) = 2 := by norm_num
  rwa [e] at h2

/-! ### The bracket of (106) -/

section Block

variable (L : ℕ) (o : List ι) {M : ℕ}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A THEOREM,
certified on its statement, binders and displayed proof (down to ChartGaugeBound:77;
ChartGaugeBound:103 not re-read). The SECOND line of CMP 99a (1.70) (PDF p. 88) [:173: the step from
it to (1.73) through CMP 98 (107); :197: (1.74), PDF p. 89, from CMP 98 (108), PDF p. 33] for the
gauge of CMP 98 (106), in EXPONENTIAL AND PRODUCT form: `2 (e^λ − 1)` per bracket, `∏ (1 + 2 (e^{λₘ}
− 1)) − 1` over the levels, `e^λ − 1` in (1.74). The print has `2 λ`, `2 Σ λₘ` and `λ`; this gives
them to first order in λ only, and of the print's constants only the factor `2` is here: `4dB₁(α₀ +
α₁)L^{n+1−j}`, `8dB₁(α₀ + α₁)/(1 − L⁻¹)` and `16dB₁(α₀ + α₁)` are not. The logarithm is the
carrier's local logarithm, with `exp (log r) = r` carried as a hypothesis (it holds within an
unquantified δ of 1, ChartGaugeLogBound:72). The gauge is unit-valued and is not shown unitary: that
is why the levels multiply. Bounds uniform over each level (the print: the ancestry of x); the whole
torus; no average of fields enters (`W₀`, `W` are arbitrary families of unitary level fields,
standing for the backgrounds and the double-bar averages of CMP 98 (90)–(91)); one axial word per
offset. The linear form of the print is owed alongside. At the average of CMP 98 (one axial word per
offset), at which CMP 99a Theorem 4 is stated. **The second line of CMP 99a (1.70), one bracket of
(106)**: if the relative contour variables `r(q)` from the centre of the block of `x` along the
axial words of the offsets have `exp (log r(q)) = r(q)` and `‖log r(q)‖ ≤ λ`, then `‖c(x) − 1‖ ≤ 2
(e^λ − 1)`. Weaker than the print: `2 (e^λ − 1)` in place of `2 λ`. -/
theorem norm_chartGaugeFactor_sub_one_le_of_localLog [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (x : ι → ZMod (L * M)) (r : (ι → ℤ) → unitary A)
    (hr : ∀ q, r q = pathHolonomy (Pi.single · 1) V (torusBlockCenter L M (torusBlockIndex L M x))
        (axialWord o q) * (pathHolonomy (Pi.single · 1) V₀
          (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o q))⁻¹)
    {lam : ℝ}
    (hexp : ∀ q ∈ blockOffsets (ι := ι) L, NormedSpace.exp (localLog ℂ A (r q : A)) = r q)
    (hlam : ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r q : A)‖ ≤ lam) :
    ‖(chartGaugeFactor L o V₀ V x : A) - 1‖ ≤ 2 * (Real.exp lam - 1) := by
  refine (norm_chartGaugeFactor_sub_one_le L o V₀ V x).trans ?_
  have h1 : ‖relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
      (torusBlockCenter L M (torusBlockIndex L M x))‖ ≤ lam := by
    unfold relativeLogAverage
    refine norm_contourAverage_le (isContourChoice_axialWord ho ho') fun q hq Γ hΓ ↦ ?_
    simp only [Finset.mem_singleton] at hΓ
    subst hΓ
    rw [← hr q]
    exact hlam q hq
  have hq0 : torusBlockOffset L M x ∈ blockOffsets (ι := ι) L :=
    mem_blockOffsets.2 (torusBlockOffset_mem_box x)
  have e : blockTransport L o V x * (blockTransport L o V₀ x)⁻¹ = r (torusBlockOffset L M x) := by
    rw [hr]
    rfl
  have h2 : ‖((blockTransport L o V x * (blockTransport L o V₀ x)⁻¹ : unitary A) : A) - 1‖ ≤
      Real.exp lam - 1 := by
    rw [e]
    calc ‖((r (torusBlockOffset L M x) : unitary A) : A) - 1‖
        = ‖NormedSpace.exp (localLog ℂ A (r (torusBlockOffset L M x) : A)) - 1‖ := by
          rw [hexp _ hq0]
      _ ≤ Real.exp ‖localLog ℂ A (r (torusBlockOffset L M x) : A)‖ - 1 :=
          NormedSpace.norm_exp_sub_one_le _
      _ ≤ Real.exp lam - 1 := sub_le_sub_right (Real.exp_le_exp.2 (hlam _ hq0)) 1
  linarith [Real.exp_le_exp.2 h1]

end Block

/-! ### The levels -/

section Tower

variable {L N : ℕ} (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A THEOREM,
certified on its statement, binders and displayed proof (down to ChartGaugeBound:77;
ChartGaugeBound:103 not re-read). The SECOND line of CMP 99a (1.70) (PDF p. 88) [:173: the step from
it to (1.73) through CMP 98 (107); :197: (1.74), PDF p. 89, from CMP 98 (108), PDF p. 33] for the
gauge of CMP 98 (106), in EXPONENTIAL AND PRODUCT form: `2 (e^λ − 1)` per bracket, `∏ (1 + 2 (e^{λₘ}
− 1)) − 1` over the levels, `e^λ − 1` in (1.74). The print has `2 λ`, `2 Σ λₘ` and `λ`; this gives
them to first order in λ only, and of the print's constants only the factor `2` is here: `4dB₁(α₀ +
α₁)L^{n+1−j}`, `8dB₁(α₀ + α₁)/(1 − L⁻¹)` and `16dB₁(α₀ + α₁)` are not. The logarithm is the
carrier's local logarithm, with `exp (log r) = r` carried as a hypothesis (it holds within an
unquantified δ of 1, ChartGaugeLogBound:72). The gauge is unit-valued and is not shown unitary: that
is why the levels multiply. Bounds uniform over each level (the print: the ancestry of x); the whole
torus; no average of fields enters (`W₀`, `W` are arbitrary families of unitary level fields,
standing for the backgrounds and the double-bar averages of CMP 98 (90)–(91)); one axial word per
offset. The linear form of the print is owed alongside. At the average of CMP 98 (one axial word per
offset), at which CMP 99a Theorem 4 is stated. **The second line of CMP 99a (1.70)** at the gauge of
CMP 98 (106), product form: if on every level `m + 1` the relative contour variables `r m z q` from
the block centres along the axial words have `exp (log r) = r` and `‖log r‖ ≤ λₘ`, then on every
level `i` `‖P_i(x) − 1‖ ≤ ∏_{m<i} (1 + 2 (e^{λₘ} − 1)) − 1`. Weaker than the print: the product and
the exponentials (the print's `2 Σ λₘ` to first order); a bound uniform over each level. -/
theorem norm_chartGaugeLevel_sub_one_le_of_localLog [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (lam : ℕ → ℝ) (r : (m : ℕ) → (ι → ZMod (towerSize L N m)) → (ι → ℤ) → unitary A)
    (hr : ∀ m z q, r m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (hexp : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r m z q : A)) = r m z q)
    (hlam : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r m z q : A)‖ ≤ lam m) :
    ∀ i (x : ι → ZMod (towerSize L N i)),
      ‖(chartGaugeLevel A L N o W₀ W i x : A) - 1‖ ≤
        ∏ m ∈ Finset.range i, (1 + 2 * (Real.exp (lam m) - 1)) - 1 := by
  have h := norm_chartGaugeLevel_sub_one_le_prod (W₀ := W₀) (W := W) o
    (fun m ↦ 2 * (Real.exp (lam m) - 1)) fun m y ↦
      norm_chartGaugeFactor_sub_one_le_of_localLog L o (M := towerSize L N m) ho ho'
        (W₀ (m + 1)) (W (m + 1)) y (r m (torusBlockIndex L (towerSize L N m) y))
        (hr m (torusBlockIndex L (towerSize L N m) y))
        (hexp m (torusBlockIndex L (towerSize L N m) y))
        (hlam m (torusBlockIndex L (towerSize L N m) y))
  exact h

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A THEOREM,
certified on its statement, binders and displayed proof (down to ChartGaugeBound:77;
ChartGaugeBound:103 not re-read). The SECOND line of CMP 99a (1.70) (PDF p. 88) [:173: the step from
it to (1.73) through CMP 98 (107); :197: (1.74), PDF p. 89, from CMP 98 (108), PDF p. 33] for the
gauge of CMP 98 (106), in EXPONENTIAL AND PRODUCT form: `2 (e^λ − 1)` per bracket, `∏ (1 + 2 (e^{λₘ}
− 1)) − 1` over the levels, `e^λ − 1` in (1.74). The print has `2 λ`, `2 Σ λₘ` and `λ`; this gives
them to first order in λ only, and of the print's constants only the factor `2` is here: `4dB₁(α₀ +
α₁)L^{n+1−j}`, `8dB₁(α₀ + α₁)/(1 − L⁻¹)` and `16dB₁(α₀ + α₁)` are not. The logarithm is the
carrier's local logarithm, with `exp (log r) = r` carried as a hypothesis (it holds within an
unquantified δ of 1, ChartGaugeLogBound:72). The gauge is unit-valued and is not shown unitary: that
is why the levels multiply. Bounds uniform over each level (the print: the ancestry of x); the whole
torus; no average of fields enters (`W₀`, `W` are arbitrary families of unitary level fields,
standing for the backgrounds and the double-bar averages of CMP 98 (90)–(91)); one axial word per
offset. The linear form of the print is owed alongside. At the average of CMP 98 (one axial word per
offset), at which CMP 99a Theorem 4 is stated. **The bound of (1.70) for the averages of `u`** (the
step of CMP 99a (1.73) from (1.70)): with CMP 98 (107) the average on level `i ≤ K` of `u = P_K` is
`P_i`, so under the hypotheses of `norm_chartGaugeLevel_sub_one_le_of_localLog` it is within
`∏_{m<i} (1 + 2 (e^{λₘ} − 1)) − 1` of `1`. Weaker than the print: as there. -/
theorem norm_finestGaugeTransformAverage_chartGaugeLevel_sub_one_le_of_localLog [NeZero L]
    [NeZero N] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (lam : ℕ → ℝ)
    (r : (m : ℕ) → (ι → ZMod (towerSize L N m)) → (ι → ℤ) → unitary A)
    (hr : ∀ m z q, r m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (hexp : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r m z q : A)) = r m z q)
    (hlam : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r m z q : A)‖ ≤ lam m)
    {K i : ℕ} (hi : i ≤ K) (x : ι → ZMod (towerSize L N i)) :
    ‖(finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
        (fun j ↦ Unitary.toUnits ∘ W₀ j) i (chartGaugeLevel A L N o W₀ W K) x : A) - 1‖ ≤
      ∏ m ∈ Finset.range i, (1 + 2 * (Real.exp (lam m) - 1)) - 1 := by
  rw [finestGaugeTransformAverage_chartGaugeLevel o ho ho' hi]
  exact norm_chartGaugeLevel_sub_one_le_of_localLog o ho ho' lam r hr hexp hlam i x

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A THEOREM,
certified on its statement, binders and displayed proof (down to ChartGaugeBound:77;
ChartGaugeBound:103 not re-read). The SECOND line of CMP 99a (1.70) (PDF p. 88) [:173: the step from
it to (1.73) through CMP 98 (107); :197: (1.74), PDF p. 89, from CMP 98 (108), PDF p. 33] for the
gauge of CMP 98 (106), in EXPONENTIAL AND PRODUCT form: `2 (e^λ − 1)` per bracket, `∏ (1 + 2 (e^{λₘ}
− 1)) − 1` over the levels, `e^λ − 1` in (1.74). The print has `2 λ`, `2 Σ λₘ` and `λ`; this gives
them to first order in λ only, and of the print's constants only the factor `2` is here: `4dB₁(α₀ +
α₁)L^{n+1−j}`, `8dB₁(α₀ + α₁)/(1 − L⁻¹)` and `16dB₁(α₀ + α₁)` are not. The logarithm is the
carrier's local logarithm, with `exp (log r) = r` carried as a hypothesis (it holds within an
unquantified δ of 1, ChartGaugeLogBound:72). The gauge is unit-valued and is not shown unitary: that
is why the levels multiply. Bounds uniform over each level (the print: the ancestry of x); the whole
torus; no average of fields enters (`W₀`, `W` are arbitrary families of unitary level fields,
standing for the backgrounds and the double-bar averages of CMP 98 (90)–(91)); one axial word per
offset. The linear form of the print is owed alongside. At the average of CMP 98 (one axial word per
offset), at which CMP 99a Theorem 4 is stated. **CMP 99a (1.74) from CMP 98 (108)**: along the axial
word of an offset `q` of a block `z` of level `i`, the relative transport of `P_{i+1}` at the
background is the relative contour variable `r` of the fields (108); so if `exp (log r) = r` and
`‖log r‖ ≤ λ`, it is within `e^λ − 1` of `1`. Weaker than the print: `e^λ − 1` in place of the bound
`λ` of (1.71), which is not here. -/
theorem norm_relTransport_chartGaugeLevel_sub_one_le_of_localLog [NeZero L] [NeZero N]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (i : ℕ) (z : ι → ZMod (towerSize L N i)) {q : ι → ℤ}
    (hq : q ∈ blockOffsets (ι := ι) L) (r : unitary A)
    (hr : r = pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹)
    {lam : ℝ} (hexp : NormedSpace.exp (localLog ℂ A (r : A)) = r)
    (hlam : ‖localLog ℂ A (r : A)‖ ≤ lam) :
    ‖(relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
        (Unitary.toUnits ∘ W₀ (i + 1)) (chartGaugeLevel A L N o W₀ W (i + 1))
        (torusBlockCenter L (towerSize L N i) z) (axialWord o q) : A) - 1‖ ≤
      Real.exp lam - 1 := by
  rw [relTransport_chartGaugeLevel o ho ho' i z hq, ← hr]
  calc ‖((Unitary.toUnits r : Aˣ) : A) - 1‖ = ‖NormedSpace.exp (localLog ℂ A (r : A)) - 1‖ := by
        rw [hexp]
        rfl
    _ ≤ Real.exp ‖localLog ℂ A (r : A)‖ - 1 := NormedSpace.norm_exp_sub_one_le _
    _ ≤ Real.exp lam - 1 := sub_le_sub_right (Real.exp_le_exp.2 hlam) 1

end Tower

/-! ### The sum of (1.72) and the argument of (1.71)–(1.73) -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. **The sum
of CMP 99a (1.72), uniformly in the depth**: if `0 ≤ λₘ ≤ a rᵐ` with `0 ≤ r < 1`, then `∏_{m<i} (1 +
2 (e^{λₘ} − 1)) − 1 ≤ exp (2 e^a a / (1 − r)) − 1` for every `i`. Weaker than the print: the
exponential of the print's geometric sum `2 a / (1 − r)` (it agrees to first order in `a`). -/
theorem prod_one_add_two_mul_exp_sub_one_le_of_geometric {lam : ℕ → ℝ} {a r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hlam0 : ∀ m, 0 ≤ lam m) (hlam : ∀ m, lam m ≤ a * r ^ m) (i : ℕ) :
    ∏ m ∈ Finset.range i, (1 + 2 * (Real.exp (lam m) - 1)) - 1 ≤
      Real.exp (2 * Real.exp a * a / (1 - r)) - 1 := by
  have ha : 0 ≤ a := by
    have h0 := hlam 0
    rw [pow_zero, mul_one] at h0
    exact (hlam0 0).trans h0
  have hterm : ∀ m, Real.exp (lam m) - 1 ≤ Real.exp a * (a * r ^ m) := by
    intro m
    have h1 : -lam m + 1 ≤ Real.exp (-lam m) := Real.add_one_le_exp _
    have h2 : Real.exp (lam m) * Real.exp (-lam m) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam m)).le
    rw [h2] at h3
    have h4 : Real.exp (lam m) - 1 ≤ lam m * Real.exp (lam m) := by nlinarith
    have hrm : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1.le
    have hle : lam m ≤ a := (hlam m).trans (by nlinarith [pow_nonneg hr0 m])
    have h5 : Real.exp (lam m) ≤ Real.exp a := Real.exp_le_exp.2 hle
    calc Real.exp (lam m) - 1 ≤ lam m * Real.exp (lam m) := h4
      _ ≤ (a * r ^ m) * Real.exp a :=
          mul_le_mul (hlam m) h5 (Real.exp_pos _).le (mul_nonneg ha (pow_nonneg hr0 m))
      _ = Real.exp a * (a * r ^ m) := by ring
  have hgeom : ∑ m ∈ Finset.range i, r ^ m ≤ 1 / (1 - r) := by
    have h := geom_sum_mul r i
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hr0 i]
  have hsum : ∑ m ∈ Finset.range i, 2 * (Real.exp (lam m) - 1) ≤
      2 * Real.exp a * a / (1 - r) := by
    calc ∑ m ∈ Finset.range i, 2 * (Real.exp (lam m) - 1)
        ≤ ∑ m ∈ Finset.range i, 2 * Real.exp a * a * r ^ m :=
          Finset.sum_le_sum fun m _ ↦ by nlinarith [hterm m]
      _ = 2 * Real.exp a * a * ∑ m ∈ Finset.range i, r ^ m := by rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp a * a * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * Real.exp a * a / (1 - r) := by ring
  have hprod : ∏ m ∈ Finset.range i, (1 + 2 * (Real.exp (lam m) - 1)) ≤
      Real.exp (∑ m ∈ Finset.range i, 2 * (Real.exp (lam m) - 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun m _ ↦ ?_) (fun m _ ↦ ?_)
    · have := Real.add_one_le_exp (lam m)
      linarith [hlam0 m]
    · have := Real.add_one_le_exp (2 * (Real.exp (lam m) - 1))
      linarith
  linarith [Real.exp_le_exp.2 hsum]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A
REDUCTION, NOT counted as CMP 99a (1.72) or (1.73). Premise, named first: (1.71) (PDF p. 88) in the
form `0 ≤ λₘ ≤ a ρᵐ`, `0 ≤ ρ < 1`, for bounds `λₘ` of the local logarithms of the relative contour
variables of level `m + 1` (`m = 0` the coarsest blocks; the print: `m = j − 1 − n`, `ρ = L⁻¹`, `a =
4dB₁(α₀ + α₁)`, 'for α₀ + α₁ sufficiently small'), together with `exp (log r) = r`. The premise is a
hypothesis; it is not proved here. Conclusion: the constant `exp (2 e^a a / (1 − ρ)) − 1`, uniform
in the level and the depth (`a`, `ρ` are bound before the level); it is NOT the print's
`8dB₁(α₀+α₁)/(1 − L⁻¹) ≤ 16dB₁(α₀+α₁)` (equal to first order in `a`, not linear in `a`). The
hypotheses are over all levels `m` and all blocks; a tower of depth `K` satisfies them after
extension by the background above `K`. Otherwise as label RV142-a. A logical wrapper: the bound
(1.70), (π1) and the level bounds are hypotheses; no transport, average or gauge enters; it is not a
statement over a covariant block transport (`W(V)(y, y) = 1`, `W(V^u)(y, x) = u(y) W(V)(y, x)
u(x)⁻¹`). **The argument of CMP 99a (1.71)–(1.73) over the two properties it uses**, for any family
`P` of averages of a gauge transformation on the levels (at the average of CMP 98, `P =
chartGaugeLevel`; the same argument at any other average): if `P` satisfies the bound of (1.70) in
product form, `‖P i x − 1‖ ≤ ∏_{m<i} (1 + 2 (e^{λₘ} − 1)) − 1` on every level, and the level bounds
(1.71) hold in the form `0 ≤ λₘ ≤ a rᵐ`, `0 ≤ r < 1`, then `‖P i x − 1‖ ≤ exp (2 e^a a / (1 − r)) −
1` on every level `i`, uniformly in the depth ((1.72) for `u`, (1.73) for its averages). A
REDUCTION: both properties are hypotheses. Weaker than the print: the constant, as in
`prod_one_add_two_mul_exp_sub_one_le_of_geometric`. -/
theorem norm_sub_one_le_of_le_prod_of_geometric {X : ℕ → Type*} (P : (i : ℕ) → X i → Aˣ)
    {lam : ℕ → ℝ} {a r : ℝ}
    (h170 : ∀ i (x : X i),
      ‖(P i x : A) - 1‖ ≤ ∏ m ∈ Finset.range i, (1 + 2 * (Real.exp (lam m) - 1)) - 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hlam0 : ∀ m, 0 ≤ lam m) (hlam : ∀ m, lam m ≤ a * r ^ m) :
    ∀ i (x : X i), ‖(P i x : A) - 1‖ ≤ Real.exp (2 * Real.exp a * a / (1 - r)) - 1 :=
  fun i x ↦ (h170 i x).trans (prod_one_add_two_mul_exp_sub_one_le_of_geometric hr0 hr1 hlam0 hlam i)

section Tower

variable {L N : ℕ} (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A
REDUCTION, NOT counted as CMP 99a (1.72) or (1.73). Premise, named first: (1.71) (PDF p. 88) in the
form `0 ≤ λₘ ≤ a ρᵐ`, `0 ≤ ρ < 1`, for bounds `λₘ` of the local logarithms of the relative contour
variables of level `m + 1` (`m = 0` the coarsest blocks; the print: `m = j − 1 − n`, `ρ = L⁻¹`, `a =
4dB₁(α₀ + α₁)`, 'for α₀ + α₁ sufficiently small'), together with `exp (log r) = r`. The premise is a
hypothesis; it is not proved here. Conclusion: the constant `exp (2 e^a a / (1 − ρ)) − 1`, uniform
in the level and the depth (`a`, `ρ` are bound before the level); it is NOT the print's
`8dB₁(α₀+α₁)/(1 − L⁻¹) ≤ 16dB₁(α₀+α₁)` (equal to first order in `a`, not linear in `a`). The
hypotheses are over all levels `m` and all blocks; a tower of depth `K` satisfies them after
extension by the background above `K`. Otherwise as label RV142-a. At the average of CMP 98 (one
axial word per offset), at which CMP 99a Theorem 4 is stated. **CMP 99a (1.72) at the gauge of CMP
98 (106), a REDUCTION on (1.71)**: the instance of `norm_sub_one_le_of_le_prod_of_geometric` at `P =
chartGaugeLevel`, the bound of (1.70) proved (`norm_chartGaugeLevel_sub_one_le_of_localLog`); the
premise is (1.71) in the form `0 ≤ λₘ ≤ a rᵐ`, `0 ≤ r < 1` for bounds `λₘ` of the logarithms of the
relative contour variables of level `m + 1`. Conclusion: on every level `i`, `‖P_i(x) − 1‖ ≤ exp (2
e^a a / (1 − r)) − 1`, uniformly in the depth; on the finest level this is (1.72) for `u`, on the
others the bound (1.73) of its averages (CMP 98 (107)). Weaker than the print: the constant `exp (2
e^a a / (1 − r)) − 1` (the print's `2 a / (1 − r)` to first order); (1.71) is a premise. -/
theorem norm_chartGaugeLevel_sub_one_le_of_geometric [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {lam : ℕ → ℝ} {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlam0 : ∀ m, 0 ≤ lam m)
    (hlam171 : ∀ m, lam m ≤ a * ρ ^ m)
    (r : (m : ℕ) → (ι → ZMod (towerSize L N m)) → (ι → ℤ) → unitary A)
    (hr : ∀ m z q, r m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (hexp : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r m z q : A)) = r m z q)
    (hlam : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r m z q : A)‖ ≤ lam m) :
    ∀ i (x : ι → ZMod (towerSize L N i)),
      ‖(chartGaugeLevel A L N o W₀ W i x : A) - 1‖ ≤
        Real.exp (2 * Real.exp a * a / (1 - ρ)) - 1 :=
  norm_sub_one_le_of_le_prod_of_geometric (chartGaugeLevel A L N o W₀ W)
    (norm_chartGaugeLevel_sub_one_le_of_localLog o ho ho' lam r hr hexp hlam) hρ0 hρ1 hlam0
    hlam171

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. NOT A
WITNESS in the sense of the rule: it applies no theorem. It does not show a field with non-zero
logarithms. It shows the two hypotheses of :145 at the trivial datum `W = W₀`, `λ = 0`, where both
sides of the conclusion are `0`. At the average of CMP 98 (one axial word per offset), at which CMP
99a Theorem 4 is stated. **Witness: the hypotheses on the logarithms are attained at the
background** — at `W = W₀` the relative contour variables are `1`, so `exp (log 1) = 1` and `‖log 1‖
≤ 0`: the hypotheses of `norm_chartGaugeLevel_sub_one_le_of_localLog` hold with `λ = 0`, and the
gauge and the bound `∏ (1 + 2 (e⁰ − 1)) − 1` are `1` and `0`. It does not show a field with
nontrivial logarithms. -/
theorem chartGaugeLevel_localLog_hypotheses_self :
    (∀ (m : ℕ) (z : ι → ZMod (towerSize L N m)), ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A
        (((fun (m : ℕ) (z : ι → ZMod (towerSize L N m)) (q : ι → ℤ) ↦
          pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
            (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹) m z q : unitary A) :
          A)) =
        (((fun (m : ℕ) (z : ι → ZMod (towerSize L N m)) (q : ι → ℤ) ↦
          pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
            (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹) m z q : unitary A) :
          A)) ∧
    (∀ (m : ℕ) (z : ι → ZMod (towerSize L N m)), ∀ q ∈ blockOffsets (ι := ι) L,
      ‖localLog ℂ A
        (((fun (m : ℕ) (z : ι → ZMod (towerSize L N m)) (q : ι → ℤ) ↦
          pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
            (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹) m z q : unitary A) :
          A)‖ ≤ (0 : ℕ → ℝ) m) ∧
    ∀ i (x : ι → ZMod (towerSize L N i)),
      ‖(chartGaugeLevel A L N o W W i x : A) - 1‖ = 0 ∧
        ∏ m ∈ Finset.range i, (1 + 2 * (Real.exp ((0 : ℕ → ℝ) m) - 1)) - 1 = 0 := by
  have hlog1 : localLog ℂ A (1 : A) = 0 := (localLog_spec ℂ A).2.1
  refine ⟨fun m z q _ ↦ ?_, fun m z q _ ↦ ?_, fun i x ↦ ⟨by simp, by simp⟩⟩
  · simp [hlog1]
  · simp [hlog1]

end Tower

end LatticeGauge
