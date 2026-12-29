/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxCharacterReflectionLimit
public import GibbsMeasure.Specification.RandomField.AnySide

/-!
# The dominating reflection positive state along arbitrary cubic sides

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce): `thm:comparison-any-side`
(L4668–4713) and the claim `eq:diag-dominating-state` at an arbitrary sequence of sides (§11,
L4735–4770), from the finite-volume comparison `eq:sides-expectation-comparison` of
`prop:fold-any-side` (L4440–4443) on an auxiliary sequence of divisible comparison sides. The
current master `QED3/QED3.tex` 31a47c5 states the diagonal clause along divisible sides only
(L2707–2716, L4119–4198); the any-side claim is the archived edition's.

* `RandomField.tendsto_companionSide_comp`, `RandomField.eventually_dvd_companionSide_comp`,
  `RandomField.infinite_setOf_eventually_dvd_companionSide` ([LP1] `lem:companions-exist`,
  L4643–4666, at the explicit companions `companionSide`): the companion sides of `nᵢ → ∞` tend to
  infinity and every positive integer divides them eventually, so they satisfy the side hypotheses
  of the comparison states (`8 ∣ mᵢ` eventually, infinitely many eventual divisors).
* `AbelianGauge.exists_mem_reflectionPositiveLaws_integral_le_of_anySide`: the REDUCTION of lgt's
  `hdom` at any cubic sides to `eq:sides-expectation-comparison` (the hypothesis `hcmp`, error
  `|Q| Δ'(nᵢ, mᵢ, h) / t`, `|Q| = h³/2`): the comparison states on the sides `mᵢ`
  (`exists_mem_reflectionPositiveLaws_integral_le_of_fold`), their coordinate link reflection
  invariance (`measurePreserving_coordinateField_of_isIteratedLimit_diagTorus`) and `Δ'ᵢ → 0`
  (`tendsto_anySideDefect` with `f(mᵢ/2, 2mᵢ, mᵢ) → f_∞`). The owed source step is `hcmp` at
  `mᵢ = companionSide nᵢ` (Divergences C10-DIAG-CONSUMERS).
* `AbelianGauge.sub_le_anySideDefect`, `AbelianGauge.eventually_integral_le_add_anySideDefect_of_
  divisible`: the witness of `hcmp` — along divisible sides with `mᵢ = nᵢ` it is the divisible fold
  `integral_le_integral_tilted_diagTorus_add_pressure`, since `Δ(n) ≤ Δ'(n, n, h)` for every
  `f̄ ≥ f_∞`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §10 `sec:different-sides`, §11 `sec:completion`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField

namespace RandomField

/-- **The companion sides tend to infinity** ([LP1] `lem:companions-exist`): for `nᵢ → ∞`,
`companionSide nᵢ → ∞`. -/
theorem tendsto_companionSide_comp {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i ↦ companionSide (n i)) Filter.atTop Filter.atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
  have hratio := tendsto_companionSide_div.comp hn
  have hnR : Filter.Tendsto (fun i ↦ (n i : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  refine (hratio.pos_mul_atTop one_pos hnR).congr' ?_
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop 64)] with i hi
  have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (by omega : n i ≠ 0)
  simp only [Function.comp_apply]
  field_simp

/-- **Every positive integer divides the companion sides eventually** ([LP1]
`lem:companions-exist`). -/
theorem eventually_dvd_companionSide_comp {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ i in Filter.atTop, d ∣ companionSide (n i) := by
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop (64 * d.factorial ^ 2))] with i hi
  exact dvd_companionSide hd hi

/-- **The eventual divisors of the companion sides form an infinite set**: it contains every
positive integer. -/
theorem infinite_setOf_eventually_dvd_companionSide {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    {d : ℕ | ∀ᶠ i in Filter.atTop, d ∣ companionSide (n i)}.Infinite :=
  (Set.Ioi_infinite 0).mono fun _ hd ↦ eventually_dvd_companionSide_comp hn hd

end RandomField

namespace AbelianGauge

/-! ### The reduction -/

open Classical in
/-- **Reduction of [LP1, eq:diag-dominating-state] at arbitrary cubic sides (lgt's `hdom`) to
[LP1, eq:sides-expectation-comparison]** ([LP1] `thm:comparison-any-side` L4668–4713 and §11
L4735–4770 at `c₀ = 0`; a reduction, NOT the source statement: the owed finite-volume step
`prop:fold-any-side` is the hypothesis `hcmp`). Let `μC i → ν`, `ν` invariant under the lattice
translations, and let `mᵢ` be comparison sides with `mᵢ → ∞`, `mᵢ / nᵢ → 1`, `8 ∣ mᵢ`
eventually and infinitely many eventual divisors (the companions `companionSide nᵢ`,
`RandomField.tendsto_companionSide_comp`, `tendsto_companionSide_div`,
`RandomField.eventually_dvd_companionSide_comp`, `RandomField.infinite_setOf_eventually_dvd_
companionSide`). Assume `hcmp`: for every real polynomial `O` in the base cell of an admissible
width `h` and every `t > 0`, eventually `μC_i(O) ≤ μ_{D_{mᵢ}}^t(O) + |Q| Δ'(nᵢ, mᵢ, h) / t`, with
`|Q| = h³/2`, `Δ' = anySideDefect (f(mᵢ/2, 2mᵢ, mᵢ)) f_∞ f̄ nᵢ mᵢ h` and any constant `f̄`. Then
every real trigonometric polynomial `O` has a law `ν₀ ∈ reflectionPositiveLaws (1/2) θ P` (`θ` the
mirror `x₀ - x₁ = 0`) with `ν(O) ≤ ν₀(O)`. -/
theorem exists_mem_reflectionPositiveLaws_integral_le_of_anySide {n m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hmn : Filter.Tendsto (fun i ↦ (m i : ℝ) / n i) Filter.atTop (nhds 1))
    (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ m i)
    (h𝒟 : {d : ℕ | ∀ᶠ i in Filter.atTop, d ∣ m i}.Infinite) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (fBar : ℝ)
    {μC : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    {ν : ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hν : Filter.Tendsto μC Filter.atTop (nhds ν))
    (hνtr : ∀ v : Fin 3 → ℤ, MeasurePreserving (translateField v 2)
      (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ν)
    (hcmp : ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ᶠ i in Filter.atTop, 4 * h ∣ m i) →
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ t : ℝ, 0 < t →
        ∀ μD : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
        (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((m i / 2 : ℕ) : ℤ) ((2 * (m i / 2) : ℕ) : ℤ)
            ((2 * (m i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
            ![2 * ((m i / 2 : ℕ) : ℤ), 2 * ((2 * (m i / 2) : ℕ) : ℤ),
              ((2 * (m i / 2) : ℕ) : ℤ)])),
          (μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((m i / 2 : ℕ) : ℤ)
              ((2 * (m i / 2) : ℕ) : ℤ) ((2 * (m i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (m i / 2) (2 * (m i / 2)) (2 * (m i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((m i / 2 : ℕ) : ℤ) ((2 * (m i / 2) : ℕ) : ℤ) ((2 * (m i / 2) : ℕ) : ℤ))) 2))) →
        ∀ᶠ i in Filter.atTop, ∫ F, O F ∂(μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
          ∫ F, O F ∂(μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) +
            (h : ℝ) ^ 3 / 2 * anySideDefect (cubicPressure Matrix.pauli w ρ M r
              ![m i / 2, 2 * m i, m i]) (cubicPressureInf Matrix.pauli w ρ M r) fBar (n i) (m i)
                h / t) :
    ∀ O ∈ RandomField.realTrigPolynomial (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      ∃ ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2),
      ∫ F, O F ∂(ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
        ∫ F, O F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) := by
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have h2 : Filter.Tendsto (fun a : ℕ ↦ a / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun a ha ↦ by omega⟩
  have h3 : Filter.Tendsto (fun a : ℕ ↦ 2 * a) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hfD : Filter.Tendsto (fun i ↦ cubicPressure Matrix.pauli w ρ M r ![m i / 2, 2 * m i, m i])
      Filter.atTop (nhds (cubicPressureInf Matrix.pauli w ρ M r)) := by
    refine tendsto_cubicPressure_of_tendsto Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul
      hw' (hw 0).le (hw 3).le hρ hr fun j ↦ ?_
    fin_cases j
    · exact h2.comp hm
    · exact h3.comp hm
    · exact hm
  refine exists_mem_reflectionPositiveLaws_integral_le_of_fold hm h8 h𝒟 hw hρ M hr hν hνtr
    (fun h cO O rO yO hh heven h4 hO hsupp hcube hrOh ↦ ⟨fun i ↦ (h : ℝ) ^ 3 / 2 *
      anySideDefect (cubicPressure Matrix.pauli w ρ M r ![m i / 2, 2 * m i, m i])
        (cubicPressureInf Matrix.pauli w ρ M r) fBar (n i) (m i) h, ?_,
      hcmp h cO O rO yO hh heven h4 hO hsupp hcube hrOh⟩)
    (measurePreserving_coordinateField_of_isIteratedLimit_diagTorus hm h8 h𝒟 hw hρ M hr)
  have hΔ := (tendsto_anySideDefect (fBar := fBar) (h := (h : ℝ)) (n := fun i ↦ (n i : ℝ))
    (m := fun i ↦ (m i : ℝ)) hfD hmn (tendsto_natCast_atTop_atTop.comp hm)).const_mul
      ((h : ℝ) ^ 3 / 2)
  rwa [mul_zero] at hΔ

/-! ### The witness -/

/-- **The divisible error is at most the any-side error at equal sides**: for `f_∞ ≤ f(n, n, n)`,
`f_∞ ≤ f̄` and `0 ≤ h ≤ n`, `f_D - f(n, n, n) ≤ Δ'(n, n, h)` (`V^exc = n³ - V^reg ≥ 0`). -/
theorem sub_le_anySideDefect {fD fC fInf fBar n h : ℝ} (hC : fInf ≤ fC) (hBar : fInf ≤ fBar)
    (hh : 0 ≤ h) (hhn : h ≤ n) : fD - fC ≤ anySideDefect fD fInf fBar n n h := by
  have h0 : 0 ≤ 2 * n - h := by linarith
  have hV0 : 0 ≤ (n - h) ^ 2 * (2 * n - h) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) h0) zero_le_two
  have hVn : (n - h) ^ 2 * (2 * n - h) / 2 ≤ n ^ 3 := by
    have h1 : (n - h) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (n - h) ^ 2 * (2 * n - h) / 2 = (n - h) ^ 2 * ((2 * n - h) / 2) := by ring
      _ ≤ n ^ 2 * n := mul_le_mul h1 (by linarith) (by linarith) (sq_nonneg _)
      _ = n ^ 3 := by ring
  have hX : 0 ≤ (n ^ 3 - (n - h) ^ 2 * (2 * n - h) / 2) / ((n - h) ^ 2 * (2 * n - h) / 2) *
      (fBar - fInf) := mul_nonneg (div_nonneg (sub_nonneg.2 hVn) hV0) (sub_nonneg.2 hBar)
  rw [anySideDefect]
  linarith

open Classical in
/-- **The hypothesis `hcmp` of `exists_mem_reflectionPositiveLaws_integral_le_of_anySide` holds
along divisible sides with `mᵢ = nᵢ`** (the witness): for `nᵢ → ∞`, `8 ∣ nᵢ` eventually, the
cubic laws `μC i` (eventually `chamberExtensionLaw w ρ M r (nᵢ/2)`) and every `f̄ ≥ f_∞`, the
divisible fold `integral_le_integral_tilted_diagTorus_add_pressure` (error `|Q| Δ(nᵢ) / t`) gives
the any-side form, `Δ(n) ≤ Δ'(n, n, h)` (`sub_le_anySideDefect`). The side sequences, laws and a
weak limit exist (`comparisonStateWitness`, `diagFiniteFoldWitness`). -/
theorem eventually_integral_le_add_anySideDefect_of_divisible {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {fBar : ℝ} (hfBar : cubicPressureInf Matrix.pauli w ρ M r ≤ fBar)
    {μC : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)}
    (hμC : ∀ᶠ i in Filter.atTop, ∃ (_ : NeZero (n i / 2)),
      (μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        chamberExtensionLaw w ρ M r (n i / 2)) :
    ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ᶠ i in Filter.atTop, 4 * h ∣ n i) →
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ t : ℝ, 0 < t →
        ∀ μD : ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ),
        (∀ᶠ i in Filter.atTop,
        ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * h)
            ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
              ((2 * (n i / 2) : ℕ) : ℤ)])),
          (μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
              ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) Matrix.pauli w ρ M
                (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                  (fieldStrength _ r 1)).tilted fun F ↦ t * torusFold ![0, 0, -1] (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
                ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2))) →
        ∀ᶠ i in Filter.atTop, ∫ F, O F ∂(μC i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) ≤
          ∫ F, O F ∂(μD i : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) +
            (h : ℝ) ^ 3 / 2 * anySideDefect (cubicPressure Matrix.pauli w ρ M r
              ![n i / 2, 2 * n i, n i]) (cubicPressureInf Matrix.pauli w ρ M r) fBar (n i) (n i)
                h / t := by
  intro h cO O rO yO hh _ h4 hO hsupp _ _ t ht μD hμD
  filter_upwards [hμD, hμC, h8, h4, hn.eventually_ge_atTop 8] with i hDi hCi h8i h4i hni
  obtain ⟨iQ, iW, hDeq⟩ := hDi
  obtain ⟨j, hj⟩ := h4i
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hj; omega
  have e1 : n i / 2 = 2 * j * h := by
    rw [hj, show 4 * h * j = 2 * (2 * j * h) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hm : n i / 2 = (2 * j - 1 + 1) * h := by rw [e1, Nat.sub_add_cancel (by omega)]
  obtain ⟨_, hCi⟩ := hCi
  have key := integral_le_integral_tilted_diagTorus_add_pressure (k := 2 * j - 1) hh hm
    (by omega) hw hρ M hr cO hO hsupp ht
  rw [hCi, hDeq]
  refine key.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht.le))
  have e2 : 2 * (n i / 2) = n i := by omega
  rw [e2]
  have hhn : h ≤ n i := Nat.le_of_dvd (by omega) ⟨4 * j, by rw [hj]; ring⟩
  refine sub_le_anySideDefect (cubicPressureInf_le Matrix.isHermitian_pauli
    Matrix.pauli_mul_add_pauli_mul (fun k ↦ (hw k).ne') (hw 0).le (hw 3).le hρ hr fun k ↦ ?_)
    hfBar (by positivity) (by exact_mod_cast hhn)
  fin_cases k <;> simp <;> omega

end AbelianGauge
