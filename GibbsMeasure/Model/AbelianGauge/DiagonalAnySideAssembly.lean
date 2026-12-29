/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideFold

/-!
# The dominating state at arbitrary cubic sides from the any-side chessboard

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce; the current master
`QED3/QED3.tex` 31a47c5 has no any-side argument): the claim `eq:diag-dominating-state` along an
arbitrary sequence of cubic sides (§11 L4735–4770 at `c₀ = 0`; lgt's `hdom` in
`chamberLaw_periodicExtension_limit_basic`), REDUCED to the finite-volume chessboard
eq:sides-partition-comparison of `prop:fold-any-side` (L4596–4600) at the companion sides
`mᵢ = companionSide nᵢ` of `lem:companions-exist` (L4643–4666):

  `Z_{C(n)}[e^{t Õ_reg}] ≤ e^{f̄ V^exc} Z_{D_m}[e^{t O_m^fold}]^{V^reg / m³}`,

`Õ_reg = ∑_{κ ∈ 𝒦^reg} O^{τ_{v(κ)}}` with the source's translates
`v(κ) = (h/2)(κ₁ e₋ + κ₂ e₊) + h κ₃ e₃` (L4464–4470; `∑_μ κ_μ • diagFrameStep (h/2) μ`) over the
regular indices `0 ≤ κ_a ≤ 2k_a - 2`, `k₁ = k₃ = m/2h`, `k₂ = m/h` (L4448–4453; at `m/2 = (k+1)h`
the ranges `Fin (2 ![k, 2k+1, k] μ + 1)`), `V^reg = (m-h)²(2m-h)/2`, `V^exc = n³ - V^reg`,
`f̄ = pressureCeiling`.

* `AbelianGauge.exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison`: the
  REDUCTION, in the shape of lgt's `hdom` (sides `nᵢ → ∞` of any parity, `ν` any weak limit of
  the cubic laws `μ_{C(nᵢ)}`): the family `hchess` of eq:sides-partition-comparison gives, by the
  normalization of `prop:fold-any-side` (`integral_le_integral_tilted_diagTorus_add_anySideDefect`),
  the comparison eq:sides-expectation-comparison at the companions, and then
  `exists_mem_reflectionPositiveLaws_integral_le_of_anySide` (`thm:comparison-any-side`); the
  translation invariance of `ν` is proved (weak limit of invariant laws).
* `AbelianGauge.eventually_partitionComparison_zero`: the witness of `hchess` — its instance at
  the zero polynomial holds along every side sequence.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §10 `sec:different-sides`, §11 `sec:completion`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField

namespace AbelianGauge

open Matrix (pauli)

open Classical in
/-- **Reduction of [LP1, eq:diag-dominating-state] along arbitrary cubic sides (lgt's `hdom`) to
[LP1, eq:sides-partition-comparison] at the companion sides** ([LP1] `prop:fold-any-side`
L4429–4445 with its proof L4447–4632, `thm:comparison-any-side` L4668–4713, §11 L4735–4770 at
`c₀ = 0`; a reduction, NOT the source statement: the owed chessboard of the three one-step folds is
the hypothesis `hchess`, Divergences C10-DIAG-CONSUMERS). Let `nᵢ → ∞` be any sides (any parity),
`μ_{C(nᵢ)}` the cubic chamber laws and `ν` a probability measure with `∫ g dμ_{C(nᵢ)} → ∫ g dν`
for bounded continuous `g`. Assume `hchess`: for every even width `h > 0`, real polynomial `O` in
the base cell `frameCell diagFrame (0, 0, -1) (2h) 0` inside a cube `y + [-r, r]³`, `8r + 8 < h`,
and `t > 0`, eventually in `i`, at `mᵢ = companionSide nᵢ = 2a`, `a = (k + 1) h` with
`4h ∣ mᵢ`, `4h ≤ mᵢ ≤ nᵢ` (the data of `prop:fold-any-side`, L4430):

  `∫ w_{C(nᵢ)} e^{t ∑_{κ ∈ 𝒦^reg} O(τ_{v(κ)} F̃)} ≤`
    `e^{f̄ (nᵢ³ - V^reg)} (∫ w_{D_{mᵢ}} e^{t O^fold})^{R/𝒩}`

(`w` the photon–fermion weights, `R = |𝒦^reg|`, `𝒩` the cells of `D_{mᵢ}`). The source fixes
`h ≥ 18`, `r ≥ 1` (L4421–4422); `hchess` is asked at every even `h > 8r + 8`, the widths of
`exists_mem_reflectionPositiveLaws_integral_le_of_anySide`. Then every real trigonometric
polynomial `O` has a law `ν₀ ∈ reflectionPositiveLaws (1/2) θ P` (`θ` the mirror `x₀ - x₁ = 0`)
with `ν(O) ≤ ν₀(O)`. Parameters: `r > 0`, `w > 0`, `|ρ| < 1`, `M` real. -/
theorem exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison {n : ℕ → ℕ}
    [∀ i, NeZero (n i)] (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ g : BoundedContinuousFunction (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) ℝ,
      Filter.Tendsto (fun i ↦ ∫ F, g F ∂(Measure.map (periodicExtension (cubicProjHom
        fun _ : Fin 3 ↦ n i) 2) (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom
          fun _ : Fin 3 ↦ n i) pauli w ρ M (cubicBackground (fun _ : Fin 3 ↦ n i) 1) r))))
        Filter.atTop (nhds (∫ F, g F ∂ν)))
    (hchess : ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ t : ℝ, 0 < t → ∀ᶠ i in Filter.atTop, ∀ a k : ℕ, companionSide (n i) = 2 * a →
        a = (k + 1) * h → 4 * h ∣ 2 * a → 4 * h ≤ 2 * a → 2 * a ≤ n i →
        ∀ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])),
        ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n i) (Pi.single μ 1)) r 1,
            photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n i) pauli w ρ M
              (cubicBackground (fun _ : Fin 3 ↦ n i) 1) c *
            Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
              O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
                (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n i) 2
                  (fieldStrength _ r 1 c)))) ≤
          Real.exp (pressureCeiling w ρ M r * ((n i : ℝ) ^ 3 -
              (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
            (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
                ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
              photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
              Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
            ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
              Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
                ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]))) :
    ∀ O ∈ RandomField.realTrigPolynomial (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      ∃ ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2),
      ∫ F, O F ∂ν ≤ ∫ F, O F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) := by
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hρ2 : ρ ^ 2 ≠ 1 := fun h' ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hP : ∀ i, IsProbabilityMeasure (Measure.map (periodicExtension (cubicProjHom
      fun _ : Fin 3 ↦ n i) 2) (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom
        fun _ : Fin 3 ↦ n i) pauli w ρ M (cubicBackground (fun _ : Fin 3 ↦ n i) 1) r))) :=
    fun i ↦ by
      have := isProbabilityMeasure_chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n i) pauli w ρ M
        (cubicBackground (fun _ : Fin 3 ↦ n i) 1) hr Matrix.pauli_mul_add_pauli_mul hw' hρ2
      infer_instance
  have hν' : Filter.Tendsto (β := ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
      (fun i ↦ ⟨_, hP i⟩) Filter.atTop (nhds ⟨ν, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hν
  have hνtr : ∀ v : Fin 3 → ℤ, MeasurePreserving (translateField v 2) ν ν := fun v ↦
    RandomField.measurePreserving_of_tendsto hν' (continuous_translateField v 2)
      (Filter.Eventually.of_forall fun i ↦
        measurePreserving_translateField_map_periodicExtension_chamberLaw_cubic hr w ρ M (n i) v)
  have hcs := RandomField.tendsto_companionSide_comp hn
  refine exists_mem_reflectionPositiveLaws_integral_le_of_anySide
    (m := fun i ↦ companionSide (n i)) hcs (tendsto_companionSide_div.comp hn)
    (RandomField.eventually_dvd_companionSide_comp hn (by norm_num))
    (RandomField.infinite_setOf_eventually_dvd_companionSide hn) hw hρ M hr
    (pressureCeiling w ρ M r) hν' hνtr ?_
  intro h cO O rO yO hh heven h4 hO hsupp hcube hrOh t ht μD hμD
  filter_upwards [hμD, hchess h cO O rO yO hh heven hO hsupp hcube hrOh t ht, h4,
    hn.eventually_ge_atTop 64, hcs.eventually_ge_atTop 8] with i hDi hCi h4i hni hci
  obtain ⟨iQ, iW, hDeq⟩ := hDi
  obtain ⟨j, hj⟩ := h4i
  have hj' : companionSide (n i) = 4 * h * j := hj
  have hci' : 8 ≤ companionSide (n i) := hci
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hj'; omega
  have e1 : companionSide (n i) / 2 = 2 * j * h := by
    rw [hj', show 4 * h * j = 2 * (2 * j * h) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have ha : companionSide (n i) / 2 = (2 * j - 1 + 1) * h := by
    rw [e1, Nat.sub_add_cancel (by omega)]
  have e2 : 2 * (companionSide (n i) / 2) = companionSide (n i) :=
    Nat.mul_div_cancel' ⟨2 * h * j, by rw [hj']; ring⟩
  have h4' : 4 * h ∣ 2 * (companionSide (n i) / 2) := by rw [e2]; exact ⟨j, hj'⟩
  have h4le : 4 * h ≤ 2 * (companionSide (n i) / 2) := by
    rw [e2]
    exact Nat.le_of_dvd (by omega) ⟨j, hj'⟩
  have hle : 2 * (companionSide (n i) / 2) ≤ n i := by
    rw [e2]
    exact companionSide_le hni
  have _ : NeZero (companionSide (n i) / 2) := ⟨by omega⟩
  have key := integral_le_integral_tilted_diagTorus_add_anySideDefect (N := n i)
    (a := companionSide (n i) / 2) (k := 2 * j - 1) hh ha (by omega) (by omega) hw hρ M hr cO hO
    ht (fun κ ↦ ∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ)
    (hCi _ _ e2.symm ha h4' h4le hle iQ iW)
  rw [hDeq]
  refine key.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [e2]

open Classical in
/-- **The hypothesis `hchess` of
`exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison` holds for the zero
polynomial along every side sequence** (the witness): for `O = 0` both insertions are `1`, and
`Z_{C(nᵢ)} ≤ e^{f̄ (nᵢ³ - V^reg)} Z_{D_m}^{R/𝒩}` at every `m = 2a ≤ nᵢ`, `a = (k + 1) h`,
`4h ≤ m`, `h` even (`integral_photonFermionWeight_le_anySide_zero`: the uniform ceiling, pressure
monotonicity and eq:slab-partition-chain). -/
theorem eventually_partitionComparison_zero {n : ℕ → ℕ} [∀ i, NeZero (n i)] {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) {h : ℕ}
    (hh : 0 < h) (heven : Even h) (t : ℝ) :
    ∀ᶠ i in Filter.atTop, ∀ a k : ℕ, companionSide (n i) = 2 * a →
      a = (k + 1) * h → 4 * h ∣ 2 * a → 4 * h ≤ 2 * a → 2 * a ≤ n i →
      ∀ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
          ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])),
      ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n i) (Pi.single μ 1)) r 1,
          photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n i) pauli w ρ M
            (cubicBackground (fun _ : Fin 3 ↦ n i) 1) c *
          Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
            (0 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
              (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
                (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n i) 2
                  (fieldStrength _ r 1 c)))) ≤
        Real.exp (pressureCeiling w ρ M r * ((n i : ℝ) ^ 3 -
            (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
          (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
              ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
            photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
              ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
            Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2
              (0 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (fieldStrength _ r 1 c))) ^
          ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
            Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
              ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])) := by
  obtain ⟨q, hq⟩ := heven
  refine Filter.Eventually.of_forall fun i a k _ ha _ h4le hle _ _ ↦ ?_
  have _ : NeZero a := ⟨by omega⟩
  exact integral_photonFermionWeight_le_anySide_zero hh ha (by omega) hle hw hρ M hr t
    fun κ ↦ ∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ

end AbelianGauge
