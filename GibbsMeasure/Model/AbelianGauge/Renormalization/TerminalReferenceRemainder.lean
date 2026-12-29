/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalMatterTransferFit
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalLeafChargeCondition
public import GibbsMeasure.Model.AbelianGauge.ReferenceProductBound

/-!
# The common partition comparison and the leaf with the reference side given by its data

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149) reads of the trajectory on the reference
torus only the remainder identity of prop:term-remainder at its stop (l.14960–14969) and its
terminal vacuum (l.15116–15122); in the print that trajectory is run with the projection of the top
system (l.13497–13500). The statements here take those facts as hypotheses about binders, so that
they name no flow of the reference torus.

* `exists_constants_matterDefect_matterPartition_le_of_referenceRemainder`: the comparison, every
  numerical premise discharged, the top stop by the tuned flow of the top torus;
* `exists_constants_matterDefect_matterPartition_le_of_referenceRemainder_zeroFlux`: with the
  zero-flux data constructed;
* `exists_spacing_matterDefect_matterPartition_le_of_referenceRemainder`: at the reference tori of
  the transfer and the data of the lgt leaf;
* `exists_commonPair_referenceWick_le_of_referenceRemainder`: the conclusion of the lgt leaf
  `exists_commonPair_referenceWick_le`, a reduction on that hypothesis, the reference roots and the
  free inputs.
* `eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder`: the same at every odd
  `L`, reflection eigenbasis and large block exponent, with the named tuned pair as the mass
  shift; the previous item is its corollary.
* `eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell` and
  `exists_commonPair_referenceWick_le_of_referenceRemainder_midCell`: the last two items with
  the reference roots read at the admitted placements only (the probe centred in the first
  cell); those items are their instances. The placement facts: `admitted_of_placement`,
  `cellFit_of_admitted`, `exists_latticePoint_cellFit_and_admitted`,
  `exists_forall_admitted_of_exists_forall_halfCell`.

## References

* QED3.tex (31a47c5): l.13497–13500, l.14960–14969, l.15103–15149, l.19766–19931, l.20854–21283.
-/

@[expose] public section

universe u

section ReferenceRemainder

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain
open scoped Real

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **thm:term-common-partition with the common pair, the reference side given by its data**
(QED3.tex 31a47c5 l.15103–15149; prop:term-remainder l.14960–14969 at the reference stop; the
terminal vacuum l.15116–15122). REDUCTION, NOT the source statement. PREMISE, named first, `hR`:
at the reference stop `j₁ + 1 = k_*(R_*)` there are a terminal vacuum `ε^v₁` with
`|ε^v₁| ≤ 5 c_fl e_{k_*}^{1/4-6ε}` and, for every `θ` and every mean-zero real `A` with
`|curl A| ≤ v̂^{19}`, the remainder identity of the tower fine density of the reference torus at
the top tuned pair, `Y_*((L^{k_*})^{1/2}(A + c_θ)) = c⁻¹ e^{-ε^v₁ ℓ³} R_θ (1 + δ)`,
`‖δ‖ ≤ ½ e_*^{1/4-9ε}`. These are the facts that
`exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson` reads of the reference
trajectory (its proof uses of its premise (i) only the mass window, spent on that identity, the
vacuum bound at the stop and the stop order); here they are about binders and name no flow of the
reference torus (the initial pair is the tuned pair of the TOP torus, `chamberTunedFlowPair`): the
trajectory run at the projected photon family is meant to be an instance, through its own twin of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop` (owed: det lane).
No instance is known: the statement has no datum. Every other premise of
`exists_constants_matterDefect_matterPartition_le_of_commonPair_stopConditions` is discharged as
there; the top stop by the tuned flow of the top torus
(`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson`). WEAKER THAN
THE PRINT, said first: `hR`; the zero-flux data `f_i`, `dl` stand; `r = 2`, `p₀ = 9`, `p = 19`
fixed; existential constants; the carrier's `ε_5`. -/
theorem exists_constants_matterDefect_matterPartition_le_of_referenceRemainder {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ (N : ℕ) (e : ℝ), 0 < e →
      3 ≤ N + (Int.log L mbar⁻¹).toNat →
      ∀ (vK : ℝ) (Tr K : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      Real.exp (-vK) ≤ ē →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * ε) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK ε α
                  κd ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK ε α
                  κd ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * ε)) →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) →
      ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m 2 (Tr + 1) K vK →
      ∀ {N₂ : ℕ} [NeZero N₂], N₂ = L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) →
      ∀ {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
        [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
        [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
        (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ (j₁ + 1)) i)) (Fin 3) 1))
        (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ (j₂ + 1)) i)) (Fin 3) 1))
        {dl : List (Fin 3)},
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁
            (j₁ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂
            (j₂ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ (j₁ + 1)) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ (j₂ + 1)) →
      |matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', -, CF, hCF, γF, hγF, -, h𝒮F, H586⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson hρ hρ1
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson hρ hρ1 hα0 hα1
  obtain ⟨CP0, γP, hγP, hLan0⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := Fin 3)
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα ((9 : ℕ) : ℝ)).and
    (((tendsto_pow_atTop_atTop_of_one_lt hL1r).eventually_ge_atTop M₀).and
      (eventually_ge_atTop 1))).mono fun m hm ↦ ?_
  have hM₀m : M₀ ≤ (L : ℝ) ^ m := hm.2.1
  have hm1 : 1 ≤ m := hm.2.2
  have hbdc : 0 < boundaryDecayConst γP := by
    unfold boundaryDecayConst
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
      (zero_lt_one.trans_le (one_le_latticeExpSum hγP))
  refine Exists.elim (⟨_, rfl⟩ : ∃ x : ℝ, x = max CP0 (√226 * 𝒮 / boundaryDecayConst γP))
    fun CPv hCPv ↦ ?_
  have hCP0v : CP0 ≤ CPv := by
    rw [hCPv]
    exact le_max_left _ _
  have hCPSv : √226 * 𝒮 / boundaryDecayConst γP ≤ CPv := by
    rw [hCPv]
    exact le_max_right _ _
  have h3 : 0 ≤ √226 * 𝒮 := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans h𝒮)
  have hCPv0 : 0 ≤ CPv := (div_nonneg h3 hbdc.le).trans hCPSv
  have hLan : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CPv * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) :=
    fun n N _ _ _ z' ν y μ ↦ (hLan0 n N z' ν y μ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP0v
        (inv_nonneg.2 (Nat.cast_nonneg n))) (Real.exp_pos _).le)
  have hC0 : 1 ≤ terminalCalibConst CPv γP CF γF :=
    one_le_terminalCalibConst CPv γP (zero_le_one.trans hCF) hγF
  have h226 : 226 * 𝒮 ^ 2 ≤ terminalCalibConst CPv γP CF γF ^ 2 := by
    have h1 : √226 * 𝒮 ≤ CPv * boundaryDecayConst γP := (div_le_iff₀ hbdc).1 hCPSv
    have h2 : CPv * boundaryDecayConst γP ≤ terminalCalibConst CPv γP CF γF := by
      unfold terminalCalibConst
      exact (le_max_left _ _).trans (le_max_left _ _)
    calc 226 * 𝒮 ^ 2 = (√226 * 𝒮) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ ≤ _ := pow_le_pow_left₀ h3 (h1.trans h2) 2
  refine Exists.elim (⟨_, rfl⟩ : ∃ x : ℝ, x = (L : ℝ)⁻¹ ^ 3) fun μmv hμmv ↦ ?_
  have hμm0 : 0 < μmv := by
    rw [hμmv]
    exact pow_pos (inv_pos.2 (zero_lt_one.trans hL1r)) 3
  refine Exists.elim (⟨_, rfl⟩ : ∃ x : ℝ, x = twistPenaltyConst (2 * twistDetConst
      ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μmv) (enlargedDerivConst (responseScaleConst CF γF))
      (enlargedRadiusConst μmv (responseScaleConst CF γF))) C' κ' μmv) fun Csv hCsv ↦ ?_
  refine Exists.elim (⟨_, rfl⟩ : ∃ x : ℝ,
      x = twistPenaltyRate (enlargedRadiusConst μmv (responseScaleConst CF γF)) κ' μmv)
    fun γsv hγsv ↦ ?_
  have hγs0 : 0 < γsv := by
    rw [hγsv]
    exact lt_min (enlargedRadiusConst_bounds hμm0 (zero_lt_one.trans_le h𝒮F)).1
      (mul_pos hκ' hμm0)
  have hcK0 : (0 : ℝ) ≤ count₀ := by
    unfold count₀
    positivity
  have hcfl := orderedFluctuationConstant_eq_sizeConst_mul_count₀
  have hcfl0 : (0 : ℝ) ≤ orderedFluctuationConstant := by
    unfold orderedFluctuationConstant orderedVolumeConstant orderedKZero
    positivity
  have hκd0 : decay₀ ≤ κd := le_trans (by linarith only [Polymer.decay₀_nonneg]) hκd1
  have hε2 : ε ≤ 1 / 2 := hεbar.trans (by norm_num)
  refine Exists.elim (exists_chargeCeiling_stopConditions_reference_top hε hεbar hL2 m hC0 hcK0
    (le_max_right Csv 0) hγs0) fun eb heb ↦ ?_
  refine Exists.elim (hm.1 19) fun ē₀ hē₀ ↦ ?_
  refine ⟨min (min eb ē₀) (4 * cδ ^ 2),
    lt_min (lt_min heb.1 hē₀.1) (mul_pos (by norm_num) (pow_pos hcδ 2)), ?_⟩
  intro mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK hē hR j₁ hj₁ N₁ _ hN₁ j₂ hj₂ N₂ _ hN₂
    F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl hf₁ hf₂ hdl hdl3 hdl₁ hdl₂
  subst hN₁ hN₂
  have hK3 : 3 ≤ K := by
    rw [hK]
    exact hN3
  have Q := heb.2.2.2 Tr K vK mbar (hē.trans ((min_le_left _ _).trans (min_le_left _ _))) hTr
    hK3 hmbar j₁ hj₁ j₂ hj₂
  have S₁ := Q.2.2.1
  have S₂ := Q.2.2.2.2
  have hvK1 : 1 ≤ vK := le_trans (by norm_num : (1 : ℝ) ≤ 15) Q.1.1
  have R₁ := stopLevel_scales_of_three_le (T := Tr) hL1 hvK1 Q.1.2.1 Q.1.2.2 (Or.inr hTr) hK3
    hmbar
  have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1 hvK1 Q.1.2.1 Q.1.2.2 (Or.inl hTr)
    hK3 hmbar
  have TW := towerSize_stopLevel_reference_top hL1 hvK1 Q.1.2.1 Q.1.2.2 hTr hK3 hj₁ hj₂
  have hEv : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ Real.exp (-vK) := fun t ↦
    (exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le t)).trans_eq
      (by rw [depthLogCharge_zero])
  have hv : ∀ t : ℕ, 0 ≤ depthLogCharge L vK t := fun t ↦
    le_trans (le_trans (by norm_num : (0 : ℝ) ≤ 15) Q.1.1) (le_depthLogCharge hL1.le t)
  have hE4 : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ 4 * cδ ^ 2 := fun t ↦
    (hEv t).trans (hē.trans (min_le_right _ _))
  have hE0 : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ ē₀ := fun t ↦
    (hEv t).trans (hē.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hwpos : ∀ t : ℕ, 0 < (terminalCalibConst CPv γP CF γF)⁻¹ *
      Real.exp (-depthLogCharge L vK t) ^ (-(1 / 4) + ε) := fun t ↦
    mul_pos (inv_pos.2 (zero_lt_one.trans_le hC0)) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  refine Exists.elim (⟨fun _ ↦ (terminalCalibConst CPv γP CF γF)⁻¹ *
      Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-(1 / 4) + ε), fun _ ↦ rfl⟩ :
      ∃ w : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ, ∀ g, w g = (terminalCalibConst CPv γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-(1 / 4) + ε)) fun wt₂ hwt₂ ↦ ?_
  have : Fact (∀ g, 0 < wt₂ g) := ⟨fun g ↦ by rw [hwt₂ g]; exact hwpos _⟩
  have hpol : ∀ (T' j' : ℕ) (y : Fin 3 → ZMod (L * chamberFlowSide L m T' K (j' + 1))),
      ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T' K (j' + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T' K (j' + 1)) Z) ≤ count₀ :=
    fun T' j' y ↦ Polymer.sum_exp_neg_mul_size_le y _ (fun _ hX ↦
      ⟨(Finset.mem_filter.1 hX).2, mem_connectedPolymers.1 (Finset.mem_filter.1 hX).1⟩) hκd0
  have C₂ := cubeRelations_chamberFlowSide (T := Tr + 1) (K := K) (j := j₂) hL hL5 hm1 hM₀m
  have hμ₁ : μmv ≤ depthMass L mbar K * (L : ℝ) ^ (j₁ + 1) := by
    rw [hμmv, mul_comm (depthMass L mbar K), hj₁]
    exact R₁.2.2.2.2.1.le
  have hμu₁ : depthMass L mbar K * (L : ℝ) ^ (j₁ + 1) ≤ 1 := by
    rw [mul_comm (depthMass L mbar K), hj₁]
    exact R₁.2.2.2.2.2
  have hμ₂ : μmv ≤ depthMass L mbar K * (L : ℝ) ^ (j₂ + 1) := by
    rw [hμmv, mul_comm (depthMass L mbar K), hj₂]
    exact R₂.2.2.2.2.1.le
  have hμu₂ : depthMass L mbar K * (L : ℝ) ^ (j₂ + 1) ≤ 1 := by
    rw [mul_comm (depthMass L mbar K), hj₂]
    exact R₂.2.2.2.2.2
  have htt : ∀ x y : ℝ, max Csv 0 * x ^ 2 * Real.exp (-(γsv * x)) ≤ y →
      Csv * x ^ 2 * Real.exp (-(γsv * x)) ≤ y := fun x y h ↦
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg x)) (Real.exp_pos _).le) h
  have hmn : depthMass L mbar K *
      ((towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1) : ℕ) : ℝ) =
        depthMass L mbar K * (L : ℝ) ^ (Tr + K) := by
    rw [TW.2]
  have hCF0 : 0 ≤ CF := zero_le_one.trans hCF
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hvK0 : (0 : ℝ) < vK := lt_of_lt_of_le one_pos hvK1
  have hvK1' : ∀ i : ℕ, 1 ≤ depthLogCharge L vK (K - i) := fun i ↦
    hvK1.trans (le_depthLogCharge hL1.le (K - i))
  have he1 : ∀ i : ℕ, Real.exp (-depthLogCharge L vK (K - i)) ≤ 1 := fun i ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (zero_le_one.trans (hvK1' i)))
  have hjK₁ : j₁ + 1 ≤ K := by
    rw [hj₁]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 Q.1.2.1 Q.1.2.2 Q.2.1.1
      Q.2.1.2).2.1
  have hjK₂ : j₂ + 1 ≤ K := by
    rw [hj₂]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 Q.1.2.1 Q.1.2.2 Q.2.2.2.1.1
      Q.2.2.2.1.2).2.1
  have HR := hR j₁ hj₁
  have hεv₁ := HR.choose_spec.1
  have hrem₁ := exists_towerFineDensity_constantLink_eq_mul_one_add_of_seam L bE j₁
    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) hjK₁ _ _ _ _ _ _ 9 _ HR.choose_spec.2
    (fun _ ↦ rfl)
  have hO := hē₀.2 hCPv0 hγP hLan hCF0 hγF 2 (Tr + 1) K vK mbar orderedFluctuationConstant
    S₂.2.2.2.2.2.2.2 Q.1.1 le_rfl Q.1.2.1 Q.1.2.2 Q.2.2.2.1.1 Q.2.2.2.1.2 hcfl.ge
    (by norm_num) hmbar (hE0 _) (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl) j₂ hj₂
    (depthLogCharge L vK (K - (j₂ + 1)) ^ 19) (pow_nonneg (hv _) 19) (Real.rpow_ofNat _ 19).ge
    (L * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) count₀ orderedFluctuationConstant wt₂
    (two_mul_exp_mul_le_of_four_mul_lt (hv _) hε2 hcδ S₂.2.2.2.1 (hE4 _)) S₂.2.2.2.1.le
    C₂.1 C₂.2.1 C₂.2.2.1 C₂.2.2.2.1 C₂.2.2.2.2.1 C₂.2.2.2.2.2 h226 hcK0 hcfl0 S₂.1 S₂.2.1
    S₂.2.2.1 (hpol (Tr + 1) j₂) hwt₂
  have hrem₂ := exists_towerFineDensity_constantLink_eq_mul_one_add_of_seam L bE j₂
    (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1))) hjK₂ _ _ _ _ _ _ 9 0 hO
    (fun _ ↦ by rw [neg_zero, Real.exp_zero, one_mul])
  have hV₁ := abs_vacuum_mul_pow_three_le
    (Nat.cast_nonneg (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Real.exp_pos _)
    (he1 (j₁ + 1)) hε.le (zero_le_one.trans hC0) hcK0 hcfl.ge hεv₁ S₁.2.1
  have hfacts := depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass ρ L m 2 ε α κd bE
    mbar ((9 : ℕ) : ℝ) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) hmbar hmbar1 N he hN3 hvK hTr hK
    rfl rfl rfl
  rw [← hfacts.2.2.1, ← hfacts.2.2.2]
  exact H586 bE (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)
    (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1))) (j₂ + 1) f₁ f₂ hL hL2
    (Real.exp_pos _) hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ (hvK1' (j₁ + 1)) (hvK1' (j₂ + 1))
    S₁.2.2.2.2.2.2.1 S₂.2.2.2.2.2.2.1 (one_le_terminalCalibConst CPv γP hCF0 hγF)
    (pow_nonneg (hv _) 19) (pow_nonneg (hv _) 19) hε.le hεbar (Real.exp_pos _) (Real.exp_pos _)
    S₁.2.2.1 S₂.2.2.1 S₁.2.2.2.2.1 S₂.2.2.2.2.1 (htt _ _ S₁.2.2.2.2.2.1)
    (htt _ _ S₂.2.2.2.2.2.1) hrem₁ hrem₂ (Nat.le_add_left 1 j₁) (Nat.le_add_left 1 j₂) hμm0 hμ₁
    hμu₁ hμ₂ hμu₂ rfl rfl hCsv hγsv hV₁ (by rw [abs_zero]; positivity) TW.1
    (depthMass_pos hL1 hmbar K) (depthMass_le_one hL1 hmbar K) hmbar hmn

/-- **The comparison with the reference side given by its data and the zero-flux data
constructed** (QED3.tex 31a47c5 l.15103–15149). REDUCTION, NOT the source statement. PREMISE,
named first: `hR` of `exists_constants_matterDefect_matterPartition_le_of_referenceRemainder`
(the vacuum bound and the remainder identity at the reference stop, about binders; no instance
known). The isometries `f_i` and the directions `dl` are constructed as in
`exists_constants_matterDefect_matterPartition_le_of_chamberFlowPairAgree`. -/
theorem exists_constants_matterDefect_matterPartition_le_of_referenceRemainder_zeroFlux {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ (N : ℕ) (e : ℝ), 0 < e →
      3 ≤ N + (Int.log L mbar⁻¹).toNat →
      ∀ (vK : ℝ) (Tr K : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      Real.exp (-vK) ≤ ē →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * ε) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK ε α
                  κd ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK ε α
                  κd ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * ε)) →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) →
      |matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, H⟩ :=
    exists_constants_matterDefect_matterPartition_le_of_referenceRemainder.{0} hρ hρ1 hα0 hα1
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  obtain ⟨ēs, hēs, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε (r := 2) le_rfl
    (le_refl (0 : ℝ)) one_pos
  refine (H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm ↦ ?_
  obtain ⟨ē, hē, A⟩ := hm
  refine ⟨min ē ēs, lt_min hē hēs, ?_⟩
  intro mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK hceil hR j₁ hj₁ N₁ _ hN₁
  have hq : 0 < e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
  have hexp : Real.exp (-vK) = e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hc : e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ēs := by
    rw [← hexp]
    exact hceil.trans (min_le_right _ _)
  obtain ⟨-, hvK15, hscale, h31, -, -, -⟩ := hsc m (Int.log L mbar⁻¹).toNat N e he hc hN3 vK
    (Tr + 1) K (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK (Or.inl hTr) hK rfl
  have hK3 : 3 ≤ K := by
    rw [hK]
    exact hN3
  have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1
    (le_trans (by norm_num : (1 : ℝ) ≤ 15) hvK15) hscale h31 (Or.inl hTr) hK3 hmbar
  have hj₂ : stopLevel L m 2 (Tr + 1) K vK - 1 + 1 = stopLevel L m 2 (Tr + 1) K vK :=
    Nat.sub_add_cancel R₂.2.2.1
  have h2 : ∀ (j N' : ℕ), N' ≠ 0 → 2 ≤ towerSize L N' (j + 1) := by
    intro j N' hN'
    have h3 : L ≤ L ^ (j + 1) :=
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [towerSize_eq]
    calc 2 ≤ L ^ (j + 1) := le_trans hL2 h3
      _ = L ^ (j + 1) * 1 := (mul_one _).symm
      _ ≤ L ^ (j + 1) * N' := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 hN')
  obtain ⟨⟨V₁, hV₁⟩, -, -, -, -, -, -, -, hl, hk, hside₁⟩ :=
    partitionFreeBound_hypotheses_witness (L := L) (j₁ + 1) N₁ (h2 j₁ N₁ (NeZero.ne N₁))
  obtain ⟨⟨V₂, hV₂⟩, -, -, -, -, -, -, -, -, -, hside₂⟩ :=
    partitionFreeBound_hypotheses_witness (L := L) (stopLevel L m 2 (Tr + 1) K vK - 1 + 1)
      (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (stopLevel L m 2 (Tr + 1) K vK - 1 + 1)))
      (h2 _ _ (NeZero.ne _))
  exact A mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK (hceil.trans (min_le_left _ _)) hR
    j₁ hj₁ hN₁ (stopLevel L m 2 (Tr + 1) K vK - 1) hj₂ rfl V₁.subtypeₗᵢ V₂.subtypeₗᵢ hV₁ hV₂ hl
    hk hside₁ hside₂

/-- **The matter comparison at the reference tori of the transfer, the reference side given by
its data** (the premise `hmat` of `referenceWickBound_le_transferCU` at the data of the lgt leaf
`exists_commonPair_referenceWick_le`; QED3.tex 31a47c5 l.15103–15149, l.19860–19887). REDUCTION,
NOT the source statement. PREMISE, named first: `hR` (the vacuum bound and the remainder identity
at the reference stop, about binders, for every cutoff `N` with `N + log_L h ≥ 3`; no instance
known). As `exists_spacing_matterDefect_matterPartition_le_of_chamberFlowPairAgree` with its
agreement premise replaced by `hR`: an odd spacing `ℓ` with `L ℓ = L^{T_r} h`, the leaf's
spacing clause, and `C_mat = (L³ + 1)(C(-log(1 - e^{-κ/L})) + 1)` a constant of `ρ`, `α`, `L`. -/
theorem exists_spacing_matterDefect_matterPartition_le_of_referenceRemainder {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∃ (ℓ : ℕ) (_ : NeZero ℓ), Odd ℓ ∧ L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) ∧
        (∀ T, Tr < T → ∃ R : ℕ, L ≤ R ∧
          8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
        ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
        (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
          ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * ε) ∧
            ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
              (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
              (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
            ∃ δ : ℂ,
              towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                  (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                  (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                  (chamberTunedFlowPair L m (Tr + 1) K vK ε α
                    κd ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                  (Real.exp (-depthLogCharge L vK K))
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                  (chamberTunedFlowPair L m (Tr + 1) K vK ε α
                    κd ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                  (chamberSeamField
                    (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                  (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                    (A + fun l : LatticeLink (Fin 3 → ZMod
                        (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                      θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                        ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
                ((((chamberDiracC (n := 2) (ZMod.torusCast
                    (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                      depthMass L mbar K) 1).det.re /
                  (chamberDiracC (n := 2) (ZMod.torusCast
                    (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                      depthMass L mbar K)
                    (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                      (chamberSeamField
                        (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                  (Real.exp (-(εv₁ *
                    ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                  ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                      ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                      (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                      (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                    (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                      ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                      (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                      (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
              ‖δ‖ ≤ 1 / 2 *
                Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * ε)) →
        matterDefect L (matterPartition (L * (ℓ * L ^ N)) (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * (L * (ℓ * L ^ N))) (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, H⟩ :=
    exists_constants_matterDefect_matterPartition_le_of_referenceRemainder_zeroFlux hρ hρ1 hα0 hα1
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  obtain ⟨ēs, hēs, hsc⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε (r := 2) le_rfl
    (le_refl (0 : ℝ)) one_pos
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and (eventually_ge_atTop 2)).mono
    fun m hm ↦ ?_
  obtain ⟨⟨ē, hē, A⟩, hm2⟩ := hm
  refine ⟨min ē ēs, lt_min hē hēs, ?_⟩
  intro mbar hmbar hmbar1 e he hce vK Tr hvK hTr
  have hTr1 : 1 ≤ Tr := by omega
  have hℓ : L * L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) =
      L ^ (Tr + (Int.log L mbar⁻¹).toNat) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1), inferInstance, hL.pow, hℓ, ?_, ?_⟩
  · intro T hT
    refine ⟨8 * L ^ (T - Tr), ?_, ?_⟩
    · calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (T - Tr) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 8 * L ^ (T - Tr) := Nat.le_mul_of_pos_left _ (by norm_num)
    · calc 8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T =
            8 * L ^ (T - Tr) * L ^ (Tr + (Int.log L mbar⁻¹).toNat) := by
            rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add,
              show T - Tr + (Tr + (Int.log L mbar⁻¹).toNat) =
                (Int.log L mbar⁻¹).toNat + T by omega]
        _ = 8 * L ^ (T - Tr) * L * L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) := by
            rw [mul_assoc _ L, hℓ]
  · intro N K hKN hK3 hR
    have hq : 0 < e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
      mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
    have hexp : Real.exp (-vK) = e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) := by
      rw [hvK, neg_neg, Real.exp_log hq]
    have hN3 : 3 ≤ N + (Int.log L mbar⁻¹).toNat := by
      rw [← hKN]
      exact hK3
    obtain ⟨-, hvK15, hscale, h31, -, -, -⟩ := hsc m (Int.log L mbar⁻¹).toNat N e he
      (hce.trans (min_le_right _ _)) hN3 vK Tr K
      (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK (Or.inr hTr) hKN rfl
    have hvK1 : (1 : ℝ) ≤ vK := le_trans (by norm_num : (1 : ℝ) ≤ 15) hvK15
    have R₁ := stopLevel_scales_of_three_le (T := Tr) hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
    have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1 hvK1 hscale h31 (Or.inl hTr) hK3
      hmbar
    have hj₁ : stopLevel L m 2 Tr K vK - 1 + 1 = stopLevel L m 2 Tr K vK :=
      Nat.sub_add_cancel R₁.2.2.1
    have hj₂ : stopLevel L m 2 (Tr + 1) K vK - 1 + 1 = stopLevel L m 2 (Tr + 1) K vK :=
      Nat.sub_add_cancel R₂.2.2.1
    have TW := towerSize_stopLevel_reference_top hL1 hvK1 hscale h31 hTr hK3 hj₁ hj₂
    have hr : L * (L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) * L ^ N) = L ^ (Tr + K) := by
      rw [← mul_assoc, hℓ, ← pow_add, hKN]
      congr 1
      omega
    have htw : towerSize L (L * (L ^ m * chamberFlowSide L m Tr K
        (stopLevel L m 2 Tr K vK - 1 + 1))) (stopLevel L m 2 Tr K vK - 1 + 1) =
          L * (L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1) * L ^ N) := by
      rw [hr]
      exact_mod_cast TW.2
    exact (matterDefect_matterPartition_congr L htw _ _ _ _ _).symm.trans_le
      (A mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hKN
        (by rw [hexp]; exact hce.trans (min_le_left _ _)) hR
        (stopLevel L m 2 Tr K vK - 1) hj₁ rfl).2

/-- **A centred placement is admitted** (QED3.tex 31a47c5 eq:interacting-admitted-placement
l.17134–17139 and l.17139–17142: a centred placement, `|v + z - (ℓ_c/2)(1,1,1)|_∞ ≤ η/2`, is
admitted when `D^buf/2 + η/2 ≤ 3ℓ_c/8`), in the ball form of the reference-root frame (the cube
`Q_β` replaced by the ball of radius `r + 2` about `z + v`) at `ℓ_c = ηp/2`: if
`r + 2 + η/2 ≤ 3(ηp/2)/8` and `|v_i + z_i - ηp/4| ≤ η/2` for every `i`, every point at distance at
most `r + 2` from `z + v` lies in `[p(η/2)/8, 7p(η/2)/8]³`. The placement hypothesis is that of
`cellFit_of_placement`; `exists_placement` gives one. -/
theorem admitted_of_placement {z v : ProbeSpace} {r η : ℝ} {p : ℕ}
    (hfit : r + 2 + η / 2 ≤ 3 * (η * p / 2) / 8) (hv : ∀ i, |v i + z i - η * p / 4| ≤ η / 2)
    (y : ProbeSpace) (hy : ‖y - (z + v)‖ ≤ r + 2) (μ : Fin 3) :
    (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 := by
  have h1 := abs_le.1 (hv μ)
  have h2 : ‖y μ - (z μ + v μ)‖ ≤ r + 2 := (norm_le_pi_norm (y - (z + v)) μ).trans hy
  rw [Real.norm_eq_abs] at h2
  have h3 := abs_le.1 h2
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- **An admitted placement satisfies the cell fit** (QED3.tex 31a47c5
eq:interacting-admitted-placement l.17134–17139 in the ball form of the reference-root frame,
`ℓ_c = ηp/2`): if every point at distance at most `r + 2` from `z + v` lies in
`[p(η/2)/8, 7p(η/2)/8]³`, `0 ≤ r` and `0 ≤ η` with `3η ≤ 2`, then `r + 2η < z_i + v_i` and
`2(z_i + v_i + r + 3η) ≤ ηp`, the conclusion of `cellFit_of_placement`. -/
theorem cellFit_of_admitted {z v : ProbeSpace} {r η : ℝ} {p : ℕ} (hr : 0 ≤ r) (hη : 0 ≤ η)
    (hη1 : 3 * η ≤ 2)
    (h : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) (i : Fin 3) :
    r + 2 * η < z i + v i ∧ 2 * (z i + v i + r + 3 * η) ≤ η * p := by
  have hp : (0 : ℝ) ≤ η * p := mul_nonneg hη (Nat.cast_nonneg p)
  have hcst : ‖(fun _ : Fin 3 ↦ r + 2)‖ = r + 2 := by
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h₁ := h (z + v + fun _ ↦ r + 2) (le_of_eq (by rw [add_sub_cancel_left, hcst])) i
  have h₂ := h (z + v - fun _ ↦ r + 2) (le_of_eq (by rw [sub_sub_cancel_left, norm_neg, hcst])) i
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **The centred placement at the data of the leaf is in the half cell and admitted**, and the
witness of the admitted-placement premise of
`eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell` (QED3.tex 31a47c5
l.17134–17142 at `z = 0`, `η = L^{-N}`, the cell period `p = ℓ L^N`, so `ηp = ℓ`): for every `N`
and every `ℓ ≥ 6r + 16` with `0 ≤ r` some lattice point `x` (`exists_placement` at the centre
`(ℓ/4)(1,1,1)` of the first cell) satisfies the leaf's half-cell clauses
(`cellFit_of_placement`, `2r + 4 + 3η ≤ ℓ/2`) and its ball of radius `r + 2` lies in
`[p(η/2)/8, 7p(η/2)/8]³` (`admitted_of_placement`, `r + 2 + η/2 ≤ 3ℓ/16`). -/
theorem exists_latticePoint_cellFit_and_admitted {L ℓ : ℕ} [NeZero L] (N : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hℓ : 6 * r + 16 ≤ (ℓ : ℝ)) :
    ∃ x : ProbeLattice,
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < (0 : ProbeSpace) i +
          latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * ((0 : ProbeSpace) i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r +
          3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ) ∧
      ∀ y : ProbeSpace, ‖y - ((0 : ProbeSpace) + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hη : 0 < (L : ℝ) ^ (-(N : ℤ)) := zpow_pos (by linarith) _
  have hη1 : (L : ℝ) ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL1 (by simp)
  have hpη : (L : ℝ) ^ (-(N : ℤ)) * ((ℓ * L ^ N : ℕ) : ℝ) = ℓ := by
    have hmul : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
      rw [_root_.zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ (by linarith : (0 : ℝ) < L).ne')]
    push_cast
    linear_combination (ℓ : ℝ) * hmul
  have hfit1 : 2 * r + 4 + 3 * (L : ℝ) ^ (-(N : ℤ)) ≤
      (L : ℝ) ^ (-(N : ℤ)) * ((ℓ * L ^ N : ℕ) : ℝ) / 2 := by
    rw [hpη]
    linarith
  have hfit2 : r + 2 + (L : ℝ) ^ (-(N : ℤ)) / 2 ≤
      3 * ((L : ℝ) ^ (-(N : ℤ)) * ((ℓ * L ^ N : ℕ) : ℝ) / 2) / 8 := by
    rw [hpη]
    linarith
  obtain ⟨x, hx⟩ := exists_placement (0 : ProbeSpace)
    (fun _ ↦ (L : ℝ) ^ (-(N : ℤ)) * ((ℓ * L ^ N : ℕ) : ℝ) / 4) hη
  refine ⟨x, fun i ↦ ?_, admitted_of_placement hfit2 hx⟩
  have h := cellFit_of_placement hη1 hfit1 hx i
  rwa [hpη] at h

/-- **Lifting a half-cell statement to the admitted placements** (QED3.tex 31a47c5
eq:interacting-admitted-placement l.17134–17139, at `η = L^{-N}`, `p = ℓ L^N`): a statement
`Q N x` that holds, beyond some `N_θ`, at every placement in the half cell with the probe
supported in the ball `B(z, r)`, holds beyond `max N_θ 1` at every admitted placement with
`0 ≤ r` (`cellFit_of_admitted`, at `η ≤ 1/2` from `L ≥ 2`, `N ≥ 1`). -/
theorem exists_forall_admitted_of_exists_forall_halfCell {L ℓ : ℕ} [NeZero L] (hL : 2 ≤ L)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {Q : ℕ → ProbeLattice → Prop}
    (h : ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) → Q N x) :
    ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      Q N x := by
  obtain ⟨Nθ, H⟩ := h
  refine ⟨max Nθ 1, fun N hN x z r hs hr hadm ↦ H N ((le_max_left _ _).trans hN) x z r hs
    fun i ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hη : 0 < (L : ℝ) ^ (-(N : ℤ)) := zpow_pos (by linarith) _
  have hmul : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ (by linarith : (0 : ℝ) < L).ne')]
  have hLN : (2 : ℝ) ≤ (L : ℝ) ^ N := hL2.trans (le_self_pow₀ hL1 (by omega))
  have hη3 : 3 * (L : ℝ) ^ (-(N : ℤ)) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hLN hη.le
    linarith
  have hpη : (L : ℝ) ^ (-(N : ℤ)) * ((ℓ * L ^ N : ℕ) : ℝ) = ℓ := by
    push_cast
    linear_combination (ℓ : ℝ) * hmul
  have hc := cellFit_of_admitted hr hη.le hη3 hadm i
  rwa [hpη] at hc

/-- **The leaf `exists_commonPair_referenceWick_le` at the named tuned pair, in frame form, the
reference roots read at the probe's own support ball** (a REDUCTION, NOT the source statement;
QED3.tex 31a47c5 thm:term-common-partition l.15103–15149, prop:transfer-UV-inputs
l.19860–19931, prop:ordered-constants l.20854–20870). Everything said in
`eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell` but `hroot`: here
the probe's support ball `B(z, r)` is fixed with the probe, BEFORE the constants `C_ref`, `e_θ`
of `hroot`, as in the print, whose support cube `Q_β` of side `D_β + 4` is chosen with `β`
(l.15869–15870, l.16140–16145) and whose placements are read for that cube
(eq:interacting-terminal-input's placement condition l.17139–17140); the root constant may then
depend on `r` through `D_β = 2r + 4`. The premise is WEAKER than that statement's `hroot` (there
`C_ref`, `e_θ` serve every ball chosen after the charge), so that statement is an instance
(its proof). The conclusion is that statement's, token for token. Proof: that statement's former
proof, with `hroot` read at the ball `B(0, r_0)` of `hsupp`, obtained before `hroot` is read.
No mass gap is claimed. -/
theorem eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_probeBall {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (href : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)))
    (hroot : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon))
    (hfree : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p : P, adm p →
      ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2| ≤
        J * e ^ (-6 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4| ≤
        16 * J ^ 2 * e ^ (-12 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ^ 2 -
        b mbar hm p| ≤
        (Cfr + 1) * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
          orderedTransferLoss L))
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hvar : ∀ p, adm p → ∃ s : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → latticeVariance η (β p) ≤ s ^ 2) :
    ∀ (L : ℕ) [NeZero L], Odd L →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    ∀ᶠ m in atTop, ∃ e₁ : ℝ, 0 < e₁ ∧ e₁ ≤ 1 / 3 ∧
    ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
      (∀ N e, 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
        |(chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
            ((9 : ℕ) : ℝ) N e).1| ≤
          1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * orderedEpsilon)) ∧
      ∀ p : P, adm p →
        ∃ eβ CU : ℝ, 0 < eβ ∧
          eβ ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ∧ eβ ≤ 1 / 3 ∧
          0 < CU ∧
          ∀ e, 0 < e → e ≤ eβ →
            ∃ (ℓ : ℕ) (_ : NeZero ℓ) (Nref Tref : ℕ) (c₂ c₄ : ℕ → ℝ)
              (x : ℕ → ProbeLattice) (z : ProbeSpace) (r : ℝ),
              Odd ℓ ∧ (∃ B, ∀ N, |c₂ N| + |c₄ N| ≤ B) ∧
              6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (L * ℓ)) * Real.log (1 / e) ≤ π ^ 2 ∧
              (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
              (∀ T, Tref < T → ∃ R : ℕ, L ≤ R ∧
                8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
              ∀ N, Nref ≤ N →
                (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) <
                    z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i ∧
                  2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i + r +
                    3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ) ∧
                referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon
                      (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₄ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 4 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) ∧
                (1 + |c₂ N|) * referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L
                    ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon
                      (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₂ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 2 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) ∧
                |c₄ N - 3 * c₂ N ^ 2 - b mbar hm p| ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) := by
  intro L _ hLo hLfl κb _ bE hbE
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hw6 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have hρa : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hL48 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL48
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    have hd : (0 : ℝ) ≤ decay₀ := by
      unfold decay₀
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have hL7 : (7 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL48
    nlinarith [mul_nonneg (sub_nonneg.2 hL7) (by linarith : (0 : ℝ) ≤ decay₀ + 3)]
  obtain ⟨κ, -, C, -, H80⟩ :=
    exists_spacing_matterDefect_matterPartition_le_of_referenceRemainder hρ hρ1 hα0 hα1
  filter_upwards [H80 L hLo bE hbE hLfl (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα,
    exists_chargeCeiling_abs_chamberTunedPair_fst_le hρ hρ1.le L hLo hα0 hα1 bE hbE hLfl
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα,
    href L hLo hLfl bE hbE, hroot L hLo hLfl bE hbE, hfree L hLo hLfl, eventually_ge_atTop 2]
    with m h80 hmass hag hrt hfr hm2
  obtain ⟨ē₁, hē₁, A⟩ := h80
  obtain ⟨ē₂, hē₂, hē₂3, M⟩ := hmass 2 le_rfl ((9 : ℕ) : ℝ) (by norm_num)
  obtain ⟨ē₃, hē₃, G⟩ := hag
  obtain ⟨ē₄, hē₄, W⟩ := exists_chargeCeiling_referenceSide_le_pi_sq (by omega : 2 ≤ L) m
  have hē : 0 < min (min ē₁ ē₂) (min ē₃ ē₄) := lt_min (lt_min hē₁ hē₂) (lt_min hē₃ hē₄)
  refine ⟨min (min ē₁ ē₂) (min ē₃ ē₄), hē,
    (min_le_left _ _).trans ((min_le_right _ _).trans hē₂3), fun mbar hmbar hmbar1 ↦
    ⟨fun N e he hce ↦ M mbar hmbar N e he
      (hce.trans ((min_le_left _ _).trans (min_le_right _ _))), ?_⟩⟩
  intro p hp
  obtain ⟨r₀, hr₀, hsp⟩ := hsupp p hp
  have hsupp0 : ∀ μ ν y, β p μ ν y ≠ 0 → ‖y - 0‖ ≤ r₀ := fun μ ν y hy ↦ by
    rw [sub_zero]
    exact hsp μ ν y hy
  obtain ⟨Cref, eθ, heθ, R⟩ := hrt mbar hmbar hmbar1 p hp 0 r₀ hsupp0 hr₀
  obtain ⟨J, Cfr, hJ, hCfr, efr, hefr, F⟩ := hfr mbar hmbar hmbar1 p hp
  obtain ⟨s, hs⟩ := hvar p hp
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hsq : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hG := physicalChargeCeiling_pos hē hh1
  refine ⟨min (min (physicalChargeCeiling (min (min ē₁ ē₂) (min ē₃ ē₄))
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) (1 / 3))
      (min (min eθ efr) (Real.exp (-(6 * r₀ + 16)) / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ))),
    transferCU L (((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1))
      Cref s J Cfr,
    lt_min (lt_min hG (by norm_num)) (lt_min (lt_min heθ hefr) (div_pos (Real.exp_pos _) hsq)),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_,
    ?_⟩
  · unfold transferCU
    exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  intro e he heβ
  have heG := heβ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he3 : e ≤ 1 / 3 := heβ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heθ' : e ≤ eθ :=
    heβ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hefr' : e ≤ efr :=
    heβ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hepl := heβ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hce, hclog⟩ := physicalChargeCeiling_spec hh1 heG
  have hx : 0 < e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := mul_pos he hsq
  obtain ⟨vK, hvK⟩ : ∃ vK : ℝ, vK = -Real.log (e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  have hvpl : 6 * r₀ + 16 ≤ vK := by
    have h1 := Real.log_le_log hx ((le_div_iff₀ hsq).1 hepl)
    rw [Real.log_exp] at h1
    linarith
  obtain ⟨Tr, hTr⟩ : ∃ Tr : ℕ, Tr + 1 = m + depthSizeExp L 2 vK 0 :=
    ⟨m + depthSizeExp L 2 vK 0 - 1, by omega⟩
  obtain ⟨ℓ, hℓ0, hℓo, hℓ, hsp80, A'⟩ := A mbar hmbar hmbar1 e he
    (hce.trans ((min_le_left _ _).trans (min_le_left _ _))) vK Tr hvK hTr
  obtain ⟨Nθ, Rθ⟩ := R e he heθ' vK Tr ℓ hvK hTr hℓ
  obtain ⟨Nf, Rf⟩ := F e he hefr' vK Tr ℓ hvK hTr hℓ
  have hℓr : 6 * r₀ + 16 ≤ (ℓ : ℝ) :=
    hvpl.trans (le_natCast_of_mul_eq_pow_depthSizeExp (by omega) hm2 (by linarith) hTr hℓ)
  choose xc hxc using fun N : ℕ ↦
    exists_latticePoint_cellFit_and_admitted (L := L) (ℓ := ℓ) N hr₀ hℓr
  have hW3 : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (L * ℓ)) * Real.log (1 / e) ≤ π ^ 2 := by
    have h1 : ((L * ℓ : ℕ) : ℝ) = ((L ^ Tr * L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
      rw [hℓ, pow_add]
    have hLℓ : (L : ℝ) * ℓ = (L : ℝ) ^ Tr * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
      push_cast at h1 ⊢
      exact h1
    rw [hLℓ]
    exact W e _ he hh1 (hce.trans ((min_le_right _ _).trans (min_le_right _ _))) hclog vK Tr
      hvK hTr
  refine ⟨ℓ, hℓ0, max (max Nθ Nf) 3, Tr,
    fun N ↦ referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
      ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ)))
        (xc N)) (β p) 2,
    fun N ↦ referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
      ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ)))
        (xc N)) (β p) 4,
    xc, 0, r₀, hℓo, ?_, hW3, hsupp0, hsp80, ?_⟩
  · refine exists_forall_le_of_forall_ge_le_nat (N₀ := max (max Nθ Nf) 3)
      (B₀ := J * e ^ (-6 * orderedEpsilon) + 16 * J ^ 2 * e ^ (-12 * orderedEpsilon))
      fun N hN ↦ ?_
    obtain ⟨hc₂, hc₄, -⟩ := Rf N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
      (xc N) 0 r₀ hsupp0
      (hxc N).1
    exact add_le_add hc₂ hc₄
  · intro N hN
    have hNθ : Nθ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hNf : Nf ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
    have hpl := (hxc N).1
    obtain ⟨hΘ₄, hΘ₂⟩ := Rθ N hNθ (xc N) (hxc N).2
    obtain ⟨hc₂, hc₄, hcb⟩ := Rf N hNf (xc N) 0 r₀ hsupp0 hpl
    have hmat := A' N (N + (Int.log L mbar⁻¹).toNat) rfl (by omega)
      (G mbar hmbar hmbar1 e he (hce.trans ((min_le_right _ _).trans (min_le_left _ _))) vK Tr
        hvK hTr N _ rfl (by omega))
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hη : 0 < (L : ℝ) ^ (-(N : ℤ)) := zpow_pos (by linarith) _
    have hη1 : (L : ℝ) ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL1 (by simp)
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)
    have hn : 2 ≤ L * (ℓ * L ^ N) := le_trans (by omega : 2 ≤ L)
      (Nat.le_mul_of_pos_right L (Nat.mul_pos (NeZero.pos ℓ) (pow_pos (by omega) N)))
    have hR : 1 ≤ ((L * (ℓ * L ^ N) : ℕ) : ℝ) * (L : ℝ) ^ (-(N : ℤ)) := by
      rw [natCast_mul_mul_pow_mul_zpow_neg]
      exact one_le_mul_of_one_le_of_one_le hL1 hℓ1
    have hW3' : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (((L * (ℓ * L ^ N) : ℕ) : ℝ) *
        (L : ℝ) ^ (-(N : ℤ)))) * Real.log (1 / e) ≤ π ^ 2 := by
      rw [natCast_mul_mul_pow_mul_zpow_neg]
      exact hW3
    exact ⟨hpl, referenceWickBound_le_transferCU (L := L) (n := L * (ℓ * L ^ N)) (ℓ * L ^ N)
      hL5 hn (fun i ↦ (hw6 i).ne') (hw6 0).le (hw6 (Fin.last 3)).le hρa _ he he3 hη hR hW3'
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hε0 hε1 hJ _ (β p) hmat hΘ₄ hΘ₂ hc₂ hc₄ hcb
      (latticeVariance_nonneg hη.le _) (hs _ hη hη1)⟩

/-- **The leaf `exists_commonPair_referenceWick_le` at the named tuned pair, in frame form, the
reference roots read at the admitted placements only** (a REDUCTION, NOT the source statement;
QED3.tex 31a47c5 thm:term-common-partition l.15103–15149, prop:transfer-UV-inputs
l.19860–19931, prop:ordered-constants l.20854–20870, eq:interacting-admitted-placement
l.17134–17142). Everything said in
`eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder` but `hroot`: here `hroot` is
asked only at the admitted placements of the print, in the ball form of the reference-root frame
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement` (every point at distance
at most `r + 2` from `z + η x` in `[p(η/2)/8, 7p(η/2)/8]³`, `η = L^{-N}`, `p = ℓ L^N`), and at
`0 ≤ r`. An admitted placement satisfies the cell fit beyond `N = 1` (`cellFit_of_admitted`), so
this statement is STRONGER than that one, which is its instance
(`exists_forall_admitted_of_exists_forall_halfCell`). The conclusion is that statement's, token
for token. Proof: that statement's proof with the probe centred in the first cell (l.17139–17142:
`z = 0`, a lattice point within `η/2` of `(ℓ/4)(1,1,1)` by `exists_placement`; in the half cell and
admitted once `ℓ ≥ 6 r_0 + 16`, `exists_latticePoint_cellFit_and_admitted`), which the raised
ceiling `e √h ≤ e^{-(6 r_0 + 16)}` gives through `ℓ ≥ v_K ≥ 6 r_0 + 16`. No mass gap is
claimed. -/
theorem eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (href : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)))
    (hroot : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon))
    (hfree : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p : P, adm p →
      ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2| ≤
        J * e ^ (-6 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4| ≤
        16 * J ^ 2 * e ^ (-12 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ^ 2 -
        b mbar hm p| ≤
        (Cfr + 1) * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
          orderedTransferLoss L))
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hvar : ∀ p, adm p → ∃ s : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → latticeVariance η (β p) ≤ s ^ 2) :
    ∀ (L : ℕ) [NeZero L], Odd L →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    ∀ᶠ m in atTop, ∃ e₁ : ℝ, 0 < e₁ ∧ e₁ ≤ 1 / 3 ∧
    ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
      (∀ N e, 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
        |(chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
            ((9 : ℕ) : ℝ) N e).1| ≤
          1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * orderedEpsilon)) ∧
      ∀ p : P, adm p →
        ∃ eβ CU : ℝ, 0 < eβ ∧
          eβ ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ∧ eβ ≤ 1 / 3 ∧
          0 < CU ∧
          ∀ e, 0 < e → e ≤ eβ →
            ∃ (ℓ : ℕ) (_ : NeZero ℓ) (Nref Tref : ℕ) (c₂ c₄ : ℕ → ℝ)
              (x : ℕ → ProbeLattice) (z : ProbeSpace) (r : ℝ),
              Odd ℓ ∧ (∃ B, ∀ N, |c₂ N| + |c₄ N| ≤ B) ∧
              6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (L * ℓ)) * Real.log (1 / e) ≤ π ^ 2 ∧
              (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
              (∀ T, Tref < T → ∃ R : ℕ, L ≤ R ∧
                8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
              ∀ N, Nref ≤ N →
                (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) <
                    z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i ∧
                  2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i + r +
                    3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ) ∧
                referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon
                      (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₄ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 4 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) ∧
                (1 + |c₂ N|) * referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L
                    ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon
                      (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₂ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 2 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) ∧
                |c₄ N - 3 * c₂ N ^ 2 - b mbar hm p| ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) := by
  refine eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_probeBall hρ hρ1 adm β b
    href ?_ hfree hsupp hvar
  intro L _ hLo hLfl κb _ bE hbE
  filter_upwards [hroot L hLo hLfl bE hbE] with m hm mbar h0 h1 p hp z r hzr hr
  obtain ⟨Cref, eθ, heθ, R⟩ := hm mbar h0 h1 p hp
  exact ⟨Cref, eθ, heθ, fun e he hle vK Tr ℓ _ hvK hTr hℓ ↦
    (R e he hle vK Tr ℓ hvK hTr hℓ).imp fun _ RN N hN x hpl ↦ RN N hN x z r hzr hr hpl⟩

/-- **The leaf `exists_commonPair_referenceWick_le` at the named tuned pair, in frame form** (a
REDUCTION, NOT the source statement; QED3.tex 31a47c5 thm:term-common-partition
l.15103–15149, prop:transfer-UV-inputs l.19860–19931, prop:ordered-constants l.20854–20870, the
tuned pair `P_N(e)` of l.13738–13747). The premises are those of
`exists_commonPair_referenceWick_le_of_referenceRemainder`, and no other. The conclusion is that
reduction's at every odd `L` with the flow parameter condition, every reflection eigenbasis `b_E`
of the block kernel and every large block exponent `m` (`M = L^m`): the mass shifts are THE
tuned shifts `m_{0,N}(e) = (chamberTunedPair ρ L m 2 ε̄ (399/400) (7κ₀ + 7) b_E m̄ 9 N e).1` at
`ε = ε̄ = 1/200` (`orderedEpsilon`), not an existential `m₀`, so that a statement about the same
pair (QCM1 Theorem 6.1 (a), QED3_supplement.tex l.4879–4886) can be joined to it at one `m`. The
ceiling `e₁` is chosen after `m` and before `m̄`.
`exists_commonPair_referenceWick_le_of_referenceRemainder` is its corollary at the `L` of
`exists_odd_baseScale` and the basis of `exists_isReflectionEigenbasis`. -/
theorem eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (href : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)))
    (hroot : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon))
    (hfree : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p : P, adm p →
      ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2| ≤
        J * e ^ (-6 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4| ≤
        16 * J ^ 2 * e ^ (-12 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ^ 2 -
        b mbar hm p| ≤
        (Cfr + 1) * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
          orderedTransferLoss L))
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hvar : ∀ p, adm p → ∃ s : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → latticeVariance η (β p) ≤ s ^ 2) :
    ∀ (L : ℕ) [NeZero L], Odd L →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    ∀ᶠ m in atTop, ∃ e₁ : ℝ, 0 < e₁ ∧ e₁ ≤ 1 / 3 ∧
    ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
      (∀ N e, 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
        |(chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
            ((9 : ℕ) : ℝ) N e).1| ≤
          1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * orderedEpsilon)) ∧
      ∀ p : P, adm p →
        ∃ eβ CU : ℝ, 0 < eβ ∧
          eβ ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ∧ eβ ≤ 1 / 3 ∧
          0 < CU ∧
          ∀ e, 0 < e → e ≤ eβ →
            ∃ (ℓ : ℕ) (_ : NeZero ℓ) (Nref Tref : ℕ) (c₂ c₄ : ℕ → ℝ)
              (x : ℕ → ProbeLattice) (z : ProbeSpace) (r : ℝ),
              Odd ℓ ∧ (∃ B, ∀ N, |c₂ N| + |c₄ N| ≤ B) ∧
              6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (L * ℓ)) * Real.log (1 / e) ≤ π ^ 2 ∧
              (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
              (∀ T, Tref < T → ∃ R : ℕ, L ≤ R ∧
                8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
              ∀ N, Nref ≤ N →
                (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) <
                    z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i ∧
                  2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i + r +
                    3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ) ∧
                referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon
                      (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₄ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 4 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) ∧
                (1 + |c₂ N|) * referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L
                    ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon
                      (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₂ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 2 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) ∧
                |c₄ N - 3 * c₂ N ^ 2 - b mbar hm p| ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
                    orderedTransferLoss L) := by
  refine eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell hρ hρ1 adm β b
    href ?_ hfree hsupp hvar
  intro L _ hLo hLfl κb _ bE hbE
  have hL2 : 2 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  filter_upwards [hroot L hLo hLfl bE hbE] with m hm mbar h0 h1 p hp
  obtain ⟨Cref, eθ, heθ, R⟩ := hm mbar h0 h1 p hp
  exact ⟨Cref, eθ, heθ, fun e he hle vK Tr ℓ _ hvK hTr hℓ ↦
    exists_forall_admitted_of_exists_forall_halfCell hL2 (R e he hle vK Tr ℓ hvK hTr hℓ)⟩

/-- **The leaf `exists_commonPair_referenceWick_le` as a REDUCTION at the data level, the
reference roots read at the probe's own support ball** (NOT the source statement; QED3.tex
31a47c5 thm:term-common-partition l.15103–15149, prop:transfer-UV-inputs l.19860–19931,
prop:ordered-constants l.20854–20870). Everything said in
`exists_commonPair_referenceWick_le_of_referenceRemainder_midCell` but `hroot`, which is read as
in `eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_probeBall`: the support ball
`B(z, r)` of the probe fixed before `C_ref` and `e_θ` (the print's `Q_β`, l.15869–15870,
l.16140–16145). WEAKER premise than that statement's, which is an instance (its proof); the
conclusion is that statement's, token for token. Proof: that statement's former proof at
`eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_probeBall`. No mass gap is
claimed. -/
theorem exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (href : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)))
    (hroot : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon))
    (hfree : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p : P, adm p →
      ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2| ≤
        J * e ^ (-6 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4| ≤
        16 * J ^ 2 * e ^ (-12 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ^ 2 -
        b mbar hm p| ≤
        (Cfr + 1) * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
          orderedTransferLoss L))
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hvar : ∀ p, adm p → ∃ s : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → latticeVariance η (β p) ≤ s ^ 2) :
    ∃ (L : ℕ) (_ : NeZero L), Odd L ∧ 5 ≤ L ∧ ∃ ε e₁ : ℝ, 0 < ε ∧ ε ≤ 1 / 200 ∧ 0 < e₁ ∧
    e₁ ≤ 1 / 3 ∧
    ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
    ∃ m₀ : ℕ → ℝ → ℝ,
      (∀ N e, 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
        |m₀ N e| ≤ 1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε)) ∧
      ∀ p : P, adm p →
        ∃ eβ CU : ℝ, 0 < eβ ∧
          eβ ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ∧ eβ ≤ 1 / 3 ∧
          0 < CU ∧
          ∀ e, 0 < e → e ≤ eβ →
            ∃ (ℓ : ℕ) (_ : NeZero ℓ) (Nref Tref : ℕ) (c₂ c₄ : ℕ → ℝ)
              (x : ℕ → ProbeLattice) (z : ProbeSpace) (r : ℝ),
              Odd ℓ ∧ (∃ B, ∀ N, |c₂ N| + |c₄ N| ≤ B) ∧
              6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (L * ℓ)) * Real.log (1 / e) ≤ π ^ 2 ∧
              (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
              (∀ T, Tref < T → ∃ R : ℕ, L ≤ R ∧
                8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
              ∀ N, Nref ≤ N →
                (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) <
                    z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i ∧
                  2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i + r +
                    3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ) ∧
                referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀ N e) (e * √((L : ℝ) ^ (-(N : ℤ))))
                    ((L : ℝ) ^ (-(N : ℤ))) e (c₄ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 4 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
                (1 + |c₂ N|) * referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L
                    ![6, 6 * √2, 6 * √2, 6] ρ (mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀ N e)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₂ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 2 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
                |c₄ N - 3 * c₂ N ^ 2 - b mbar hm p| ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  obtain ⟨L, hLo, hL5, -, hfl, -, -⟩ :=
    exists_odd_baseScale (κ := 7 * orderedKappaZero + 7) le_rfl
  have : NeZero L := ⟨by omega⟩
  have hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 := by
    have hf : orderedFluctuationConstant * (L : ℝ) ^ ((-3 / 8 : ℝ) + 6 * orderedEpsilon) ≤
        1 / 16 := hfl
    rw [show (-3 / 8 : ℝ) + 6 * orderedEpsilon = -(3 / 8 : ℝ) + 6 / 200 by
      unfold orderedEpsilon; norm_num, orderedFluctuationConstant_eq_sizeConst_mul_count₀] at hf
    exact hf
  obtain ⟨bE, hbE⟩ : ∃ bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L)))
      ℝ (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis bE :=
    exists_isReflectionEigenbasis hLo
  obtain ⟨m, e₁, he₁, he₁3, H⟩ :=
    (eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_probeBall hρ hρ1 adm β b
      href hroot hfree hsupp hvar L hLo hLfl bE hbE).exists
  exact ⟨L, inferInstance, hLo, hL5, orderedEpsilon, e₁, hε0, hε1, he₁, he₁3,
    fun mbar hm hm1 ↦ ⟨fun N e ↦ (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
      (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1, H mbar hm hm1⟩⟩

/-- **The leaf `exists_commonPair_referenceWick_le` as a REDUCTION at the data level, the reference
roots read at the admitted placements only** (NOT the source statement; QED3.tex 31a47c5
thm:term-common-partition l.15103–15149, prop:transfer-UV-inputs l.19860–19931,
prop:ordered-constants l.20854–20870, eq:interacting-admitted-placement l.17134–17142).
Everything said in `exists_commonPair_referenceWick_le_of_referenceRemainder` but `hroot`, which is
asked only at the admitted placements in the ball form of the reference-root frame and at
`0 ≤ r`, as in
`eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell`; STRONGER than that
statement, which is its instance. The conclusion is that statement's, token for token.
Proof: as there, from
`eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell`. No mass gap is
claimed. -/
theorem exists_commonPair_referenceWick_le_of_referenceRemainder_midCell {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (href : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)))
    (hroot : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon))
    (hfree : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p : P, adm p →
      ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2| ≤
        J * e ^ (-6 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4| ≤
        16 * J ^ 2 * e ^ (-12 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ^ 2 -
        b mbar hm p| ≤
        (Cfr + 1) * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
          orderedTransferLoss L))
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hvar : ∀ p, adm p → ∃ s : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → latticeVariance η (β p) ≤ s ^ 2) :
    ∃ (L : ℕ) (_ : NeZero L), Odd L ∧ 5 ≤ L ∧ ∃ ε e₁ : ℝ, 0 < ε ∧ ε ≤ 1 / 200 ∧ 0 < e₁ ∧
    e₁ ≤ 1 / 3 ∧
    ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
    ∃ m₀ : ℕ → ℝ → ℝ,
      (∀ N e, 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
        |m₀ N e| ≤ 1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε)) ∧
      ∀ p : P, adm p →
        ∃ eβ CU : ℝ, 0 < eβ ∧
          eβ ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ∧ eβ ≤ 1 / 3 ∧
          0 < CU ∧
          ∀ e, 0 < e → e ≤ eβ →
            ∃ (ℓ : ℕ) (_ : NeZero ℓ) (Nref Tref : ℕ) (c₂ c₄ : ℕ → ℝ)
              (x : ℕ → ProbeLattice) (z : ProbeSpace) (r : ℝ),
              Odd ℓ ∧ (∃ B, ∀ N, |c₂ N| + |c₄ N| ≤ B) ∧
              6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (L * ℓ)) * Real.log (1 / e) ≤ π ^ 2 ∧
              (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
              (∀ T, Tref < T → ∃ R : ℕ, L ≤ R ∧
                8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
              ∀ N, Nref ≤ N →
                (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) <
                    z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i ∧
                  2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i + r +
                    3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ) ∧
                referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀ N e) (e * √((L : ℝ) ^ (-(N : ℤ))))
                    ((L : ℝ) ^ (-(N : ℤ))) e (c₄ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 4 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
                (1 + |c₂ N|) * referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L
                    ![6, 6 * √2, 6 * √2, 6] ρ (mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀ N e)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₂ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 2 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
                |c₄ N - 3 * c₂ N ^ 2 - b mbar hm p| ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) := by
  refine exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall hρ hρ1 adm β b
    href ?_ hfree hsupp hvar
  intro L _ hLo hLfl κb _ bE hbE
  filter_upwards [hroot L hLo hLfl bE hbE] with m hm mbar h0 h1 p hp z r hzr hr
  obtain ⟨Cref, eθ, heθ, R⟩ := hm mbar h0 h1 p hp
  exact ⟨Cref, eθ, heθ, fun e he hle vK Tr ℓ _ hvK hTr hℓ ↦
    (R e he hle vK Tr ℓ hvK hTr hℓ).imp fun _ RN N hN x hpl ↦ RN N hN x z r hzr hr hpl⟩

/-- **The leaf `exists_commonPair_referenceWick_le` as a REDUCTION at the data level, the
reference side given by its data** (lgt `Challenge/AbelianGauge/ChamberLimitInputs.lean` at lgt
`ad04e736`, l.500–537; QED3.tex 31a47c5 thm:term-common-partition l.15103–15149,
prop:transfer-UV-inputs l.19860–19931, prop:ordered-constants l.20854–20870). NOT the source
statement. PREMISES, named first, and no other:
* `href`: at the leaf's data, eventually in `m` below a ceiling on `e √h`, for every cutoff with
  `N + log_L h ≥ 3`: at the reference stop a terminal vacuum `ε^v₁` with
  `|ε^v₁| ≤ 5 c_fl e_{k_*}^{1/4-6ε}` and the remainder identity of the tower fine density of the
  reference torus at the top tuned pair (prop:term-remainder l.14960–14969 at `R = R_*`): the
  facts the comparison reads of the reference trajectory, about binders and naming no flow of the
  reference torus (the initial pair is the top tuned pair)
  (`exists_constants_matterDefect_matterPartition_le_of_referenceRemainder`); the trajectory run
  at the projected photon family is meant to be an instance (owed: det lane); no instance known;
* `hroot`: eq:transfer-terminal-input l.19808–19816 for the reference roots, `Θ_4 ≤ C_ref e^𝔢`,
  `(1 + |c_2|) Θ_2 ≤ C_ref e^𝔢`, `𝔢 = (1/2)(1/4 - 9ε) - 12ε`, at the reference tori
  `n = L ℓ L^N`, `p = ℓ L^N`, the mass `m̄η + m_{0,N}(e)` and the coefficients `referenceFreeCoeff`
  of every placement in the half cell, `C_ref` after the probe and before the charge (QED-REF);
* `hfree`: eq:transfer-free-input l.19838–19845, `|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}` and
  the third display `|c_4 - 3c_2² - b| ≤ (C_β^fr + 1) e^σ`, `J`, `C_β^fr` after the probe and
  before the charge, hence before the cell period `p = ℓ L^N` (the third display UNIFORM in the
  cell period; QED-REF);
* `hsupp`, `hvar`: facts of the probe class (a support ball about `0`; a variance bound at every
  mesh `η ≤ 1`).
CONCLUSION, in the leaf's order of constants (`L`, `ε`, `e₁` before `m̄`; `m₀` after `m̄`; `e_β`,
`C_U` after the probe and before the charge; `ℓ`, `N_ref`, `T_ref`, the coefficients and the
placements after the charge): the leaf's conclusion with its `let`s unfolded and the probe a
class with coordinates `β p` and response `b m̄ p`. Discharged inside: the mass clause
(`exists_chargeCeiling_abs_chamberTunedPair_fst_le`), the matter comparison under `href`, the
charge condition, the placements, the spacing clause, the boundedness of the coefficients, the
transfer, every choice. WEAKER THAN THE PRINT, said first: `href`, `hroot`, `hfree` are
hypotheses; `r = 2`, `p₀ = 9`, `ε = 1/200` fixed; existential constants; `C_U` contains `C_mat` in
the carrier's form. -/
theorem exists_commonPair_referenceWick_le_of_referenceRemainder {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (b : (mbar : ℝ) → 0 < mbar → P → ℝ)
    (href : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon) ∧
          ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
            (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
          ∃ δ : ℂ,
            towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
                (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
                (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
                (Real.exp (-depthLogCharge L vK K))
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
                (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                  (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
                (chamberSeamField
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
                (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                  (A + fun l : LatticeLink (Fin 3 → ZMod
                      (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                    θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
              ((((chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K) 1).det.re /
                (chamberDiracC (n := 2) (ZMod.torusCast
                  (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                    depthMass L mbar K)
                  (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                    (chamberSeamField
                      (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
                (Real.exp (-(εv₁ *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
                ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                  (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                    (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                    (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
            ‖δ‖ ≤ 1 / 2 *
              Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)))
    (hroot : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon))
    (hfree : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ᶠ m in atTop, ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 → ∀ p : P, adm p →
      ∃ J Cfr : ℝ, 0 ≤ J ∧ 0 ≤ Cfr ∧ ∃ efr : ℝ, 0 < efr ∧ ∀ e : ℝ, 0 < e → e ≤ efr →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nfr : ℕ, ∀ N, Nfr ≤ N → ∀ (x : ProbeLattice) (z : ProbeSpace) (r : ℝ),
      (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) < z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i ∧
        2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x i + r + 3 * (L : ℝ) ^ (-(N : ℤ))) ≤
          ℓ) →
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2| ≤
        J * e ^ (-6 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4| ≤
        16 * J ^ 2 * e ^ (-12 * orderedEpsilon) ∧
      |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 -
        3 * referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ^ 2 -
        b mbar hm p| ≤
        (Cfr + 1) * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon -
          orderedTransferLoss L))
    (hsupp : ∀ p, adm p → ∃ r : ℝ, 0 ≤ r ∧ ∀ μ ν y, β p μ ν y ≠ 0 → ‖y‖ ≤ r)
    (hvar : ∀ p, adm p → ∃ s : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → latticeVariance η (β p) ≤ s ^ 2) :
    ∃ (L : ℕ) (_ : NeZero L), Odd L ∧ 5 ≤ L ∧ ∃ ε e₁ : ℝ, 0 < ε ∧ ε ≤ 1 / 200 ∧ 0 < e₁ ∧
    e₁ ≤ 1 / 3 ∧
    ∀ (mbar : ℝ) (hm : 0 < mbar), mbar ≤ 1 →
    ∃ m₀ : ℕ → ℝ → ℝ,
      (∀ N e, 0 < e → e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ e₁ →
        |m₀ N e| ≤ 1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε)) ∧
      ∀ p : P, adm p →
        ∃ eβ CU : ℝ, 0 < eβ ∧
          eβ ≤ physicalChargeCeiling e₁ (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ∧ eβ ≤ 1 / 3 ∧
          0 < CU ∧
          ∀ e, 0 < e → e ≤ eβ →
            ∃ (ℓ : ℕ) (_ : NeZero ℓ) (Nref Tref : ℕ) (c₂ c₄ : ℕ → ℝ)
              (x : ℕ → ProbeLattice) (z : ProbeSpace) (r : ℝ),
              Odd ℓ ∧ (∃ B, ∀ N, |c₂ N| + |c₄ N| ≤ B) ∧
              6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (L * ℓ)) * Real.log (1 / e) ≤ π ^ 2 ∧
              (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
              (∀ T, Tref < T → ∃ R : ℕ, L ≤ R ∧
                8 * L ^ (Int.log L mbar⁻¹).toNat * L ^ T = R * L * ℓ) ∧
              ∀ N, Nref ≤ N →
                (∀ i, r + 2 * (L : ℝ) ^ (-(N : ℤ)) <
                    z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i ∧
                  2 * (z i + latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N) i + r +
                    3 * (L : ℝ) ^ (-(N : ℤ))) ≤ ℓ) ∧
                referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
                    (mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀ N e) (e * √((L : ℝ) ^ (-(N : ℤ))))
                    ((L : ℝ) ^ (-(N : ℤ))) e (c₄ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 4 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
                (1 + |c₂ N|) * referenceWickBound (L * (ℓ * L ^ N)) (ℓ * L ^ N) L
                    ![6, 6 * √2, 6 * √2, 6] ρ (mbar * (L : ℝ) ^ (-(N : ℤ)) + m₀ N e)
                    (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e (c₂ N)
                    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) (x N)) (β p) 2 ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
                |c₄ N - 3 * c₂ N ^ 2 - b mbar hm p| ≤
                  CU * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) := by
  refine exists_commonPair_referenceWick_le_of_referenceRemainder_midCell hρ hρ1 adm β b href ?_
    hfree hsupp hvar
  intro L _ hLo hLfl κb _ bE hbE
  have hL2 : 2 ≤ L := le_trans (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  filter_upwards [hroot L hLo hLfl bE hbE] with m hm mbar h0 h1 p hp
  obtain ⟨Cref, eθ, heθ, R⟩ := hm mbar h0 h1 p hp
  exact ⟨Cref, eθ, heθ, fun e he hle vK Tr ℓ _ hvK hTr hℓ ↦
    exists_forall_admitted_of_exists_forall_halfCell hL2 (R e he hle vK Tr ℓ hvK hTr hℓ)⟩

/-- info: 'AbelianGauge.eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder

/-- info: 'AbelianGauge.exists_commonPair_referenceWick_le_of_referenceRemainder'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_commonPair_referenceWick_le_of_referenceRemainder

/-- info: 'AbelianGauge.admitted_of_placement'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.admitted_of_placement

/-- info: 'AbelianGauge.cellFit_of_admitted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.cellFit_of_admitted

/-- info: 'AbelianGauge.exists_latticePoint_cellFit_and_admitted'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_latticePoint_cellFit_and_admitted

/-- info: 'AbelianGauge.exists_forall_admitted_of_exists_forall_halfCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_admitted_of_exists_forall_halfCell

/-- info: 'AbelianGauge.eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_midCell

/-- info: 'AbelianGauge.exists_commonPair_referenceWick_le_of_referenceRemainder_midCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_commonPair_referenceWick_le_of_referenceRemainder_midCell

/--
info: 'AbelianGauge.eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_probeBall'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_chamberTunedPair_referenceWick_le_of_referenceRemainder_probeBall

/-- info: 'AbelianGauge.exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall

end AbelianGauge

end ReferenceRemainder
