/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPairComparison
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStopConditionsUniform

/-!
# The common partition comparison with its numerical premises discharged

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149) with the common pair `P_N(e)` on the
reference torus `R^*` and the top torus `R_top`, at the print's choice of
prop:ordered-constants (l.20854–20870: `r = 2`, `p₀ = 9`, `p = 19`, l.20922–20923; the terminal
conditions eq:term-stop-conditions "hold on the top and reference tori throughout `0 < e ≤ e_G`")
and `μ_- = L^{-3}` (l.21046–21052). The comparison
`exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson` is a reduction whose
numerical premises (the stop conditions at both stops, the scale data of both tori, the
calibration `C_K ≤ C₀²`, the cube relations, the polymer sums, the weights, the charge
conditions, the twist tails, the mass window and the tower and mass relations) are stated as
hypotheses; here they are DISCHARGED together, below one charge ceiling on `e√h` chosen
eventually in the block exponent `m`, for every cutoff `N` with `N + log_L h ≥ 3` and every
mass `0 < m̄ ≤ 1`, by the stop conditions uniform in the cutoff
(`exists_chargeCeiling_stopConditions_reference_top`) and the photon kernel decay
(`exists_abs_lineLandauMinimizer_one_single_le`).

* `orderedFluctuationConstant_eq_sizeConst_mul_count₀`: `c_fl = 61 c_X K_pol`;
* `cubeRelations_chamberFlowSide`: the cube relations of a level side;
* `two_mul_exp_mul_le_of_four_mul_lt`: the remainder radius from the fourth stop condition;
* `towerSize_stopLevel_reference_top`: the tower relation of the two fine tori and their side;
* `exists_constants_matterDefect_matterPartition_le_of_commonPair_stopConditions`: the
  comparison with every numerical premise discharged; what is kept is the agreement of the
  scalars of `P_N(e)` on the reference torus with the top's (thm:rgfl-common-pair) and the
  zero-flux data.

## References

* QED3.tex 31a47c5: l.13383–13476, l.14830–14852, l.15098–15149, l.20854–21052.
-/

@[expose] public section

universe u

section CommonPairDatum

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **`c_fl = 61 c_X K_pol`** (QED3.tex 31a47c5 l.20875–20876: `c_X = 54`,
`K_pol = 72^{54}/36`, `c_fl = 61 c_X K_pol`): the fluctuation constant of the ordered choice is
the constant `61 · sizeConst · count₀` of the polymer estimates. -/
theorem orderedFluctuationConstant_eq_sizeConst_mul_count₀ :
    orderedFluctuationConstant = 61 * (sizeConst * count₀) := by
  unfold orderedFluctuationConstant orderedVolumeConstant orderedKZero sizeConst
  rw [count₀_eq]
  ring

/-- **The cube relations of a level side** (the frozen step typing `ℓ = L M K'` of QED3.tex
31a47c5 l.13395–13399 at level `j + 1`, with the conditions on `M = L^m` of l.20903–20921): for
odd `L ≥ 5`, `m ≥ 1` and `M₀ ≤ L^m`, at the side `K'_{j+1}` of a torus: `(L^{j+1} M) (L K') =
L^{j+1} (L M K')`, `L^{j+1} ∣ L^{j+1} M`, `M` odd, `3 L^{j+1} M + L^{j+1} ≤ L^{j+1} L M K'`,
`4 L^{j+1} < L^{j+1} M` and `M₀ L^{j+1} ≤ L^{j+1} M`. -/
theorem cubeRelations_chamberFlowSide {L m T K j : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (hm : 1 ≤ m)
    {M₀ : ℝ} (hM₀ : M₀ ≤ (L : ℝ) ^ m) :
    (L ^ (j + 1) * L ^ m) * (L * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) ∧
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m ∧
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) ∧
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤
        L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) ∧
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m ∧
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) := by
  have hL0 : 0 < L := by omega
  have hp : 0 < L ^ (j + 1) := pow_pos hL0 _
  have hc : 0 < chamberFlowSide L m T K (j + 1) := by
    simp only [chamberFlowSide]
    exact pow_pos hL0 _
  have hLm : L ≤ L ^ m := Nat.le_self_pow (by omega) L
  have hLm1 : 1 ≤ L ^ m := Nat.one_le_pow _ _ hL0
  refine ⟨by ring, dvd_mul_right _ _, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left _ hp]
    exact hL.pow
  · have h1 : 3 * L ^ m + 1 ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := by
      calc 3 * L ^ m + 1 ≤ 5 * L ^ m := by omega
        _ ≤ L * L ^ m := Nat.mul_le_mul_right _ hL5
        _ ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)
    calc 3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) = L ^ (j + 1) * (3 * L ^ m + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  · calc 4 * L ^ (j + 1) = L ^ (j + 1) * 4 := mul_comm _ _
      _ < L ^ (j + 1) * L ^ m := Nat.mul_lt_mul_of_pos_left (by omega) hp
  · rw [Nat.cast_mul, mul_comm (((L ^ (j + 1) : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_right (by rw [Nat.cast_pow]; exact hM₀) (Nat.cast_nonneg _)

/-- **The remainder radius from the fourth stop condition** (QED3.tex 31a47c5
eq:term-stop-conditions l.14837 with the charge below `4 c_δ²`): if
`4 C N P < e^{-ε}` at `e = e^{-v}`, `v ≥ 0`, `ε ≤ 1/2` and `e ≤ 4 c_δ²` with `c_δ > 0`, then
`2 e C N P ≤ c_δ`, since `2 e C N P < e^{1-ε}/2 ≤ e^{1/2}/2 ≤ c_δ`. -/
theorem two_mul_exp_mul_le_of_four_mul_lt {v ε C N P cδ : ℝ} (hv : 0 ≤ v) (hε : ε ≤ 1 / 2)
    (hcδ : 0 < cδ) (h4 : 4 * C * N * P < Real.exp (-v) ^ (-ε))
    (he : Real.exp (-v) ≤ 4 * cδ ^ 2) :
    2 * Real.exp (-v) * C * N * P ≤ cδ := by
  have hE0 : 0 < Real.exp (-v) := Real.exp_pos _
  have hE1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hmul : Real.exp (-v) * Real.exp (-v) ^ (-ε) = Real.exp (-v) ^ (1 - ε) := by
    rw [Real.rpow_sub hE0, Real.rpow_one, Real.rpow_neg hE0.le, div_eq_mul_inv]
  have hhalf : Real.exp (-v) ^ (1 - ε) ≤ Real.exp (-v) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hE0 hE1 (by linarith)
  have hsq : Real.exp (-v) ^ (1 / 2 : ℝ) ≤ 2 * cδ := by
    rw [← Real.sqrt_eq_rpow]
    calc √(Real.exp (-v)) ≤ √((2 * cδ) ^ 2) := Real.sqrt_le_sqrt (he.trans_eq (by ring))
      _ = 2 * cδ := Real.sqrt_sq (by linarith)
  calc 2 * Real.exp (-v) * C * N * P = Real.exp (-v) / 2 * (4 * C * N * P) := by ring
    _ ≤ Real.exp (-v) / 2 * Real.exp (-v) ^ (-ε) :=
        mul_le_mul_of_nonneg_left h4.le (by positivity)
    _ = Real.exp (-v) ^ (1 - ε) / 2 := by rw [← hmul]; ring
    _ ≤ cδ := by linarith

/-- **The two fine tori at the stops** (QED3.tex 31a47c5 l.15103–15106 with prop:rgfl-scales
l.13403–13431): on the reference side `T + 1 = m + i_0` and the top side `T + 1`, under the scale
hypotheses at `r = 2` and for `K ≥ 3`, at the stops `j₁ + 1 = k_*(R^*)` and
`j₂ + 1 = k_*(R_top)`: the fine torus of the top stop is `L` times the fine torus of the reference
stop, `L^{k_2} ℓ_2 = L · L^{k_1} ℓ_1`, and the latter has side `L^{T+K}`. -/
theorem towerSize_stopLevel_reference_top {L m T K : ℕ} {vK : ℝ} (hL : 1 < L) (hvK : 1 ≤ vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ 2) (hT : T + 1 = m + depthSizeExp L 2 vK 0) (hK : 3 ≤ K)
    {j₁ j₂ : ℕ} (hj₁ : j₁ + 1 = stopLevel L m 2 T K vK)
    (hj₂ : j₂ + 1 = stopLevel L m 2 (T + 1) K vK) :
    towerSize L (L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1))) (j₂ + 1) =
        L * towerSize L (L * (L ^ m * chamberFlowSide L m T K (j₁ + 1))) (j₁ + 1) ∧
      ((towerSize L (L * (L ^ m * chamberFlowSide L m T K (j₁ + 1))) (j₁ + 1) : ℕ) : ℝ) =
        (L : ℝ) ^ (T + K) := by
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have R₁ := stopLevel_scales_of_three_le (T := T) (mbar := 1) hL hvK hscale h31 (Or.inr hT) hK
    one_pos
  have R₂ := stopLevel_scales_of_three_le (T := T + 1) (mbar := 1) hL hvK hscale h31 (Or.inl hT)
    hK one_pos
  have k₁ := (stopLevel_eq hL hvK0 hscale R₁.1 R₁.2.1).1
  have k₂ := (stopLevel_eq hL hvK0 hscale R₂.1 R₂.2.1).1
  have s₁ := R₁.2.1
  have s₂ := R₂.2.1
  have e₁ : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j₁ + 1))) (j₁ + 1) =
      L ^ (T + K) := by
    rw [LatticeGauge.towerSize_eq, hj₁, R₁.2.2.2.1.2.1, ← pow_add]
    congr 1
    omega
  have e₂ : towerSize L (L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1))) (j₂ + 1) =
      L ^ (T + 1 + K) := by
    rw [LatticeGauge.towerSize_eq, hj₂, R₂.2.2.2.1.2.1, ← pow_add]
    congr 1
    omega
  refine ⟨?_, ?_⟩
  · rw [e₁, e₂, ← pow_succ']
    congr 1
    omega
  · rw [e₁, Nat.cast_pow]

/-- The premises of the comparison on the block factor hold at the base scale of the ordered
choice (eq:constants-L, QED3.tex 31a47c5 l.20877–20890, at `κ = 7κ₀ + 7`): an odd `L` with
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16`, the window of `κ_d = 7κ₀ + 7`, and a reflection
eigenbasis of the block kernel. -/
example : ∃ L : ℕ, Odd L ∧
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
    7 * decay₀ + 7 ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 ∧
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
      (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis b := by
  obtain ⟨L, hLo, -, -, hfl, hκ, -⟩ :=
    exists_odd_baseScale (κ := 7 * orderedKappaZero + 7) le_rfl
  have hf : orderedFluctuationConstant * (L : ℝ) ^ ((-3 / 8 : ℝ) + 6 * orderedEpsilon) ≤ 1 / 16 :=
    hfl
  rw [show (-3 / 8 : ℝ) + 6 * orderedEpsilon = -(3 / 8 : ℝ) + 6 / 200 by
    unfold orderedEpsilon; norm_num, orderedFluctuationConstant_eq_sizeConst_mul_count₀] at hf
  exact ⟨L, hLo, hf, hκ, exists_isReflectionEigenbasis hLo⟩

/-- PREMISE BETWEEN NATIVE FLOWS, said first: premise (i) compares the masses and vacua produced
from `P_N(e)` by the NATIVE flows of the two tori (the sides `T_r` and `T_r + 1`); by the review
RV215 (ruling 218) it is expected to have no instance when the reference stop is above level one;
the print's premise is the agreement of the top flow with the flow run at the PROJECTED photon
family (QED3.tex 31a47c5 l.13497–13500: on a smaller torus use the projection of the top system),
so this statement is not a step of the print's proof as it stands. (i) is passed unchanged to
`exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson`, whose proof reads of it
only the mass bounds up to the reference stop, the vacuum bound at it and `k_*(R_*) ≤ k_top`, not
the equalities.
**thm:term-common-partition with the common pair on both tori and its numerical premises
discharged, at every Wilson parameter `0 < ρ < 1`** (QED3.tex 31a47c5 l.15103–15149 with
l.15098–15099; the terminal conditions at the print's choice, prop:ordered-constants
l.20854–20870, "The terminal conditions eq:term-stop-conditions hold on the top and reference
tori throughout `0 < e ≤ e_G`", and "Thus the conditions are uniform in the cutoff",
l.14844–14852). REDUCTION, NOT the source statement. PREMISES, named first: (i) the scalar
clauses of thm:rgfl-common-pair at `R = R^*` (l.13749–13760: the reference stop is at most the
top stop, and up to it the masses and vacua produced from `P_N(e)` on the reference torus equal
the top's, with `|m_j| ≤ ⅛ e_j^{3/4-8ε}` and `|ε_j^v| ≤ 5 c_fl e_j^{1/4-6ε}`), exactly premise
(i) of `exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson` at `r = 2`,
`p₀ = 9`; (ii) the zero-flux data (the isometries `f_i` onto the cocycle-orthogonal fields and
the directions `dl`). Every other premise of that statement is discharged: the stop conditions
at both stops and the scale data of both tori (`exists_chargeCeiling_stopConditions_reference_top`
below one ceiling, for every cutoff), the calibration `226 𝒮² ≤ C₀²` (the photon constant of
`exists_abs_lineLandauMinimizer_one_single_le` enlarged, `C₀ ≥ C_P^ph c_bd(γ_P)`), the cube
relations (`cubeRelations_chamberFlowSide`, `M₀ ≤ L^m` eventually in `m`), the polymer sums
(`Polymer.sum_exp_neg_mul_size_le`, `c_κ = K_pol`), the weights, `c_fl = 61 c_X K_pol`, the
remainder radius (`two_mul_exp_mul_le_of_four_mul_lt`, the ceiling `4 c_δ²`), the curvature
thresholds `p_* = v_*^{19}`, the twist tails at the twist constants of `μ_- = L^{-3}`, the mass
window `L^{-3} < μ_* ≤ 1` (`stopLevel_scales_of_three_le`), the tower and mass relations
(`towerSize_stopLevel_reference_top`). WEAKER THAN THE PRINT, said first: premise (i) is a
hypothesis; the items of the comparison and of its remainders stand (the external families
vanishing at the zero connection; existential constants; the carrier's `ε_5`); the ceiling `ē`
is on `e√h` and is chosen eventually in `m`, after `L`, `κ_d`, `ε` (the print: `ē₁` after `M`,
and `e ≤ e_G` with `e_G` from `ē₁` and `h`); the print's integers `r = 2`, `p₀ = 9`, `p = 19`
are fixed. BINDER ORDER: `ρ`, `α`; `κ`, `C`; `L` with `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` and
an eigenbasis; `κ_d` in its window; `ε` with `1 - ε < α`; eventually in `m`, `∃ ē`; `m̄`, `N`,
`e` with `e√h ≤ ē`; `v_K`, `T_r`, `K` by their equations; (i); the stops `j_i` and the sides
`N_i` by their equations; the zero-flux data. The block-factor premises hold at the base scale
of the ordered choice (the example above). The comparison is the case of
`exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson` at these data. -/
theorem exists_constants_matterDefect_matterPartition_le_of_commonPair_stopConditions {ρ : ℝ}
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
      (stopLevel L m 2 Tr K vK ≤ stopLevel L m 2 (Tr + 1) K vK ∧
        ∀ j ≤ stopLevel L m 2 Tr K vK,
          (chamberFlowPairProduced ρ L m Tr K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1 j).1 =
            (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1 j).1 ∧
          chamberFlowPairVacuum ρ L m Tr K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).2 j =
            chamberFlowPairVacuum ρ L m (Tr + 1) K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1
                (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).2 j ∧
          |(chamberFlowPairProduced ρ L m Tr K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1 j).1| ≤
            1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) ∧
          |chamberFlowPairVacuum ρ L m Tr K vK ε α κd bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).1
              (chamberTunedPair ρ L m 2 ε α κd bE mbar ((9 : ℕ) : ℝ) N e).2 j| ≤
            5 * (61 * (sizeConst * count₀)) *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε)) →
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
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', -, CF, hCF, γF, hγF, -, h𝒮F, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson hρ hρ1 hα0 hα1
  obtain ⟨CP0, γP, hγP, hLan0⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := Fin 3)
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα 9).and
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
  intro mbar hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK hē hI j₁ hj₁ N₁ _ hN₁ j₂ hj₂ N₂ _ hN₂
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
      Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-(1 / 4) + ε), fun _ ↦ rfl⟩ :
      ∃ w : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ, ∀ g, w g = (terminalCalibConst CPv γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-(1 / 4) + ε)) fun wt₁ hwt₁ ↦ ?_
  refine Exists.elim (⟨fun _ ↦ (terminalCalibConst CPv γP CF γF)⁻¹ *
      Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-(1 / 4) + ε), fun _ ↦ rfl⟩ :
      ∃ w : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ, ∀ g, w g = (terminalCalibConst CPv γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-(1 / 4) + ε)) fun wt₂ hwt₂ ↦ ?_
  have : Fact (∀ g, 0 < wt₁ g) := ⟨fun g ↦ by rw [hwt₁ g]; exact hwpos _⟩
  have : Fact (∀ g, 0 < wt₂ g) := ⟨fun g ↦ by rw [hwt₂ g]; exact hwpos _⟩
  have hpol : ∀ (T' j' : ℕ) (y : Fin 3 → ZMod (L * chamberFlowSide L m T' K (j' + 1))),
      ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T' K (j' + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T' K (j' + 1)) Z) ≤ count₀ :=
    fun T' j' y ↦ Polymer.sum_exp_neg_mul_size_le y _ (fun _ hX ↦
      ⟨(Finset.mem_filter.1 hX).2, mem_connectedPolymers.1 (Finset.mem_filter.1 hX).1⟩) hκd0
  have C₁ := cubeRelations_chamberFlowSide (T := Tr) (K := K) (j := j₁) hL hL5 hm1 hM₀m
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
  exact hē₀.2 hCPv0 hγP hLan 2 mbar orderedFluctuationConstant le_rfl hcfl.ge (by norm_num)
    hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK Q.1.1 Q.1.2.1 Q.1.2.2 hI Q.2.1.1 Q.2.1.2
    (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl) j₁ hj₁ (depthLogCharge L vK (K - (j₁ + 1)) ^ 19)
    (pow_nonneg (hv _) 19) (Real.rpow_ofNat _ 19).ge
    (L * chamberFlowSide L m Tr K (j₁ + 1)) count₀ orderedFluctuationConstant wt₁
    (two_mul_exp_mul_le_of_four_mul_lt (hv _) hε2 hcδ S₁.2.2.2.1 (hE4 _)) S₁.2.2.2.1.le
    C₁.1 C₁.2.1 C₁.2.2.1 C₁.2.2.2.1 C₁.2.2.2.2.1 C₁.2.2.2.2.2 h226 hcK0 hcfl0 S₁.1 S₁.2.1
    S₁.2.2.1 (hpol Tr j₁) hwt₁ hcfl.ge rfl S₂.2.2.2.2.2.2.2 Q.2.2.2.1.1 Q.2.2.2.1.2 (hE0 _)
    (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl) j₂ hj₂ (depthLogCharge L vK (K - (j₂ + 1)) ^ 19)
    (pow_nonneg (hv _) 19) (Real.rpow_ofNat _ 19).ge
    (L * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) count₀ orderedFluctuationConstant wt₂
    (two_mul_exp_mul_le_of_four_mul_lt (hv _) hε2 hcδ S₂.2.2.2.1 (hE4 _)) S₂.2.2.2.1.le
    C₂.1 C₂.2.1 C₂.2.2.1 C₂.2.2.2.1 C₂.2.2.2.2.1 C₂.2.2.2.2.2 h226 hcK0 hcfl0 S₂.1 S₂.2.1
    S₂.2.2.1 (hpol (Tr + 1) j₂) hwt₂ rfl f₁ f₂ hf₁ hf₂ hdl hdl3 hdl₁ hdl₂
    S₁.2.2.2.2.2.2.1 S₂.2.2.2.2.2.2.1 S₁.2.2.2.2.1 S₂.2.2.2.2.1
    (htt _ _ S₁.2.2.2.2.2.1) (htt _ _ S₂.2.2.2.2.2.1) hμm0 hμ₁ hμu₁ hμ₂ hμu₂ hCsv hγsv
    TW.1 hmbar hmn

end AbelianGauge

end CommonPairDatum
