/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogIndependence

/-!
# The free ratio at every cell and the independence of the one-cell free logarithm

prop:interacting-one-cell (QED3.tex 31a47c5 l.18195–18202): `N₀ = e^{ℓ₀}` on the printed disc at
the probe placed in each cell, with the free ratio of eq:response-free-ratio, and `ℓ₀` the same at
every cell and at every lattice placement of the probe, for the antiperiodic fermions (l.948–949).
The two theorems joined are proved at their own existential constants; the joined statement takes
the smaller ceiling and the larger `𝒮` and cube threshold.

* `exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement`

## References

* QED3.tex 31a47c5: l.948–949, l.15886–15890, l.17133–17159, l.18186–18202, l.18235–18238.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **`N₀(t) = e^{ℓ₀(t)}` at every cell, with `ℓ₀` independent of the cell and of the lattice
placement** (QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log
l.18195–18200 and the independence of `c` and of the placement l.18200–18202, at `θ = 0`), ONE
statement, an APPLICATION of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` at every cell and of
`exists_chargeCeiling_oneCellFreeLog_cell_placement_eq`. SAID FIRST: (1) the
constants are by existence: one exponent `a'`, the ceiling `ē₀` the smaller of the two ceilings,
`𝒮` and the cube threshold `M₀` the larger of the two; l.18190 is a hypothesis at that `𝒮`, not at
the calibrated `𝒮` of l.17440. Each clause is monotone in the constants, and this is where the
combination uses it: `q_j ≤ ē₀` at the minimum, `M₀ ≤ L^m` at the maximum, and l.18190 at the
larger `𝒮` gives it at each of the two (`1328 𝒮²` increases for `𝒮 ≥ 0`). (2) The character:
`e^{i q_0 α_0{ν}} = -1` in every direction (antiperiodic fermions at the fine level, l.948–949) is
a hypothesis, beside `χ² = 1` below `k`. (3) The placement class: the second placement is `v + η w`
with `w ∈ ℤ³`, only `v` under the cube condition (no `v ∈ ηℤ³`); two placements under the cube
condition whose difference is not in `ηℤ³` are not covered. STATEMENT: with `N₀(c)` the free ratio
of eq:response-free-ratio of the probe placed in the cell `c` and `ℓ₀` a function of the real stop
probe, on `|t| < t_x^+ = e_*^{3ε}/(√h C_β)`, `C_β = 2 √h (1 + h + 3h²) B`: for every cell `c`,
`ℓ₀(ĉ_c)` is analytic and `N₀(c)(t) = e^{ℓ₀(ĉ_0)(t)}`; `ℓ₀(ĉ_c) = ℓ₀(ĉ_{c'})`; and
`ℓ₀(ĉ'_{c'}) = ℓ₀(ĉ_c)` for the copies `ĉ'` placed at `v + η w`. NOT stated: the bounds
l.18204–18208, `w_c`. BINDER ORDER: that of the first theorem without the cell, the character
hypothesis after `χ² = 1`, the probe a family over the cells. -/
theorem exists_chargeCeiling_freeRatio_eq_exp_oneCellFreeLog_cell_placement {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      ∀ hlev : (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le k))) (Equiv.refl (Fin 3))
                    (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
              linkPhaseC (q 0)
                (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b)
            i + (depthMass L mbar K : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (depthMass L mbar K : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ c : Fin 3 → ℕ,
      AnalyticOnNhd ℂ (ℓ₀ (ĉ c))
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        N₀ c t = Complex.exp (ℓ₀ (ĉ 0) t)) ∧
    (∀ c c' : Fin 3 → ℕ,
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
    ∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c c' : Fin 3 → ℕ,
        ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
          ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t := by
  obtain ⟨a', ha', ē₁, hē₁, 𝒮₁, h𝒮₁, M₁, HP⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp hρ hρ1 L hL hL5 hε hε2
      hαh0 hαh1
  obtain ⟨ē₂, hē₂, 𝒮₂, h𝒮₂, M₂, HI⟩ :=
    exists_chargeCeiling_oneCellFreeLog_cell_placement_eq hρ hρ1 L hL hL5 hε hε2
  refine ⟨a', ha', min ē₁ ē₂, lt_min hē₁ hē₂, max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _),
    max M₁ M₂, fun m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ hanti β z η r B
      hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm hcond ↦ ?_⟩
  intro N₀ mj ej μ qc αc ℓ₀
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have hg : 0 ≤ 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) := by
    have h1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL1.le)
    exact mul_nonneg zero_le_two
      (add_nonneg (inv_nonneg.2 (by linarith)) (div_nonneg (by norm_num) hμm0.le))
  have hcond' : ∀ 𝒮' : ℝ, 0 ≤ 𝒮' → 𝒮' ≤ max 𝒮₁ 𝒮₂ →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮' ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 := by
    intro 𝒮' h0 h𝒮'
    refine le_trans ?_ hcond
    have hp2 : 𝒮' ^ 2 ≤ (max 𝒮₁ 𝒮₂) ^ 2 := pow_le_pow_left₀ h0 h𝒮' 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hg)
      (Real.rpow_nonneg hes0.le _)
  have HI' := HI m T K k hLM hodd h4 ((le_max_right _ _).trans hM₀) hk hlev mbar hm q αχ
    (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _)⟩) hq hα hχ hanti β z η r B
    hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm
    (hcond' 𝒮₂ (by linarith) (le_max_right _ _))
  have HP' := fun c : Fin 3 → ℕ ↦ HP m T K k hLM hodd h4 hthr ((le_max_left _ _).trans hM₀) hk
    hlev mbar hm q αχ (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_left _ _)⟩) hq hα hχ
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e he hes1 hes hah (ĉ c) (hĉ c) μm hμm0
    hμm (hcond' 𝒮₁ (by linarith) (le_max_left _ _))
  refine ⟨fun c ↦ ⟨(HP' c).1, fun t ht ↦ ((HP' c).2 t ht).trans
    (congrArg Complex.exp (HI'.1 c 0 t ht))⟩, HI'.1, HI'.2⟩

end AbelianGauge
