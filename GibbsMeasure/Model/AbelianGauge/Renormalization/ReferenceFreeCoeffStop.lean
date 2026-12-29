/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioPlaced
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeRatioSeam
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# The free coefficients of the reference torus are the jets of the stop free logarithm

QED3.tex 31a47c5 eq:interacting-reference-error (l.17907–17913) takes `c_m = N_0^{(m)}(0)`, and
prop:interacting-one-cell (eq:interacting-one-cell-free-log, l.18195–18200) writes `N_0 = e^{ℓ_0}`
on the disc of radius `t_x^+`, `ℓ_0` the free logarithm at the stop. So the reference coefficients
`referenceFreeCoeff` are the derivatives at `0` of `e^{ℓ_0}`, the coefficients that the reference
error at the stop takes as `c_0 = (e^{ℓ_0(ĉ_{c₁})})^{(m)}(0)`.

* `ofReal_referenceFreeCoeff_eq_iteratedDeriv_cexp`: if the free ratio in the seam form of
  eq:response-free-ratio (l.15886–15890) equals `e^{ℓ}` on a disc about `0`, the reference
  coefficients are the derivatives of `e^{ℓ}` at `0`.
* `exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_oneCellFreeLog`: the same at
  the stop of the levels of prop:interacting-one-cell, with `ℓ = ℓ_0` the free logarithm of the
  base cell at the stop.

## References

* QED3.tex 31a47c5: l.948–949, l.15886–15890, l.17907–17913, l.18003–18007, l.18195–18200.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain ChamberDirac

/-- **The reference coefficients are the derivatives of `e^{ℓ}`** (QED3.tex 31a47c5
eq:response-free-ratio l.15886–15890 with the antiperiodic fermions carried by the seam,
l.948–949; `c_m = N_0^{(m)}(0)`, l.17911): on `(ℤ/T)³` with balanced nonnegative weights `W`,
`ρ ≥ 0`, lattice mass `m_0 = m̄ η > 0`, an antiperiodic character `e^{i q α(I)} = -1` and a function
`ℓ` with `N_0(t) = e^{ℓ(t)}` on a disc `|t| < R` about `0`, `N_0` the free ratio
`det(∑ᵢ Δᵢ[e^{itB} e^{iqA_χ}] + m_0)/det(∑ᵢ Δᵢ[e^{iqA_χ}] + m_0)` of the connection
`B = √η â_0` of the base cell: `c_k = referenceFreeCoeff … k = (e^{ℓ})^{(k)}(0)`. -/
theorem ofReal_referenceFreeCoeff_eq_iteratedDeriv_cexp {T p : ℕ} [NeZero T] {W : Fin 4 → ℝ}
    (hW : ∀ r : SignedPerm (Fin 3), ∑ i, W i • bondDirection r i = 0) (hW0 : ∀ i, 0 ≤ W i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {mbar η m₀ : ℝ} (hm : mbar * η = m₀) (hm₀ : 0 < m₀) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) {q : ℝ} {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hα : ∀ I, Complex.exp (Complex.I * q * α I) = -1) {ℓ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hN : ∀ t ∈ Metric.ball (0 : ℂ) R,
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma W ρ
          (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource (fun _ ↦ T) η
            (referenceCellForm p η v β 0) b : ℝ) : ℂ))) *
            linkPhaseC q (chamberSeamField T α) b) i + (m₀ : ℂ) • 1).det /
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma W ρ
          (linkPhaseC q (chamberSeamField T α)) i + (m₀ : ℂ) • 1).det = Complex.exp (ℓ t))
    (k : ℕ) :
    (referenceFreeCoeff T p W ρ mbar η v β k : ℂ) =
      iteratedDeriv k (fun s ↦ Complex.exp (ℓ s)) 0 := by
  subst hm
  rw [referenceFreeCoeff, ofReal_freeResponseCoeff _ hρ hW0 hm₀ k]
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with t ht
  rw [chamberFreeRatio_cubicBackground_eq_div hW ρ (mbar * η) hα _ t]
  exact hN t ht

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` (its constants, its
frame and its probe data); the base cell `c = 0`; the character at level `0` antiperiodic,
`e^{i q_0 α_0} = -1` (l.948–949), in place of its square; the reference torus is the level-zero
torus (`n` its side) and the free mass `m_ref` of the reference coefficients is given by
`m_ref η = μ̂_K`, a closed condition here: the print fixes only the free mass `m = m̄ η`
(l.15887); that it is the carrier's depth mass `μ̂_K` is this condition.
**The reference coefficients are the jets of the stop free logarithm** (QED3.tex 31a47c5
`c_m = N_0^{(m)}(0)` l.17911 with eq:interacting-one-cell-free-log l.18195–18200), a THEOREM:
no premise is another statement's conclusion. CONCLUSION: for every `d`,
`referenceFreeCoeff n p W ρ m_ref η v β d = (e^{ℓ_0})^{(d)}(0)`, `W = (6, 6√2, 6√2, 6)`, `ℓ_0` the
free logarithm of the base cell at the stop `k` (the object of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`). Proof: that statement
gives `N_0 = e^{ℓ_0}` on its disc; `ofReal_referenceFreeCoeff_eq_iteratedDeriv_cexp` at the
level-zero torus (the source read through `periodizedSource_equivCubicalCell_congr_siteCast`).
BINDER ORDER: as that statement without the cell `c` and without `N_0`, then the antiperiodic
character at level `0`, `n`, `m_ref`, the `let`s and `d`. -/
theorem exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_oneCellFreeLog {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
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
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
      (∀ I, Complex.exp (Complex.I * q 0 * αχ 0 I) = -1) →
      ∀ (n : ℕ) [NeZero n], L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) = n →
      ∀ mref : ℝ, mref * η = depthMass L mbar K →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : ℂ → ℂ := fun t ↦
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
          k X (fun l ↦ t * (ĉ l : ℂ))) +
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
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) +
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
    ∀ dd : ℕ, (referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mref η v β dd : ℂ) =
      iteratedDeriv dd (fun s ↦ Complex.exp (ℓ₀ s)) 0 := by
  obtain ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp hρ hρ1 L hL hL5 hε hε2
      hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, ?_⟩
  intro m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ β z η r B hη hη1 hr hB hβ
    hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm hcond hχ0 n _ hn mref hmref mj ej μ
    qc αc ℓ₀ dd
  have HP := H m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ β z η r B hη hη1 hr
    hB hβ hβz hB₁ hB₂ p v 0 hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm hcond
  dsimp only at HP
  obtain ⟨-, hN⟩ := HP
  subst hn
  have hL1 : 1 < L := by omega
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hh0 : 0 < h := lt_of_lt_of_le (mul_pos hη hLk) hah
  have hqk : 0 < q k := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 (mul_pos hη hLk))
  have hC : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B :=
    mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh0))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh0) (by positivity))) hB
  exact ofReal_referenceFreeCoeff_eq_iteratedDeriv_cexp sum_smul_bondDirection_standard
    (fun i ↦ (standardWeights_pos i).le) hρ.le hmref (depthMass_pos hL1 hm K) v β hχ0
    (div_pos (Real.rpow_pos_of_pos hqk _) (mul_pos (Real.sqrt_pos.2 hh0) hC))
    (fun t ht ↦ by
      have hP := hN t ht
      simp only [periodizedSource_equivCubicalCell_congr_siteCast] at hP
      exact hP) dd

end AbelianGauge
