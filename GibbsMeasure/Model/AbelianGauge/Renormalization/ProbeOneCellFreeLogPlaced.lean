/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioPlaced
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogCell

/-!
# The one-cell free logarithm at the placed probe: analytic, `N₀ = e^{ℓ₀}`, even, real, even cells

QED3.tex 31a47c5 prop:interacting-one-cell l.18195–18202: "The free ratio `N_0` has the logarithm
`ℓ_0(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`, `N_0(t) = e^{ℓ_0(t)}`, analytic on `|t| < t_x^+`. It is
independent of `c` and of the admitted placement, is even and real on the real axis", at the probe
placed in the cell (l.17155–17159), in an existential frame, WITHOUT the independence at the cells
with an odd index and of the placement.

* `exists_chargeCeiling_oneCellFreeLog_analytic_exp_even_real_twoMulCell`: for every cell, `ℓ₀`
  analytic on the printed disc, `N₀ = e^{ℓ₀}` there, `ℓ₀` even and real on the real axis; and `ℓ₀`
  the same at every two even cells; one statement.

## References

* QED3.tex 31a47c5: l.15886–15890, l.17133–17138, l.17155–17159, l.17309, l.17440,
  l.18186–18202, l.18343–18352.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **QED3.tex 31a47c5 prop:interacting-one-cell l.18195–18202 at the placed probe WITHOUT the
independence at odd cells and of the placement: `ℓ₀` is analytic on the printed disc,
`N₀(t) = e^{ℓ₀(t)}` there, `ℓ₀` is even, real on the real axis and the same at every two even
cells**, in an existential frame, ONE statement, a THEOREM. SAID FIRST, WHAT IS MISSING AND WHAT IS
WEAKER THAN THE PRINT: "independent of `c` and of the admitted placement" (l.18200–18201) is stated
only for the cells `c ∈ 2ℕ³` at one admitted placement; the cells with an odd index and a second
placement are not covered (that statement is not on the carrier; in the print it goes through `N₀`
and the determinant translation and reflection symmetries, l.18350–18352); the first clause of
eq:interacting-one-cell-conditions (l.18190) is a hypothesis at this statement's own `𝒮 ≥ 1`,
bound existentially after `(ρ, L, ε, α_h)` with one exponent `a'`, one ceiling `ē₀` and one
threshold `M₀`, not at the print's calibrated `𝒮 = C^F (24/γ^F)³` (l.17440), and `g_1` is taken at
any lower mass `0 < μ₋ ≤ L^k m` (print `μ₋ = L⁻³`, l.17309). NOT STATED: eq:interacting-P-probe-gain
(l.18204–18206), eq:interacting-free-log-bound (l.18207), `w_c` (l.18210–18216). NOT USED among
l.18186–18194: the conditions l.18080–18086, `r_* > 31L+16`, `B_0 ≤ 1/4`, `τ_s ≥ 1` and
`52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}`. THE FRAME AND THE DATA are those of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` (its docstring lists
them), with the cell moved into the conclusion. THE PLACEMENT: one vector `v` of `ProbeSpace` (the
print's `v ∈ ηℤ³` is not required), admitted in the sense that every point within `r + 2` of
`z + v` lies in `[ℓ_c/8, 7ℓ_c/8]³` with `ℓ_c = p η/2`, for the print's
`v + Q_β ⊂ [ℓ_c/8, 7ℓ_c/8]³` (eq:interacting-admitted-placement, l.17133–17138); the condition
does not involve the cell. THE PROBES: the family `ĉ_c = e⁻¹ L^{-k/2} â_c` over all cells `c`
(eq:interacting-marked-connections, l.17155–17159); `N₀(c)` and `ℓ₀(c)` are the objects of that
statement at the cell `c`. CONCLUSION: for every cell `c`, `ℓ₀(c)` is analytic on `|t| < t_x^+`,
`N₀(c)(t) = exp ℓ₀(c)(t)` there, `ℓ₀(c)(-t) = ℓ₀(c)(t)` for every complex `t` and `ℓ₀(c)(t)` is
real for real `t`; and `ℓ₀(2c)(t) = ℓ₀(2c')(t)` for every two cells `c`, `c'` and every complex
`t`. Proof: the identity and the analyticity from that statement at each cell; evenness and
reality term by term (`oneCellFreeLog_neg_eq_and_conj_ofReal_eq`, its premise `χ² = 1` at the
coarse character derived from `q_k α_k = q_{k-1} α_{k-1}` and `χ² = 1` at `k - 1`); the even
cells by block translation (`oneCellFreeLog_succ_twoMulCell` at the level `k = k' + 1`); not
through `N₀` as l.18343–18352. BINDER ORDER: that of the statement it extends, with `p v` before
`hp`, no cell, and `ĉ` a family over the cells. -/
theorem exists_chargeCeiling_oneCellFreeLog_analytic_exp_even_real_twoMulCell {ρ : ℝ}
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
    let ℓ₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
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
          k X (fun l ↦ t * (ĉ c l : ℂ))) +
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
              (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) +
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
    (∀ c : Fin 3 → ℕ, AnalyticOnNhd ℂ (ℓ₀ c)
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))))) ∧
      (∀ c : Fin 3 → ℕ,
        ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
          N₀ c t = Complex.exp (ℓ₀ c t)) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ℓ₀ c (-t) = ℓ₀ c t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℝ), starRingEnd ℂ (ℓ₀ c t) = ℓ₀ c t) ∧
      ∀ (c c' : Fin 3 → ℕ) (t : ℂ), ℓ₀ (fun i ↦ 2 * c i) t = ℓ₀ (fun i ↦ 2 * c' i) t := by
  obtain ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp hρ hρ1 L hL hL5 hε hε2
      hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, fun m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ
    hq0 hq hα hχ β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpl h e he hes1 hes hah ĉ hĉ μm
    hμm0 hμm hcond ↦ ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro N₀ mj ej μ qc αc ℓ₀
  have HC := fun c : Fin 3 → ℕ ↦ H m T K (k' + 1) hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0
    hq hα hχ β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e he hes1 hes hah (ĉ c)
    (hĉ c) μm hμm0 hμm hcond
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hχk : ∀ I, Complex.exp (Complex.I * qc * αc I) ^ 2 = 1 := by
    intro I
    have hqa : qc * αc I = q k' * αχ k' I := by
      have h1 : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
        rw [← Real.rpow_add hL0]
        norm_num
      change q (k' + 1) * αχ (k' + 1) I = q k' * αχ k' I
      rw [hq k' (Nat.lt_succ_self k'), hα k' (Nat.lt_succ_self k'), Pi.smul_apply, smul_eq_mul]
      calc (L : ℝ) ^ (1 / 2 : ℝ) * q k' * ((L : ℝ) ^ (-(1 / 2) : ℝ) * αχ k' I)
          = ((L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (-(1 / 2) : ℝ)) * (q k' * αχ k' I) := by ring
        _ = q k' * αχ k' I := by rw [h1, one_mul]
    have h3 := hχ k' (Nat.lt_succ_self k') I
    rw [mul_assoc, ← Complex.ofReal_mul, hqa, Complex.ofReal_mul, ← mul_assoc]
    exact h3
  have HE := fun c : Fin 3 → ℕ ↦ oneCellFreeLog_neg_eq_and_conj_ofReal_eq ρ L m T K (k' + 1) mj
    ej αχ μ qc αc (ĉ c) hχk
  have HI := oneCellFreeLog_succ_twoMulCell ρ L m T K hL hL5 hLM hodd h4 k' hlev mj ej αχ hχ μ qc
    αc hp η v β (e⁻¹ * (√((L ^ (k' + 1) : ℕ) : ℝ))⁻¹) ĉ hĉ
  exact ⟨fun c ↦ (HC c).1, fun c ↦ (HC c).2, fun c t ↦ (HE c).1 t, fun c t ↦ (HE c).2 t,
    fun c c' t ↦ (HI c t).trans (HI c' t).symm⟩

end AbelianGauge
