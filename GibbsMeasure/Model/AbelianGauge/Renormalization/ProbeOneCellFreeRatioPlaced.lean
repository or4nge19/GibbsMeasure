/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatio
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLogDisc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeFlowMass

/-!
# The free ratio of one cell at the placed probe: its logarithm and its analyticity

QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log (l.18195–18200):
"The free ratio `N_0` has the logarithm `ℓ_0(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`,
`N_0(t) = e^{ℓ_0(t)}`, analytic on `|t| < t_x^+`", at the probe placed in the cell
(eq:interacting-marked-connections l.17155–17159), with `N_0` the free ratio of
eq:response-free-ratio (l.15886–15890), at `θ = 0`.

* `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`: `ℓ₀` is analytic on
  the printed disc and `N₀(t) = exp ℓ₀(t)` there, one statement.

## References

* QED3.tex 31a47c5: l.15886–15890, l.17095–17111, l.17155–17159, l.17253–17255, l.17309,
  l.17440, l.17919–17934, l.18003–18007, l.18080–18086, l.18185–18200.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **`ℓ₀` is analytic on the printed disc and `N₀(t) = e^{ℓ₀(t)}` there, at the probe placed in
the cell and with `N₀` the free ratio of eq:response-free-ratio** (QED3.tex 31a47c5
prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18200, at `θ = 0`), ONE
statement, a THEOREM. SAID FIRST, THE CONDITION AT THE CARRIER'S CONSTANT: the first clause of
eq:interacting-one-cell-conditions (l.18190, `2 g_1 C_K' e_*^{2ε} ≤ 1/2`, `C_K' = 1328 𝒮²`,
`g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`) is a hypothesis at this statement's own `𝒮 ≥ 1` (the larger of the
terminal constants of the two statements joined), NOT at the print's calibrated
`𝒮 = C^F (24/γ^F)³` (l.17440), and at any lower mass `0 < μ₋ ≤ L^k m` (the print: `μ₋ = L⁻³`,
l.17309); it is the print's clause only if this `𝒮` is at most the print's, which is not shown.
NOT USED among l.18186–18194: eq:interacting-factor-conditions (l.18080–18084),
eq:interacting-small-complex-mass (l.18086), `r_* > 31L+16` (l.18188), `B_0 ≤ 1/4`, `τ_s ≥ 1`
and `52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}` (l.18191–18193). FURTHER HYPOTHESES BEYOND THE PRINT: one
exponent `a' ≥ 0`, one ceiling `ē₀`, one `𝒮` and one threshold `M₀` after `(ρ, L, ε, α_h)`;
odd `L ≥ 5`, `0 < ε ≤ 1/2` (print `ε < 1/3`, l.17941), `0 < α_h < 1`; `L ∣ M = L^m`, `M/L`
odd, `4L < M`, the fermion threshold and `M₀ ≤ M`; the level data (`j + 1 ≤ K`,
`m + 2 ≤ T + (K - (j+1))` below `k`, `k ≥ 1`); the charges `0 < q_j ≤ ē₀` with
`q_{j+1} = L^{1/2} q_j` and the characters `α_{j+1} = L^{-1/2} α_j` with
`exp(i q_j α_j)² = 1` below `k`; the stop charge `e_* := q_k ≤ 1` with `e_* = e √(η L^k)`
(l.17099 at `k_*`) and `η L^k ≤ h`; the mass `m = μ̂_K` (`depthMass`; `m = m̄ η`, l.15887) at
every level, the coarse mass `L^k m`, the coarse charge `e_*` and character `α_k`; the base is
the seam `A_χ` (the print's zero connection). THE PLACED PROBE: `β` smooth with support in
`‖y - z‖ ≤ r` and first and second partials at most `B > 0`, `0 < η ≤ 1`, `n = L p`, the
placement condition of `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam`, and
`ĉ = e⁻¹ L^{-k/2} â_c` with `â_c` the periodized source of `referenceCellForm p η v β c`
(eq:interacting-marked-connections l.17155–17159); the radius is `t_x^+ = e_*^{3ε}/(√h C_β)`
(l.17923) at the constant `C_β = 2 √h (1 + h + 3h²) B` of the stop clauses (l.17253–17255).
THE FREE RATIO: `N₀(t) = det(D[B_t] + m)/det(D[0] + m)` on the level-zero torus, the link phases
of `D[B_t]` being `e^{i t √η â_c}` (read on the stop torus) times the seam phases
`e^{i q_0 A_χ}`: eq:response-free-ratio (l.15886–15890) with `B_t = t √η â_c`
(l.18003–18007: "`q a(t) = √η ∑_c t_c â_c`. For a single cell this is precisely the phase
connection `B_t`") and the zero connection read as the seam. CONCLUSION: `ℓ₀` is analytic on
`|t| < t_x^+` and `N₀(t) = exp ℓ₀(t)` there, `ℓ₀` the object of
`oneCellFreeLog_neg_eq_and_conj_ofReal_eq`. NOT stated: the independence of `c` and of the
placement, evenness and reality (other statements), the bounds l.18204–18208, `w_c`; no statement
applies this one at a datum. Proof: `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam`
and `exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball` at one datum (the ceiling
the minimum, `𝒮` and the threshold the maxima), the stop clauses at the placed probe, and the
phases of the level-zero member of the family. BINDER ORDER: `ρ, L, ε, α_h`; `∃ a', ē₀, 𝒮, M₀`;
`m T K k` with the conditions on `M`; `hlev`; `m̄`; `q α_χ`; `β z η r B`; `p v c`; `h e`; `ĉ`;
`μ₋`; l.18190; the `let`s; the conclusion. -/
theorem exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp {ρ : ℝ}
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
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let N₀ : ℂ → ℂ := fun t ↦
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
    AnalyticOnNhd ℂ ℓ₀
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        N₀ t = Complex.exp (ℓ₀ t) := by
  obtain ⟨a', ha', ē₁, hē₁, 𝒮₁, h𝒮₁, M₁, HA⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam hρ hρ1 L hL hL5 hε
      (hε2.trans (by norm_num)) hαh0 hαh1
  obtain ⟨ē₂, hē₂, 𝒮₂, h𝒮₂, M₂, HN⟩ :=
    exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball hρ hρ1 L hL hL5 hε hε2
  refine ⟨a', ha', min ē₁ ē₂, lt_min hē₁ hē₂, max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _),
    max M₁ M₂, fun m T K k hLM hodd h4 hthr hM₀ hk hlev mbar hm q αχ hq0 hq hα hχ β z η r B hη hη1
      hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e he hes1 hes hah ĉ hĉ μm hμm0 hμm hcond ↦ ?_⟩
  intro N₀ mj ej μ qc αc ℓ₀
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hN
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη hLk) hah
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have hesh : q k ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le
  have hej : ∀ n, n ≤ k → q (k - n) * (L : ℝ) ^ ((n : ℝ) / 2) = q k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := hq (k - (n + 1)) (by omega)
      rw [show k - (n + 1) + 1 = k - n by omega] at h1
      rw [← ih (by omega), h1, Nat.cast_succ, add_div, Real.rpow_add hL0]
      ring
  have hej' : ∀ j < k, q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = q k := fun j hj ↦ by
    have h1 := hej (k - j) (Nat.sub_le k j)
    rwa [Nat.sub_sub_self hj.le] at h1
  have he₀ : q 0 * (L : ℝ) ^ ((k : ℝ) / 2) = q k := by
    have h1 := hej k le_rfl
    rwa [Nat.sub_self] at h1
  have hkK : k ≤ K := by
    have := (hlev (k - 1) (by omega)).1
    omega
  have hK2 : 2 ≤ chamberFlowSide L m T K k := by
    have h1 := hlev (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    unfold chamberFlowSide
    calc 2 ≤ L ^ 1 := by rw [pow_one]; omega
      _ ≤ L ^ (T + (K - k) - m - 1) := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  have hm0 : 0 < depthMass L mbar K := depthMass_pos hL1 hm K
  have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
  have hm1 : ∀ j, j ≤ k → (L : ℝ) ^ j * depthMass L mbar K ≤ 1 := by
    intro j hj
    have h1 := depthMass_le_one_div_pow_of_le hL1 hm (hj.trans hkK)
    rw [Nat.cast_pow] at h1
    calc (L : ℝ) ^ j * depthMass L mbar K ≤ (L : ℝ) ^ j * (1 / (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hL0.le j)
      _ = 1 := by field_simp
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
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B := by
    have := Real.sqrt_pos.2 hh
    positivity
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hpl)).1
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he hN hB hβ
    hβz hB₁ hB₂ hsep hah p v c ĉ hĉ).2.2.2
  refine ⟨HA m T K k hLM hodd h4 hthr hlev mbar hm q αχ
    (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_left _ _), hχ j hj⟩) β z η r B hη hη1
    hr hB hβ hβz hB₁ hB₂ p v c hp hpl h e (q k) he hes0 hes1 hesh hah hej' ĉ hĉ hk
    ((le_max_left _ _).trans hM₀) hK2 ((L : ℝ) ^ k * depthMass L mbar K) μm hμm0 hμm
    (hm1 k le_rfl) (q k) (αχ k) (abs_of_pos hes0).le
    (hcond' 𝒮₁ (by linarith) (le_max_left _ _)), fun t ht ↦ ?_⟩
  have h0k : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) :=
    pow_mul_chamberFlowSide_eq L m T K hlev (Nat.zero_le k)
  have hsN : √((L ^ k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hLk).ne'
  have he0 : e ≠ 0 := he.ne'
  have hval : ∀ l : LatticeLink
      (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3),
      ((q 0 : ℝ) : ℂ) * (if hN : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - ((0 : ℕ) : ℝ)) / 2) : ℝ) : ℂ) *
          (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0) = t * ((√η * periodizedSource
          (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
            (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3)) l)) : ℝ) : ℂ) := by
    intro l
    rw [dite_eq_left h0k]
    have key0 : q 0 * ((L : ℝ) ^ (((k : ℝ) - ((0 : ℕ) : ℝ)) / 2) *
        ĉ (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3)) l)) =
        √η * periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
            (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3)) l)) := by
      rw [Nat.cast_zero, sub_zero, ← mul_assoc, he₀, hĉ, hes, Real.sqrt_mul hη.le]
      field_simp
    rw [← key0]
    push_cast
    ring
  have hph : linkPhaseC (q 0) ((fun l : LatticeLink
        (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3) ↦
      if hN : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - ((0 : ℕ) : ℝ)) / 2) : ℝ) : ℂ) *
          (t * (ĉ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0) +
      chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) =
      fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
          (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
            (LatticeLink.congr (siteCast h0k) (Equiv.refl (Fin 3))
              (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
        linkPhaseC (q 0)
          (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b := by
    funext b
    rw [linkPhaseC_add_chamberSeamField]
    congr 1
    simp only [linkPhaseC]
    rw [mul_assoc, hval]
  have key := HN m T K hLM hodd h4 ((le_max_right _ _).trans hM₀) q (depthMass L mbar K) αχ k hk
    hlev (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _)⟩) hq hα hχ hm0 hm1 μm
    hμm0 hμm e h (2 * √h * (1 + h + 3 * h ^ 2) * B) hh hCβ hes1 hesh ĉ hcl
    (hcond' 𝒮₂ (by linarith) (le_max_right _ _)) t ht
  have e2 := congrArg (fun Φ : CubicalCell
      (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3) 1 → ℂ ↦
      (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ Φ i + (depthMass L mbar K : ℂ) • 1).det /
        (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC (q 0)
            (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
          (depthMass L mbar K : ℂ) • 1).det) hph
  exact e2.symm.trans key

end AbelianGauge
