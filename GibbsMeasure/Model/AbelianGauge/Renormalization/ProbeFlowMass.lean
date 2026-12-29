/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScale

/-!
# The determinant input at the mass of the flow

The determinant input eq:interacting-determinant-input (QED3.tex 31a47c5 l.17951–17955) is the
function `E_j^d` of `prop:local-determinant-expansion` (l.8280–8296), proved in the subsection
that opens "Throughout this subsection the mass satisfies `0 < μ ≤ 1`, the range of the
renormalization data" (l.7446–7447): its mass is POSITIVE. Along the flow it is the reference mass
`μ_j = m̄ a_j` (eq:rgfl-physical-scales l.13341), `0 < μ_j ≤ μ_* ≤ m̄ h ≤ 1` (l.13416); "`μ_j =
m̄ a_j` is the positive reference mass and `m_j` the mass interaction" (l.21962–21963). The tuned
masses `m_j` (`|m_j| ≤ e_j^{3/4-8ε}/8`, l.13757) are the bare mass coupling `-m ⟨ψ̄, ψ⟩` of the
interaction (eq:rg-step-interaction-action l.10636–10639; "the bare mass coupling is treated
separately", l.17312–17313) and do not enter the determinant activity `E_j^det` of
eq:rgfl-activity-recursion (l.13533–13535). At the carrier's fine mesh the reference mass of
every level is `μ_j L^{-j} = m̄ η = μ̂_K` (`depthMass`), the mass the tuned flow passes to
`chamberDeterminantTerm` (`chamberFlowStep`); the carrier's inputs ask `0 ≤ m ≤ L^{-k}`, which
this mass satisfies at every level `k ≤ K`.

* `depthMass_le_one_div_pow_of_le`: `μ̂_K ≤ L^{-j}` for `j ≤ K`.
* `exists_chargeCeiling_norm_chamberDeterminantTerm_depthMass_le`: the input at the flow mass.
* `exists_chargeCeiling_differentiableAt_chamberDeterminantTerm_depthMass`: the complex
  differentiability of `E^d_k(X, ·)` at the flow mass.
* `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_depthMass`: the analyticity in the
  mark of the determinant part of the one-cell logarithm at the flow mass.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

section FlowMass

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod SimpleGraph AffineSignedPerm
open scoped Kronecker

/-- **The reference mass of the flow at the fine mesh is at most `L^{-j}` at every level `j ≤ K`**
(QED3.tex 31a47c5 eq:rgfl-physical-scales l.13341, eq:rgfl-scale-ranges l.13416:
`μ_j = m̄ a_j ≤ m̄ h ≤ 1` with `a_j = L^{j-N}`; at the fine mesh `μ_j L^{-j} = m̄ η = μ̂_K`): for
`m̄ > 0` and `j ≤ K`, `μ̂_K = m̄ h L^{-K} ≤ L^{-K} ≤ 1 / L^j`. -/
theorem depthMass_le_one_div_pow_of_le {L : ℕ} (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar)
    {K j : ℕ} (hj : j ≤ K) : depthMass L mbar K ≤ 1 / ((L ^ j : ℕ) : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hinv : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)
  calc depthMass L mbar K ≤ (L : ℝ)⁻¹ ^ K := (depthMass_bounds hL hm K).2
    _ ≤ (L : ℝ)⁻¹ ^ j := pow_le_pow_of_le_one (inv_nonneg.2 hL0.le) hinv hj
    _ = 1 / ((L ^ j : ℕ) : ℝ) := by rw [inv_pow, one_div, Nat.cast_pow]

/-- **eq:interacting-determinant-input at the reference mass of the flow** (QED3.tex 31a47c5
l.17951–17955 at the mass `μ_k = m̄ a_k` of eq:rgfl-physical-scales l.13341, `0 < μ_k ≤ 1`
l.13416, the range `0 < μ ≤ 1` of prop:local-determinant-expansion l.7446–7447), a THEOREM.
WEAKER than the print, said first: as `exists_chargeCeiling_norm_chamberDeterminantTerm_le` (real
characters; the carrier's cornered convention; `C_d = determinantCalibConst C^F C_P^ph γ_w M`
above the carrier's bound; the existential `(γ_d, a')`), whose
mass hypotheses `0 ≤ m ≤ L^{-k}` are discharged at `m = μ̂_K = m̄ h L^{-K}` (`depthMass`) for
every `m̄ > 0` and `k ≤ K`. The mass is the reference mass of the level, not the tuned bare
coupling `m_k`, which the print keeps in the interaction (l.10636–10639, l.13533–13535,
l.21962–21963). BINDER ORDER: as `exists_chargeCeiling_norm_chamberDeterminantTerm_le`, with
`∀ k K, k ≤ K → ∀ m̄ > 0` in the place of `∀ k m, 0 ≤ m → m ≤ L^{-k}`: `γ_d`, `a'` and `ē₀` do
not depend on `m̄`, `K` or the level; the rate `κ` before the ceiling `ē₀` is the print's order
(l.20877–20880, l.21146–21148). -/
theorem exists_chargeCeiling_norm_chamberDeterminantTerm_depthMass_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * κw) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k K : ℕ), k ≤ K → ∀ mbar : ℝ, 0 < mbar →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (e ^ (-1 + ε)) A →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ‖chamberDeterminantTerm ρ L M K' k (depthMass L mbar K) e αχ X A‖ ≤
        determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * Polymer.size (L * K') X)) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_norm_chamberDeterminantTerm_le hρ hρ1 L hL hL1 hε hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ κw hκw
  exact ⟨ē₀, hē₀, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13 k K hkK mbar hm e
    he he₀ A hA αχ hχ X hX ↦ H CF CPph γw hγw hCF M K' hLM hoddM h4 hthr hoddK h13 k
      (depthMass L mbar K) (depthMass_pos hL1 hm K).le (depthMass_le_one_div_pow_of_le hL1 hm hkK)
      e he he₀ A hA αχ hχ X hX⟩

/-- **The complex differentiability of `E^d_k(X, ·)` at the reference mass of the flow**
(QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8280–8287 at the mass `μ_k = m̄ a_k` of
l.13341, l.13416), a THEOREM. WEAKER than the print, said first: as
`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm` (real characters, the carrier's
cornered convention, the existential `a'` and `ē₀`), whose mass hypotheses are discharged at
`μ̂_K` for every `m̄ > 0` and `k ≤ K`. BINDER ORDER: as that statement, with `∀ k K, k ≤ K →
∀ m̄ > 0` in the place of `∀ k m, 0 ≤ m → m ≤ L^{-k}`. -/
theorem exists_chargeCeiling_differentiableAt_chamberDeterminantTerm_depthMass {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k K : ℕ), k ≤ K → ∀ mbar : ℝ, 0 < mbar → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (e ^ (-1 + ε)) A →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      DifferentiableAt ℂ (chamberDeterminantTerm ρ L M K' k (depthMass L mbar K) e αχ X)
        A := by
  obtain ⟨a', ha', ē₀, hē₀, D⟩ :=
    exists_chargeCeiling_differentiableAt_chamberDeterminantTerm hρ hρ1 L hL hL5 hε hαh0 hαh1
  have hL1 : 1 < L := by omega
  exact ⟨a', ha', ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr hoddK h13 k K hkK mbar hm e he he₀ A hA
    αχ hχ X hX ↦ D M K' hLM hoddM h4 hthr hoddK h13 k (depthMass L mbar K)
      (depthMass_pos hL1 hm K).le (depthMass_le_one_div_pow_of_le hL1 hm hkK) e he he₀ A hA αχ hχ
      X hX⟩

end FlowMass

section FlowMassMark

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **T2 at the reference mass of the flow: the determinant part of the one-cell logarithm is
analytic in the mark** (QED3.tex 31a47c5 l.18198–18200 with l.17963–17969, at the masses
`μ_j = m̄ a_j` of l.13341, l.13416), a THEOREM. WEAKER than the print, said first: as
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul` (the determinant part only;
the radius any `ρ_x` with `ρ_x L^k |ĉ| ≤ rad_k`; real characters; the existential `a'`, `ē₀`), with
its mass hypotheses discharged at `m_j = μ̂_K` for `j < k` (from `j + 1 ≤ K`). IDENTIFICATION: along
the flow the per-level family `mj` of the stop forms is the one bare mass `mj j = depthMass L m̄ K`
at every level (l.13340–13341, l.13415–13416, l.21961–21964); this statement is that instance.
BINDER ORDER: as that statement, with `∀ m̄ > 0` in the place of `∀ m_j`: `a'` and `ē₀` do not
depend on `m̄`; the rate `κ` before the ceiling `ē₀` is the print's order (l.20877–20880,
l.21146–21148). -/
theorem exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_depthMass {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar → ∀ (ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ rad : ℕ → ℝ, (∀ j < k, rad j ≤ ej j ^ (-1 + ε) ∧ rad (j + 1) ≤ rad j) → 0 < rad k →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) (ρx : ℝ),
      (∀ l, ρx * (((L ^ k : ℕ) : ℝ) * |ĉ l|) ≤ rad k) →
      AnalyticOnNhd ℂ (fun t : ℂ ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
            (depthMass L mbar K) (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ)))
        (Metric.ball 0 ρx) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul hρ hρ1 L hL hL5 hε hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hlev mbar hm ej αχ hdata rad hrad hradk
    ĉ ρx hρx ↦ ?_⟩
  have hL1 : 1 < L := by omega
  have hd : ∀ j < k, 0 ≤ (fun _ : ℕ ↦ depthMass L mbar K) j ∧
      (fun _ : ℕ ↦ depthMass L mbar K) j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
      ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1 := fun j hj ↦
    ⟨(depthMass_pos hL1 hm K).le,
      depthMass_le_one_div_pow_of_le hL1 hm (Nat.le_of_succ_le (hlev j hj).1), (hdata j hj).1,
      (hdata j hj).2.1, (hdata j hj).2.2⟩
  exact H m T K k hLM hoddM h4 hthr hlev (fun _ ↦ depthMass L mbar K) ej αχ hd rad hrad hradk ĉ
    ρx hρx

end FlowMassMark

end AbelianGauge
