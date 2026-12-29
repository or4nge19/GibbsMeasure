/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberExternalQuotient
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The one-step determinant identity at an external connection

The determinant telescope of the reference response (QED3.tex 31a47c5
eq:interacting-determinant-telescope, proof l.18008–18020) iterates "the one-step identity
`det D_{j+1}(a^{[j+1]}) = b^{4 n_{j+1}} det D_j(a^{[j]}) / δZ_j(a^{[j]})`" (l.18010–18011,
eq:rg-step-determinant-normalization l.10514–10522 at the connection `a^{[j]} = (a^{[j+1]})_L`),
divided "by its zero-field version", with eq:local-determinant-quotient. The step data have
`b = 1` (`c_k = 1`, R/ChamberStepDeterminant), `δZ_k = det K_k`, and the print's antiperiodic zero
connection is the seam `A_χ` (Divergences DEF-W111-CHAR).

* `det_coarseOperatorC_step_eq_div`: at every level `k ≥ 1` and every external connection `𝒞'`
  of the output torus `(ℤ/L L^k N)³` where `F_∞` and `K_k` are invertible at
  `B = 𝒞'_L + A_χ`, the output operator at the charge `L^{1/2} q` and the character
  `L^{-1/2} α_χ` has `det D_{k+1}(𝒞' + A_{χ'}) = det D_k(B) / det K_k(B)`
  (`det_coarseOperatorC_succ_eq_div` at `B` with the transport `coarseOperatorC_step` at the zero
  photon field).
* `det_coarseOperatorC_step_seam_eq_div` (eq:rg-step-zero-normalization, the zero-field version):
  `det D_{k+1}(A_{χ'}) = det D_k(A_χ) / det K_k(A_χ)` for every real character, every charge and
  `μ > 0`, with no charge ceiling (prop:rg-step-real-inverses gives `F_∞` and `K_k` at the real
  connection `A_χ`). Route step A6 (`inv_det_coarseOperatorC_seam_eq`) is its inverse form.
* `div_eq_mul_div_of_eq_div`: the algebra of the division (l.18012–18020).
* `exists_chargeCeiling_det_div_det_eq_exp_mul_det_div_det_step` (**the one-step factor of the
  telescope at an external connection**, l.18012–18020): at the printed data, below one charge
  ceiling and above one cube threshold, at every level `k ≥ 1` and every `𝒞'` with
  `𝒞'_L + A_χ ∈ G̃_k`, `det D_k(𝒞'_L + A_χ) / det D_k(A_χ) =
  exp (∑_{X ∈ 𝒫_k} E_k^det(X, 𝒞'_L)) · det D_{k+1}(𝒞' + A_{χ'}) / det D_{k+1}(A_{χ'})`.
  WEAKER than the print in the charge ceiling, the cube threshold and `k ≥ 1` (those of route
  step B4 and of INV-k); the print has every level with the domain hypotheses of l.10514.

## References

* QED3.tex 31a47c5: prop:rg-step-determinant-normalization l.10514–10547;
  prop:rg-step-real-inverses l.10297–10302; eq:local-determinant-quotient l.8289–8292;
  eq:interacting-determinant-telescope and its proof l.17991–18027.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction

section Identity

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The one-step determinant identity at an external connection** (QED3.tex 31a47c5
l.18010–18011; eq:rg-step-determinant-normalization l.10517–10522 at `b = 1`): on the output torus
`(ℤ/L L^k N)³` of the level-`k` step, `k ≥ 1`, the level-`(k+1)` coarse operator at the
connection `𝒞' + A_{χ'}`, the charge `L^{1/2} q`, the character `L^{-1/2} α_χ` and the mass `L μ`
has `det D_{k+1}(𝒞' + A_{χ'}) = det D_k(B) / det K_k(B)` at `B = 𝒞'_L + A_χ` on `(ℤ/L^k (L N))³`
(`𝒞'_L = Extraction.connectionScale`), wherever `F_∞(B)` and `K_k(B)` are invertible. -/
theorem det_coarseOperatorC_step_eq_div (hL : 1 < L) (hk : 1 ≤ k)
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q ((connectionScale L (L ^ k) N (C', 0)).1 +
        chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q ((connectionScale L (L ^ k) N (C', 0)).1 +
        chamberSeamField (L ^ k * (L * N)) αχ))).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q ((connectionScale L (L ^ k) N (C', 0)).1 +
        chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q ((connectionScale L (L ^ k) N (C', 0)).1 +
        chamberSeamField (L ^ k * (L * N)) αχ)))
      (blockAverageUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q ((connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ)))
      (blockLiftUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q ((connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ)))
      (1 / (L : ℝ))).det) :
    (coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) (L * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (C' + chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (C' + chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det =
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q ((connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ))).det /
      (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q ((connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockLiftUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ)))
        (1 / (L : ℝ))).det := by
  have h : L ^ k * (L * N) = L ^ (k + 1) * N := by ring
  have e : L * L ^ k * N = L ^ k * (L * N) := by ring
  have hA : chamberPhotonField L (k + 1) N hT' 0 = 0 := by
    funext l
    simp [chamberPhotonField]
  have hA' : chamberPhotonField L (k + 1) N h 0 = 0 := by
    funext l
    simp [chamberPhotonField]
  have h1 := coarseOperatorC_step L k N (k + 1) hT' h e γ w ρ ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L (k + 1)) (L * μ) q αχ 0 C'
  simp only [hA, hA', smul_zero, zero_add] at h1
  rw [h1]
  exact det_coarseOperatorC_succ_eq_div L k N hL hk rfl h γ w ρ μ q _ hF hK

/-- **eq:rg-step-zero-normalization at every real character, with no charge ceiling**
(QED3.tex 31a47c5 l.10524–10526 and the sentence "At the zero connection all denominators are
nonzero by prop:rg-step-real-inverses", l.10544–10546; the zero-field version of l.18012):
`det D_{k+1}(A_{χ'}) = det D_k(A_χ) / det K_k(A_χ)` for a Hermitian spin family, nonnegative
balanced weights, `ρ ≥ 0`, `k ≥ 1`, `μ > 0`, every charge `q` and every real character `α_χ`
(`F_∞(A_χ)` and `K_k(A_χ)` are invertible at the real connection `A_χ`,
`isUnit_det_chamberOperators_of_im_eq_zero`, `isUnit_det_chamberTwoLevel_of_im_eq_zero`). -/
theorem det_coarseOperatorC_step_seam_eq_div {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    (hk : 1 ≤ k) (hT' : L * L ^ k * N = L ^ (k + 1) * N) {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    (coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) (L * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det =
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))).det /
      (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q (chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockLiftUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q (chamberSeamField (L ^ k * (L * N)) αχ)))
        (1 / (L : ℝ))).det := by
  have hC0 : (connectionScale L (L ^ k) N
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  have hB : ∀ l, (chamberSeamField (L ^ k * (L * N)) αχ l).im = 0 := fun l ↦ by
    simp only [chamberSeamField, Complex.ofReal_im]
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero hγ hw0 hwb hρ L hL k hk
    (N' := L * N) rfl hμ q _ hB).1
  have hK := isUnit_det_chamberTwoLevel_of_im_eq_zero hγ hw0 hwb hρ L hL k N hk rfl hμ q _ hB
  have H := det_coarseOperatorC_step_eq_div L k N hL hk hT' γ w ρ μ q αχ 0
    (by simpa only [hC0, zero_add] using hF) (by simpa only [hC0, zero_add] using hK)
  simpa only [hC0, zero_add] using H

end Identity

/-- **The division of the one-step identity by its zero-field version** (QED3.tex 31a47c5
l.18012–18020): if `x' = x / z`, `x'₀ = x₀ / z₀` and `z / z₀ = c` with `z, z₀, x₀ ≠ 0`, then
`x / x₀ = c · x' / x'₀`. -/
theorem div_eq_mul_div_of_eq_div {x x₀ z z₀ x' x₀' c : ℂ} (hz : z ≠ 0) (hz₀ : z₀ ≠ 0)
    (hx₀ : x₀ ≠ 0) (h : x' = x / z) (h₀ : x₀' = x₀ / z₀) (hc : z / z₀ = c) :
    x / x₀ = c * (x' / x₀') := by
  rw [h, h₀, ← hc]
  field_simp

/-- **The one-step factor of the determinant telescope at an external connection** (QED3.tex
31a47c5 l.18008–18020: "Divide [the one-step identity] by its zero-field version and use
eq:local-determinant-quotient. The resulting ratio acquires the factor
`exp(-∑_X E_j^det(X, a^{[j]}))` at each step"): at the printed data (`γ_μ = diag(σ_μ, -σ_μ)`,
weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, odd `L > 1`, `ε > 0`) there are a charge ceiling
`ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube
side `M` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, mass `μ = L^k m₀ ∈ (0, 1]`,
antiperiodic real character `α_χ` and external connection `𝒞'` of the output torus with
`𝒞'_L + A_χ ∈ G̃_k`:
`det D_k(𝒞'_L + A_χ) / det D_k(A_χ) =
  exp (∑_{X ∈ 𝒫_k} E_k^det(X, 𝒞'_L)) · det D_{k+1}(𝒞' + A_{χ'}) / det D_{k+1}(A_{χ'})`,
`D_{k+1}` the output operator (charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`).
WEAKER than the print: a charge ceiling, a cube threshold and `k ≥ 1` (route step B4 and INV-k);
the level `k = 0` is owed (lane C9-B). -/
theorem exists_chargeCeiling_det_div_det_eq_exp_mul_det_div_det_step {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → L ∣ M → Odd (M / L) → 4 * L < M →
      M₀ ≤ M → 13 ≤ K' → ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 < μ → μ ≤ 1 →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
          ((connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) →
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q ((connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det /
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det =
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
                (connectionScale L (L ^ k) (M * K') (C', 0)).1) *
            ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
                  (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
                ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
                (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (C' + chamberSeamField (L * L ^ k * (M * K'))
                    ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
                (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (C' + chamberSeamField (L * L ^ k * (M * K'))
                    ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det /
              (coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
                  (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
                ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
                (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
                (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (chamberSeamField (L * L ^ k * (M * K'))
                    ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hw0 : ∀ i, 0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦
    (standardWeights_pos i).le
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_det_div_det_eq_exp_sum_externalDeterminant hρ hρ1 L hL hL1 hε
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ :=
    exists_chargeCeiling_isUnit_det_chamberTwoLevel_chamberGamma hρ L hL hL1 hε
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ M₂, fun q hq hqē k M K' _ _ hk hLM hodd h4 hM₀ hK'
    μ m₀ hμ hμ0 hμ1 αχ hχ C' hB ↦ ?_⟩
  have hz := H₁ q hq (hqē.trans (min_le_left _ _)) k M K' hk hLM hodd h4
    ((le_max_left _ _).trans hM₀) hK' μ m₀ hμ hμ0.le hμ1 αχ hχ _ hB
  have hFK := H₂ q hq (hqē.trans (min_le_right _ _)) k M K' hk hLM hodd h4
    ((le_max_right _ _).trans hM₀) hK' μ hμ0.le hμ1 _ hB
  have hx := det_coarseOperatorC_step_eq_div L k (M * K') hL1 hk
    (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ μ q αχ C' hFK.1 hFK.2
  have hx₀ := det_coarseOperatorC_step_seam_eq_div L k (M * K') hγ hw0
    sum_smul_bondDirection_standard hρ.le hL1 hk
    (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) hμ0 q αχ
  have hD₀ := isUnit_det_coarseOperatorC_chamberSeamField hγ hw0 sum_smul_bondDirection_standard
    hρ.le L hL1 k hk (N' := L * (M * K')) rfl hμ0 q αχ
  have hK₀ := isUnit_det_chamberTwoLevel_chamberSeamField hγ hw0 sum_smul_bondDirection_standard
    hρ.le L hL1 k (M * K') hk rfl hμ0 q αχ (s := Fin 2 ⊕ Fin 2)
  exact div_eq_mul_div_of_eq_div hFK.2.ne_zero hK₀.ne_zero hD₀.ne_zero hx hx₀ hz

end AbelianGauge
