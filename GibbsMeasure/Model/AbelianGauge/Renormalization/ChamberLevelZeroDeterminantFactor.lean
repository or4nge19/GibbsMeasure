/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepDeterminantQuotient
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowAccumulatedDeterminant

/-!
# The level-zero factor of the determinant telescope

QED3.tex 31a47c5 eq:interacting-determinant-telescope (l.17991–17997) with
eq:interacting-P-telescope (l.17998–18000), proof l.18008–18027, at the level `j = 0`: "The
one-step identity reads `det D_{j+1}(a^{[j+1]}) = b^{4n_{j+1}} det D_j(a^{[j]})/δZ_j(a^{[j]})`.
Divide it by its zero-field version and use eq:local-determinant-quotient"; "At `j = 0` the
incoming determinant has dimension `192 n_0`, the outgoing one dimension `4 n_1`". The left side
of eq:interacting-determinant-telescope is the fine chamber ratio
`det(D^ch[qa] + m̄η)/det(D^ch[0] + m̄η)`, for one cell the free ratio `N_0` of
eq:response-free-ratio (l.15889–15890, l.18003–18007); on the carrier the fine operator is
`D_0(B) = D_B + μ` on the chamber modes and the print's antiperiodic zero connection is the seam
`A_χ` (Divergences DEF-W111-CHAR).

* `exists_chargeCeiling_levelZero_det_div_det_eq_exp_mul_det_div_det_step` (**THEOREM**, the
  level-zero factor at an external connection): one charge ceiling and one cube threshold such
  that `det D_0(𝒞'_L + A_χ)/det D_0(A_χ) =
  exp (∑_{X ∈ 𝒫_0} E_0^det(X, 𝒞'_L)) · det D_1(𝒞' + A_{χ'})/det D_1(A_{χ'})`.
* `exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul` (**THEOREM**,
  eq:interacting-determinant-telescope with eq:interacting-P-recursion at the level family of the
  flow, from the fine ratio): the premise of
  `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero` discharged,
  `det D_0(a_0 + A_χ)/det D_0(A_χ) = exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k)) · det D_k(a_k)/det D_k(0)`.

WEAKER than the print: one charge ceiling and one cube threshold after `(ρ, L, ε)`, `L ∣ M`,
`M/L` odd, `4L < M`, `K'_j ≥ 13`, the masses `L^j m₀ ∈ (0, 1]`, real antiperiodic characters, and
the hypotheses at every level `j < k` (route step B4 at `k = 0` and the frame of the levels
`j ≥ 1`).

## References

* QED3.tex 31a47c5: l.15889–15890; l.17957–17962; l.17991–18027;
  prop:rg-step-determinant-normalization l.10514–10548; eq:local-determinant-quotient l.8289–8292.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- THE FRAME: one charge ceiling `ē₀` and one cube threshold `M₀` after `(ρ, L, ε)`, before the
cube side `M = L^m`, the sides, the charges, the mass, the characters, the level and the
connections. The print chooses `M` before the charge ceiling (l.20847–20849, l.20912–20921,
l.21145–21148); a ceiling uniform in `M ≥ M₀` is not a statement of the print.
**The level-zero factor of the determinant telescope at an external connection** (QED3.tex
31a47c5 l.18008–18020 at `j = 0`: "The one-step identity reads
`det D_{j+1}(a^{[j+1]}) = b^{4n_{j+1}} det D_j(a^{[j]})/δZ_j(a^{[j]})`. Divide it by its zero-field
version and use eq:local-determinant-quotient"; at `j = 0` the incoming determinant is the fine
chamber determinant, l.18024–18027). SAID FIRST: one charge ceiling and one cube threshold after
`(ρ, L, ε)` (those of the level-zero determinant quotient at `k = 0`), another order of constants
than the print's (the frame above), not a weakening; WEAKER THAN THE PRINT: `L ∣ M`, `M/L` odd,
`4L < M`, `K' ≥ 13`, `μ ∈ (0, 1]`, a real antiperiodic character; the
print's zero connection is the seam `A_χ`. STATEMENT: at the printed data (`γ_μ = diag(σ_μ, -σ_μ)`,
weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, odd `L > 1`, `ε > 0`), for every charge `0 < q ≤ ē₀`, cube
side `M ≥ M₀`, torus factor `K' ≥ 13`, unit-mesh mass `μ`, character `α_χ` and external connection
`𝒞'` of the output torus `(ℤ/L L^0 (M K'))³` with `𝒞'_L + A_χ ∈ G̃_0`:
`det D_0(𝒞'_L + A_χ) / det D_0(A_χ)` `= exp (∑_{X ∈ 𝒫_0} E_0^det(X, 𝒞'_L))`
`· det D_1(𝒞' + A_{χ'}) / det D_1(A_{χ'})`, with `D_0(B) = D_B + μ` the fine chamber operator,
`E_0^d = chamberDeterminantTerm … 0` and `D_1` the output operator (charge `L^{1/2} q`, character
`L^{-1/2} α_χ`, mass `L μ`). PROOF: the level-zero determinant normalization
`det_coarseOperatorC_levelZero_step_eq_div` at the zero photon field, its zero-field version
`inv_det_levelZero_chamberSeamField_eq`, the level-zero determinant quotient
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift` at `𝒜 = 0` (the shift
`δE_0^det(X; 0, 𝒞)` vanishes) and `div_eq_mul_div_of_eq_div`. The twin at the levels `k ≥ 1` is
`exists_chargeCeiling_det_div_det_eq_exp_mul_det_div_det_step`. -/
theorem exists_chargeCeiling_levelZero_det_div_det_eq_exp_mul_det_div_det_step {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
          ((connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) →
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q ((connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i + (μ : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i + (μ : ℂ) • 1).det =
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K') (C', 0)).1) *
            ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ 1) (M * K')
                  (siteCast (show L * L ^ 0 * (M * K') = L ^ 1 * (M * K') by ring) x))
                ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) (L * μ)
                (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (C' + chamberSeamField (L * L ^ 0 * (M * K'))
                    ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
                (chamberSitePhase L 1 ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (C' + chamberSeamField (L * L ^ 0 * (M * K'))
                    ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det /
              (coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ 1) (M * K')
                  (siteCast (show L * L ^ 0 * (M * K') = L ^ 1 * (M * K') by ring) x))
                ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) (L * μ)
                (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
                (chamberSitePhase L 1 ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                  (chamberSeamField (L * L ^ 0 * (M * K'))
                    ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hw0 : ∀ i, 0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦
    (standardWeights_pos i).le
  have hdiv : ∀ {x y z : ℂ}, x / y = Complex.exp z → y ≠ 0 → x ≠ 0 := fun h hy hx ↦ by
    rw [hx, zero_div] at h
    exact Complex.exp_ne_zero _ h.symm
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ0 hμ1 αχ hχ C' hB ↦ ?_⟩
  have h₀ : L ^ 0 * (L * (M * K')) = L * (M * K') := by ring
  have h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K') := by ring
  have hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K') := by ring
  have e : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')) := by ring
  have hds : ∀ X, determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
      (0, (connectionScale L (L ^ 0) (M * K') (C', 0)).1) = 0 := fun X ↦ by
    simp only [determinantShift, zero_add, sub_self]
  have hc := H q hq hqē M K' hLM hodd h4 hM₀ hK' μ hμ0.le hμ1 αχ hχ 0
    (connectionScale L (L ^ 0) (M * K') (C', 0)).1
    (by rwa [zero_add ((connectionScale L (L ^ 0) (M * K') (C', 0)).1)])
  simp only [hds, Finset.sum_const_zero, zero_add] at hc
  have hz₀ := isUnit_det_terminalFineMaps_levelZero_chamberSeamField L (M * K') h₀ hρ hμ0 q αχ
  have hz := hdiv hc hz₀.ne_zero
  have hA : chamberPhotonField L (0 + 1) (M * K') hT' 0 = 0 := by
    have h0 := chamberPhotonField_smul L (M * K') (0 + 1) hT' 0 0
    rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h0
  have hA' : chamberPhotonField L (0 + 1) (M * K') h 0 = 0 := by
    have h0 := chamberPhotonField_smul L (M * K') (0 + 1) h 0 0
    rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h0
  have hx := det_coarseOperatorC_levelZero_step_eq_div L (M * K') hL1 hT' h₀ h e chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ μ q αχ 0 C' (by
      rw [hA', smul_zero, zero_add ((connectionScale L (L ^ 0) (M * K') (C', 0)).1)]
      exact isUnit_iff_ne_zero.2 hz)
  rw [hA, hA', smul_zero, zero_add C',
    zero_add ((connectionScale L (L ^ 0) (M * K') (C', 0)).1)] at hx
  have hinv := inv_det_levelZero_chamberSeamField_eq L (M * K') hL1 hT' h₀ h e hρ hμ0 q αχ
  have hD₁ := isUnit_det_coarseOperatorC_chamberSeamField hγ hw0 sum_smul_bondDirection_standard
    hρ.le L hL1 (0 + 1) (by omega) hT' (mul_pos (Nat.cast_pos.2 (NeZero.pos L)) hμ0)
    ((L : ℝ) ^ (1 / 2 : ℝ) * q) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
  have hx₀ := (eq_div_iff hz₀.ne_zero).2 (inv_inj.1 hinv).symm
  exact div_eq_mul_div_of_eq_div hz hz₀.ne_zero
    (by rw [inv_inj.1 hinv]; exact mul_ne_zero hD₁.ne_zero hz₀.ne_zero) hx hx₀ hc

/-- Label RV142-k. A THEOREM, certified on its statement and binders. QED3.tex 31a47c5
eq:interacting-determinant-telescope (l.17991–17997) at the level family of the flow, for every
level `k ≥ 1` of the family: the fine ratio `det D_0(a_0 + A_χ)/det D_0(A_χ)` is
`exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k)) · det D_k(a_k + A_χ)/det D_k(A_χ)`, with `𝔓_k` the family of
eq:interacting-P-recursion (l.17957–17962; `Extraction.accumulatedDeterminant`: `𝔓_0 = 0`,
`E_j^det = E_j^d − E_j^d(·, 0)`, l.17949) at the polymers `connectedPolymers (L K'_j)`, the classes
read through `siteCast`, the scalings `C ↦ C_L` and `E_j^d = chamberDeterminantTerm`; the class map
and the scaling carry a default branch (`∅`, `0`) off the level conditions, not reached below `k`.
No premise: an identity; no bound of `𝔓_k` or of the determinant terms is claimed. THE FRAME: one
charge ceiling `ē₀` and one cube threshold `M₀` after `(ρ, L, ε)`, before the cube side `M = L^m`,
the sides, the charges, the mass, the characters, the level and the connections. The print chooses
`M` before the charge ceiling (l.20847–20849, l.20912–20921, l.21145–21148); a ceiling uniform in
`M ≥ M₀` is not a statement of the print. HYPOTHESES against the print: `a_j = (a_{j+1})_L`
(l.14182–14184) and `q_{j+1} = L^{1/2} q_j` (l.17940) are the print's; the domain is
`a_j + A_χ ∈ G̃_j` at every `j < k` in the place of the print's `a^{[j]} ∈ 𝔛_j` (l.18002), and the
inclusion is not part of this statement; `4L < M` is l.20915; NOT the print's: `K'_j ≥ 13`,
`L^j m₀ ≤ 1`, the characters with `exp(i q_j α_j)² = 1` and `α_{j+1} = L^{-1/2} α_j`, the seam `A_χ`
in the place of the antiperiodic zero connection, `L ∣ M`, `M/L` odd. Not in this statement:
eq:interacting-P-telescope (l.17998–18000), eq:interacting-P-bound (l.17982–17985), the phase
convention of the fine determinant at one cell (l.18003–18007), the terminal level `k_*`.
**eq:interacting-determinant-telescope at the level family of the flow, from the fine ratio**
(QED3.tex 31a47c5 l.17991–18027 with eq:interacting-P-recursion l.17957–17962): the level-zero
premise of `exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero` discharged by
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_mul_det_div_det_step`. SAID FIRST: one charge
ceiling `ē₀` and one cube threshold `M₀` after `(ρ, L, ε)`, another order of constants than the
print's (label RV142-k), not a weakening; WEAKER THAN THE PRINT: on the sides
`K'_j = chamberFlowSide L m T K j` (`j + 1 ≤ K`, `m + 2 ≤ T + (K - (j + 1))` below `k`, so that
`K'_j = L K'_{j+1}`), cube side `M = L^m ≥ M₀` with `L ∣ M`, `M/L` odd, `4 L < M`, and at EVERY
level `j < k` (the level `0` included): `K'_j ≥ 13`, charges `0 < q_j ≤ ē₀` with
`q_{j+1} = L^{1/2} q_j`, characters `α_{j+1} = L^{-1/2} α_j` antiperiodic at `q_j`, masses
`L^j m₀ ∈ (0, 1]`, `a_j = (a_{j+1})_L` read through the identification of the step's output torus
with the next level's torus, and `a_j + A_χ ∈ G̃_j`; the print's zero connection is the seam `A_χ`;
`k ≥ 1`. STATEMENT: the fine ratio `det D_0(a_0 + A_χ) / det D_0(A_χ)` (`D_0(B) = D_B + m₀` the fine
chamber operator at the charge `q_0`) is `exp (∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k)) · det D_k(a_k)/det D_k(0)`,
`𝔓_k` the accumulated family `Extraction.accumulatedDeterminant` at the polymers
`connectedPolymers (L K'_j)`, the classes `X̄^L/L` read through `siteCast`, the scalings `C_L` and
`E_j^d = chamberDeterminantTerm`. -/
theorem exists_chargeCeiling_fineRatio_eq_exp_sum_accumulatedDeterminant_mul {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
        (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ),
        1 ≤ k → ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
        (∀ j, j < k → 13 ≤ chamberFlowSide L m T K j) →
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
        (∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
            0)).1) →
        (∀ j, j < k → IsLocallyGaugeBounded (L ^ j)
          (L * (L ^ m * chamberFlowSide L m T K j)) (L ^ m) ((5 * L ^ m : ℕ) : ℝ) (q j ^ (-1 + ε))
          (a j + chamberSeamField (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))) (αχ j))) →
      (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC (q 0) (a 0 +
            chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
          (m₀ : ℂ) • 1).det /
        (∑ i, bondDifferenceC (n := 2)
          (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC (q 0)
            (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
          (m₀ : ℂ) • 1).det =
        Complex.exp (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
            (fun j ↦
              chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j m₀ (q j) (αχ j))
            k X (a k)) *
          ((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (a k +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (a k +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))).det /
          (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))).det) := by
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_levelZero_det_div_det_eq_exp_mul_det_div_det_step hρ hρ1 L hL hL1 hε
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ :=
    exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero hρ hρ1 L hL hL1 hε
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ M₂, fun m T K hLM hodd h4 hM₀ q m₀ αχ k a hk hlev
    h13 hq0 hq hα hχ hm₀ hm1 ha hB ↦ ?_⟩
  have hk0 : 0 < k := by omega
  refine H₂ m T K hLM hodd h4 ((le_max_right _ _).trans hM₀) q m₀ αχ k a hk hlev
    (fun j _ hj ↦ h13 j hj)
    (fun j _ hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _)⟩)
    (fun j _ hj ↦ hq j hj) (fun j _ hj ↦ hα j hj) (fun j _ hj ↦ hχ j hj) hm₀
    (fun j _ hj ↦ hm1 j hj) ha (fun j _ hj ↦ hB j hj) _ ?_
  have hside : chamberFlowSide L m T K 0 = L * chamberFlowSide L m T K 1 :=
    chamberFlowSide_eq_mul_succ (hlev 0 hk0).1 (hlev 0 hk0).2
  have ha0 : a 0 = (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) ↦
        a 1 (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L 0 (L ^ m) hside))
          (Equiv.refl (Fin 3)) l)), 0)).1 :=
    ha 0 hk0
  have hq1 : q 1 = (L : ℝ) ^ (1 / 2 : ℝ) * q 0 := hq 0 hk0
  have hα1 : αχ 1 = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ 0 := hα 0 hk0
  have hμ1 : m₀ ≤ 1 := by simpa using hm1 0 hk0
  have H0 := H₁ (q 0) (hq0 0 hk0).1 ((hq0 0 hk0).2.trans (min_le_left _ _)) (L ^ m)
    (chamberFlowSide L m T K 0) hLM hodd h4 ((le_max_left _ _).trans hM₀) (h13 0 hk0) m₀ hm₀ hμ1
    (αχ 0) (hχ 0 hk0)
    (fun l : LatticeLink
        (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) ↦
      a 1 (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L 0 (L ^ m) hside))
        (Equiv.refl (Fin 3)) l))
    (by rw [← ha0]; exact hB 0 hk0)
  have hN : L ^ m * chamberFlowSide L m T K 0 = L * (L ^ m * chamberFlowSide L m T K 1) := by
    rw [hside]; ring
  rw [ha0, H0, hq1, hα1, show (L : ℝ) ^ 1 * m₀ = L * m₀ by ring]
  refine congrArg (HMul.hMul _) (congrArg₂ HDiv.hDiv ?_ ?_)
  · refine det_coarseOperatorC_castSide (by ring) rfl (outputSide_eq_of_eq_mul L 0 (L ^ m) hside)
      hN chamberGamma _ ρ L 1 _ _ _ _ _ _ fun l ↦ ?_
    simp only [Pi.add_apply]
    exact congrArg₂ (· + ·) rfl (chamberSeamField_linkCongr _ _ l)
  · exact det_coarseOperatorC_castSide (by ring) rfl (outputSide_eq_of_eq_mul L 0 (L ^ m) hside)
      hN chamberGamma _ ρ L 1 _ _ _ _ _ _ fun l ↦ chamberSeamField_linkCongr _ _ l

end AbelianGauge
