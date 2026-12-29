/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTraceLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseProbeInsertion

/-!
# The free coefficients at the reference torus from the terminal input at the seam

The composed statement `AbelianGauge.exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero`
(CoarseTraceLog, label RV118-h) takes three premises on the circle `|t| = t_x`: (P1) the
level-zero factor, (P2) the probe gain on the range form, (P3) the two insertion bounds of the
coarse logarithm at the stop level. Here (P3) is discharged at the stop-level probe
`a_k(t) = t ĉ` (QED3.tex 31a47c5 l.17155–17158) by
`AbelianGauge.insertionBounds_chamberProbe_of_terminalInput` (CoarseProbeInsertion), so that the
only premise left beside (P1) and (P2) is the terminal input at the seam.

WEAKER than the print, first: a REDUCTION on (P1), (P2) and the terminal input at the seam
`‖F_k(A_χ)⁻¹‖ ≤ 𝒮` (block Schur norm of weight one; eq:interacting-terminal-input
l.17409–17413, Divergences QED3-ORDERED-CALIBRATION); the data smallness of the probe on the
circle is a hypothesis; `C_K = 1328 𝒮²` where the proof writes `226 𝒮²`.

* `exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero_of_terminalInput`: the composed
  statement with (P3) replaced by the terminal input at the seam and the probe data.

Witness of the new hypotheses: `exists_ne_zero_chamberProbe_terminalInput_data`
(CoarseProbeInsertion) gives the terminal input, the probe data and the smallness jointly at some
`t ≠ 0` at every datum (with a volume-dependent `𝒮`); (P1) and (P2) are owed.

## References

* QED3.tex 31a47c5: l.17155–17158, l.17409–17413, l.17928–17930, l.18195–18235, l.19835–19846.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian CubicalCochain
open scoped Matrix.Norms.L2Operator NNReal

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **Reduction of the first two displays of eq:transfer-free-input at the reference coefficients
to the level-zero factor, eq:interacting-P-probe-gain and the terminal input at the seam**
(QED3.tex 31a47c5 l.18195–18235 with l.17991–18027, l.17409–17413 and l.19835–19846).
REDUCTION on (P1), (P2), (T); NOT the source statement. WEAKER than the print, first: three
PREMISES, named first, on the circle `|t| = t_x = e_*^{3ε}/C_b`: (P1) and (P2) of
`exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero` (label RV118-h there: the level-zero
factor with the identification of the placed probe and the level-zero frame; the probe gain on
the range form), and (T) the terminal input at the seam `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur
norm of weight one (eq:interacting-terminal-input l.17409–17413; Divergences
QED3-ORDERED-CALIBRATION) at the stop level `k`, mass `L^k m₀`, charge `q_k` and character
`α_χ(k)`. Premise (P3) of that statement, the two insertion bounds, is discharged by
`insertionBounds_chamberProbe_of_terminalInput` at the stop-level probe `a_k(t) = t ĉ` (`ĉ` real,
`|ĉ| ≤ M_c`, the supporting bonds with both end blocks in `P`, `|P| ≤ p_β`), with
`g_1 = b₋⁻¹ + 4/μ₋` (`b₋ = 1 - L⁻¹`, `0 < μ₋ ≤ L^k m₀`) and `C_K = 1328 𝒮² ≤ C_K'` where the
proof writes `C_K = 226 𝒮²`. Also hypotheses, not derived here: the data smallness on the circle,
`𝔦 = L^k |q_k| t_x M_c ≤ 1/4`, `𝔦 ≤ e_*^{2ε}`, `146 𝔦 𝒮 ≤ 1/2` (the print has
`e_* |𝒞(t)|_∞ < e_*^{3ε}` on `𝔻(t_x^+)`, l.17928–17930, from eq:interacting-external-probe-bound,
and the smallness from eq:interacting-factor-conditions), the charge ceiling and the cube
threshold of the telescope. Conclusion: `|c_2| ≤ C_b² e_*^{-6ε}`, `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}`, and
the same with `e_* ≥ e/L`, `J = C_b² L^{6ε}`. NOT the source statement. -/
theorem exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero_of_terminalInput
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ (M : ℕ) [NeZero M], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ (K' : ℕ → ℕ) [∀ j, NeZero (K' j)] (q : ℕ → ℝ) (m₀ : ℝ)
        (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
        (a : ℂ → ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (M * K' j)))) (Fin 3) → ℂ)
        (n p : ℕ) [NeZero n] (mbar η : ℝ) (v : ProbeSpace)
        (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (Cb eStar e Cfr Bwr CK' pβ μm 𝒮 Mc : ℝ)
        (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K' k)))) (Fin 3) → ℝ)
        (P : Finset (Fin 3 → ZMod (L * (M * K' k)))),
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
          AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            (mbar * η + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (cubicBackground (fun _ : Fin 3 ↦ n) 1)
            (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0) b) t =
          Complex.exp (∑ X ∈ connectedPolymers (L * K' 0),
              externalDeterminant (chamberDeterminantTerm ρ L M (K' 0) 0 m₀ (q 0) (αχ 0)) X
                (a t 0)) *
            ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
              (linkPhaseC (q 1)
                (a t 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
              (chamberSitePhase L 1 (q 1)
                (a t 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
              (linkPhaseC (q 1)
                (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
              (chamberSitePhase L 1 (q 1)
                (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det)) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
          ‖∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * K' j),
              externalDeterminant (chamberDeterminantTerm ρ L M (K' j) j m₀ (q j) (αχ j)) X
                (a t j)‖ ≤ Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) →
        1 ≤ 𝒮 →
        (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
            (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K' k)))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl y.1.1))
            (fun y : ((Fin 3 → ZMod (L ^ k * (L * (M * K' k)))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl y.1.1))
            (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
              (linkPhaseC (q k) (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
              (chamberSitePhase L k (q k)
                (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k))))⁻¹ : ℝ) ≤ 𝒮 →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → a t k = t • (fun l ↦ (ĉ l : ℂ))) →
        (∀ (y : Fin 3 → ZMod (L ^ k * (L * (M * K' k)))) (ν : Fin 3), ĉ ⟨y, ν⟩ ≠ 0 →
          torusBlockIndex (L ^ k) (L * (M * K' k)) y ∈ P ∧
            torusBlockIndex (L ^ k) (L * (M * K' k)) (y + Pi.single ν 1) ∈ P) →
        (∀ l, |ĉ l| ≤ Mc) →
        (L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc ≤ 1 / 4 →
        (L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc ≤ eStar ^ (2 * ε) →
        146 * ((L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc) * 𝒮 ≤ 1 / 2 →
        0 < μm → μm ≤ (L : ℝ) ^ k * m₀ → (#P : ℝ) ≤ pβ →
        1 ≤ k → ∀ hK : ∀ j, 1 ≤ j → j < k → K' j = L * K' (j + 1),
        (∀ j, 1 ≤ j → j < k → 13 ≤ K' j) →
        (∀ j, 1 ≤ j → j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, 1 ≤ j → j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, 1 ≤ j → j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, 1 ≤ j → j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, 1 ≤ j → j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ∀ j (h1 : 1 ≤ j) (hj : j < k),
          a t j = (connectionScale L (L ^ j) (M * K' j)
            ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * K' j))) (Fin 3) ↦
              a t (j + 1) (LatticeLink.congr
                (siteCast (outputSide_eq_of_eq_mul L j M (hK j h1 hj))) (Equiv.refl (Fin 3)) l)),
              0)).1) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ∀ j, 1 ≤ j → j < k →
          IsLocallyGaugeBounded (L ^ j) (L * (M * K' j)) M ((5 * M : ℕ) : ℝ) (q j ^ (-1 + ε))
            (a t j + chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j))) →
        0 < mbar * η → 1 ≤ Cb → 0 < e → e / L ≤ eStar → 0 ≤ Cfr → 1328 * 𝒮 ^ 2 ≤ CK' →
        2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * CK' * eStar ^ (2 * ε) ≤ 1 / 2 →
        Cfr * eStar ^ (4 * ε) + Bwr +
          16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * CK' * pβ * eStar ^ (2 * ε) ≤ 1 / 4 →
        |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 2| ≤
            Cb ^ 2 * eStar ^ (-6 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 4| ≤
            16 * Cb ^ 4 * eStar ^ (-12 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 2| ≤
            Cb ^ 2 * (L : ℝ) ^ (6 * ε) * e ^ (-6 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 4| ≤
            16 * (Cb ^ 2 * (L : ℝ) ^ (6 * ε)) ^ 2 * e ^ (-12 * ε) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun M _ hLM hodd h4 hM₀ K' _ q m₀ αχ k a n p _ mbar η v β Cb eStar e Cfr
    Bwr CK' pβ μm 𝒮 Mc ĉ P hP1 hP2 h𝒮 hS hak hĉP hM h𝔦 h𝔦e hsmall hμm0 hμm hP hk hK h13 hq0 hq
    hα hχ hm₀ hm1 ha hB hm hCb he heL hCfr hCK hcond hB₀ ↦ ?_⟩
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  have hg₁ : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 hbm0.le) (div_nonneg (by norm_num) hμm0.le)
  have hCK0 : (0 : ℝ) ≤ 1328 * 𝒮 ^ 2 := by positivity
  have hpβ : 0 ≤ pβ := (Nat.cast_nonneg _).trans hP
  have hI (t : ℂ) (ht : ‖t‖ = eStar ^ (3 * ε) / Cb) :=
    insertionBounds_chamberProbe_of_terminalInput hρ.le hρ1 L hL hL1 k hk (L * (M * K' k))
      hμm0 hμm (q k) (αχ k) ĉ hĉP hM t (by rw [ht]; exact h𝔦) h𝒮 hS (by rw [ht]; exact hsmall)
  refine H M hLM hodd h4 hM₀ K' q m₀ αχ k a n p mbar η v β Cb eStar e Cfr Bwr
    ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) (1328 * 𝒮 ^ 2) CK' pβ hP1 hP2 (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    hk hK h13 hq0 hq hα hχ hm₀ hm1 ha hB hm hCb he heL hCfr hg₁ hCK0 hCK hpβ hcond hB₀
  · rw [hak t ht]
    refine (hI t ht).1.trans ?_
    rw [ht]
    exact mul_le_mul_of_nonneg_left h𝔦e (mul_nonneg (mul_nonneg (by norm_num) hg₁) hCK0)
  · rw [hak t ht]
    refine (hI t ht).2.trans ?_
    rw [ht]
    have hM0 : 0 ≤ Mc := (abs_nonneg _).trans (hM ⟨0, 0⟩)
    have ht0 : 0 ≤ eStar ^ (3 * ε) / Cb := (norm_nonneg t).trans_eq ht
    have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) ht0) hM0
    have hx := mul_le_mul h𝔦e hP (Nat.cast_nonneg _) (h𝔦0.trans h𝔦e)
    calc 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
          ((L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc) * (#P : ℝ)
        = 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
          (((L : ℝ) ^ k * |q k| * (eStar ^ (3 * ε) / Cb) * Mc) * (#P : ℝ)) := by ring
      _ ≤ 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * (eStar ^ (2 * ε) * pβ) :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg (by norm_num) hg₁) hCK0)
      _ = 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * pβ * eStar ^ (2 * ε) := by ring

end AbelianGauge
