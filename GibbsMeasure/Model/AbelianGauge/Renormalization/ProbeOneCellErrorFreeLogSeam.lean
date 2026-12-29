/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamLogAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogPlacement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevels

/-!
# The one-cell interacting error against the free one-cell logarithm at the antiperiodic seam

QED3.tex 31a47c5 prop:interacting-one-cell l.18210–18216: "`w_c(t) = 𝒢(t e_c; θ, A) - ℓ₀(t)` is
analytic, vanishes at zero, and obeys `|w_c(t)| ≤ 3 e_*^{1/4-9ε}`", proof l.18353–18408, with
`ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)` of eq:interacting-one-cell-free-log l.18195–18197. The
reduction `exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe` is composed with the
object `ℓ₀` of `exists_chargeCeiling_oneCellFreeLog_connectionAct_eq` (the same `let`s) at the
penalty `blockPenaltyCoeff L k`, the mass `L^k m₀` and the antiperiodic seam `α_χ = π/q_k`: the
determinant part is analytic on the disc
(`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul`) and vanishes at zero
(`accumulatedDeterminant_flow_apply_zero`), so the premises left are those on the objects that
are not formed at a twist: `𝒢`, `f_int` and the identity between them.

* `AbelianGauge.exists_oneCellError_sub_oneCellFreeLog_of_seam`: the reduction.

## References

* QED3.tex 31a47c5: l.948–949, l.6428–6431, l.17440, l.17676, l.17963–17969, l.18088–18091,
  l.18190–18216, l.18353–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction

namespace AbelianGauge

open SimpleGraph EuclideanSpace

/-- **eq:interacting-one-cell-error against the free one-cell logarithm `ℓ₀` at the antiperiodic
seam: a REDUCTION** (QED3.tex 31a47c5 prop:interacting-one-cell l.18210–18216, proof
l.18353–18408). PREMISES, named first: the normalized logarithm identity
`exp 𝒢 = exp(∑_X 𝔓_*(X, t ĉ)) · f/f(0) · exp g_D^θ` on the disc (l.18396–18401), with `𝒢`
analytic there and `𝒢(0) = 0`; `f` continuous there with the factor bound `|f - 1| ≤ δ/2`
(prop:interacting-factor l.18088–18091). `𝒢 = G` and `f = f_int` are binders: the carrier's `𝒢`
and `f_int` at `θ ≠ 0` are not formed. DISCHARGED: the analyticity of the determinant part on the
disc and its value `0` at `t = 0`, the analyticity of `g_D^0` and `g_D^θ` and the insertion data
of `t ĉ`. WEAKER than the print, said first: a reduction; the disc is any `|t| < r` with
`r L^k M ≤ e_*^{-1+ε}` and `L^k e_* r M ≤ ε_i` for `|ĉ| ≤ M` (the print's `t_x^+`, l.17923, is
not computed here); the strip is the open carrier strip `|Im θ_μ| < c ℓ_*`, `ℓ_* = L N`, with
`146 (c + ε_i) 𝒮 ≤ 1/2`, narrower than the print's `τ_s = c_τ ℓ_*` (l.17676, l.18192);
`𝒮 = C^F (24/γ^F)³` is the print's formula (l.17440) at EXISTENTIAL `C^F ≥ 1`, `0 < γ^F ≤ 1`
chosen after `ρ` only, not the calibrated `C^F` of l.17382–17384; `B_1 = 16 g_1 C_K' p x`,
`C_K' = 1328 𝒮²`; one real twist `θ`; the existential `a'`, `ē₀` of the determinant part; the
charges below the stop are at most `q_k` (the print's `q_{j+1} = L^{1/2} q_j` gives it) with real
characters `χ² = 1`; the character at the stop is the antiperiodic one, `α_χ = π/q_k` in every
direction (l.948–949, l.6428–6431); the level masses are `m₀` and the coarse mass `L^k m₀ ≤ 1`, as
in `exists_chargeCeiling_oneCellFreeLog_connectionAct_eq`. The condition
`52 B_1 e^{-c ℓ_*} ≤ δ` is the print's fourth one-cell condition (l.18190) at the carrier's width.
On `(ℤ/L^k (L N))³`, `N = L^m K'_k`, with the blocks of side `L^k`: `G - ℓ₀(ĉ)` is analytic on
the disc, vanishes at `0`, and has modulus at most `3 δ` there. BINDER ORDER: `ρ L ε`; `∃ C^F γ^F`;
`∃ a' ē₀`; the levels and the side data; `∀ q m₀ α_χ` with their data; the strip data; the probe
and the disc; the `let`s; `∀ θ G f δ` and the premises. -/
theorem exists_oneCellError_sub_oneCellFreeLog_of_seam {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧ ∃ a' : ℝ, 0 ≤ a' ∧
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) → 1 ≤ k →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < q j ∧ q j ≤ ē₀ ∧ q j ≤ q k ∧
        ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
      0 < q k → q k ≤ 1 → αχ k = (fun _ ↦ Real.pi / q k) →
      0 < m₀ → (∀ j ≤ k, (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ {h h' cs εi g₁ p₀ x : ℝ}, 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ (L : ℝ) ^ k * m₀ / 2 → 0 ≤ εi →
      cs + εi ≤ 1 / 4 → Real.exp (cs + εi) * h ≤ 8 →
      146 * (cs + εi) * responseScaleConst CF γF ≤ 1 / 2 →
      (blockPenaltyCoeff L k)⁻¹ + 4 / ((L : ℝ) ^ k * m₀) ≤ g₁ →
      ∀ {P : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))},
      (#P : ℝ) ≤ p₀ → εi ≤ x → 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) {r M : ℝ}, 0 < r → (∀ l, |ĉ l| ≤ M) →
      (∀ (y : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (ν : Fin 3),
        ĉ ⟨y, ν⟩ ≠ 0 →
        torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) y ∈ P ∧
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (y + Pi.single ν 1) ∈ P) →
      r * (((L ^ k : ℕ) : ℝ) * M) ≤ q k ^ (-1 + ε) →
      (L : ℝ) ^ k * |q k| * r * M ≤ εi →
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))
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
    let gD : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ) → ℂ → ℂ := fun C₀ t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc C₀)
            (chamberSitePhase L k qc C₀))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀)))
            -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc C₀)
              (chamberSitePhase L k qc C₀)))) ^ i).trace / i
    ∀ (θ : Fin 3 → ℝ) {G f : ℂ → ℂ} {δ : ℝ}, δ ≤ 1 →
      52 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤ δ →
      AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r) → ContinuousOn f (Metric.ball (0 : ℂ) r) →
      (∀ t ∈ Metric.ball (0 : ℂ) r, ‖f t - 1‖ ≤ δ / 2) → G 0 = 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (G t) = Complex.exp (𝔓 ĉ t) * (f t / f 0) *
        Complex.exp (gD ((fun l : LatticeLink
            (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) ↦
          ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ)) :
            ℝ) : ℂ)) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
            fun _ ↦ Real.pi / q k) t)) →
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ ĉ t) (Metric.ball (0 : ℂ) r) ∧ G 0 - ℓ₀ ĉ 0 = 0 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) r, ‖G t - ℓ₀ ĉ t‖ ≤ 3 * δ := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, H⟩ :=
    exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe hρ (bl := 1 / 2) (by norm_num)
  obtain ⟨a', ha', ē₀, hē₀, D⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul hρ hρ1 L hL hL5 hε
      (αh := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, a', ha', ē₀, hē₀, ?_⟩
  intro m T K k hLM hodd h4 hthr hlev hk q m₀ αχ hq0 hqk0 hqk1 hαk hm₀ hm1 h h' cs εi g₁ p₀ x
    hh hh' hhop hhop' hcs hcs8 hcsμ hεi h4' hθh hsmall hg₁ P hP hεx hcond hτ ĉ r M hr hM hĉP
    hrad hrM mj ej μ qc αc 𝔓 ℓ₀ gD θ G f δ hδ1 hcδ hGa hfc hf hG0 hexp
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hb : (1 / 2 : ℝ) ≤ blockPenaltyCoeff (L : ℝ) k := by
    refine le_trans ?_ (sub_le_blockPenaltyCoeff hL1 hk)
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    have h3 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
    linarith
  have hP𝔓 : AnalyticOnNhd ℂ (𝔓 ĉ) (Metric.ball (0 : ℂ) r) :=
    D m T K k hLM hodd h4 hthr hlev mj ej αχ
      (fun j hj ↦ ⟨hm₀.le, by
        change m₀ ≤ 1 / ((L ^ j : ℕ) : ℝ)
        rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0 j)]
        linarith [hm1 j hj.le], (hq0 j hj).1, (hq0 j hj).2.1, (hq0 j hj).2.2.2⟩)
      (fun _ ↦ q k ^ (-1 + ε))
      (fun j hj ↦ ⟨Real.rpow_le_rpow_of_nonpos (hq0 j hj).1 (hq0 j hj).2.2.1 (by linarith),
        le_rfl⟩)
      (Real.rpow_pos_of_pos hqk0 _) ĉ r
      (fun l ↦ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM l)
        (Nat.cast_nonneg _)) hr.le).trans hrad)
  have h𝔓0 : 𝔓 ĉ 0 = 0 := by
    have h0 : (fun l ↦ (0 : ℂ) * (ĉ l : ℂ)) = 0 := by
      funext l
      simp
    simp only [𝔓]
    rw [h0]
    exact Finset.sum_eq_zero fun X _ ↦ accumulatedDeterminant_flow_apply_zero L m T K _ k X
  have hℓ : ∀ t, ℓ₀ ĉ t = 𝔓 ĉ t +
      gD (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
        fun _ ↦ Real.pi / q k) t := by
    intro t
    rw [← hαk]
  obtain ⟨h1, h2, h3⟩ := H (L := L) (k := k) (N := L ^ m * chamberFlowSide L m T K k) hL hb
    (blockPenaltyCoeff_le_one hL1 hk) (mul_pos (pow_pos hL0 k) hm₀) (hm1 k le_rfl) hh hh' hhop
    hhop' hcs hcs8 hcsμ hεi h4' hθh hsmall hg₁ hP hεx hcond hτ hqk0.ne' ĉ hr hM hĉP hrM θ hδ1
    hcδ hGa hP𝔓 hfc hf hG0 h𝔓0 hexp
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · have e : (fun t ↦ G t - ℓ₀ ĉ t) = fun t ↦ G t - (𝔓 ĉ t +
        gD (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          fun _ ↦ Real.pi / q k) t) := funext fun t ↦ by rw [hℓ]
    rw [e]
    exact h1
  · rw [hℓ]
    exact h2
  · rw [hℓ]
    exact h3 t ht

end AbelianGauge
