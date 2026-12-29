/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeRatioSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPlacement
public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeJet
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# The free input of the reference coefficients

QED3.tex 31a47c5 eq:transfer-free-input, first two displays (l.19835–19846):
`|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`, `J = C_b² L^{6ε}`, at the reference coefficients
`c_m = N_0^{(m)}(0)`, from the free-jet estimate eq:interacting-free-jet and the free-log bound
eq:interacting-free-log-bound of prop:interacting-one-cell (l.18185–18216).

* `exists_abs_referenceFreeCoeff_le_of_oneCellFreeLog`: the two displays at `referenceFreeCoeff`
  with the free-log bound discharged at the reference torus: the free ratio of the reference
  coefficients is the fine ratio of the one-cell analysis
  (`chamberFreeRatio_cubicBackground_eq_div`), which is `e^{ℓ_0}` on the printed disc
  (`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`) with
  `|ℓ_0| ≤ B_0` (`exists_norm_oneCellFreeLog_le`).
-/

@[expose] public section

noncomputable section

open Finset Matrix SimpleGraph EuclideanSpace CubicalCochain ChamberDirac
open scoped ContDiff NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **The stop scale and the stop charge** (QED3.tex 31a47c5 l.13336, l.17095–17101,
l.17933): for `L ≥ 1`, `h ≥ 1` and a stop scale `a_* = h/L` or `a_* = h/L²`, `a_* ≤ h`, and the
stop charge `e √a_*` of a charge `e > 0` is at least `e/L`. -/
theorem le_and_div_le_mul_sqrt_of_stopScale {L h as e : ℝ} (hL : 1 ≤ L) (hh : 1 ≤ h)
    (has : as = h / L ∨ as = h / L ^ 2) (he : 0 < e) : as ≤ h ∧ e / L ≤ e * √as := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hh0 : 0 ≤ h := le_trans zero_le_one hh
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  refine ⟨?_, ?_⟩
  · rcases has with h1 | h1 <;> rw [h1]
    · exact div_le_self hh0 hL
    · exact div_le_self hh0 hL2
  · have h2 : (1 / L) ^ 2 ≤ as := by
      rw [div_pow, one_pow]
      rcases has with h1 | h1 <;> rw [h1]
      · rw [div_le_div_iff₀ (by positivity) hL0]
        nlinarith [mul_nonneg (sub_nonneg.2 hh) (sq_nonneg L),
          mul_nonneg (sub_nonneg.2 hL) hL0.le]
      · gcongr
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h2) he.le

/-- WEAKER THAN THE PRINT, said first: the frame is the join of the frames of
`exists_norm_oneCellFreeLog_le` and of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` (their existential
constants `𝒮`, `M₀`, `a`, `a'`, `ē₀`, not identified with the print's calibration
`𝒮 = C^F (24/γ^F)³`, l.17440; two fermion thresholds on the cube side `L^m`; the first clause of
eq:interacting-one-cell-conditions, l.18190, at this statement's `𝒮`); `B_0 ≤ 1/4` (l.18191) is a
hypothesis, at the carrier's `B_0` (the print's tokens with `C_K' = 1328 𝒮²`, `C_d` the
calibration constant `determinantCalibConst`, `D_β^buf = 2r + 4`); the free mass of the
reference coefficients is the fine mass of the flow, `m_ref η = μ̂_K` (the print's
`m̄ η = μ̂_K`, l.15887, a closed condition here); the characters are antiperiodic below the stop,
`e^{i q_j α_j} = -1` (l.948–949, l.12927–12929); the reference torus is the level-zero torus of
the flow (`n` is its side) and the probe is placed in the base cell; `h ≥ 1` (l.13336), the stop
scale `a_* = h/L` or `h/L²` and `r_* > 31L + 16` (l.18188).
**eq:transfer-free-input, first two displays, at the reference coefficients, with the
free-log bound discharged** (QED3.tex 31a47c5 l.19835–19846 with prop:interacting-one-cell
l.18185–18216, eq:interacting-free-log-bound l.18207, eq:interacting-free-jet l.18413–18421), a
THEOREM: no premise is another statement's conclusion. CONCLUSION: `|c_2| ≤ J e^{-6ε}` and
`|c_4| ≤ 16 J² e^{-12ε}` at `c_m = referenceFreeCoeff n p W ρ m_ref η v β m`,
`W = (6, 6√2, 6√2, 6)`, with `J = C_b² L^{6ε}`, `C_b = 1 + √h C_β`, `C_β = 2 √h (1 + h + 3h²) B`
(l.17253–17255, l.17920–17922). `J` is a closed formula in `h`, `B`, `L`, `ε`: it does not depend
on the cutoff, the stop level `k`, the volume data `m T K`, the mesh `η`, the charge `e` or the
frame constants. Route: the free ratio of the reference coefficients is the fine ratio of the
one-cell analysis (`chamberFreeRatio_cubicBackground_eq_div`, the source read through
`periodizedSource_equivCubicalCell_congr_siteCast`); on the circle `|t| = e_*^{3ε}/C_b`, inside
the disc `|t| < e_*^{3ε}/(√h C_β)`, it is `e^{ℓ_0(t)}`
(`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`) with
`|ℓ_0(t)| ≤ B_0` (`exists_norm_oneCellFreeLog_le`); then `abs_referenceFreeCoeff_le_of_freeLog`
with `e_* = q_k ≥ e/L`. BINDER ORDER: `ρ, L, ε, α_h`; `∃ 𝒮, M₀, a, a'`; `κ`; `∃ ē₀`; `C^F, C_P^ph,
γ_w`; `m T K k` with the conditions on the cube side and the levels; `m̄`; `q α_χ`;
`β z η r B`; `p v` with the placement; `h e` with the stop scale and the stop charge `q_k`;
`μ₋`; l.18190; `B_0 ≤ 1/4`; `n`; `m_ref`. -/
theorem exists_abs_referenceFreeCoeff_le_of_oneCellFreeLog {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ a a' : ℝ, 0 ≤ a ∧ 0 ≤ a' ∧
      ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) = -1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace), L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 1 ≤ h → 0 < e →
      (η * ((L ^ k : ℕ) : ℝ) = h / L ∨ η * ((L ^ k : ℕ) : ℝ) = h / L ^ 2) →
      q k = e * √(η * ((L ^ k : ℕ) : ℝ)) → q k ≤ 1 →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
      2592 * determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) * count₀ *
            (2 * √h * (1 + h + 3 * h ^ 2) * B) ^ 2 *
            (((L ^ m : ℕ) : ℝ) ^ 2 * (2 * r + 4) ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
              8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * q k ^ (4 * ε) +
          16 * Real.exp 6 * determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) *
            ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
            ((2 * r + 4) / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) +
          16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
            ((2 * r + 4) / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            q k ^ (2 * ε) ≤ 1 / 4 →
      ∀ (n : ℕ) [NeZero n], L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) = n →
      ∀ mref : ℝ, mref * η = depthMass L mbar K →
      |referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mref η v β 2| ≤
          (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ^ 2 * (L : ℝ) ^ (6 * ε) *
            e ^ (-6 * ε) ∧
        |referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mref η v β 4| ≤
          16 * ((1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ^ 2 * (L : ℝ) ^ (6 * ε)) ^ 2 *
            e ^ (-12 * ε) := by
  obtain ⟨𝒮₁, h𝒮₁, M₁, a, ha, HF⟩ :=
    exists_norm_oneCellFreeLog_le hρ hρ1 L hL hL5 hε hε2 hαh0 hαh1
  obtain ⟨a', ha', ē₂, hē₂, 𝒮₂, h𝒮₂, M₂, HP⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp hρ hρ1 L hL hL5 hε
      hε2 hαh0 hαh1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), max M₁ M₂, a, a', ha, ha',
    fun κ hκ ↦ ?_⟩
  obtain ⟨ē₁, hē₁, HF⟩ := HF κ hκ
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hthr'
    hM₀ hk hlev h31 mbar hm q αχ hq0 hq hα hχ β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp
    hplace h e hh he hash hes hes1 μm hμm0 hμm hcond hB₀ n _ hn mref hmref ↦ ?_⟩
  subst hn
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hLinv : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1r
  have hG : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 (sub_nonneg.2 hLinv)) (div_nonneg (by norm_num) hμm0.le)
  obtain ⟨hkK1, hmk1⟩ := hlev (k - 1) (by omega)
  have hkK : k ≤ K := by omega
  have hmk : m + 1 ≤ T + (K - k) := by omega
  have hK2 : 2 ≤ chamberFlowSide L m T K k := by
    by_contra hlt
    have hle : chamberFlowSide L m T K k ≤ 1 := by omega
    have h1 : L * chamberFlowSide L m T K k ≤ L := by simpa using Nat.mul_le_mul_left L hle
    have h2 : ((L * chamberFlowSide L m T K k : ℕ) : ℝ) ≤ L := by exact_mod_cast h1
    linarith only [h31, h2, hL0]
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have has0 : 0 < η * ((L ^ k : ℕ) : ℝ) := mul_pos hη hLk
  have hh0 : 0 < h := lt_of_lt_of_le one_pos hh
  have hqk : 0 < q k := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 has0)
  have hdm : ∀ j, j ≤ K → depthMass L mbar K ≤ 1 / ((L ^ j : ℕ) : ℝ) :=
    fun j hj ↦ depthMass_le_one_div_pow_of_le hL1 hm hj
  have hμ1 : (L : ℝ) ^ k * depthMass L mbar K ≤ 1 := by
    have h1 := hdm k hkK
    rw [Nat.cast_pow] at h1
    have hLk' : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
    calc (L : ℝ) ^ k * depthMass L mbar K ≤ (L : ℝ) ^ k * (1 / (L : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h1 hLk'.le
      _ = 1 := mul_one_div_cancel hLk'.ne'
  obtain ⟨hah, heL'⟩ := le_and_div_le_mul_sqrt_of_stopScale hL1r hh hash he
  have heL : e / L ≤ q k := by
    rw [hes]
    exact heL'
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ ↦ rfl⟩
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hplace)).1
  have hχsq : ∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 :=
    fun j hj I ↦ by rw [hχ j hj I]; norm_num
  have hCβ0 : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B :=
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hh0))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh0) (by positivity))) hB
  have hCb0 : 0 < 1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.sqrt_nonneg h) hCβ0.le)
  have hx0 : 0 < q k ^ (3 * ε) := Real.rpow_pos_of_pos hqk _
  have hX2 : 0 ≤ q k ^ (2 * ε) := (Real.rpow_pos_of_pos hqk _).le
  have hP0 : 0 ≤ (2 * r + 4) / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4 :=
    add_nonneg (add_nonneg (div_nonneg (by linarith only [hr]) has0.le) (by positivity))
      (by norm_num)
  have hcond' : ∀ 𝒮' : ℝ, 1 ≤ 𝒮' → 𝒮' ≤ max 𝒮₁ 𝒮₂ →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮' ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 := by
    intro 𝒮' h1 h2
    refine le_trans ?_ hcond
    have hsq : 𝒮' ^ 2 ≤ max 𝒮₁ 𝒮₂ ^ 2 := pow_le_pow_left₀ (zero_le_one.trans h1) h2 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsq (by norm_num)) (mul_nonneg (by norm_num) hG)) hX2
  have hej : ∀ j < k, 0 < η * ((L ^ k : ℕ) : ℝ) / (L : ℝ) ^ (k - j) ∧
      η * ((L ^ k : ℕ) : ℝ) / (L : ℝ) ^ (k - j) * (L : ℝ) ^ (k - j) =
        η * ((L ^ k : ℕ) : ℝ) ∧
      q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = q k := fun j hj ↦
    ⟨div_pos has0 (pow_pos hL0 _), div_mul_cancel₀ _ (pow_pos hL0 _).ne',
      mul_rpow_div_two_eq_of_succ hL0 hq hj.le⟩
  have HFb := HF CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hkK hmk hlev
    (fun _ ↦ depthMass L mbar K) q αχ
    (fun j hj ↦ ⟨(depthMass_pos hL1 hm K).le, hdm j (by omega), (hq0 j hj).1,
      (hq0 j hj).2.trans (min_le_left _ _), hχsq j hj⟩)
    _ rfl β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v 0 ĉ
    (fun j ↦ η * ((L ^ k : ℕ) : ℝ) / (L : ℝ) ^ (k - j)) (η * ((L ^ k : ℕ) : ℝ)) (q k) h
    (2 * √h * (1 + h + 3 * h ^ 2) * B) (2 * r + 4) e hh0 he hĉ rfl hash hes hes1 rfl le_rfl
    hej h31 hk ((le_max_left _ _).trans hM₀) hK2 ((L : ℝ) ^ k * depthMass L mbar K) μm hμm0
    hμm hμ1 (q k) (αχ k) (abs_of_pos hqk).le (hcond' 𝒮₁ h𝒮₁ (le_max_left _ _))
  have HPb := HP m T K k hLM hodd h4 hthr' ((le_max_right _ _).trans hM₀) hk hlev mbar hm q αχ
    (fun j hj ↦ ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _)⟩) hq hα hχsq β z η r B
    hη hη1 hr hB hβ hβz hB₁ hB₂ p v 0 hp hplace h e he hes1 hes hah ĉ hĉ μm hμm0 hμm
    (hcond' 𝒮₂ h𝒮₂ (le_max_right _ _))
  dsimp only at HPb
  obtain ⟨-, hN⟩ := HPb
  have hball : ∀ t : ℂ, ‖t‖ = q k ^ (3 * ε) / (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) →
      t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))) := by
    intro t ht
    rw [mem_ball_zero_iff, ht]
    exact div_lt_div_of_pos_left hx0 (mul_pos (Real.sqrt_pos.2 hh0) hCβ0)
      (lt_add_of_pos_left _ one_pos)
  have hmη : 0 < mref * η := by
    rw [hmref]
    exact depthMass_pos hL1 hm K
  have key := abs_referenceFreeCoeff_le_of_freeLog
    (n := L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (p := p)
    (w := ![6, 6 * √2, 6 * √2, 6]) (mbar := mref) hρ.le (fun i ↦ (standardWeights_pos i).le)
    hmη v β hCb0 he hL0 hε.le heL hB₀ (fun t ht ↦ by
      have hP := hN t (hball t ht)
      simp only [periodizedSource_equivCubicalCell_congr_siteCast] at hP
      rw [chamberFreeRatio_cubicBackground_eq_div sum_smul_bondDirection_standard ρ (mref * η)
        (hχ 0 (by omega)), hmref]
      refine ⟨_, hP, (HFb t ht.le).trans (add_le_add le_rfl ?_)⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h𝒮₁) (le_max_left _ _) 2)
          (by norm_num)) (mul_nonneg (by norm_num) hG)) (pow_nonneg hP0 3)) hX2)
  exact ⟨key.2.2.1, key.2.2.2⟩

end AbelianGauge
