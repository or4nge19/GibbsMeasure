/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineGlobalGaugeLinear
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerShift

/-!
# The photon bound at the trajectory

QED3.tex 31a47c5 l.14864–14877, in the proof of prop:term-remainder: a mean-zero real coarse
field `A` with `‖dA‖_∞ ≤ p_*` has a real periodic gauge with `‖A^g‖_∞ ≤ 2 ℓ_*² p_*`
(l.14864–14868, from l.5900–5925), and the photon background `𝒜⁰ = H_k^ph A^g` obeys
`‖𝒜⁰‖ ≤ 2 C₀ ℓ_*² p_* < e_*^{-ε}/2` (l.14876–14877, by the fourth stop condition
`4 C₀ ℓ_*² p_* < e_*^{-ε}`, l.14838), so that `e_* ‖𝒜⁰‖_∞ < e_*^{1-ε}/2` (l.14926). In the link
variables of the carrier (the fine field `linkTransport (lineLandauMinimizer …)`, which is
`η_k H_k^ph`):

* `AbelianGauge.exists_abs_mul_linkTransport_lineLandauMinimizer_basePoint_le`: there is an
  absolute `C_ph ≥ 0` with `|q H_k (A - ∇λ₀)| ≤ L^{-k} |q| C_ph 2 N² t` for every `A` of mean zero
  with `|curl A| ≤ t`.
* `AbelianGauge.exists_photonBound_of_le`: with the NAMED hypothesis `C_ph ≤ C₀`, `|q| t ≤ e p`
  and the fourth stop condition `4 C₀ N² p ≤ e^{-ε}`, the photon bound in the form of the
  hypotheses of the step-data reductions: `|q 𝒜⁰| ≤ η_k ε_B` with `ε_B = 2 |q| C₀ N² t` and
  `ε_B ≤ e^{1-ε}/2`.

The membership in `Dom_k` (l.14869–14870) is not used: the carrier's segment is perturbed from the
twist.

## References

* QED3.tex 31a47c5: l.5889–5926, l.14420–14422, l.14838, l.14864–14877, l.14926.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

/-- **`ε_B = 2 |q| C₀ N² t ≤ e^{1-ε}/2`** (QED3.tex 31a47c5 l.14876–14877 and l.14926 with the
fourth stop condition l.14838): from `|q| t ≤ e p` and `4 C₀ N² p ≤ e^{-ε}`, for `C₀ ≥ 0`,
`N² ≥ 0` and `e > 0`. -/
theorem two_mul_abs_mul_le_rpow_one_sub_div_two {q t e ε C₀ p N2 : ℝ} (hC₀ : 0 ≤ C₀)
    (hN2 : 0 ≤ N2) (he0 : 0 < e) (hqt : |q| * t ≤ e * p) (hs₄ : 4 * C₀ * N2 * p ≤ e ^ (-ε)) :
    2 * |q| * C₀ * N2 * t ≤ e ^ (1 - ε) / 2 := by
  have hc : 0 ≤ 2 * C₀ * N2 := mul_nonneg (mul_nonneg zero_le_two hC₀) hN2
  have h1 : 2 * |q| * C₀ * N2 * t ≤ 2 * C₀ * N2 * (e * p) := by
    calc 2 * |q| * C₀ * N2 * t = 2 * C₀ * N2 * (|q| * t) := by ring
      _ ≤ 2 * C₀ * N2 * (e * p) := mul_le_mul_of_nonneg_left hqt hc
  have h3 : e * e ^ (-ε) = e ^ (1 - ε) := by
    rw [sub_eq_add_neg, Real.rpow_add he0, Real.rpow_one]
  calc 2 * |q| * C₀ * N2 * t ≤ e / 2 * (4 * C₀ * N2 * p) := h1.trans_eq (by ring)
    _ ≤ e / 2 * e ^ (-ε) := mul_le_mul_of_nonneg_left hs₄ (div_nonneg he0.le zero_le_two)
    _ = e ^ (1 - ε) / 2 := by rw [← h3]; ring

/-- **The photon field at the base-point gauge is bounded by the curvature** (QED3.tex 31a47c5
l.14864–14877, in the link variables of the carrier): there is `C_ph ≥ 0`, an absolute constant,
such that for all `L ≥ 1`, `k`, `N`, every charge `q` and every real coarse field `A` on `(ℤ/N)³`
of mean zero (`dirMean A = 0`) with `|curl A| ≤ t`, the fine photon field at the base-point gauge
`A^g = A - ∇λ₀` (`λ₀` the base-point potential at `0`, l.14864–14868) has
`|q H_k A^g| ≤ L^{-k} |q| C_ph 2 N² t` on every fine link (`H_k^ph = L^k H_k`, l.14871–14875).
Weaker than the print, first: `C_ph` is existential, not the print's `C₀` (l.14420–14422); the
statement at the print's `C₀` is `exists_photonBound_of_le`. -/
theorem exists_abs_mul_linkTransport_lineLandauMinimizer_basePoint_le :
    ∃ Cph : ℝ, 0 ≤ Cph ∧ ∀ (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ}
      (hT : T = L ^ k * N) (q t : ℝ), 0 ≤ t →
      ∀ A ∈ terminalSmall (Fin 3) N t, dirMean A = 0 →
      ∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
        (A - gradient (Pi.single · 1) (basePointPotential A 0))) l| ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * (|q| * (Cph * (2 * (N : ℝ) ^ 2 * t))) := by
  obtain ⟨C, hC, hH⟩ := exists_mul_abs_lineLandauMinimizer_basePoint_le (Fin 3)
  refine ⟨C, hC, fun L _ k N _ T hT q t ht A hA hmean l ↦ ?_⟩
  have hsum : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0 := fun μ ↦ by
    have h := congrFun hmean μ
    simp only [dirMean, Pi.zero_apply, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at h
    exact h.resolve_left Fintype.card_ne_zero
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hc : ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) = 2 := by simp
  have hb : ∀ l', |lineLandauMinimizer L N k
      (A - gradient (Pi.single · 1) (basePointPotential A 0)) l'| ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * (C * (2 * (N : ℝ) ^ 2 * t)) := fun l' ↦ by
    have h1 := hH L k N A t ht hA hsum l'
    rw [hc] at h1
    calc |lineLandauMinimizer L N k (A - gradient (Pi.single · 1) (basePointPotential A 0)) l'|
        = ((L ^ k : ℕ) : ℝ)⁻¹ * (((L ^ k : ℕ) : ℝ) * |lineLandauMinimizer L N k
          (A - gradient (Pi.single · 1) (basePointPotential A 0)) l'|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLk.ne', one_mul]
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (C * (2 * (N : ℝ) ^ 2 * t)) :=
          mul_le_mul_of_nonneg_left (by rw [Nat.cast_pow]; exact h1) (inv_nonneg.2 hLk.le)
  rw [abs_mul]
  calc |q| * |linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
        (A - gradient (Pi.single · 1) (basePointPotential A 0))) l|
      ≤ |q| * (((L ^ k : ℕ) : ℝ)⁻¹ * (C * (2 * (N : ℝ) ^ 2 * t))) :=
        mul_le_mul_of_nonneg_left (abs_linkTransport_le _ _ hb l) (abs_nonneg q)
    _ = ((L ^ k : ℕ) : ℝ)⁻¹ * (|q| * (C * (2 * (N : ℝ) ^ 2 * t))) := by ring

/-- **The photon bound at the trajectory in the form of the step-data reductions** (QED3.tex
31a47c5 l.14864–14877 and l.14926, with the fourth stop condition l.14838): there is `C_ph ≥ 0`
such that, for all `L ≥ 1`, `k`, `N`, a charge `q`, a curvature bound `t ≥ 0`, `e > 0`, `ε`, `C₀`,
`p` with the NAMED hypothesis `C_ph ≤ C₀` (the print's one `C₀` dominates the photon row sums,
l.14420–14422, the first entry of l.21030), `|q| t ≤ e p` and `4 C₀ N² p ≤ e^{-ε}`: every real
coarse field `A` of mean zero with `|curl A| ≤ t` has, at the base-point gauge `A^g = A - ∇λ₀`,
`|q H_k A^g| ≤ L^{-k} ε_B` on every fine link with `ε_B = 2 |q| C₀ N² t`, and
`ε_B ≤ e^{1-ε}/2`. These are the hypotheses `hA0`, `hεB` of the step-data reductions at
`𝒜⁰ = H_k A^g`, and the premise on the photon field of the composition into prop:term-remainder
at the gauge map `A ↦ A - ∇λ₀`. Weaker than the print, first: `C_ph ≤ C₀` is a hypothesis
(`C_ph` is existential); `|q| t ≤ e p` is a hypothesis (in the print's normalisation `t = p_*`
and the charge is `e_*`; at the curvature scale of the carrier's terminal small set,
`t = towerCurlScale L k * p`, it reads `|q| c_k ≤ e`); the fourth stop condition is `≤` here and
strict in the print. -/
theorem exists_photonBound_of_le :
    ∃ Cph : ℝ, 0 ≤ Cph ∧ ∀ (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ}
      (hT : T = L ^ k * N) (q t e ε C₀ p : ℝ), Cph ≤ C₀ → 0 ≤ t → 0 < e →
      |q| * t ≤ e * p → 4 * C₀ * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) →
      (∀ A ∈ terminalSmall (Fin 3) N t, dirMean A = 0 →
        ∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
          (A - gradient (Pi.single · 1) (basePointPotential A 0))) l| ≤
          ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * C₀ * (N : ℝ) ^ 2 * t)) ∧
      2 * |q| * C₀ * (N : ℝ) ^ 2 * t ≤ e ^ (1 - ε) / 2 := by
  obtain ⟨C, hC, hph⟩ := exists_abs_mul_linkTransport_lineLandauMinimizer_basePoint_le
  refine ⟨C, hC, fun L _ k N _ T hT q t e ε C₀ p hCph ht he0 hqt hs₄ ↦ ⟨fun A hA hmean l ↦ ?_,
    two_mul_abs_mul_le_rpow_one_sub_div_two (hC.trans hCph) (sq_nonneg _) he0 hqt hs₄⟩⟩
  have hLk : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h2t : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2 * t := mul_nonneg (by positivity) ht
  refine (hph L k N hT q t ht A hA hmean l).trans (mul_le_mul_of_nonneg_left ?_ hLk)
  calc |q| * (C * (2 * (N : ℝ) ^ 2 * t)) ≤ |q| * (C₀ * (2 * (N : ℝ) ^ 2 * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCph h2t) (abs_nonneg q)
    _ = 2 * |q| * C₀ * (N : ℝ) ^ 2 * t := by ring

end AbelianGauge
