/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedInteractionConstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityTunedStopComposed
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInteractionField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingEntries

/-!
# The tuned interaction at a twisted block field: its norm, the entries of `K_E` and `𝒜_4`

QED3_supplement.tex, Proposition 6.2, proof, Step 1 (l.5139–5152): "in Step 9, the bound on
`∑_X E_{k⋆}` in the norm `|·|_{aw₂}`, the bounds on `K_E` and on `𝒜_4` in terms of `δ_⋆` and
`δ_2`" are carried out at `A_{k⋆} = A' = A + c_θ`. Step 9 of the proof of Theorem 5.16
(l.4596–4604): `|∑_X E_{k⋆}(X; Ω, H^♯ Ψ)|_{aw₂} ≤ 4 e_⋆^{1/4-6ε} K_pol (ℓ_⋆/M)³` with
`aw₂ = C_0⁻¹ e_⋆^{-1/4+ε}`; "Therefore the moduli of the entries of `K_E` have a sum not larger
than `ℓ_⋆³ δ_⋆`, and `|𝒜_4|_1 ≤ ℓ_⋆³ δ_2`", `δ_⋆ = 4 C_0² K_pol M⁻³ e_⋆^{3/4-8ε}`,
`δ_2 = 4 C_0⁴ K_pol M⁻³ e_⋆^{5/4-10ε}`. `ChamberTunedInteractionConstant` has the first bound
at a constant field.

* `AbelianGauge.Extraction.sum_norm_pairCoeff_le_and_sum_norm_repr_card_four_le`: the second
  sentence at every element of the Grassmann algebra.
* `AbelianGauge.abs_mul_linkTransport_lineLandauMinimizer_le_terminalCalibConst`: the photon
  premise `|q H_k B| ≤ L^{-k} |q| C_0 σ` at every coarse field with `|B| ≤ σ`.
* `exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd`: the
  three bounds at the stop of the tuned trajectory, at the photon field of `A + c_θ` for every
  terminal field `A` of mean zero with `|A| ≤ σ`, under numerical premises, at every Wilson
  parameter `0 < ρ ≤ 1`; `..._wilson`: its instance at `A^g + c_θ`.
* `AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd`: the
  same from the membership of a charge ceiling in the terminal ceiling set, at every terminal
  field with `|A| ≤ ℓ_⋆^{5/2} P` (a coclosed `A` by (K24), and `A^g`).
* `AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson`:
  the same from the membership of a charge ceiling in the terminal ceiling set.
* The two statements without the suffix `_wilson`: their instances at `ρ = 1/2`.

Not proved here: the two inequalities for `ℓ_⋆³ δ_⋆` and `δ_2` derived from the terminal
smallness (l.4605–4608); the coefficients of `𝒜_4` as covariances (l.4593–4594).

## References

* QED3_supplement.tex: l.4596–4608, l.5139–5152, l.5175–5178.
* QED3.tex 31a47c5: l.14864–14877, l.14937–14946, l.17424–17431, l.21151–21169.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge.Extraction

/-- `(e^{-1/4+ε})² e^{3/4-8ε} = e^{1/4-6ε}`. -/
theorem rpow_neg_quarter_sq_mul {e ε : ℝ} (he : 0 < e) :
    (e ^ (-1 / 4 + ε)) ^ 2 * e ^ (3 / 4 - 8 * ε) = e ^ (1 / 4 - 6 * ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
  congr 1
  push_cast
  ring

/-- `(e^{-1/4+ε})⁴ e^{5/4-10ε} = e^{1/4-6ε}`. -/
theorem rpow_neg_quarter_pow_four_mul {e ε : ℝ} (he : 0 < e) :
    (e ^ (-1 / 4 + ε)) ^ 4 * e ^ (5 / 4 - 10 * ε) = e ^ (1 / 4 - 6 * ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
  congr 1
  push_cast
  ring

/-- If `(C₀⁻¹ x)ⁿ S ≤ B` and `B = xⁿ Y` with `C₀, x > 0`, then `S ≤ C₀ⁿ Y`. -/
theorem le_pow_mul_of_inv_mul_pow_mul_le {C₀ x S B Y : ℝ} {n : ℕ} (hC : 0 < C₀) (hx : 0 < x)
    (h : (C₀⁻¹ * x) ^ n * S ≤ B) (hB : B = x ^ n * Y) : S ≤ C₀ ^ n * Y := by
  have ha : 0 < (C₀⁻¹ * x) ^ n := pow_pos (mul_pos (inv_pos.2 hC) hx) n
  refine le_of_mul_le_mul_left (h.trans_eq ?_) ha
  have hinv : (C₀ ^ n)⁻¹ * C₀ ^ n = 1 := inv_mul_cancel₀ (pow_pos hC n).ne'
  rw [hB, mul_pow, inv_pow]
  linear_combination (-(x ^ n * Y)) * hinv

/-- If `x = 0` and `b ≤ B` with `c ≥ 0`, then `4 x y z + b c ≤ B c`. -/
theorem four_mul_mul_mul_add_mul_le_of_eq_zero {x y z b B c : ℝ} (hx : x = 0) (hb : b ≤ B)
    (hc : 0 ≤ c) : 4 * x * y * z + b * c ≤ B * c := by
  rw [hx, mul_zero, zero_mul, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_right hb hc

/-- **The entries of `K_E` and the part `𝒜_4` from the weighted norm of the interaction**
(QED3_supplement.tex l.4601–4604: "Therefore the moduli of the entries of `K_E` have a sum not
larger than `ℓ_⋆³ δ_⋆`, and `|𝒜_4|_1 ≤ ℓ_⋆³ δ_2`"): if an element `x` of the Grassmann algebra
has `‖x‖_{aw₂} ≤ 4 e^{1/4-6ε} c K₃` at the weight `aw₂ = C₀⁻¹ e^{-1/4+ε}` (`C₀, e > 0`), then
the moduli of its coefficients of `ψ̄_i ψ_j` have a sum at most `C₀² · 4 c e^{3/4-8ε} K₃`, and
the moduli of its coefficients of degree four a sum at most `C₀⁴ · 4 c e^{5/4-10ε} K₃`. With
`c = K_pol` and `K₃ = (ℓ_⋆/M)³` the two right sides are `ℓ_⋆³ δ_⋆` and `ℓ_⋆³ δ_2`. The second
sum runs over all monomials of degree four; the print's `𝒜_4` is the part of degree `(2, 2)`,
a subfamily. -/
theorem sum_norm_pairCoeff_le_and_sum_norm_repr_card_four_le {κ : Type*} [Fintype κ]
    [LinearOrder κ] {C₀ e ε c K3 : ℝ} (hC : 0 < C₀) (he : 0 < e)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (h : weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) x ≤
      4 * e ^ (1 / 4 - 6 * ε) * (c * K3)) :
    ∑ i : κ, ∑ j : κ, ‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ ≤
        C₀ ^ 2 * (4 * c * e ^ (3 / 4 - 8 * ε) * K3) ∧
      ∑ S : Finset (κ ×ₗ Fin 2) with S.card = 4,
          ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr x S‖ ≤
        C₀ ^ 4 * (4 * c * e ^ (5 / 4 - 10 * ε) * K3) := by
  have hx : 0 < e ^ (-1 / 4 + ε) := Real.rpow_pos_of_pos he _
  have ha : 0 ≤ C₀⁻¹ * e ^ (-1 / 4 + ε) := (mul_pos (inv_pos.2 hC) hx).le
  refine ⟨le_pow_mul_of_inv_mul_pow_mul_le hC hx ((sq_mul_sum_norm_pairCoeff_le ha x).trans h)
      ?_, le_pow_mul_of_inv_mul_pow_mul_le hC hx
      ((ExteriorAlgebra.pow_mul_sum_norm_repr_card_eq_le_weightedCoeffNorm
        (b := Pi.basisFun ℂ (κ ×ₗ Fin 2)) ha 4 x).trans h) ?_⟩
  · rw [← rpow_neg_quarter_sq_mul he]
    ring
  · rw [← rpow_neg_quarter_pow_four_mul he]
    ring

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The photon premise at a terminal field of bounded sup norm** (QED3.tex 31a47c5
l.14420–14422, the photon rows, at the calibrated `C₀` of eq:constants-terminal-calibration
l.21030–21041): for the kernel clause of the photon constants, odd `L` and every real coarse
field `B` with `|B| ≤ σ` on every link, `|q H_k B| ≤ L^{-k} (|q| C₀ σ)` on every fine link,
`C₀ = terminalCalibConst C_P γ_P C^F γ^F`. At the base-point gauge `B = A^g`, `σ = 2 N² t`, this
is the first clause of `photonBound_terminalCalibConst`; a coclosed `B` of mean zero with
`|curl B| ≤ t` has `σ = N^{5/2} t` by (K24). -/
theorem abs_mul_linkTransport_lineLandauMinimizer_le_terminalCalibConst {CP γP : ℝ}
    (hCP : 0 ≤ CP) (hγP : 0 < γP)
    (hP : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CP * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (CF γF : ℝ) {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N] {T : ℕ}
    (hT : T = L ^ k * N) (q : ℝ) (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σB : ℝ}
    (hB : ∀ c, |B c| ≤ σB) (l : LatticeLink (Fin 3 → ZMod T) (Fin 3)) :
    |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k B) l| ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * (|q| * terminalCalibConst CP γP CF γF * σB) := by
  have hσ : 0 ≤ σB := (abs_nonneg _).trans (hB ⟨0, 0⟩)
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hCph := three_mul_mul_latticeExpSum_le_terminalCalibConst hCP hγP.le CF γF
  have hb : ∀ l', |lineLandauMinimizer L N k B l'| ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * (terminalCalibConst CP γP CF γF * σB) := by
    intro l'
    have h1 := mul_abs_lineLandauMinimizer_le_photonRow hCP hγP
      (abs_lineLandauMinimizer_single_le_of_odd hP hL k N) B hB l'
    calc |lineLandauMinimizer L N k B l'|
        = ((L ^ k : ℕ) : ℝ)⁻¹ * (((L ^ k : ℕ) : ℝ) * |lineLandauMinimizer L N k B l'|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLk.ne', one_mul]
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (terminalCalibConst CP γP CF γF * σB) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hLk.le)
          rw [Nat.cast_pow]
          exact h1.trans (mul_le_mul_of_nonneg_right hCph hσ)
  rw [abs_mul]
  calc |q| * |linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k B) l|
      ≤ |q| * (((L ^ k : ℕ) : ℝ)⁻¹ * (terminalCalibConst CP γP CF γF * σB)) :=
        mul_le_mul_of_nonneg_left (abs_linkTransport_le _ _ hb l) (abs_nonneg q)
    _ = ((L ^ k : ℕ) : ℝ)⁻¹ * (|q| * terminalCalibConst CP γP CF γF * σB) := by ring

/-- `n^{5/2} = n^{1/2} n²` for `n > 0`. -/
theorem rpow_five_halves_eq_rpow_half_mul_sq {n : ℝ} (hn : 0 < n) :
    n ^ (5 / 2 : ℝ) = n ^ (1 / 2 : ℝ) * n ^ 2 := by
  rw [← Real.rpow_natCast n 2, ← Real.rpow_add hn]
  norm_num

/-- **`2 n² ≤ n^{5/2}` for `n ≥ 4`**: the base-point bound `2 ℓ² P` of the photon field lies
below the coclosed bound `ℓ^{5/2} P` of (K24) (QED3_supplement.tex l.5329–5331). -/
theorem two_mul_sq_le_rpow_five_halves {n : ℝ} (hn : 4 ≤ n) : 2 * n ^ 2 ≤ n ^ (5 / 2 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have h2 : 2 ≤ n ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √n := Real.sqrt_le_sqrt (by linarith)
  rw [rpow_five_halves_eq_rpow_half_mul_sq hn0]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg n)

/-- **The sup-norm calibration at the stop** (QED3_supplement.tex l.5329–5331 with the fourth
stop condition, QED3.tex 31a47c5 l.14838): for `0 < e ≤ 1`, `ε ≤ 1/4`, `C₀ ≥ 1`, `n ≥ 1` and
`P ≥ 0`, if `4 C₀ n² ≤ e^{-ε}`, `4 C₀ n² P ≤ e^{-ε}` and `e^{1/2} ≤ 2 c_δ`, then
`e C₀ (n^{5/2} P) ≤ c_δ`: `n^{1/2} ≤ n² ≤ e^{-ε}/4` and `e C₀ n² P ≤ e^{1-ε}/4`, so the
product is at most `e^{1-2ε}/16 ≤ e^{1/2}/16`. -/
theorem mul_mul_rpow_five_halves_mul_le {e C₀ n P ε cδ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε : ε ≤ 1 / 4) (hC : 1 ≤ C₀) (hn : 1 ≤ n) (hP : 0 ≤ P)
    (h4 : 4 * C₀ * n ^ 2 ≤ e ^ (-ε)) (h4P : 4 * C₀ * n ^ 2 * P ≤ e ^ (-ε))
    (hcδ : e ^ (1 / 2 : ℝ) ≤ 2 * cδ) :
    e * C₀ * (n ^ (5 / 2 : ℝ) * P) ≤ cδ := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hhalf : n ^ (1 / 2 : ℝ) ≤ n ^ 2 := by
    rw [← Real.rpow_natCast n 2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hCn : 1 * n ^ 2 ≤ C₀ * n ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg n)
  have hn2 : 4 * n ^ 2 ≤ e ^ (-ε) := by linarith
  have hX0 : 0 ≤ e * C₀ * n ^ 2 * P :=
    mul_nonneg (mul_nonneg (mul_nonneg he0.le (by linarith)) (sq_nonneg n)) hP
  have hX1 := mul_le_mul_of_nonneg_left h4P he0.le
  have hX : 4 * (e * C₀ * n ^ 2 * P) ≤ e * e ^ (-ε) := by linarith
  have he' : 0 < e ^ (-ε) := Real.rpow_pos_of_pos he0 _
  have hee : e * e ^ (-ε) * e ^ (-ε) ≤ e ^ (1 / 2 : ℝ) := by
    have h : e * e ^ (-ε) * e ^ (-ε) = e ^ (1 + -ε + -ε) := by
      rw [Real.rpow_add he0, Real.rpow_add he0, Real.rpow_one]
    rw [h]
    exact Real.rpow_le_rpow_of_exponent_ge he0 he1 (by linarith)
  calc e * C₀ * (n ^ (5 / 2 : ℝ) * P) = n ^ (1 / 2 : ℝ) * (e * C₀ * n ^ 2 * P) := by
        rw [rpow_five_halves_eq_rpow_half_mul_sq hn0]
        ring
    _ ≤ n ^ 2 * (e * C₀ * n ^ 2 * P) := mul_le_mul_of_nonneg_right hhalf hX0
    _ ≤ (e ^ (-ε) / 4) * (e * e ^ (-ε) / 4) :=
        mul_le_mul (by linarith) (by linarith) hX0 (div_nonneg he'.le (by norm_num))
    _ = e * e ^ (-ε) * e ^ (-ε) / 16 := by ring
    _ ≤ cδ := by
        have h0 : 0 ≤ e * e ^ (-ε) * e ^ (-ε) := mul_nonneg (mul_nonneg he0.le he'.le) he'.le
        linarith

/-- **The base-point gauge representative is admissible** (QED3.tex 31a47c5 l.5900–5922 and
l.14866–14870): for a real `A` of mean zero in each direction on `(ℤ/N)³` with `|curl A| ≤ P`,
`P ≥ 0`, the representative `A^g = A - ∇λ₀` has `|curl A^g| ≤ P`, mean zero in each direction,
and `|A^g| ≤ 2 N² P` on every link (`abs_sub_gradient_basePointPotential_le_card_sub_one_mul_sq`
at `d = 3`). -/
theorem sub_gradient_basePointPotential_mem_terminalSmall {N : ℕ} [NeZero N] {P : ℝ}
    (hP : 0 ≤ P) {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hA : A ∈ terminalSmall (Fin 3) N P) (hmean : dirMean A = 0) :
    A - gradient (Pi.single · 1) (basePointPotential A 0) ∈ terminalSmall (Fin 3) N P ∧
      dirMean (A - gradient (Pi.single · 1) (basePointPotential A 0)) = 0 ∧
      ∀ c, |(A - gradient (Pi.single · 1) (basePointPotential A 0)) c| ≤
        2 * (N : ℝ) ^ 2 * P := by
  have hA' : ∀ Q, |Abelian.curl (Pi.single · 1) A Q| ≤ P := hA
  have hsum : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0 := fun μ ↦ by
    have h := congrFun hmean μ
    simp only [dirMean, Pi.zero_apply, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at h
    exact h.resolve_left Fintype.card_ne_zero
  have hcurl : Abelian.curl (Pi.single · 1)
      (A - gradient (Pi.single · 1) (basePointPotential A 0)) =
      Abelian.curl (Pi.single · 1) A := by
    rw [map_sub, curl_gradient, sub_zero]
  have h1 : ∀ Q, |Abelian.curl (Pi.single · 1)
      (A - gradient (Pi.single · 1) (basePointPotential A 0)) Q| ≤ P := fun Q ↦ by
    rw [hcurl]
    exact hA' Q
  refine ⟨h1, by rw [dirMean_sub, dirMean_gradient, hmean, sub_zero], fun c ↦ ?_⟩
  have h := abs_sub_gradient_basePointPotential_le_card_sub_one_mul_sq A 0 hA' hP hsum c
  have hc2 : ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) = 2 := by simp
  rw [hc2] at h
  exact h

/-- REDUCTION on numerical premises, named first and all derived from the terminal ceiling set
in `exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd`: the decay of
the Landau minimizer with constants `C_P`, `γ_P`; the frame of the controlled pair (the
charge-sum condition, `v_K ≥ 15`, the scale conditions); the calibration premise
`e_⋆ C_0 σ ≤ c_δ` for the sup bound `σ` of the terminal field; `226 𝒮² ≤ C_0²`. WEAKER THAN
THE PRINT, besides: the third sum over all monomials of degree four.

**The three bounds of Step 9 at `A' = A + c_θ` on the tuned trajectory, at every terminal field
of bounded sup norm, under numerical premises, at every Wilson parameter `0 < ρ ≤ 1`**
(QED3_supplement.tex l.5150 with l.4596–4604; Step 1 forms the objects at `A_{k⋆} = A + c_θ`,
l.5139–5152): at the stop level `j + 1 = k_*`, for every `θ` and every real `A` of mean zero in
each direction with `|curl A| ≤ P ≤ v_*^p` and `|A| ≤ σ` on every link, the evaluated
interaction `V = I_{k⋆}^x[m_{k⋆}, 𝓔_{k⋆}](H_{k⋆}^ph(A + c_θ), 0)` of the produced mass and
activity of the tuned initial pair satisfies (1) `‖V‖_{aw₂} ≤ 4 e_⋆^{1/4-6ε} K_pol (ℓ_⋆/M)³` at
`aw₂ = C_0⁻¹ e_⋆^{-1/4+ε}`; (2) the moduli of its coefficients of `ψ̄_a ψ_c` have a sum at most
`C_0² · 4 K_pol e_⋆^{3/4-8ε} (ℓ_⋆/M)³`; (3) the moduli of its coefficients of degree four have a
sum at most `C_0⁴ · 4 K_pol e_⋆^{5/4-10ε} (ℓ_⋆/M)³`. Proof: the photon premise at the field
(`abs_mul_linkTransport_lineLandauMinimizer_le_terminalCalibConst`, `ε_B = e_⋆ C_0 σ`) and the
field rows (`exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson`), the domain
clause at the zero gauge
(`exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow`) and the
controlled pair (`m_{k⋆} = 0`, `‖𝓔_{k⋆}‖ ≤ 4 e_⋆^{1/4-6ε}`; `0 < ρ ≤ 1` there). The base-point
gauge representative `A^g` is an instance at `σ = 2 ℓ_⋆² P`
(`exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_wilson`). -/
theorem exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ σB : ℝ,
      Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF * σB ≤ cδ →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 → (∀ c, |A c| ≤ σB) →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction ρ ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced ρ L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd ρ bE mbar p0 r).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl (A + fun l : LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / ((Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) : ℕ) : ℝ)))) 0) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (fun _ ↦ (terminalCalibConst CP γP CF γF)⁻¹ * (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε)) V ≤ 4 * (Real.exp (-depthLogCharge L
        vK (K - (j + 1)))) ^ (1 / 4 - 6 * ε) * (count₀ * ((L * chamberFlowSide L m T K (j + 1) : ℕ)
        : ℝ) ^ 3) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) ∧
      ∑ S : Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin
        2)) ×ₗ Fin 2) with S.card = 4, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
        L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤
        (terminalCalibConst CP γP CF γF) ^ 4 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j
        + 1)))) ^ (5 / 4 - 10 * ε) * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, HI⟩ :=
    exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson hρ hα0 hα1
  refine ⟨𝒮, h𝒮, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  have hL1 : 1 < L := by omega
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL1
  refine ((exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate (ρ := ρ)
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    ((tendsto_pow_atTop_atTop_of_one_lt hLr).eventually_ge_atTop (max 5 M₀))).mono
    fun m hm p ↦ ?_
  obtain ⟨Hm, hM0m⟩ := hm
  obtain ⟨ē₁, hē₁, Hc⟩ := Hm p0
  obtain ⟨ē₂, hē₂, Hd⟩ :=
    exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow hα0 hα1 L
      hL hL13 bE m p hε.le hεbar
  refine ⟨min (min ē₁ ē₂) 1, lt_min (lt_min hē₁ hē₂) one_pos, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0
    hmbar hstop j hj P hP0 hPle σB hδσ h226 θ A hA hmean hσB
  have hC1 : 1 ≤ terminalCalibConst CP γP CF γF := one_le_terminalCalibConst CP γP hCF hγF
  have hC0 : 0 ≤ terminalCalibConst CP γP CF γF := zero_le_one.trans hC1
  have he0 : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have he1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    rw [hj]
    exact hstop.trans (min_le_right _ _)
  have hvK0 : 0 < vK := by linarith only [hvK]
  have hdata := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT hK
  have hjK : j + 1 ≤ K := hj.le.trans hdata.2.1
  have h13s : 13 ≤ chamberFlowSide L m T K (j + 1) := (hdata.2.2.2 _ hj.le).2
  have hκ0 : decay₀ ≤ κd := by linarith only [hκd1, decay₀_nonneg]
  -- the controlled pair of the tuned trajectory
  have hctrl := Hc r T K vK mbar c _ rfl hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    ((hstop.trans (min_le_left _ _)).trans (min_le_left _ _))
  dsimp only at hctrl
  obtain ⟨hP, -, -, hmzero, -, -, Hb, -⟩ := hctrl
  have hfst : ∀ {a b : ℝ}, chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r = (a, b) →
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 = a := fun h ↦ by rw [h]
  have hPm := hfst hP
  rw [← hPm] at hmzero Hb
  have hz : (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m
    T K vK ε α κd ρ bE mbar p0 r).1 (j + 1)).1 = 0 := by
    rw [hj]
    exact hmzero
  have hbound := (Hb (j + 1) hj.le).2.2.1
  -- the window of the stop
  have hM5 : (5 : ℝ) ≤ (L : ℝ) ^ m := (le_max_left _ _).trans hM0m
  have hM₀ : M₀ ≤ ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact (le_max_right _ _).trans hM0m
  have hM4 : 4 < L ^ m := by exact_mod_cast (by linarith only [hM5] : (4 : ℝ) < (L : ℝ) ^ m)
  have hMpos : 0 < L ^ m := pow_pos (NeZero.pos L) m
  have hL0 : (0 : ℝ) < L := by linarith only [hLr]
  have hμ : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  have hμ1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 := by
    have Hμ := mul_le_mul_of_nonneg_left (depthMass_le_one_div_pow_of_le hL1 hmbar hjK)
      (pow_pos hL0 (j + 1)).le
    rw [Nat.cast_pow, mul_one_div_cancel (pow_ne_zero _ hL0.ne')] at Hμ
    exact Hμ
  have hN3 : 3 * L ^ m + 1 ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := by
    have h := Nat.mul_le_mul hL13 (Nat.mul_le_mul (le_refl (L ^ m)) h13s)
    linarith only [h, hMpos]
  have h4S : 4 * 𝒮 ≤ terminalCalibConst CP γP CF γF := by
    by_contra hcon
    have hlt := not_le.1 hcon
    have hpos : (0 : ℝ) < 4 * 𝒮 + terminalCalibConst CP γP CF γF := by
      linarith only [h𝒮, hC0]
    have hprod := mul_pos (sub_pos.2 hlt) hpos
    nlinarith only [hprod, h226, sq_nonneg 𝒮]
  have := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  -- the photon bound, the domain clause and the field rows
  have hph := abs_mul_linkTransport_lineLandauMinimizer_le_terminalCalibConst hCP hγP hLan CF γF
    hL (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) rfl
    (Real.exp (-depthLogCharge L vK (K - (j + 1)))) A hσB
  have hεδ : |Real.exp (-depthLogCharge L vK (K - (j + 1)))| *
      terminalCalibConst CP γP CF γF * σB ≤ cδ := by
    rw [abs_of_pos he0]
    exact hδσ
  have hζ := Hd r T K vK hvK0 hscale h31 hT hK
    ((hstop.trans (min_le_left _ _)).trans (min_le_right _ _)) j hj P hP0 hPle
    (fun _ ↦ 0) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) θ A hA hmean
  have h0 : A - gradient (Pi.single · 1)
      ((fun _ ↦ (0 : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) → ℝ)) A) =
      A := by
    simp only [map_zero, sub_zero]
  rw [h0] at hζ
  have hn := HI L hL hL1 (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) (L *
    chamberFlowSide L m T K (j + 1)) (Nat.succ_le_succ (Nat.zero_le j)) (by ring) hL.pow hM4 hN3 hM₀
    ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε κd
    (terminalCalibConst CP γP CF γF) hμ.le hμ1 he0 he1 hε.le hκ0 h4S (chamberFlowPairProduced ρ
    L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
    (j + 1)).2 ((((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 (j + 1)).1 : ℝ)) : ℂ) θ (fun _ ↦
    Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) A _ hph hεδ hζ
  have hms : ‖((((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair
    L m T K vK ε α κd ρ bE mbar p0 r).1 (j + 1)).1 : ℝ)) : ℂ)‖ = 0 := by
    rw [hz, Complex.ofReal_zero, norm_zero]
  have hfin := hn.trans (four_mul_mul_mul_add_mul_le_of_eq_zero hms hbound
    (by unfold count₀; positivity))
  intro V hV
  subst hV
  exact ⟨hfin, sum_norm_pairCoeff_le_and_sum_norm_repr_card_four_le (zero_lt_one.trans_le hC1)
    he0 _ hfin⟩

/-- REDUCTION on numerical premises, named first and all derived from the terminal ceiling set
in `exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson`: the decay of
the Landau minimizer with constants `C_P`, `γ_P`; the frame of the controlled pair (the
charge-sum condition, `v_K ≥ 15`, the scale conditions); the calibration premises
`2 e_⋆ C_0 ℓ_⋆² P ≤ c_δ` and `4 C_0 ℓ_⋆² P ≤ e_⋆^{-ε}`; `226 𝒮² ≤ C_0²`. WEAKER THAN THE PRINT,
besides: the gauge representative `A^g = A - ∇λ₀`; the third sum over all monomials of degree
four.

**The three bounds of Step 9 at `A' = A + c_θ` on the tuned trajectory, under numerical
premises, at every Wilson parameter `0 < ρ ≤ 1`** (QED3_supplement.tex l.5150 with l.4596–4604,
at the supplement's `0 < ρ < 1`, l.4412): at the stop level `j + 1 = k_*`, for every `θ` and
every mean-zero real `A` with `|curl A| ≤ P ≤ v_*^p`, the evaluated interaction
`V = I_{k⋆}^x[m_{k⋆}, 𝓔_{k⋆}](H_{k⋆}^ph(A^g + c_θ), 0)` of the produced mass and activity of
the tuned initial pair satisfies (1) `‖V‖_{aw₂} ≤ 4 e_⋆^{1/4-6ε} K_pol (ℓ_⋆/M)³` at
`aw₂ = C_0⁻¹ e_⋆^{-1/4+ε}`; (2) the moduli of its coefficients of `ψ̄_a ψ_c` have a sum at most
`C_0² · 4 K_pol e_⋆^{3/4-8ε} (ℓ_⋆/M)³`; (3) the moduli of its coefficients of degree four have a
sum at most `C_0⁴ · 4 K_pol e_⋆^{5/4-10ε} (ℓ_⋆/M)³`. Proof: the photon bound
`photonBound_terminalCalibConst` and the field rows
(`exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson`), the domain clause
(`exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow`) and the
controlled pair (`m_{k⋆} = 0`, `‖𝓔_{k⋆}‖ ≤ 4 e_⋆^{1/4-6ε}`; `0 < ρ ≤ 1` there). GENERALISATION
of the statement at `ρ = 1/2`, its instance below. It is the instance at the base-point gauge
`A^g` (`σ = 2 ℓ_⋆² P`) of
`exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd`. -/
theorem exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction ρ ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced ρ L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd ρ bE mbar p0 r).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl (A - gradient (Pi.single · 1) (basePointPotential A
        0) + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin
        3) ↦ θ l.dir / ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) : ℕ) : ℝ)))) 0) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (fun _ ↦ (terminalCalibConst CP γP CF γF)⁻¹ * (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε)) V ≤ 4 * (Real.exp (-depthLogCharge L
        vK (K - (j + 1)))) ^ (1 / 4 - 6 * ε) * (count₀ * ((L * chamberFlowSide L m T K (j + 1) : ℕ)
        : ℝ) ^ 3) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) ∧
      ∑ S : Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin
        2)) ×ₗ Fin 2) with S.card = 4, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
        L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤
        (terminalCalibConst CP γP CF γF) ^ 4 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j
        + 1)))) ^ (5 / 4 - 10 * ε) * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) := by
  obtain ⟨𝒮, h𝒮, cδ, hcδ, H⟩ :=
    exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd hρ hρ1 hα0
      hα1
  refine ⟨𝒮, h𝒮, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm p
  obtain ⟨ē, hē, Hē⟩ := hm p
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0
    hmbar hstop j hj P hP0 hPle hδ1 _ h226 θ A hA hmean
  obtain ⟨hAg, hmg, hsup⟩ := sub_gradient_basePointPotential_mem_terminalSmall hP0 hA hmean
  exact Hē hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop
    j hj P hP0 hPle _ (by linarith only [hδ1]) h226 θ _ hAg hmg hsup

/-- **The three bounds of Step 9 at `A' = A + c_θ` on the tuned trajectory, under numerical
premises, at `ρ = 1/2`** (the value QED3.tex 31a47c5 l.949–950 fixes for the continuum
theorem): the instance `ρ = 1/2` of
`exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_wilson`, with its
premises and its weaker-than-print items. -/
theorem exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop
    {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction (1 / 2) ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced (1 / 2) L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced (1 / 2) L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd (1 / 2) bE mbar p0 r).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl (A - gradient (Pi.single · 1) (basePointPotential A
        0) + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin
        3) ↦ θ l.dir / ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) : ℕ) : ℝ)))) 0) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (fun _ ↦ (terminalCalibConst CP γP CF γF)⁻¹ * (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε)) V ≤ 4 * (Real.exp (-depthLogCharge L
        vK (K - (j + 1)))) ^ (1 / 4 - 6 * ε) * (count₀ * ((L * chamberFlowSide L m T K (j + 1) : ℕ)
        : ℝ) ^ 3) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) ∧
      ∑ S : Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin
        2)) ×ₗ Fin 2) with S.card = 4, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
        L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤
        (terminalCalibConst CP γP CF γF) ^ 4 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j
        + 1)))) ^ (5 / 4 - 10 * ε) * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) :=
  exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_wilson
    (ρ := 1 / 2) (by norm_num) (by norm_num) hα0 hα1

/-- WEAKER THAN THE PRINT, said first: the integers `r = 2`, `p = 19` and `b_- = 1 - L⁻¹` of the
carrier's terminal ceiling set; `C^F ≥ 𝒮`, `γ^F ≤ 24` are free (the print's `C_0` is the
calibrated constant); the third sum runs over all monomials of degree four.

**The three bounds of Step 9 at `A' = A + c_θ` on the tuned trajectory, at every terminal field
with `|A| ≤ ℓ_⋆^{5/2} P`, at every Wilson parameter `0 < ρ ≤ 1`** (QED3_supplement.tex l.5150
with l.4596–4604; Step 1 of the proof of Proposition 6.2 forms the objects at
`A_{k⋆} = A + c_θ` with `A` coclosed, l.5139–5152, and Step 8 bounds `|A|_∞ ≤ ℓ_⋆^{5/2} |dA|_∞`
by (K24), l.5329–5331): with the constants and the frame of
`exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson`, for every `θ`
and every real `A` of mean zero in each direction with `|curl A| ≤ P ≤ v_*^{19}` and
`|A| ≤ ℓ_⋆^{5/2} P` on every link, the evaluated interaction
`V = I_{k⋆}^x[m_{k⋆}, 𝓔_{k⋆}](H_{k⋆}^ph(A + c_θ), 0)` satisfies the three bounds (1)–(3) there.
A coclosed `A` of mean zero (the print's `A ∈ V_t`, l.5140–5141) with `|curl A| ≤ P` has
`|A| ≤ ℓ_⋆^{5/2} P` (`abs_le_rpow_mul_of_divergence_eq_zero`); the base-point gauge
representative has `|A^g| ≤ 2 ℓ_⋆² P` (`sub_gradient_basePointPotential_mem_terminalSmall`).
Proof: the form under numerical premises
(`exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd`) at
`σ = ℓ_⋆^{5/2} P`, with `e_⋆ C_0 ℓ_⋆^{5/2} P ≤ c_δ` from the fourth stop condition and
`e_⋆ ≤ (2 c_δ)²` (`mul_mul_rpow_five_halves_mul_le`). -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      (∀ c, |A c| ≤ ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ (5 / 2 : ℝ) * P) →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction ρ ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced ρ L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd ρ bE mbar p0 2).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl (A + fun l : LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / ((Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) : ℕ) : ℝ)))) 0) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (fun _ ↦ (terminalCalibConst CP γP CF γF)⁻¹ * (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε)) V ≤ 4 * (Real.exp (-depthLogCharge L
        vK (K - (j + 1)))) ^ (1 / 4 - 6 * ε) * (count₀ * ((L * chamberFlowSide L m T K (j + 1) : ℕ)
        : ℝ) ^ 3) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) ∧
      ∑ S : Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin
        2)) ×ₗ Fin 2) with S.card = 4, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
        L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤
        (terminalCalibConst CP γP CF γF) ^ 4 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j
        + 1)))) ^ (5 / 4 - 10 * ε) * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) := by
  obtain ⟨C, γP, hγP, hLanC⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := Fin 3)
  refine (exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd
    hρ hρ1 hα0 hα1).elim fun 𝒮 h𝒮' ↦ h𝒮'.2.elim fun cδ hcδ' ↦ ?_
  have h𝒮 : 1 ≤ 𝒮 := h𝒮'.1
  have hcδ : 0 < cδ := hcδ'.1
  refine ⟨max C 0, γP, le_max_right _ _, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  have hL1 : 1 < L := by omega
  refine (hcδ'.2 L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  refine (Hm ((19 : ℕ) : ℝ)).elim fun ē hē ↦
    ⟨min ē ((2 * cδ) ^ 2), lt_min hē.1 (by positivity), ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj P hP0 hPle θ A hA hmean hsup
  have hCF0 : 0 ≤ CF := (zero_le_one.trans h𝒮).trans hCF
  have hC1 : 1 ≤ terminalCalibConst (max C 0) γP CF γF := one_le_terminalCalibConst _ _ hCF0 hγF
  have hC0 : 0 ≤ terminalCalibConst (max C 0) γP CF γF := zero_le_one.trans hC1
  have hcK0 : 0 ≤ orderedKZero := by
    unfold orderedKZero
    positivity
  have hck : count₀ = orderedKZero := by rw [Polymer.count₀_eq, orderedKZero]
  -- the scales of the stop
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  obtain ⟨-, -, g31, -⟩ := he'.2.2 vK hlogK
  have hvK0 : 0 < vK := by linarith only [h8K]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h15 : 15 ≤ vK := by linarith only [g31, hL0]
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by nlinarith only [g31, h8K, sq_nonneg (vK - 8)]
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hvK0 hscale hT hK
  have hKs : K - (j + 1) = stopDepth L m 2 T vK := by omega
  obtain ⟨hunit, -, -⟩ := unitSide_eq_chamberFlowSide (K := K) (j := j + 1) hL13 hL hvK0
    hscale h31 hT (le_of_eq hKs.symm)
  have hN : L * (L ^ m * chamberFlowSide L m T K (j + 1)) = L ^ (T + (K - (j + 1))) := by
    rw [← mul_assoc, ← hunit]
  -- the stop conditions at the letters of the stop
  obtain ⟨-, -, -, c4, -, -, hv1, -, -, he0, he1, -, -, -, -, hN1⟩ :=
    stopConditions_of_mem_terminalCeilingSet (mbar := mbar) he' hvK hT hmbar hC0 hcK0 hCS hgS
      rfl rfl rfl rfl rfl rfl
  rw [← hKs] at c4 he0 he1 hv1 hN1
  rw [← hN] at c4 hN1
  obtain ⟨-, -, -, -, t1, -⟩ := he'.2.2 (depthLogCharge L vK (K - (j + 1)))
    (hlogK.trans (le_depthLogCharge hL1.le _))
  have hc : (orderedFluctuationConstant + 2) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
    rw [← Real.exp_mul]
    have ht : -depthLogCharge L vK (K - (j + 1)) * ε = -ε * depthLogCharge L vK (K - (j + 1)) :=
      by ring
    rw [ht]
    linarith only [t1]
  have hcX : 61 * (sizeConst * count₀) ≤ orderedFluctuationConstant := by
    rw [hck]
    unfold orderedFluctuationConstant orderedVolumeConstant sizeConst
    exact le_of_eq (by ring)
  have hstop' : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ min ē ((2 * cδ) ^ 2) := by
    rw [hj]
    exact hstop
  -- the calibration premises
  have hδ2 : 4 * terminalCalibConst (max C 0) γP CF γF *
      ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) :=
    (mul_le_mul_of_nonneg_left hPle
      (mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _))).trans c4.le
  have hcδ2 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 2 : ℝ) ≤ 2 * cδ := by
    rw [← Real.sqrt_eq_rpow]
    calc √(Real.exp (-depthLogCharge L vK (K - (j + 1))))
        ≤ √((2 * cδ) ^ 2) := Real.sqrt_le_sqrt (hstop'.trans (min_le_right _ _))
      _ = 2 * cδ := Real.sqrt_sq (by positivity)
  have h4N : 4 * terminalCalibConst (max C 0) γP CF γF *
      ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) :=
    (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _))
      (one_le_pow₀ hv1)).trans c4.le
  have hδσ := mul_mul_rpow_five_halves_mul_le he0 he1 (by linarith only [hεbar]) hC1 hN1
    hP0 h4N hδ2 hcδ2
  have hrs : 𝒮 ≤ responseScaleConst CF γF := by
    unfold responseScaleConst
    have h1 : (1 : ℝ) ≤ (24 / γF) ^ 3 := one_le_pow₀ ((one_le_div hγF).2 hγF24)
    calc 𝒮 ≤ CF := hCF
      _ = CF * 1 := (mul_one _).symm
      _ ≤ CF * (24 / γF) ^ 3 := mul_le_mul_of_nonneg_left h1 hCF0
  have h226 : 226 * 𝒮 ^ 2 ≤ terminalCalibConst (max C 0) γP CF γF ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h𝒮) hrs 2)
      (by norm_num)).trans (responseConst_le_sq_terminalCalibConst _ _ hCF0 hγF)
  exact hē.2 (CP := max C 0) (γP := γP) (le_max_right _ _) hγP
    (fun n N _ _ _ z' ν y μ ↦ (hLanC n N z' ν y μ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (inv_nonneg.2 (Nat.cast_nonneg _))) (Real.exp_pos _).le))
    hCF0 hγF 2 T K vK mbar orderedFluctuationConstant (by rw [← hj]; exact hc) h15 le_rfl hscale
    h31 hT hK hcX hp0 hmbar (by rw [← hj]; exact hstop'.trans (min_le_left _ _)) j hj P hP0
    (by rw [Real.rpow_natCast]; exact hPle) _ hδσ h226 θ A hA hmean hsup

/-- WEAKER THAN THE PRINT, said first: the field is the photon field of the gauge representative
`A^g = A - ∇λ₀` of a mean-zero real `A` with `|curl A| ≤ P` plus the twist (the print: `A`
coclosed, l.5141); the integers `r = 2`, `p = 19` and `b_- = 1 - L⁻¹` of the carrier's terminal
ceiling set; `C^F ≥ 𝒮`, `γ^F ≤ 24` are free (the print's `C_0` is the calibrated constant); the
third sum runs over all monomials of degree four.

**The three bounds of Step 9 at `A' = A + c_θ` on the tuned trajectory, at every Wilson
parameter `0 < ρ ≤ 1`** (QED3_supplement.tex l.5150 with l.4596–4604, at the supplement's
`0 < ρ < 1`, l.4412): there are the constants `C_P`, `γ_P` of the Landau minimizer and
`𝒮 ≥ 1` such that for odd `L` with the flow condition, all large cube exponents `m` and a
charge ceiling `ē > 0`: for every ceiling `e'` of the terminal ceiling set at
`C_0 = terminalCalibConst C_P γ_P C^F γ^F`, `c_κ = K_pol`, with `e^{-v_K} ≤ e'`, on every side
with `𝔫_0 ≤ 0`, every cutoff `K > s_*` and `e_* ≤ ē`: at the stop level `j + 1 = k_*`, for every
`θ` and every mean-zero real `A` with `|curl A| ≤ P ≤ v_*^{19}`, the evaluated interaction
`V = I_{k⋆}^x[m_{k⋆}, 𝓔_{k⋆}](H_{k⋆}^ph(A^g + c_θ), 0)` of the produced mass and activity of
the tuned initial pair, at the charge `e_⋆` and the character `π / e_⋆`, satisfies
(1) `‖V‖_{aw₂} ≤ 4 e_⋆^{1/4-6ε} K_pol (ℓ_⋆/M)³` at `aw₂ = C_0⁻¹ e_⋆^{-1/4+ε}`; (2) the moduli
of the coefficients of `ψ̄_a ψ_c` of `V` (the entries of `K_E`) have a sum at most
`C_0² · 4 K_pol e_⋆^{3/4-8ε} (ℓ_⋆/M)³ = ℓ_⋆³ δ_⋆`; (3) the moduli of the coefficients of degree
four of `V` have a sum at most `C_0⁴ · 4 K_pol e_⋆^{5/4-10ε} (ℓ_⋆/M)³ = ℓ_⋆³ δ_2`. Here
`ℓ_⋆/M = L K'_{k⋆}`. Proof: the statement under numerical premises
(`exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_wilson`), whose
premises are derived from the ceiling set as in `TowerDensityTunedStopComposed` (the decay of
the Landau minimizer, the fourth stop condition, `2 e_⋆ C_0 ℓ_⋆² P ≤ c_δ` from
`e_⋆ ≤ (2 c_δ)²`, `226 𝒮² ≤ C_0²`). GENERALISATION of the statement at `ρ = 1/2`, its instance
below. It is the instance at the base-point gauge `A^g` (`|A^g| ≤ 2 ℓ_⋆² P ≤ ℓ_⋆^{5/2} P`) of
`exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd`. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction ρ ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced ρ L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd ρ bE mbar p0 2).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl (A - gradient (Pi.single · 1) (basePointPotential A
        0) + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin
        3) ↦ θ l.dir / ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) : ℕ) : ℝ)))) 0) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (fun _ ↦ (terminalCalibConst CP γP CF γF)⁻¹ * (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε)) V ≤ 4 * (Real.exp (-depthLogCharge L
        vK (K - (j + 1)))) ^ (1 / 4 - 6 * ε) * (count₀ * ((L * chamberFlowSide L m T K (j + 1) : ℕ)
        : ℝ) ^ 3) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) ∧
      ∑ S : Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin
        2)) ×ₗ Fin 2) with S.card = 4, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
        L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤
        (terminalCalibConst CP γP CF γF) ^ 4 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j
        + 1)))) ^ (5 / 4 - 10 * ε) * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, H⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd hρ hρ1 hα0 hα1
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  filter_upwards [H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  obtain ⟨ē, hē, Hē⟩ := hm
  refine ⟨ē, hē, ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj P hP0 hPle θ A hA hmean
  obtain ⟨hAg, hmg, hsup⟩ := sub_gradient_basePointPotential_mem_terminalSmall hP0 hA hmean
  have hpos : 0 < L ^ m * chamberFlowSide L m T K (j + 1) := by
    unfold chamberFlowSide
    positivity
  have hN4 : (4 : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) := by
    have h := Nat.le_mul_of_pos_right L hpos
    have h4 : 4 ≤ L := le_trans (by norm_num) hL8
    exact_mod_cast h4.trans h
  exact Hē hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0 hmbar
    hstop j hj P hP0 hPle θ _ hAg hmg fun c ↦ (hsup c).trans
      (mul_le_mul_of_nonneg_right (two_mul_sq_le_rpow_five_halves hN4) hP0)

/-- **The three bounds of Step 9 at `A' = A + c_θ` on the tuned trajectory, at `ρ = 1/2`** (the
value QED3.tex 31a47c5 l.949–950 fixes for the continuum theorem; the print has `0 < ρ < 1`,
QED3_supplement.tex l.4412): the instance `ρ = 1/2` of
`exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson`, with its
weaker-than-print items. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      ∀ V : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ), V = (chamberStepInteraction (1 / 2) ((L : ℝ) ^ (j + 1) *
        depthMass L mbar K) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) *
        L ^ m) rfl (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        x.1) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ((((chamberFlowPairProduced (1 / 2) L m T K vK ε α κd
        bE mbar p0 (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2).1 (j + 1)).1 : ℝ) :
        ℂ)) (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (extendFamily _
        (chamberFlowPairProduced (1 / 2) L m T K vK ε α κd bE mbar p0 (chamberTunedFlowPair L m T K
        vK ε α κd (1 / 2) bE mbar p0 2).1 (j + 1)).2.1.1) (chamberPhotonField L (j + 1) (L * (L ^ m
        * chamberFlowSide L m T K (j + 1))) rfl (A - gradient (Pi.single · 1) (basePointPotential A
        0) + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin
        3) ↦ θ l.dir / ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) * (((L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) : ℕ) : ℝ)))) 0) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (fun _ ↦ (terminalCalibConst CP γP CF γF)⁻¹ * (Real.exp
        (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε)) V ≤ 4 * (Real.exp (-depthLogCharge L
        vK (K - (j + 1)))) ^ (1 / 4 - 6 * ε) * (count₀ * ((L * chamberFlowSide L m T K (j + 1) : ℕ)
        : ℝ) ^ 3) ∧
      ∑ a : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)), ∑ c
        : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)),
        ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2))) V‖ ≤ (terminalCalibConst CP γP
        CF γF) ^ 2 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (3 / 4 - 8 * ε)
        * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) ∧
      ∑ S : Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) × (Fin 2 ⊕ Fin
        2)) ×ₗ Fin 2) with S.card = 4, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
        L m T K (j + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤
        (terminalCalibConst CP γP CF γF) ^ 4 * (4 * count₀ * (Real.exp (-depthLogCharge L vK (K - (j
        + 1)))) ^ (5 / 4 - 10 * ε) * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) ^ 3) :=
  exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num) hα0 hα1

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.rpow_neg_quarter_sq_mul' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.rpow_neg_quarter_sq_mul

/-- info:
'AbelianGauge.Extraction.rpow_neg_quarter_pow_four_mul' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.rpow_neg_quarter_pow_four_mul

/-- info:
'AbelianGauge.Extraction.le_pow_mul_of_inv_mul_pow_mul_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.le_pow_mul_of_inv_mul_pow_mul_le

/-- info:
'AbelianGauge.Extraction.four_mul_mul_mul_add_mul_le_of_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.four_mul_mul_mul_add_mul_le_of_eq_zero

/-- info:
'AbelianGauge.Extraction.sum_norm_pairCoeff_le_and_sum_norm_repr_card_four_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sum_norm_pairCoeff_le_and_sum_norm_repr_card_four_le

/-- info:
'AbelianGauge.exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop

/-- info:
'AbelianGauge.exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_wilson

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_wilson

/-- info:
'AbelianGauge.abs_mul_linkTransport_lineLandauMinimizer_le_terminalCalibConst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.abs_mul_linkTransport_lineLandauMinimizer_le_terminalCalibConst

/-- info:
'AbelianGauge.mul_mul_rpow_five_halves_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.mul_mul_rpow_five_halves_mul_le

/-- info:
'AbelianGauge.two_mul_sq_le_rpow_five_halves'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.two_mul_sq_le_rpow_five_halves

/-- info:
'AbelianGauge.rpow_five_halves_eq_rpow_half_mul_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.rpow_five_halves_eq_rpow_half_mul_sq

/-- info:
'AbelianGauge.sub_gradient_basePointPotential_mem_terminalSmall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.sub_gradient_basePointPotential_mem_terminalSmall

/-- info:
'AbelianGauge.exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_chamberTunedFlowPair_stop_field_interaction_le_of_tunedFlowStop_bdd

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd
