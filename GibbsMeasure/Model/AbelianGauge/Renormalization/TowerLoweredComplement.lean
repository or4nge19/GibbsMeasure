/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerLoweredThreshold
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedErrors

/-!
# The small-field tail at the lowered thresholds

QED3.tex 31a47c5 eq:interacting-small-field-tail (l.19095–19097, proof l.19098–19111) with the
constant `ϖ₀` of eq:interacting-complement-constants (l.19053–19054): the event `𝔊⁻` lowers each
threshold of the small-field event `𝔊` by one (l.19047–19050), and
`μ̄(F_N \ 𝔊⁻) ≤ ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}`.

* Weaker than the print, first: as `zeroFlux_tower_complement_le_printed`, the zero-flux
  domination adds `|ρ| < 1` and a list of two directions of side at least two, which the print's
  statement does not carry; the thresholds are the carrier's `qⱼ = (v + (j + 1) log L / 2)^{p₀}`
  (the print's `p_{0,j}` in the carrier's level labels, `p_{0*} = v^{p₀}`) and `c_k p` with
  `ℓ_* = N`, `p_* = p`, `d = 3`. The hypotheses `v ≥ 3`, odd `L ≥ 2`, `p ≥ 1` and `C₀ ≥ 1`
  follow from the print's `v_* ≥ 8`, `p_* = v_*^p` (l.19490) and `C₀ ≥ 1` (l.14420).
* `zeroFlux_tower_complement_sub_one_le_printed`: eq:interacting-small-field-tail. The proof
  gives the coefficient `4` where the print has `18` ("with room in the coefficient 18",
  l.19111): the lowered tails `2 e^{-(qⱼ - 1)²/2}` are at most `2 e^{-qⱼ/2}`, and the coordinate
  count is beaten as at the unlowered thresholds
  (`sum_towerBasisIndex_exp_towerThreshold_sub_one_le`).
* `zeroFlux_tower_complement_le_smallFieldTail`: `μ̄(F_N \ 𝔊) ≤ ϖ₀`, since `𝔊⁻ ⊆ 𝔊`
  (`towerGood_mono`); the print uses it for the mass of `v_sf` (l.19151–19152).

## References

* QED3.tex 31a47c5 §subsec:interacting-complement l.19030–19111, prop:term-complement
  l.14416–14491.
-/

@[expose] public section

noncomputable section

open MeasureTheory LatticeGauge LatticeGauge.Abelian CubicalCochain

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **eq:interacting-small-field-tail** (QED3.tex 31a47c5 l.19095–19097, proof l.19098–19111,
`ϖ₀` of eq:interacting-complement-constants l.19053–19054, `𝔊⁻` l.19047–19050). Weaker than the
print, first: the zero-flux domination adds `|ρ| < 1` and a list of two directions of side at
least two (as in `zeroFlux_tower_complement_le_printed`); `v ≥ 3`, odd `L ≥ 2`, `p ≥ 1` and
`C₀ ≥ 1` follow from the print's conditions. At the lowered thresholds `qⱼ - 1` of the basis
coordinates (`qⱼ = (v + (j + 1) log L / 2)^{p₀}`, the print's `p_{0,j}`) and `c_k (p - 1)` of the
terminal curvature (`p = p_*`), the zero-flux curvature law gives
`μ̄(F_N \ 𝔊⁻) ≤ 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}`, `ℓ_* = N`, `p_{0*} = v^{p₀}`.
The proof gives the coefficient `4` in place of `18`. -/
theorem zeroFlux_tower_complement_sub_one_le_printed (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ1 : |ρ| < 1) (Mch : ℝ) {r : ℝ} (hr : 0 < r)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p) :
    ((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
          r 1))
      {F | plaquetteRelabel 2 _ (WithLp.toLp 2 F) ∈
        (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1)
          (towerCurlScale L (Fin 3) k * (p - 1)))ᶜ} ≤
      ENNReal.ofReal (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) := by
  have hq : ∀ j : Fin k, 0 ≤ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1 := fun j ↦ by
    have hlog : (0 : ℝ) ≤ Real.log L := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : 1 ≤ v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2 := by
      have : 0 ≤ ((j : ℕ) + 1 : ℝ) * Real.log L / 2 := by positivity
      linarith
    have := one_le_pow₀ (n := p₀) h1
    linarith
  refine (zeroFlux_tower_complement_le_ofReal hL k N b hσ hσσ hw hρ1 Mch hr hl hk hm _ hq
    (by linarith : (0 : ℝ) ≤ p - 1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs := sum_towerBasisIndex_exp_towerThreshold_sub_one_le b hL hL2
    (by rw [Fintype.card_fin]; norm_num) k N hv h28
  simp only [Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat] at hs
  have h4 := card_latticePlaquette_mul_two_mul_exp_le N hC₀ (p - 1)
  have hnn : 0 ≤ (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) := by positivity
  beta_reduce
  linarith

/-- **The small-field complement is at most `ϖ₀`** (QED3.tex 31a47c5 l.19151–19152, from
eq:interacting-small-field-tail l.19095–19097 and `𝔊⁻ ⊆ 𝔊`, l.19047–19050): under the hypotheses
of `zeroFlux_tower_complement_sub_one_le_printed` (weaker than the print as there), the
small-field event `𝔊` at the thresholds `qⱼ` and `c_k p` has
`μ̄(F_N \ 𝔊) ≤ 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}`. -/
theorem zeroFlux_tower_complement_le_smallFieldTail (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ1 : |ρ| < 1) (Mch : ℝ) {r : ℝ} (hr : 0 < r)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p) :
    ((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
          r 1))
      {F | plaquetteRelabel 2 _ (WithLp.toLp 2 F) ∈
        (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p))ᶜ} ≤
      ENNReal.ofReal (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) := by
  have hc := (towerCurlScale_pos (L := L) (ι := Fin 3) k).le
  have hsub : towerGood (Fin 3) L b k N
      (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1)
      (towerCurlScale L (Fin 3) k * (p - 1)) ⊆
      towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p) :=
    towerGood_mono b k N (fun j ↦ sub_le_self _ zero_le_one)
      (mul_le_mul_of_nonneg_left (by linarith) hc)
  refine (measure_mono fun F hF ↦ ?_).trans
    (zeroFlux_tower_complement_sub_one_le_printed hL hL2 k N b hσ hσσ hw hρ1 Mch hr hl hk hm hv
      h28 hC₀ hp)
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hF ⊢
  exact fun hG ↦ hF (hsub hG)

end AbelianGauge
