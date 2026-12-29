/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.TowerZeroFlux
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartitionFree

/-!
# The partition-free bound with the printed errors

QED3.tex 31a47c5 eq:term-partition-free-bound (l.15031–15037, BOTH inequalities; proof
l.15040–15091) at the carrier objects, with the printed errors eq:term-remainder-errors
(l.14855–14858) and eq:term-complement-errors (l.14428–14433), under the stop conditions
eq:term-stop-conditions (l.14831–14840), in the normalisation of record (rulings 39, 40).

* Weaker than the print, first: the bound is a REDUCTION on eq:term-density-remainder (`hrem`,
  prop:term-remainder, for the iterated box density `towerFineDensity` in lattice units with the
  constant `c_ap`; its identification with `Y_*` is owed) and eq:term-penalty-twist-bound
  (`hpen`, prop:term-block-twist); `R` is integrable; the thresholds of the basis coordinates are
  those of `zeroFlux_tower_complement_le_threshold` ([TP1] Proposition 3.2, in the carrier's level
  labels) under its hypotheses (`v ≥ 1`, `p₀ v^{p₀-1} ≥ 28`, odd `L ≥ 2`, `|ρ| < 1`, two
  directions of side at least two); the small-field masses are real parts.
* `card_latticePlaquette_mul_two_mul_exp_le` (ruling 2): the carrier's bound `#P · 2 e^{-p_*²/2}`
  of `m_*(χ_* = 0)` is at most the printed `ε₄ = 6 ℓ_*³ e^{-p_*²/(2C₀²)}` since `C₀ ≥ 1`
  (l.14420, l.14489–14491); no hypothesis beyond the print.
* `zeroFlux_tower_complement_le_printed`: the first half of eq:term-complement-bound (l.14439)
  with the printed `ε₃` at `d = 3`.
* `terminalErrors_le_of_stop`, `terminalErrors_mem_Icc_of_stop`: l.14859–14862 (`ε₁ ≤ 1/16`,
  `ε₂ ≤ e_*`, `ε₄ ≤ ε₃ ≤ e_*/2`), the errors in `[0, 1/2]` (l.15087) and the second inequality
  (l.15087–15091, `two_mul_add_le_two_mul_rpow`) from the stop conditions at the printed
  formulas; `terminalErrors_le_of_stop_witness`: the stop conditions hold at `ℓ_* = 1`.
* `abs_log_matterPartition_sub_log_freeMatterPartition_le_printed`: the bound, both inequalities.

## References

* QED3.tex 31a47c5 §subsec:term-complement l.14415–14496, §subsec:term-remainder
  l.14814–14862, §subsec:term-partition-bounds l.15000–15095.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The carrier's terminal-curvature tail is at most the printed `ε₄`** (ruling 2; QED3.tex
31a47c5 eq:term-complement-errors l.14432 and l.14485–14491): on `(ℤ/N)³` there are `3 N³`
plaquettes, so for `C₀ ≥ 1` (l.14420), `#P · 2 e^{-p²/2} ≤ 6 N³ e^{-p²/(2C₀²)}`. -/
theorem card_latticePlaquette_mul_two_mul_exp_le (N : ℕ) [NeZero N] {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (p : ℝ) :
    (Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) : ℝ) * (2 * Real.exp (-p ^ 2 / 2)) ≤
      6 * (N : ℝ) ^ 3 * Real.exp (-p ^ 2 / (2 * C₀ ^ 2)) := by
  rw [card_latticePlaquette_fin_three]
  have hC2 : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
  have hexp : Real.exp (-p ^ 2 / 2) ≤ Real.exp (-p ^ 2 / (2 * C₀ ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg p) two_pos (by linarith)
  push_cast
  have hN : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  linarith [mul_le_mul_of_nonneg_left hexp hN]

/-- **The errors at the stop** (QED3.tex 31a47c5 l.14859–14862 and the second inequality of
eq:term-partition-free-bound, l.15087–15091): at the printed formulas
`ε₁ = ½ e_*^{1/4-9ε}`, `ε₂ = C_Σ ℓ² e^{-γ_Σ ℓ}` (eq:term-remainder-errors l.14855–14858),
`ε₃ = 6 ℓ³ (e^{-p_{0,*}/2} + e^{-p²/(2C₀²)})`, `ε₄ = 6 ℓ³ e^{-p²/(2C₀²)}`
(eq:term-complement-errors l.14428–14433), the stop conditions `e^{1/4-9ε} ≤ 1/8`,
`12 ℓ³ (e^{-p_{0,*}/2} + e^{-p²/(2C₀²)}) ≤ e` and `C_Σ ℓ² e^{-γ_Σ ℓ} ≤ e` (l.14837–14840), with
`0 < e`, `0 ≤ ε ≤ 1/200` (l.13374) and `ℓ ≥ 0`, give `ε₁ ≤ 1/16`, `ε₂ ≤ e`, `ε₄ ≤ ε₃ ≤ e/2`,
`0 ≤ ε₁`, `0 ≤ ε₄`, `3e ≤ e^{1/4-9ε}` and `2ε₁ + ε₂ + 2ε₃ + 2ε₄ ≤ 2 e^{1/4-9ε}`. -/
theorem terminalErrors_le_of_stop {ℓ C₀ Cs γs p₀ p e ε ε₁ ε₂ ε₃ ε₄ : ℝ} (hℓ : 0 ≤ ℓ)
    (he : 0 < e) (hε : 0 ≤ ε) (hε200 : ε ≤ 1 / 200) (h₁ : ε₁ = 1 / 2 * e ^ (1 / 4 - 9 * ε))
    (h₂ : ε₂ = Cs * ℓ ^ 2 * Real.exp (-(γs * ℓ)))
    (h₃ : ε₃ = 6 * ℓ ^ 3 * (Real.exp (-p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))))
    (h₄ : ε₄ = 6 * ℓ ^ 3 * Real.exp (-p ^ 2 / (2 * C₀ ^ 2)))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hs₅ : 12 * ℓ ^ 3 * (Real.exp (-p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e)
    (hs₆ : Cs * ℓ ^ 2 * Real.exp (-(γs * ℓ)) ≤ e) :
    ε₁ ≤ 1 / 16 ∧ ε₂ ≤ e ∧ ε₄ ≤ ε₃ ∧ ε₃ ≤ e / 2 ∧ 0 ≤ ε₁ ∧ 0 ≤ ε₄ ∧
      3 * e ≤ e ^ (1 / 4 - 9 * ε) ∧ 2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ ≤ 2 * e ^ (1 / 4 - 9 * ε) := by
  have h3e := two_mul_add_le_two_mul_rpow he hε hε200 hs₃ le_rfl le_rfl le_rfl le_rfl
  have hl3 : 0 ≤ ℓ ^ 3 := pow_nonneg hℓ 3
  have ha := Real.exp_pos (-p₀ / 2)
  have hb := Real.exp_pos (-p ^ 2 / (2 * C₀ ^ 2))
  have h2 : ε₂ ≤ e := by rw [h₂]; exact hs₆
  have h43 : ε₄ ≤ ε₃ := by
    rw [h₃, h₄]
    linarith [mul_nonneg hl3 ha.le]
  have h3 : ε₃ ≤ e / 2 := by
    rw [h₃]
    linarith
  have h10 : 0 ≤ ε₁ := by
    rw [h₁]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg he.le _)
  have h40 : 0 ≤ ε₄ := by
    rw [h₄]
    exact mul_nonneg (mul_nonneg (by norm_num) hl3) hb.le
  refine ⟨by rw [h₁]; linarith, h2, h43, h3, h10, h40, by linarith, ?_⟩
  exact two_mul_add_le_two_mul_rpow he hε hε200 hs₃ h₁.le h2 h3 h43

/-- **The errors lie in `[0, 1/2]`** (QED3.tex 31a47c5 l.15087, from l.14859–14862): under the
hypotheses of `terminalErrors_le_of_stop` and `C_Σ ≥ 0`, each of `ε₁, ε₂, ε₃, ε₄` lies in
`[0, 1/2]`. -/
theorem terminalErrors_mem_Icc_of_stop {ℓ C₀ Cs γs p₀ p e ε ε₁ ε₂ ε₃ ε₄ : ℝ} (hℓ : 0 ≤ ℓ)
    (hCs : 0 ≤ Cs) (he : 0 < e) (hε : 0 ≤ ε) (hε200 : ε ≤ 1 / 200)
    (h₁ : ε₁ = 1 / 2 * e ^ (1 / 4 - 9 * ε)) (h₂ : ε₂ = Cs * ℓ ^ 2 * Real.exp (-(γs * ℓ)))
    (h₃ : ε₃ = 6 * ℓ ^ 3 * (Real.exp (-p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))))
    (h₄ : ε₄ = 6 * ℓ ^ 3 * Real.exp (-p ^ 2 / (2 * C₀ ^ 2)))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hs₅ : 12 * ℓ ^ 3 * (Real.exp (-p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e)
    (hs₆ : Cs * ℓ ^ 2 * Real.exp (-(γs * ℓ)) ≤ e) :
    ε₁ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ ε₂ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ε₃ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ ε₄ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have h := terminalErrors_le_of_stop hℓ he hε hε200 h₁ h₂ h₃ h₄ hs₃ hs₅ hs₆
  have h20 : 0 ≤ ε₂ := by
    rw [h₂]
    exact mul_nonneg (mul_nonneg hCs (sq_nonneg ℓ)) (Real.exp_pos _).le
  have he24 : e ≤ 1 / 24 := by linarith [h.2.2.2.2.2.2.1]
  exact ⟨⟨h.2.2.2.2.1, by linarith [h.1]⟩, ⟨h20, by linarith [h.2.1]⟩,
    ⟨h.2.2.2.2.2.1.trans h.2.2.1, by linarith [h.2.2.2.1]⟩,
    ⟨h.2.2.2.2.2.1, by linarith [h.2.2.1, h.2.2.2.1]⟩⟩

/-- **Witness of the stop conditions at the printed formulas**: at `ℓ_* = 1`, `ε = 0`,
`e_* = 8⁻⁴`, `C₀ = 1`, `C_Σ = 1`, `γ_Σ = 10⁶`, `p_{0,*} = 2^{28}` (`v = 2`, `p₀ = 28`, with
`28 ≤ p₀ v^{p₀-1}`) and `p_* = 2000`, the three stop conditions of `terminalErrors_le_of_stop`
hold. -/
theorem terminalErrors_le_of_stop_witness :
    ((1 / 8 : ℝ) ^ 4) ^ (1 / 4 - 9 * 0 : ℝ) ≤ 1 / 8 ∧
      12 * (1 : ℝ) ^ 3 * (Real.exp (-(2 : ℝ) ^ 28 / 2) +
        Real.exp (-(2000 : ℝ) ^ 2 / (2 * 1 ^ 2))) ≤ (1 / 8) ^ 4 ∧
      1 * (1 : ℝ) ^ 2 * Real.exp (-(1000000 * 1)) ≤ (1 / 8) ^ 4 ∧
      (28 : ℝ) ≤ 28 * 2 ^ (28 - 1) := by
  have hE : Real.exp (-1000000) ≤ 1 / 1000001 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1000000 : ℝ)])
  have h8 : ((1 / 8 : ℝ) ^ 4) ^ (1 / 4 - 9 * 0 : ℝ) = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  have ha : Real.exp (-(2 : ℝ) ^ 28 / 2) ≤ Real.exp (-1000000) := Real.exp_le_exp.2 (by norm_num)
  have hb : Real.exp (-(2000 : ℝ) ^ 2 / (2 * 1 ^ 2)) ≤ Real.exp (-1000000) :=
    Real.exp_le_exp.2 (by norm_num)
  have hc : Real.exp (-(1000000 * 1 : ℝ)) ≤ Real.exp (-1000000) := le_of_eq (by norm_num)
  refine ⟨h8.le, ?_, ?_, by norm_num⟩
  · linarith
  · linarith

section Tower

variable {L : ℕ} [NeZero L]

/-- **The first half of eq:term-complement-bound with the printed `ε₃`** (QED3.tex 31a47c5
l.14439, eq:term-complement-errors l.14428–14433, proof l.14445–14478, at `d = 3`): at the
[TP1] thresholds `q_j = (v + (j + 1) log L / 2)^{p₀}` of `zeroFlux_tower_complement_le_threshold`
(the print's `p_{0,j}` in the carrier's level labels, `p_{0,*} = v^{p₀}`) and the terminal
threshold `c_k p_*`, for `C₀ ≥ 1`:
`μ̄(𝔊ᶜ) ≤ ε₃ = 6 ℓ_*³ (e^{-p_{0,*}/2} + e^{-p_*²/(2C₀²)})`, `ℓ_* = N`. The threshold hypotheses
`v ≥ 1`, `p₀ v^{p₀-1} ≥ 28`, odd `L ≥ 2` are weaker than the print's `v_* ≥ 8`, `L ≥ 5`; the
zero-flux domination of `zeroFlux_tower_complement_le` adds `|ρ| < 1` and a list of two
directions of side at least two, which the print's statement does not carry. -/
theorem zeroFlux_tower_complement_le_printed (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ) [NeZero N]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ1 : |ρ| < 1) (Mch : ℝ) {r : ℝ} (hr : 0 < r)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 1 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 0 ≤ p) :
    ((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
          r 1))
      {F | plaquetteRelabel 2 _ (WithLp.toLp 2 F) ∈
        (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p))ᶜ} ≤
      ENNReal.ofReal (6 * (N : ℝ) ^ 3 *
        (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2)))) := by
  have hq : ∀ j : Fin k, 0 ≤ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ := fun j ↦ by
    have : (0 : ℝ) ≤ Real.log L := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    positivity
  refine (zeroFlux_tower_complement_le_ofReal hL k N b hσ hσσ hw hρ1 Mch hr hl hk hm _ hq
    hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs := sum_towerBasisIndex_exp_towerThreshold_le b hL hL2
    (by rw [Fintype.card_fin]; norm_num) k N hv h28
  simp only [Fintype.card_fin] at hs
  norm_num at hs
  have h4 := card_latticePlaquette_mul_two_mul_exp_le N hC₀ p
  have hnn : 0 ≤ (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) := by positivity
  beta_reduce
  linarith

/-- **eq:term-partition-free-bound, BOTH inequalities, with the printed errors** (QED3.tex
31a47c5 prop:term-partition-bounds l.15031–15037, proof l.15040–15091; eq:term-remainder-errors
l.14855–14858, eq:term-complement-errors l.14428–14433, eq:term-stop-conditions l.14831–14840;
normalisation of record, rulings 39, 40): REDUCTION, NOT the source statement. Weaker than the
print, first: two premises, `hrem` = eq:term-density-remainder (prop:term-remainder, for the
iterated box density `towerFineDensity` in lattice units, prefactor `c_ap e^{-V_k} R_θ`; its
identification with `Y_*` is owed) and `hpen` = eq:term-penalty-twist-bound
(prop:term-block-twist); `R` integrable; the small-field masses are real parts; the thresholds
`q_j` are the [TP1] ones of `zeroFlux_tower_complement_le_printed` (with its hypotheses). The
objects as in `abs_log_matterPartition_sub_log_freeMatterPartition_le` (`ℓ_* = N`, `n = L^k N`,
`p_* = p`, `p_{0,*} = v^{p₀}`); the errors are the printed ones, `ε₁ = ½ e_*^{1/4-9ε}`,
`ε₂ = C_Σ ℓ_*² e^{-γ_Σ ℓ_*}`, `ε₃ = 6 ℓ_*³ (e^{-p_{0,*}/2} + e^{-p_*²/(2C₀²)})`,
`ε₄ = 6 ℓ_*³ e^{-p_*²/(2C₀²)}`, under the stop conditions and `C₀ ≥ 1` (l.14420):
`|log z_{r,n} - log z^free_{r,n} - ε^v n³ + V_k| ≤ 2ε₁ + ε₂ + 2ε₃ + 2ε₄ ≤ 2 e_*^{1/4-9ε}`. -/
theorem abs_log_matterPartition_sub_log_freeMatterPartition_le_printed (hL : Odd L)
    (hL2 : 2 ≤ L) (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 1 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {qb : Fin k → ℝ}
    (hqb : qb = fun j : Fin k ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
    {C₀ Cs γs p e ε Vk ε₁ ε₂ ε₃ ε₄ : ℝ} (hC₀ : 1 ≤ C₀) (hp : 0 ≤ p) (he : 0 < e) (hε : 0 ≤ ε)
    (hε200 : ε ≤ 1 / 200) (h₁ : ε₁ = 1 / 2 * e ^ (1 / 4 - 9 * ε))
    (h₂ : ε₂ = Cs * (N : ℝ) ^ 2 * Real.exp (-(γs * N)))
    (h₃ : ε₃ = 6 * (N : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))))
    (h₄ : ε₄ = 6 * (N : ℝ) ^ 3 * Real.exp (-p ^ 2 / (2 * C₀ ^ 2)))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hs₅ : 12 * (N : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e)
    (hs₆ : Cs * (N : ℝ) ^ 2 * Real.exp (-(γs * N)) ≤ e) {R : (Fin 3 → ℝ) → ℝ}
    (hrem : ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k
        N qb εv q M₀ m (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        (A + fun l ↦ θ l.dir / (q * N)) =
        (((det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re *
          (Real.exp (-Vk) * R θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ ε₁)
    (hpen : ∀ θ : Fin 3 → ℝ, |Real.log (R θ) -
      Real.log ((det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          ((constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)) *
            constantLink fun μ ↦ θ μ / ((towerSize L N k : ℕ) : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re)| ≤ ε₂)
    (hR : ∀ θ, 0 < R θ)
    (hRi : Integrable R (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi])) :
    |Real.log (matterPartition (towerSize L N k) q σ w ρ (M₀ + m)) -
        Real.log (freeMatterPartition (towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ M₀ (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) -
        εv * ((towerSize L N k : ℕ) : ℝ) ^ 3 + Vk| ≤ 2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ ∧
      2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ ≤ 2 * e ^ (1 / 4 - 9 * ε) := by
  subst hqb
  have hρ : ρ ^ 2 ≠ 1 := fun h ↦ by
    have h1 : |ρ| ^ 2 = 1 := by rw [sq_abs]; exact h
    nlinarith [abs_nonneg ρ]
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have hE := terminalErrors_le_of_stop (Nat.cast_nonneg N) he hε hε200 h₁ h₂ h₃ h₄ hs₃ hs₅ hs₆
  have hε₁' : ε₁ ≤ 1 / 2 := by linarith [hE.1]
  have hε₃ : 0 ≤ ε₃ := hE.2.2.2.2.2.1.trans hE.2.2.1
  have hε₃' : ε₃ ≤ 1 / 2 := by linarith [hE.2.2.2.1, hE.2.2.2.2.2.2.1]
  have h4 : (Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)) : ℝ) *
      (2 * Real.exp (-p ^ 2 / 2)) ≤ ε₄ := by
    rw [h₄]
    exact card_latticePlaquette_mul_two_mul_exp_le N hC₀ p
  have hcompl := zeroFlux_tower_complement_le_printed hL hL2 k N b hσ hσσ hw hρ1 (M₀ + m) hr hl
    hk hm hv h28 hC₀ hp
  rw [← h₃] at hcompl
  have h1 := abs_log_matterPartition_sub_log_freeMatterPartition_le hL k N hq hσ hσσ hw hρ0 hρ
    M₀ m εv hM₀ f hf b _ hp hrem hpen hcompl hR hRi hE.2.2.2.2.1 hε₁' hε₃ hε₃'
    (h4.trans (hE.2.2.1.trans hε₃'))
  exact ⟨h1.trans (by linarith [h4]), hE.2.2.2.2.2.2.2⟩

end Tower

end AbelianGauge
