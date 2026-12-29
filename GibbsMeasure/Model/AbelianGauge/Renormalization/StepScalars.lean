/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity

/-!
# The scalar maps of the nonlinear renormalization step and their bounds

[NL1, thm:rgnl-current-step] (Theorem A) sends the mass and vacuum of one level to
`m⁺ = L (m + m(𝓔))` and `ε^{v,+} = L³ (ε^v + ε_v(𝓔) + δε_k⁰)`. Here `m(𝓔)` and `ε_v(𝓔)` are the
extracted counterterms of [RN1, Theorem A (i)] (`Extraction.massCounterterm`,
`Extraction.vacuumCounterterm`), and `δε_k⁰` is the vacuum energy of the photon box
(`LatticeGauge.Abelian.sliceBoxEnergy`). This file proves the scalar clauses of the theorem from
the extraction bounds and the box mass: first as reductions, the extracted counterterms entering
through their bounds (`hm₀`, `hε₀`), then composed at the extracted counterterms
`Extraction.massCounterterm`, `Extraction.vacuumCounterterm` with `K = K₀`, `h = e^{-1/4}`.

* `norm_le_of_sum_norm_le_of_eq_smul_one`: a scalar mass matrix `M = m 1` with
  `∑_{ββ'} |M_{ββ'}| ≤ b` has `|m| ≤ b`. This turns `Extraction.sum_norm_massCounterterm_le` into
  RN1's `|m(𝓔)| ≤ K_pol M^{-3} e_k^{1/2} ‖𝓔‖`.
* `kPol_div_le_cFl`: `K_pol / V₀ ≤ c_fl = 61 c_X K_pol` for `V₀ = M³ ≥ 1`.
* `norm_massStep_sub_le` (reduction of eq:rgnl-mass-step-bound to the counterterm bound):
  `|m⁺ - L m| ≤ L c_fl e^{1/2} ‖𝓔‖`.
* `norm_vacuumStep_sub_le` (reduction of eq:rgnl-vacuum-step-bound to the counterterm bound):
  `|ε^{v,+} - L³ ε^v| ≤ L³ (c_fl ‖𝓔‖ + e^7)`,
  from `0 ≤ δε_k⁰ ≤ 12 e^{-p₀²/2} ≤ e^7`.
* `sliceBoxEnergy_nonneg_and_le` connects these premises to the box of one block integration:
  `0 ≤ δε⁰ ≤ 12 e^{-q²/2}` in dimension `≤ 6`.
* `sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven` binds it to the level-`k` cutoff
  `p_{0,k} = (-log e_k)^{p₀}`: `0 ≤ δε_k⁰ ≤ 12 e^{-p_{0,k}²/2} ≤ e_k^7` under the source's
  fixed-range condition `12 e^{-p_{0,k}²/2} ≤ e_k^7` (eq:rgnl-fixed-smallness);
  `twelve_mul_exp_neg_rpow_neg_log_sq_le_pow_seven` proves that condition at the printed
  threshold `e_k ≤ e^{-15}` (`v ≥ 15`), and `…_of_le` is the bound there.
* `vacuumStep_zero_sub_mem_Icc` (level zero): with no activity,
  `0 ≤ ε^{v,+} - L³ ε^v ≤ L³ e^7`.
* `exists_massCounterterm_eq_smul_one_and_norm_massStep_sub_le`,
  `norm_vacuumStep_vacuumCounterterm_sub_le`: eq:rgnl-mass-step-bound and
  eq:rgnl-vacuum-step-bound at the extracted counterterms of `E₀` over wall-connected polymers
  (`sum_norm_massCounterterm_le_count₀`, `norm_vacuumCounterterm_le_count₀`), the scalar mass from
  the Clifford commutation (`exists_massCounterterm_eq_smul_one`). The binding of `E₀`, `𝒮` and
  `V₀ = M³` to the step's activity is that of the concrete step instance (owed: AUDIT-2 M3).

These are the clauses of NLM1 Theorem A that do not involve the activities (NLM1 Theorem A itself is
not stated in the carrier yet: owed, AUDIT-2 M3). The identities (8) and (9) and the activity bound
eq:rgnl-activity-step-bound involve:
* the localized fluctuation activity (`AbelianGauge.finiteActivity`);
* its logarithm (`AbelianGauge.fluctuationLogarithm`);
* the contraction of RN1 Theorem A (iii);
* the reblocked determinant activity.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), Theorem A
  (`thm:rgnl-current-step`), eq:rgnl-external-scalar-map, eq:rgnl-mass-step-bound,
  eq:rgnl-vacuum-step-bound and the level-zero clause; §9 for the bound `δε_k⁰ ≤ e_k^7`.
* [RN1] *Relevant extraction and normalized contraction* (`RNM1.tex`), Theorem A (i).
-/

@[expose] public section

noncomputable section

open Finset

namespace AbelianGauge

/-- **A scalar matrix is bounded by its entries**: if `M = m 1` and `∑_{ββ'} ‖M_{ββ'}‖ ≤ b`, then
`‖m‖ ≤ b`. -/
theorem norm_le_of_sum_norm_le_of_eq_smul_one {s : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] {M : Matrix s s ℂ} {m : ℂ} {b : ℝ} (hM : M = m • 1)
    (hb : ∑ β, ∑ β', ‖M β β'‖ ≤ b) : ‖m‖ ≤ b := by
  obtain ⟨β₀⟩ := ‹Nonempty s›
  refine le_trans ?_ hb
  calc ‖m‖ = ‖M β₀ β₀‖ := by simp [hM]
    _ ≤ ∑ β', ‖M β₀ β'‖ :=
        single_le_sum (f := fun β' ↦ ‖M β₀ β'‖) (fun _ _ ↦ norm_nonneg _) (mem_univ β₀)
    _ ≤ ∑ β, ∑ β', ‖M β β'‖ :=
        single_le_sum (f := fun β ↦ ∑ β', ‖M β β'‖)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ β₀)

/-- **The polymer constant against the contraction constant**: `K_pol / V₀ ≤ c_fl = 61 c_X K_pol`
for `c_X = 54`, `K_pol = e^{κ₀} / 36` and a polymer volume `V₀ = M³ ≥ 1`. -/
theorem kPol_div_le_cFl {κ₀ V₀ : ℝ} (hV₀ : 1 ≤ V₀) :
    Real.exp κ₀ / 36 / V₀ ≤ 61 * (54 * (Real.exp κ₀ / 36)) := by
  have hK : 0 ≤ Real.exp κ₀ / 36 := by positivity
  calc Real.exp κ₀ / 36 / V₀ ≤ Real.exp κ₀ / 36 := div_le_self hK hV₀
    _ ≤ 61 * (54 * (Real.exp κ₀ / 36)) := by nlinarith

/-- **Reduction of the mass step bound** ([NL1, eq:rgnl-mass-step-bound]; at the extracted mass:
`exists_massCounterterm_eq_smul_one_and_norm_massStep_sub_le`): if the extracted mass is
`|m(𝓔)| ≤ K_pol V₀⁻¹ e^{1/2} B`, then `m⁺ = L (m + m(𝓔))` has `|m⁺ - L m| ≤ L c_fl e^{1/2} B`.
Here `c_fl = 61 c_X K_pol`, `c_X = 54`, `V₀ = M³ ≥ 1`, and `B` bounds the activity norm. -/
theorem norm_massStep_sub_le {m m₀ : ℂ} {L e B κ₀ V₀ : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hB : 0 ≤ B) (hV₀ : 1 ≤ V₀)
    (hm₀ : ‖m₀‖ ≤ Real.exp κ₀ / 36 * B / V₀ * e ^ (1 / 2 : ℝ)) :
    ‖(L : ℂ) * (m + m₀) - L * m‖ ≤
      L * (61 * (54 * (Real.exp κ₀ / 36)) * e ^ (1 / 2 : ℝ) * B) := by
  have hsplit : (L : ℂ) * (m + m₀) - L * m = L * m₀ := by ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL]
  refine mul_le_mul_of_nonneg_left (hm₀.trans ?_) hL
  have hc := kPol_div_le_cFl (κ₀ := κ₀) hV₀
  have he' : 0 ≤ e ^ (1 / 2 : ℝ) := Real.rpow_nonneg he _
  calc Real.exp κ₀ / 36 * B / V₀ * e ^ (1 / 2 : ℝ)
      = Real.exp κ₀ / 36 / V₀ * e ^ (1 / 2 : ℝ) * B := by ring
    _ ≤ 61 * (54 * (Real.exp κ₀ / 36)) * e ^ (1 / 2 : ℝ) * B := by gcongr

/-- **Reduction of the vacuum step bound** ([NL1, eq:rgnl-vacuum-step-bound]; at the extracted
vacuum: `norm_vacuumStep_vacuumCounterterm_sub_le`): if the extracted vacuum is
`|ε_v(𝓔)| ≤ K_pol V₀⁻¹ B` and the box energy is `0 ≤ δε⁰ ≤ e^7`, then
`ε^{v,+} = L³ (ε^v + ε_v(𝓔) + δε⁰)` has `|ε^{v,+} - L³ ε^v| ≤ L³ (c_fl B + e^7)`. -/
theorem norm_vacuumStep_sub_le {εv ε₀ : ℂ} {δ L e B κ₀ V₀ : ℝ} (hL : 0 ≤ L) (hV₀ : 1 ≤ V₀)
    (hB : 0 ≤ B) (hε₀ : ‖ε₀‖ ≤ Real.exp κ₀ / 36 * B / V₀) (hδ : 0 ≤ δ) (hδe : δ ≤ e ^ 7) :
    ‖(L : ℂ) ^ 3 * (εv + ε₀ + δ) - L ^ 3 * εv‖ ≤
      L ^ 3 * (61 * (54 * (Real.exp κ₀ / 36)) * B + e ^ 7) := by
  have hsplit : (L : ℂ) ^ 3 * (εv + ε₀ + δ) - L ^ 3 * εv = (L : ℂ) ^ 3 * (ε₀ + δ) := by ring
  rw [hsplit, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hL 3)
  have hc := kPol_div_le_cFl (κ₀ := κ₀) hV₀
  calc ‖ε₀ + (δ : ℂ)‖ ≤ ‖ε₀‖ + δ := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg hδ]
    _ ≤ Real.exp κ₀ / 36 / V₀ * B + e ^ 7 := by
        rw [show Real.exp κ₀ / 36 / V₀ * B = Real.exp κ₀ / 36 * B / V₀ by ring]
        exact add_le_add hε₀ hδe
    _ ≤ 61 * (54 * (Real.exp κ₀ / 36)) * B + e ^ 7 := by gcongr

/-- **Reduction of the level-zero vacuum step** (NLM1 Theorem A, level-zero clause; owed:
AUDIT-2 M3): with no activity,
`ε^{v,+} = L³ (ε^v + δε⁰)` and `0 ≤ δε⁰ ≤ e^7` give `0 ≤ ε^{v,+} - L³ ε^v ≤ L³ e^7`. -/
theorem vacuumStep_zero_sub_mem_Icc {εv δ L e : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hδe : δ ≤ e ^ 7) :
    L ^ 3 * (εv + δ) - L ^ 3 * εv ∈ Set.Icc 0 (L ^ 3 * e ^ 7) := by
  have h3 : 0 ≤ L ^ 3 := pow_nonneg hL 3
  constructor
  · nlinarith
  · nlinarith

open LatticeGauge.Abelian in
/-- **The box energy of one block integration** ([NL1, §9]: `0 ≤ δε_k⁰ ≤ 12 e^{-p₀²/2}`): in
dimension `≤ 6` and for `q ≥ 1`, `0 ≤ δε⁰ ≤ 12 e^{-q²/2}`. With NLM1's hypothesis
`12 e^{-p₀²/2} ≤ e_k^7`, this is the premise `0 ≤ δ ≤ e^7` of `norm_vacuumStep_sub_le`. -/
theorem sliceBoxEnergy_nonneg_and_le {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ}
    [NeZero L] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (N : ℕ) [NeZero N] (hι : Fintype.card ι ≤ 6) {q : ℝ} (hq : 1 ≤ q) :
    0 ≤ sliceBoxEnergy ι L κ N q ∧ sliceBoxEnergy ι L κ N q ≤ 12 * Real.exp (-q ^ 2 / 2) :=
  ⟨(pi_gaussianReal_sliceBox_toReal b N hq).2.1, sliceBoxEnergy_le_twelve_mul b N hι hq⟩

/-- **The fixed-range condition `12 e^{-p_{0,k}²/2} ≤ e_k^7` of eq:rgnl-fixed-smallness holds at
the source's printed threshold** (QED3.tex 31a47c5 l.21136–21142: the running-charge restriction
`v^{2p₀}/2 - 7v ≥ log 12`, `v = -log e_k`, "holds for `v ≥ 15`"; `p_{0,k} = (-log e_k)^{p₀}`,
l.6237–6238; printed `p₀ = 9`, l.20933): for every `p₀ ≥ 1` and `0 < e ≤ e^{-15}`. -/
theorem twelve_mul_exp_neg_rpow_neg_log_sq_le_pow_seven {p₀ e : ℝ} (hp₀ : 1 ≤ p₀) (he : 0 < e)
    (he15 : e ≤ Real.exp (-15)) :
    12 * Real.exp (-((-Real.log e) ^ p₀) ^ 2 / 2) ≤ e ^ 7 := by
  have ht : 15 ≤ -Real.log e := by
    have h := Real.log_le_log he he15
    rw [Real.log_exp] at h
    linarith only [h]
  have hq : -Real.log e ≤ (-Real.log e) ^ p₀ := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [ht] : (1 : ℝ) ≤ -Real.log e) hp₀
    rwa [Real.rpow_one] at h
  have hsq : (-Real.log e) * (-Real.log e) ≤ (-Real.log e) ^ p₀ * (-Real.log e) ^ p₀ :=
    mul_le_mul hq hq (by linarith only [ht]) (by linarith only [ht, hq])
  have hv : 0 ≤ (-Real.log e - 15) * (-Real.log e + 1) :=
    mul_nonneg (by linarith only [ht]) (by linarith only [ht])
  have hkey : 15 / 2 + -((-Real.log e) ^ p₀) ^ 2 / 2 ≤ 7 * Real.log e := by
    rw [sq]
    linarith only [hsq, hv]
  have h52 : (7 / 2 : ℝ) ≤ Real.exp (5 / 2) := by
    have h := Real.add_one_le_exp (5 / 2 : ℝ)
    linarith only [h]
  have h12 : (12 : ℝ) ≤ Real.exp (15 / 2) := by
    have h3 : Real.exp (15 / 2) = Real.exp (5 / 2) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    have h0 : (0 : ℝ) ≤ 7 / 2 := by norm_num
    have := pow_le_pow_left₀ h0 h52 3
    linarith only [this]
  calc 12 * Real.exp (-((-Real.log e) ^ p₀) ^ 2 / 2) ≤
        Real.exp (15 / 2) * Real.exp (-((-Real.log e) ^ p₀) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    _ = Real.exp (15 / 2 + -((-Real.log e) ^ p₀) ^ 2 / 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (7 * Real.log e) := Real.exp_le_exp.2 hkey
    _ = e ^ 7 := by
      rw [show (7 : ℝ) * Real.log e = ((7 : ℕ) : ℝ) * Real.log e by norm_num, Real.exp_nat_mul,
        Real.exp_log he]

open LatticeGauge.Abelian in
/-- **The box energy at the level-`k` cutoff** ([NL1, proof of thm:rgnl-current-step], QED3.tex
31a47c5 l.12857–12859: `0 ≤ δε_k⁰ ≤ 12 e^{-p_{0,k}²/2} ≤ e_k^7`), at the source's hypotheses: the
fixed-range condition `12 e^{-p_{0,k}²/2} ≤ e^7` of eq:rgnl-fixed-smallness (l.11247–11263,
`e = e_k`, l.11205) and `e ≤ 1` (from `e^ε ≤ 1/4` there, `ε > 0`); `p_{0,k} = (-log e)^{p₀}`
(l.6237–6238). The first inequality is eq:photon-Gaussian-box-mass (l.5611–5616, `p_{0,k} ≥ 1`,
which the two hypotheses force). Witness at the printed threshold:
`twelve_mul_exp_neg_rpow_neg_log_sq_le_pow_seven`. -/
theorem sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven {L : ℕ} [NeZero L] {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ) [NeZero N]
    {p₀ e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hfix : 12 * Real.exp (-((-Real.log e) ^ p₀) ^ 2 / 2) ≤ e ^ 7) :
    0 ≤ sliceBoxEnergy (Fin 3) L κ N ((-Real.log e) ^ p₀) ∧
      sliceBoxEnergy (Fin 3) L κ N ((-Real.log e) ^ p₀) ≤
        12 * Real.exp (-((-Real.log e) ^ p₀) ^ 2 / 2) ∧
      12 * Real.exp (-((-Real.log e) ^ p₀) ^ 2 / 2) ≤ e ^ 7 := by
  have hp0 : 0 ≤ (-Real.log e) ^ p₀ :=
    Real.rpow_nonneg (neg_nonneg.2 (Real.log_nonpos he.le he1)) p₀
  have he7 : e ^ 7 ≤ 1 := pow_le_one₀ he.le he1
  have hp1 : 1 ≤ (-Real.log e) ^ p₀ := by
    by_contra h
    have hlt := not_le.1 h
    have hsq : ((-Real.log e) ^ p₀) ^ 2 < 1 := by
      rw [sq]
      calc (-Real.log e) ^ p₀ * (-Real.log e) ^ p₀ ≤ (-Real.log e) ^ p₀ * 1 :=
            mul_le_mul_of_nonneg_left hlt.le hp0
        _ < 1 := by linarith only [hlt]
    have h1 : Real.exp (-1 / 2) < Real.exp (-((-Real.log e) ^ p₀) ^ 2 / 2) :=
      Real.exp_lt_exp.2 (by linarith only [hsq])
    have h2 := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith only [h1, h2, hfix, he7]
  obtain ⟨h0, h12⟩ := sliceBoxEnergy_nonneg_and_le b N (by simp) hp1
  exact ⟨h0, h12, hfix⟩

open LatticeGauge.Abelian in
/-- The r136 form is now a corollary at the printed threshold (`e ≤ e^{-15}`, l.21136–21142). -/
theorem sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven_of_le {L : ℕ} [NeZero L] {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ) [NeZero N]
    {p₀ e : ℝ} (hp₀ : 1 ≤ p₀) (he : 0 < e) (he15 : e ≤ Real.exp (-15)) :
    0 ≤ sliceBoxEnergy (Fin 3) L κ N ((-Real.log e) ^ p₀) ∧
      sliceBoxEnergy (Fin 3) L κ N ((-Real.log e) ^ p₀) ≤ e ^ 7 := by
  have he1 : e ≤ 1 := he15.trans (Real.exp_le_one_iff.2 (by norm_num))
  obtain ⟨h0, h12, hfix⟩ := sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven b N he he1
    (twelve_mul_exp_neg_rpow_neg_log_sq_le_pow_seven hp₀ he he15)
  exact ⟨h0, h12.trans hfix⟩

/-! ### The scalar bounds at the extracted counterterms -/

section Counterterms

open Extraction Polymer SimpleGraph ExteriorAlgebra

variable {G V s : Type*} [Fintype G] [LinearOrder G] [Fintype V] [Fintype s] [DecidableEq s]
  {N : ℕ} {cube : V → (Fin 3 → ZMod N)} {ψ ψb : V × s → G} {w : G → ℝ}

/-- **NLM1 eq:rgnl-mass-step-bound at the extracted mass** (with [RN1, prop:rg-scalar-counterterms,
eq:rg-counterterm-bounds]): let `M(□)` be the mass counterterm of `E₀` over the wall-connected
polymers `𝒮`, on ordinary generators of weight `h = e^{-1/4}` and four spin components, commuting
with a Clifford family of four generators. Under the hypotheses of
`sum_norm_massCounterterm_le_count₀` (`‖E₀(X)‖ ≤ B e^{-κ d_M(X)}`, `κ ≥ κ₀`, `Vol(X) ≥ V₀ ≥ 1`),
`M(□) = m(𝓔) 1` and `m⁺ = L (m + m(𝓔))` has `|m⁺ - L m| ≤ L c_fl e^{1/2} B`,
`c_fl = 61 c_X K₀`. -/
theorem exists_massCounterterm_eq_smul_one_and_norm_massStep_sub_le (hs : Fintype.card s = 4)
    {γ : Fin 4 → Matrix s s ℂ} (hsq : ∀ i, γ i * γ i = 1)
    (hanti : ∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (hw : 0 ≤ w) {e : ℝ} (he : 0 < e)
    (hψw : ∀ a, w (ψ a) = e ^ (-1 / 4 : ℝ)) (hψbw : ∀ a, w (ψb a) = e ^ (-1 / 4 : ℝ))
    {𝒮 : Finset (Finset (Fin 3 → ZMod N))}
    (h𝒮 : ∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {ν : ℝ} (hν : 0 < ν) (σ : Finset (Fin 3 → ZMod N) → V → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    (E₀ : Finset (Fin 3 → ZMod N) → ExteriorAlgebra ℂ (G → ℂ))
    (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) {V₀ B κ : ℝ} (hV₀ : 1 ≤ V₀)
    (hvol : ∀ X ∈ 𝒮, V₀ ≤ polymerVolume cube ν X)
    (hB : ∀ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) ≤
      B * Real.exp (-κ * size N X)) (hB0 : 0 ≤ B) (hκ : decay₀ ≤ κ) (q : Fin 3 → ZMod N)
    (hcomm : ∀ i, Commute (massCounterterm cube ψ ψb 𝒮 ν σ E₀ q) (γ i)) {L : ℝ} (hL : 0 ≤ L)
    (m : ℂ) :
    ∃ m₀ : ℂ, massCounterterm cube ψ ψb 𝒮 ν σ E₀ q = m₀ • 1 ∧
      ‖(L : ℂ) * (m + m₀) - L * m‖ ≤
        L * (61 * (54 * (Real.exp decay₀ / 36)) * e ^ (1 / 2 : ℝ) * B) := by
  have : Nonempty s := Fintype.card_pos_iff.1 (by rw [hs]; norm_num)
  obtain ⟨m₀, hm₀⟩ := exists_massCounterterm_eq_smul_one hs hsq hanti hcomm
  refine ⟨m₀, hm₀, norm_massStep_sub_le hL he.le hB0 hV₀ ?_⟩
  have hh : 0 < e ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos he _
  have h1 := norm_le_of_sum_norm_le_of_eq_smul_one hm₀
    (sum_norm_massCounterterm_le_count₀ hψ hψb hdisj hw hψw hψbw hh h𝒮 hν σ hσ E₀ hne
      (by linarith) hvol hB hB0 hκ q)
  have hsq' : (e ^ (-1 / 4 : ℝ)) ^ 2 = (e ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_neg he.le]
    norm_num
  rw [hsq', count₀] at h1
  have hV0 : 0 < V₀ := by linarith
  calc ‖m₀‖ ≤ Real.exp decay₀ / 36 * B / (V₀ * (e ^ (1 / 2 : ℝ))⁻¹) := h1
    _ = Real.exp decay₀ / 36 * B / V₀ * e ^ (1 / 2 : ℝ) := by
        have := Real.rpow_pos_of_pos he (1 / 2 : ℝ)
        field_simp

/-- **NLM1 eq:rgnl-vacuum-step-bound at the extracted vacuum** (with [RN1,
prop:rg-scalar-counterterms, eq:rg-counterterm-bounds]): under the hypotheses of
`norm_vacuumCounterterm_le_count₀` with `V₀ ≥ 1` and the box energy `0 ≤ δε⁰ ≤ e^7`,
`ε^{v,+} = L³ (ε^v + ε_v(𝓔) + δε⁰)` has `|ε^{v,+} - L³ ε^v| ≤ L³ (c_fl B + e^7)`. -/
theorem norm_vacuumStep_vacuumCounterterm_sub_le (hw : 0 ≤ w)
    {𝒮 : Finset (Finset (Fin 3 → ZMod N))}
    (h𝒮 : ∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {ν : ℝ} (E₀ : Finset (Fin 3 → ZMod N) → ExteriorAlgebra ℂ (G → ℂ)) {V₀ B κ : ℝ}
    (hV₀ : 1 ≤ V₀) (hvol : ∀ X ∈ 𝒮, V₀ ≤ polymerVolume cube ν X)
    (hB : ∀ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) ≤
      B * Real.exp (-κ * size N X)) (hB0 : 0 ≤ B) (hκ : decay₀ ≤ κ) (q : Fin 3 → ZMod N)
    {εv : ℂ} {δ L e : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hδe : δ ≤ e ^ 7) :
    ‖(L : ℂ) ^ 3 * (εv + vacuumCounterterm cube 𝒮 ν E₀ q + δ) - L ^ 3 * εv‖ ≤
      L ^ 3 * (61 * (54 * (Real.exp decay₀ / 36)) * B + e ^ 7) :=
  norm_vacuumStep_sub_le hL hV₀ hB0
    (norm_vacuumCounterterm_le_count₀ hw h𝒮 E₀ (by linarith) hvol hB hB0 hκ q) hδ hδe

end Counterterms

end AbelianGauge
