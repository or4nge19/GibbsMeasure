/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberScore
public import GibbsMeasure.Model.AbelianGauge.ChamberExtension
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.MeanInequalities
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ExponentialMoment
public import GibbsMeasure.Specification.RandomField.GaussianDominationSubspace
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.FaceSingle

/-!
# The Fisher information of the field shift on one torus

[QCM1, Proposition 5.6 (a)] (`QED3/QED3_supplement.tex` L2618–2622, proof L2667–2686) for the
chamber law `chamberLaw p σ w ρ M τ r`, with the score `s_u` of the shift along a real one-cochain
`u` (`chamberScore`) and the Fisher information `I_n(u) = E[s_u²]`:

* **`I_n(u) < ∞`** (`integrable_sq_chamberScore_chamberLaw`, L2619, proof L2672–2676): where
  `ϱ > 0`, `ϱ s_u² = (∂_u ϱ)² / ϱ ≤ K (⟨d u, F⟩² + 4) e^{-‖F‖²/2}`
  (`photonFermionWeight_mul_sq_chamberScore_le`), on every torus and for every real mass;
* `E[s_u] = 0` (`integral_chamberScore_chamberLaw`, `Model/AbelianGauge/ChamberScore`);
* **`‖d u‖⁴ ≤ E⟨d u, F⟩² · I_n(u)`**
  (`sq_sum_sq_coboundary_le_integral_sq_mul_integral_sq_chamberScore`, L2621, proof L2685) for
  the chamber law as a probability measure (`ρ² ≠ 1`, nonzero weights, a Clifford family);
* on the antiperiodic cubic torus `C(2N)` with the Pauli family, positive weights and `|ρ| < 1`:
  **`E⟨β, F⟩² ≤ ‖β‖²`** at `β = d u` (`integral_sq_pairing_le_cubic`, (qcm:lattice-moments)
  L7514–7516, from Gaussian domination `isGaussianDominated_cubicChamberFieldLaw`) and
  **`I_n(u) ≥ ‖d u‖²`** (`sum_sq_coboundary_le_integral_sq_chamberScore_cubic`, L2621, proof
  L2686).

The print states (a) for `-1 ≤ ρ ≤ 1` (L2605). The first two clauses hold here for every real
`ρ`; the third uses `Z > 0`, which the carrier proves for `ρ² ≠ 1`
(`isProbabilityMeasure_chamberLaw`); the fourth uses Gaussian domination on `C(2N)`, which the
carrier proves for `|ρ| < 1`. At `ρ = ±1` the last two clauses are therefore not proved here
(the positivity of `Z` at `ρ = ±1`, S L7458–7476, and the domination there are not on the
carrier).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm Set Real Filter Topology

namespace AbelianGauge

/-- The squared derivative bound of a Gaussian times a squared modulus: for an entire `D`
bounded by `K` on the unit disc, the derivative `d` at `0` of
`t ↦ e^{-∑ (F + t d)²/2} |D(t)|²` satisfies
`d² ≤ 2 K² (⟨F, d⟩² + 4) e^{-∑ F²/2} · e^{-∑ F²/2} |D(0)|²`. -/
theorem exists_hasDerivAt_exp_neg_sum_sq_mul_norm_sq_sq_le {ι : Type*} [Fintype ι]
    (F du : ι → ℝ) {D : ℂ → ℂ} (hD : Differentiable ℂ D) {K : ℝ}
    (hK : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖D ζ‖ ≤ K) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ exp (-(∑ b, (F b + t * du b) ^ 2) / 2) * ‖D t‖ ^ 2) d 0 ∧
      d ^ 2 ≤ 2 * K ^ 2 * ((∑ b, F b * du b) ^ 2 + 4) * exp (-(∑ b, F b ^ 2) / 2) *
        (exp (-(∑ b, F b ^ 2) / 2) * ‖D 0‖ ^ 2) := by
  have hP : HasDerivAt (fun t : ℝ ↦ ∑ b, (F b + t * du b) ^ 2) (∑ b, 2 * F b * du b) 0 := by
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    convert ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (du b)).const_add (F b) |>.pow 2 using 1
    norm_num
  have h1 : HasDerivAt (fun t : ℝ ↦ D t) (deriv D 0) 0 := by
    simpa using (hD ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal
  have hW := (hP.neg.div_const 2).exp.mul h1.norm_sq
  refine ⟨_, hW, ?_⟩
  have hD0 : ‖D 0‖ ≤ K := hK 0 (by simp)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hD0
  have hD' : ‖deriv D 0‖ ≤ K := by
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) one_pos
      hD.diffContOnCl fun z hz ↦ hK z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)
    simpa using h
  have hsum : ∑ b, 2 * F b * du b = 2 * ∑ b, F b * du b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hin : (inner ℝ (D 0) (deriv D 0)) ^ 2 ≤ ‖D 0‖ ^ 2 * K ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hD' (norm_nonneg _))) 2 |>.trans_eq' (sq_abs _)
  have hN : ‖D 0‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD0 2
  have key : ∀ {E X N I : ℝ}, 0 < E → 0 ≤ N → N ≤ K ^ 2 → I ^ 2 ≤ N * K ^ 2 →
      (E * (-(2 * X) / 2) * N + E * (2 * I)) ^ 2 ≤ 2 * K ^ 2 * (X ^ 2 + 4) * E * (E * N) := by
    intro E X N I hE hN0 hNK hI
    have e1 : (E * (-(2 * X) / 2) * N + E * (2 * I)) ^ 2 = E ^ 2 * (-(X * N) + 2 * I) ^ 2 := by
      ring
    have h2 : (-(X * N) + 2 * I) ^ 2 ≤ 2 * (X ^ 2 * N ^ 2) + 2 * (4 * I ^ 2) := by
      nlinarith [sq_nonneg (X * N + 2 * I)]
    have h3 : 2 * (X ^ 2 * N ^ 2) + 2 * (4 * I ^ 2) ≤ 2 * K ^ 2 * (X ^ 2 + 4) * N := by
      have hXN : X ^ 2 * N ^ 2 ≤ X ^ 2 * (N * K ^ 2) := by
        rw [sq N]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNK hN0) (sq_nonneg X)
      nlinarith
    rw [e1]
    calc E ^ 2 * (-(X * N) + 2 * I) ^ 2 ≤ E ^ 2 * (2 * K ^ 2 * (X ^ 2 + 4) * N) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg E)
      _ = 2 * K ^ 2 * (X ^ 2 + 4) * E * (E * N) := by ring
  simp only [Pi.neg_apply, zero_mul, add_zero, Complex.ofReal_zero, hsum]
  exact key (exp_pos _) (sq_nonneg _) hN hin

section Weight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (σ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The square of `ϱ s_u` is dominated by `ϱ`** ([QCM1, Proposition 5.6, proof Step 1],
`QED3/QED3_supplement.tex` L2672–2674): there is `K ≥ 0` with
`(ϱ s_u)² ≤ K (⟨F, d u⟩² + 4) e^{-‖F‖²/2} ϱ` at every configuration. -/
theorem exists_sq_photonFermionWeight_mul_chamberScore_le
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c) ^ 2 ≤
        K * ((∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2 +
          4) * exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) *
            photonFermionWeight p σ w ρ M τ c := by
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ =
      (Fintype.card ((X × SignedPerm (Fin (n + 1))) × s)).factorial *
        (|M| + exp (|2 * π / r| * ‖u‖) * hoppingMass σ w ρ) ^
          Fintype.card ((X × SignedPerm (Fin (n + 1))) × s) := ⟨_, rfl⟩
  have hDle (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) :
      ‖(chamberDiracC p σ w ρ M (fun b ↦ ((τ * linkField c) b : ℂ) *
        expLinkC (2 * π / r) (fun b ↦ ζ * (u b : ℂ)) b)).det‖ ≤ K₀ := by
    rw [hK₀]
    refine norm_det_chamberDiracC_mul_expLinkC_le p σ w ρ M (2 * π / r) (norm_nonneg u)
      (τ * linkField c) fun b ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, abs_mul]
    calc |ζ.im| * |u b| ≤ 1 * ‖u‖ :=
          mul_le_mul ((Complex.abs_im_le_norm ζ).trans hζ)
            ((Real.norm_eq_abs (u b)).symm.le.trans (norm_le_pi_norm u b)) (abs_nonneg _)
            zero_le_one
      _ = ‖u‖ := one_mul _
  refine ⟨2 * K₀ ^ 2, by positivity, fun c ↦ ?_⟩
  have hlin : Differentiable ℂ fun ζ : ℂ ↦ fun b : CubicalCell X (Fin (n + 1)) 1 ↦ ζ * (u b : ℂ) :=
    differentiable_pi.2 fun b ↦ differentiable_id.mul_const _
  have hD : Differentiable ℂ fun ζ : ℂ ↦ (chamberDiracC p σ w ρ M
      (fun b ↦ ((τ * linkField c) b : ℂ) * expLinkC (2 * π / r) (fun b ↦ ζ * (u b : ℂ)) b)).det :=
    (differentiable_det_chamberDiracC_mul_expLinkC p σ w ρ M (2 * π / r) (τ * linkField c)).comp
      hlin
  obtain ⟨d, hd, hdsq⟩ := exists_hasDerivAt_exp_neg_sum_sq_mul_norm_sq_sq_le
    (fieldStrength _ r 1 c) (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u) hD (hDle c)
  have hfun : (fun t : ℝ ↦ photonFermionWeight p σ w ρ M τ (c + realShift _ r 1 (t • u))) =
      fun t : ℝ ↦ exp (-(∑ b, (fieldStrength _ r 1 c b +
        t * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2) / 2) *
      ‖(chamberDiracC p σ w ρ M (fun b ↦ ((τ * linkField c) b : ℂ) *
        expLinkC (2 * π / r) (fun b ↦ (t : ℂ) * (u b : ℂ)) b)).det‖ ^ 2 :=
    funext fun t ↦ photonFermionWeight_add_realShift_smul p σ w ρ M τ u c t
  rw [← hfun] at hd
  have h0 := photonFermionWeight_add_realShift_smul p σ w ρ M τ u c 0
  simp only [zero_smul, map_zero, add_zero, zero_mul, Complex.ofReal_zero] at h0
  simp only [zero_mul] at hdsq
  rw [← h0] at hdsq
  rw [photonFermionWeight_mul_chamberScore, hd.deriv]
  exact hdsq

/-- **`ϱ s_u² ≤ K (⟨F, d u⟩² + 4) e^{-‖F‖²/2}`** ([QCM1, Proposition 5.6, proof Step 1],
L2672–2674), at every configuration (both sides vanish where `ϱ = 0`). -/
theorem exists_photonFermionWeight_mul_sq_chamberScore_le
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c ^ 2 ≤
        K * ((∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2 +
          4) * exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) := by
  obtain ⟨K, hK, h⟩ := exists_sq_photonFermionWeight_mul_chamberScore_le p σ w ρ M τ (r := r) u
  refine ⟨K, hK, fun c ↦ ?_⟩
  have hϱ := photonFermionWeight_nonneg p σ w ρ M τ c
  have hR : 0 ≤ K * ((∑ b, fieldStrength _ r 1 c b *
      coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2 + 4) *
        exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) :=
    mul_nonneg (mul_nonneg hK (by positivity)) (exp_pos _).le
  rcases hϱ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact hR
  · have hc := h c
    rw [mul_pow] at hc
    have e : photonFermionWeight p σ w ρ M τ c ^ 2 * chamberScore p σ w ρ M τ u c ^ 2 =
        photonFermionWeight p σ w ρ M τ c *
          (photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c ^ 2) := by ring
    rw [e, mul_comm _ (photonFermionWeight p σ w ρ M τ c)] at hc
    exact le_of_mul_le_mul_left hc hpos

/-- The score is measurable for the configuration measure. -/
theorem aestronglyMeasurable_chamberScore (hr : 0 < r) (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    AEStronglyMeasurable (chamberScore p σ w ρ M τ u (r := r)) := by
  have hμ : ∀ t : ℝ, MeasurePreserving
      (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦ c + realShift _ r 1 (t • u))
      volume volume := fun t ↦ measurePreserving_add_right hr _
  have hsm : AEStronglyMeasurable fun c ↦
      photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c :=
    aestronglyMeasurable_of_hasDerivAt_flow (ϕ := fun t c ↦ c + realShift _ r 1 (t • u)) hμ
      (measurable_photonFermionWeight p σ w ρ M τ).aestronglyMeasurable
      (hasDerivAt_photonFermionWeight_add_realShift_chamberScore p σ w ρ M τ u)
  have he : chamberScore p σ w ρ M τ u (r := r) = fun c ↦
      photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c /
        photonFermionWeight p σ w ρ M τ c := by
    funext c
    rcases eq_or_ne (photonFermionWeight p σ w ρ M τ c) 0 with h0 | h0
    · rw [h0, zero_mul, zero_div, chamberScore, h0, div_zero]
    · rw [mul_div_cancel_left₀ _ h0]
  rw [he]
  exact (hsm.aemeasurable.div
    (measurable_photonFermionWeight p σ w ρ M τ).aemeasurable).aestronglyMeasurable

/-- A function `G` with `ϱ G` integrable for the configuration measure is integrable for the
chamber law (its density is `ϱ / Z`). -/
theorem integrable_chamberLaw_of_integrable_mul
    {G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ}
    (hG : Integrable fun c ↦ photonFermionWeight p σ w ρ M τ c * G c) :
    Integrable G (chamberLaw p σ w ρ M τ r) := by
  have hZ : 0 ≤ ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      photonFermionWeight p σ w ρ M τ c :=
    integral_nonneg (photonFermionWeight_nonneg p σ w ρ M τ)
  have hf : AEMeasurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      ENNReal.ofReal (photonFermionWeight p σ w ρ M τ c /
      ∫ c' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p σ w ρ M τ c'))
      volume :=
    ((measurable_photonFermionWeight p σ w ρ M τ).div_const _).ennreal_ofReal.aemeasurable
  rw [chamberLaw, integrable_withDensity_iff_integrable_smul₀' hf
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hG.div_const (∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
    photonFermionWeight p σ w ρ M τ c)).congr (ae_of_all _ fun c ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c) hZ)]
  ring

/-- **`I_n(u) < ∞`** ([QCM1, Proposition 5.6 (a)], `QED3/QED3_supplement.tex` L2619, proof
L2667–2676): the square of the score is integrable for the chamber law, on every torus, for
every background, every family `σ` and all real `w`, `ρ`, `M`. -/
theorem integrable_sq_chamberScore_chamberLaw (hr : 0 < r)
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    Integrable (fun c ↦ chamberScore p σ w ρ M τ u c ^ 2) (chamberLaw p σ w ρ M τ r) := by
  obtain ⟨K, hK, h⟩ := exists_photonFermionWeight_mul_sq_chamberScore_le p σ w ρ M τ (r := r) u
  refine integrable_chamberLaw_of_integrable_mul p σ w ρ M τ ?_
  refine integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength
    (Ψ := fun c ↦ photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c ^ 2)
    ((measurable_photonFermionWeight p σ w ρ M τ).aestronglyMeasurable.mul
      ((aestronglyMeasurable_chamberScore p σ w ρ M τ hr u).pow 2))
    (C := K * (2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) ^ 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hr fun c ↦ ?_
  have hlin := two_add_abs_sum_mul_le_mul_exp (fieldStrength _ r 1 c)
    (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u) (by norm_num : (0 : ℝ) < 1 / 4)
  have hX : (∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2 +
      4 ≤ ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) *
        exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) ^ 2 := by
    have h2 : (2 + |∑ b, fieldStrength _ r 1 c b *
        coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b|) ^ 2 ≤
        ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) *
          exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    nlinarith [abs_nonneg (∑ b, fieldStrength _ r 1 c b *
      coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b),
      sq_abs (∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b)]
  have hexp : exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2) ^ 2 *
      exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) =
        exp (-(1 / 4 * ∑ b, fieldStrength _ r 1 c b ^ 2)) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c)
    (sq_nonneg _)), ← hexp]
  calc photonFermionWeight p σ w ρ M τ c * chamberScore p σ w ρ M τ u c ^ 2 ≤
      K * ((∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2 +
        4) * exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) := h c
    _ ≤ K * ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) *
        exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) ^ 2 *
          exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hK) (exp_pos _).le
    _ = K * (2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) ^ 2 *
        (exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2) ^ 2 *
          exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) := by ring

/-- The pairing `⟨d u, F⟩` is square integrable for the chamber law. -/
theorem integrable_sq_pairing_chamberLaw (hr : 0 < r) (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    Integrable (fun c ↦ (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b *
      fieldStrength _ r 1 c b) ^ 2) (chamberLaw p σ w ρ M τ r) := by
  obtain ⟨K₂, hK₂⟩ := exists_normSq_det_chamberDirac_le p σ w ρ M
  have hK₂0 : 0 ≤ K₂ := (Complex.normSq_nonneg _).trans (hK₂ (fun _ ↦ 1))
  refine integrable_chamberLaw_of_integrable_mul p σ w ρ M τ ?_
  refine integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength
    (Ψ := fun c ↦ photonFermionWeight p σ w ρ M τ c *
      (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b) ^ 2)
    ((measurable_photonFermionWeight p σ w ρ M τ).mul
      ((Finset.measurable_sum _ fun b _ ↦ measurable_const.mul
        ((measurable_pi_apply b).comp measurable_fieldStrength)).pow_const 2)).aestronglyMeasurable
    (C := K₂ * (2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 +
      1 / (1 / 4)) ^ 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hr fun c ↦ ?_
  have hcomm : ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b =
      ∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b :=
    Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hlin := two_add_abs_sum_mul_le_mul_exp (fieldStrength _ r 1 c)
    (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u) (by norm_num : (0 : ℝ) < 1 / 4)
  have hX : (∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2 ≤
      ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) *
        exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) ^ 2 := by
    have h2 : (2 + |∑ b, fieldStrength _ r 1 c b *
        coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b|) ^ 2 ≤
        ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) *
          exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    nlinarith [abs_nonneg (∑ b, fieldStrength _ r 1 c b *
      coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b),
      sq_abs (∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b)]
  have hϱle : photonFermionWeight p σ w ρ M τ c ≤
      K₂ * exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) := by
    rw [photonFermionWeight, mul_comm K₂]
    exact mul_le_mul_of_nonneg_left (hK₂ _) (exp_pos _).le
  have hexp : exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2) ^ 2 *
      exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) =
        exp (-(1 / 4 * ∑ b, fieldStrength _ r 1 c b ^ 2)) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (photonFermionWeight_nonneg p σ w ρ M τ c)
    (sq_nonneg _)), ← hexp, hcomm]
  calc photonFermionWeight p σ w ρ M τ c *
        (∑ b, fieldStrength _ r 1 c b * coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b) ^ 2 ≤
      (K₂ * exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) *
        ((2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) *
          exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2)) ^ 2 :=
        mul_le_mul hϱle hX (sq_nonneg _) (mul_nonneg hK₂0 (exp_pos _).le)
    _ = K₂ * (2 + (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) / 2 + 1 / (1 / 4)) ^ 2 *
        (exp (1 / 4 / 2 * ∑ b, fieldStrength _ r 1 c b ^ 2) ^ 2 *
          exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)) := by ring

/-- **`‖d u‖⁴ ≤ E⟨d u, F⟩² · I_n(u)`** ([QCM1, Proposition 5.6 (a)],
`QED3/QED3_supplement.tex` L2621, proof L2685: `‖d u‖² = -E[⟨d u, F⟩ s_u]` and the Schwarz
inequality), for the chamber law as a probability measure. -/
theorem sq_sum_sq_coboundary_le_integral_sq_mul_integral_sq_chamberScore (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b ^ 2) ^ 2 ≤
      (∫ c, (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b) ^ 2
        ∂chamberLaw p σ w ρ M τ r) *
        ∫ c, chamberScore p σ w ρ M τ u c ^ 2 ∂chamberLaw p σ w ρ M τ r := by
  have hX2 := integrable_sq_pairing_chamberLaw p σ w ρ M τ hr u
  have hs2 := integrable_sq_chamberScore_chamberLaw p σ w ρ M τ hr u
  have hac : chamberLaw p σ w ρ M τ r ≪ volume := withDensity_absolutelyContinuous _ _
  have hXm : AEStronglyMeasurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      ∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b * fieldStrength _ r 1 c b)
      (chamberLaw p σ w ρ M τ r) :=
    (Finset.measurable_sum _ fun b _ ↦ measurable_const.mul
      ((measurable_pi_apply b).comp measurable_fieldStrength)).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (chamberScore p σ w ρ M τ u) (chamberLaw p σ w ρ M τ r) :=
    (aestronglyMeasurable_chamberScore p σ w ρ M τ hr u).mono_ac hac
  have hXs : Integrable (fun c ↦ (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b *
      fieldStrength _ r 1 c b) * chamberScore p σ w ρ M τ u c) (chamberLaw p σ w ρ M τ r) := by
    refine (hX2.add hs2).mono' (hXm.mul hsm) (ae_of_all _ fun c ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    have h := two_mul_le_add_sq |∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b *
      fieldStrength _ r 1 c b| |chamberScore p σ w ρ M τ u c|
    rw [sq_abs, sq_abs] at h
    nlinarith [abs_nonneg (∑ b, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u b *
      fieldStrength _ r 1 c b), abs_nonneg (chamberScore p σ w ρ M τ u c)]
  have h := integral_pairing_mul_chamberScore_chamberLaw p σ w ρ M τ hr hσσ hw hρ u
  have cs := sq_integral_mul_le hX2 hs2 hXs
  rw [h, neg_sq] at cs
  exact cs

end Weight

/-! ### The antiperiodic cubic torus -/

section Cubic

variable {w : Fin 4 → ℝ} {ρ M r : ℝ} {N : ℕ} [NeZero N]

/-- **`E⟨d u, F⟩² ≤ ‖d u‖²`** on the antiperiodic cubic torus `C(2N)` ((qcm:lattice-moments),
`QED3/QED3_supplement.tex` L7514–7516, at `β = d u`), for positive weights and `|ρ| < 1`: the
Gaussian domination `E e^{⟨β, F⟩} ≤ e^{‖β‖²/2}` (`isGaussianDominated_cubicChamberFieldLaw`)
bounds the second moment. -/
theorem integral_sq_pairing_le_cubic (hr : 0 < r) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1)
    (u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ) :
    ∫ c, (∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b *
        fieldStrength _ r 1 c b) ^ 2
      ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M (cubicBackground (fun _ ↦ 2 * N) 1)
        r ≤
      ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2 := by
  have hρ2 : ρ ^ 2 ≠ 1 := by
    have : ρ ^ 2 < 1 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
    exact this.ne
  have := isProbabilityMeasure_chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
    (cubicBackground (fun _ ↦ 2 * N) 1) hr Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') hρ2
  have hGD := isGaussianDominated_cubicChamberFieldLaw (M := M) (N := N) hr hw hρ
  have hmeas : Measurable fun c : Configuration
      (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1 ↦
      ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b *
        fieldStrength _ r 1 c b :=
    Finset.measurable_sum _ fun b _ ↦ measurable_const.mul
      ((measurable_pi_apply b).comp measurable_fieldStrength)
  have hexp (t : ℝ) : ∫⁻ c, ENNReal.ofReal (exp (t * ∑ b,
        coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b *
          fieldStrength _ r 1 c b))
      ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
        (cubicBackground (fun _ ↦ 2 * N) 1) r ≤
      ENNReal.ofReal (exp (t ^ 2 *
        ((∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2) / 2))) := by
    have hβ := hGD (Finsupp.equivFunOnFinite.symm
      (t • coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u))
    simp only [RandomField.pairing_eq_sum_mul, RandomField.normSq_eq_sum_sq,
      Finsupp.coe_equivFunOnFinite_symm, Pi.smul_apply, smul_eq_mul] at hβ
    have hF : Measurable fun F : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) (1 + 1) → ℝ ↦
        ENNReal.ofReal (exp (∑ b, t *
          coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b * F b)) :=
      (Finset.measurable_sum _ fun b _ ↦ measurable_const.mul
        (measurable_pi_apply b)).exp.ennreal_ofReal
    rw [cubicChamberFieldLaw, lintegral_map hF measurable_fieldStrength] at hβ
    have e1 (c : Configuration (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1) :
        t * ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b *
          fieldStrength _ r 1 c b = ∑ b, t *
            coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b *
              fieldStrength _ r 1 c b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have e2 : t ^ 2 *
        ((∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2) / 2) =
        ((1 / 2 : NNReal) : ℝ) * ∑ b,
          (t * coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b) ^ 2 := by
      simp only [mul_pow, ← Finset.mul_sum]
      push_cast
      ring
    simp only [e1]
    rw [e2]
    exact hβ
  have h := integral_sq_le_two_mul_of_lintegral_exp_le
    (μ := chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
      (cubicBackground (fun _ ↦ 2 * N) 1) r)
    (B := (∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2) / 2)
    hmeas hexp
  linarith

/-- **`I_n(u) ≥ ‖d u‖²`** on the antiperiodic cubic torus `C(2N)` ([QCM1, Proposition 5.6 (a)],
`QED3/QED3_supplement.tex` L2621, proof L2686), for the Pauli family, positive weights and
`|ρ| < 1`: from `‖d u‖⁴ ≤ E⟨d u, F⟩² I_n(u)` and `E⟨d u, F⟩² ≤ ‖d u‖²`. -/
theorem sum_sq_coboundary_le_integral_sq_chamberScore_cubic (hr : 0 < r) (hw : ∀ i, 0 < w i)
    (hρ : |ρ| < 1) (u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ) :
    ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2 ≤
      ∫ c, chamberScore (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
        (cubicBackground (fun _ ↦ 2 * N) 1) u c ^ 2
        ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
          (cubicBackground (fun _ ↦ 2 * N) 1) r := by
  have hρ2 : ρ ^ 2 ≠ 1 := by
    have : ρ ^ 2 < 1 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
    exact this.ne
  have hCR := sq_sum_sq_coboundary_le_integral_sq_mul_integral_sq_chamberScore
    (cubicTorusProjHom 3 N) Matrix.pauli w ρ M (cubicBackground (fun _ ↦ 2 * N) 1) hr
    Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') hρ2 u
  have hm := integral_sq_pairing_le_cubic (M := M) hr hw hρ u
  have hI : 0 ≤ ∫ c, chamberScore (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
      (cubicBackground (fun _ ↦ 2 * N) 1) u c ^ 2
      ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
        (cubicBackground (fun _ ↦ 2 * N) 1) r :=
    integral_nonneg fun c ↦ sq_nonneg _
  have hQ : 0 ≤ ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2 :=
    Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have h2 := hCR.trans (mul_le_mul_of_nonneg_right hm hI)
  have key : ∀ {Q I : ℝ}, 0 ≤ Q → 0 ≤ I → Q ^ 2 ≤ Q * I → Q ≤ I := by
    intro Q I hQ hI h
    nlinarith [sq_nonneg (Q - I)]
  exact key hQ hI h2

/-- **A nonzero `d u` on the cubic torus** (witness that the bounds of this file are not void):
the indicator `u` of the lower face perpendicular to the direction `1` of the plaquette
`0 + [0,1]^{0,1}` has `‖d u‖² > 0` on `C(2N)` (`CubicalCochain.coboundary_single_face_false`). -/
theorem exists_sum_sq_coboundary_pos_cubic :
    ∃ u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ,
      0 < ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2 := by
  have : Fact (1 < 2 * N) := ⟨by have := NeZero.pos N; omega⟩
  let c : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) (1 + 1) :=
    ⟨0, Set.powersetCard.ofCard (s := ({0, 1} : Finset (Fin 3))) (by decide)⟩
  have hj : (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) := by
    simp [c]
  have hne : (fun μ : Fin 3 ↦ cubicTorusProjHom 3 N (Pi.single μ 1))
      ((⟨1, hj⟩ : (c.dirs : Finset (Fin 3))) : Fin 3) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp at h1
  refine ⟨Pi.single (c.face (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) ⟨1, hj⟩ false) 1, ?_⟩
  have hc := coboundary_single_face_false_ne_zero (R := ℝ)
    (e := fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) c ⟨1, hj⟩ hne
  exact (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))).trans_le
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ c))

/-- **The Fisher bound `I_n(u) ≥ ‖d u‖² > 0` at a compiled cochain** of `C(2N)` (witness of
`sum_sq_coboundary_le_integral_sq_chamberScore_cubic`). -/
theorem exists_zero_lt_sum_sq_coboundary_le_integral_sq_chamberScore_cubic (hr : 0 < r)
    (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) :
    ∃ u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 1 → ℝ,
      0 < ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2 ∧
      ∑ b, coboundary (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) 1 u b ^ 2 ≤
        ∫ c, chamberScore (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
          (cubicBackground (fun _ ↦ 2 * N) 1) u c ^ 2
          ∂chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
            (cubicBackground (fun _ ↦ 2 * N) 1) r := by
  obtain ⟨u, hu⟩ := exists_sum_sq_coboundary_pos_cubic (N := N)
  exact ⟨u, hu, sum_sq_coboundary_le_integral_sq_chamberScore_cubic (M := M) hr hw hρ u⟩

end Cubic

end AbelianGauge
