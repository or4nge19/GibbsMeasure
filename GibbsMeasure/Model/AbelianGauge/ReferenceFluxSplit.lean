/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTransfer
public import GibbsMeasure.Mathlib.Probability.Moments.SubgaussianMoment
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.FiniteProductHolder

/-!
# The reference norm of the translated Wick products: splitting the flux

On the reference torus `(ℤ/n)³`, the all-flux expectation of the product of the translated Wick
polynomials of the `N_* = (2L)³` cell observables `X_c = ⟨d â_c, F⟩` is controlled by the
zero-flux reference root and by the Gaussian tail of the nonzero flux sectors ([VT]
Proposition 5.1, L1027–1073):

`|E^af ∏_c W_k(X_c)| ≤ (Θ_k⁽⁰⁾ + 2e⁶ M_k)^{N_*}` (`abs_integral_prod_referenceWick_le`),

`M_k = wickMoment N_* v_η e k + |c_k|`. The zero-flux part is `P(0) · E⁽⁰⁾ ∏_c W_k(X_c)`
(`zeroFluxLaw_eq_cond`), of modulus at most `Θ_k^{N_*}`; the nonzero part is at most
`ς^{1/2} ∏_c ‖W_k(X_c)‖_{2N_*}` (Cauchy–Schwarz and Hölder with `N_*` factors,
`MeasureTheory.abs_integral_le_abs_setIntegral_add`,
`MeasureTheory.integral_prod_sq_le_prod_integral_pow`), with the Gaussian moments of the
all-flux law (`HasSubgaussianMGF.integral_wick_four_pow_le`, `…_two_pow_le`) and
`ς^{1/(2N_*)} ≤ 2e⁶` from `eq:transfer-W3`. This is the chessboard-free half of [VT]
Proposition 5.1: with the fold positivity it is `‖O_k‖_* ≤ T_k`.

## Main results

* `RandomField.hasSubgaussianMGF_pairing_of_isGaussianDominated`: a Gaussian-dominated law makes
  every pairing sub-Gaussian with parameter `2C‖g‖²`.
* `MeasureTheory.setIntegral_eq_measureReal_mul_integral_cond`.
* `fluxGaussianTail_le_seven_mul_pow`: `ς_n ≤ 7 e^{12 N_*}` under `eq:transfer-W3`.
* `abs_integral_prod_referenceWick_le`.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), Proposition 5.1, L970–1089.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain Matrix Real Finset
open scoped ContDiff

namespace RandomField

variable {S : Type*}

theorem normSq_smul (t : ℝ) (g : S →₀ ℝ) : normSq (t • g) = t ^ 2 * normSq g := by
  rw [normSq, normSq, Finsupp.sum_smul_index (fun _ ↦ by simp), Finsupp.mul_sum]
  simp only [mul_pow]

/-- **A Gaussian-dominated law makes the pairings sub-Gaussian**: with
`E e^{⟨β, F⟩} ≤ e^{C‖β‖²}`, the pairing `⟨g, F⟩` has a sub-Gaussian moment-generating function
with parameter `2C‖g‖²`. -/
theorem hasSubgaussianMGF_pairing_of_isGaussianDominated {μ : Measure (S → ℝ)} {C : NNReal}
    (h : IsGaussianDominated C μ) (g : S →₀ ℝ) :
    HasSubgaussianMGF (pairing g) (2 * C * (normSq g).toNNReal) μ := by
  refine HasSubgaussianMGF.of_lintegral_exp_mul_le (measurable_pairing g).aemeasurable
    fun t ↦ ?_
  have h1 := h (t • g)
  simp only [pairing_smul_left] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
  rw [normSq_smul]
  push_cast [Real.coe_toNNReal _ (normSq_nonneg g)]
  ring

end RandomField

namespace MeasureTheory

/-- `∫_S f dν = ν(S) ∫ f dν[|S]` on a finite measure. -/
theorem setIntegral_eq_measureReal_mul_integral_cond {α : Type*} {m : MeasurableSpace α}
    {ν : Measure α} [IsFiniteMeasure ν] {S : Set α} (f : α → ℝ) :
    ∫ x in S, f x ∂ν = ν.real S * ∫ x, f x ∂ν[|S] := by
  by_cases h0 : ν S = 0
  · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, measureReal_def, h0,
      ENNReal.toReal_zero, zero_mul]
  · rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc,
      measureReal_def, ENNReal.toReal_inv, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2
        ⟨h0, measure_ne_top ν S⟩), one_mul]

end MeasureTheory

namespace AbelianGauge

/-- **The all-flux field-strength law** of the cubic torus `(ℤ/n)³`: the chamber law with Pauli
spins, weights `w`, Wilson parameter `ρ`, lattice mass `μ` (diagonal `μ + (ρ/2) ∑ᵢ wᵢ`) and
charge `q` (period `2π/q`), antiperiodic fermions, mapped to its field strength. -/
abbrev cubicFieldLaw (n : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ μ q : ℝ) :
    Measure (CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 2 → ℝ) :=
  (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ (μ + ρ / 2 * ∑ i, w i)
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)).map
      (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1))
        (2 * Real.pi / q) 1)

/-- **The flux tail under `eq:transfer-W3`** (VTM1 L1000–1004): `ς_n ≤ 7 e^{12 N_*}`,
`N_* = 8L³`. -/
theorem fluxGaussianTail_le_seven_mul_pow {L n : ℕ} [NeZero n] (hL : 5 ≤ L) {q e : ℝ}
    (hq : 0 < q) (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * n) * Real.log (1 / e) ≤ π ^ 2) :
    fluxGaussianTail n q ≤ 7 * e ^ (12 * (8 * L ^ 3)) := by
  obtain ⟨hsmall, -, -⟩ := fluxTail_bounds (L := L) (n := n) hL hq he he3 hW3
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hqn : 0 < q ^ 2 * n := by positivity
  set N : ℕ := 8 * L ^ 3
  have hNR : ((N : ℕ) : ℝ) = 8 * (L : ℝ) ^ 3 := by simp [N]
  refine (fluxGaussianTail_le hq hsmall).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hexp : 12 * (N : ℝ) * Real.log (1 / e) ≤ 2 * π ^ 2 / (q ^ 2 * n) := by
    rw [le_div_iff₀ hqn, hNR]
    nlinarith
  calc Real.exp (-(2 * π ^ 2 / (q ^ 2 * n))) ≤ Real.exp (-(12 * (N : ℝ) * Real.log (1 / e))) :=
        Real.exp_le_exp.2 (neg_le_neg hexp)
    _ = e ^ (12 * N) := by
        rw [Real.log_div one_ne_zero he.ne', Real.log_one, zero_sub, mul_neg, neg_neg,
          show 12 * (N : ℝ) * Real.log e = ((12 * N : ℕ) : ℝ) * Real.log e by push_cast; ring,
          ← Real.log_pow, Real.exp_log (by positivity)]

/-! ### The cell samples carry the probe variance -/

/-- The wall layers at half-integer cells preserve the counting norm of the probe test (the even
layers translate by a mesh vector, the odd layers reflect at a mesh plane). -/
theorem tsum_plaquetteSample_probeTest_wallLayer_half_sq (p : ℕ) (η : ℝ) (c : Fin 3 → ℕ)
    (μ : Fin 3) (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    ∑' σ, plaquetteSample η (probeTest η (wallLayer p (η / 2) c μ γ)) σ ^ 2 =
      ∑' σ, plaquetteSample η (probeTest η γ) σ ^ 2 := by
  unfold wallLayer
  split_ifs with hc
  · obtain ⟨j, hj⟩ := hc
    have ht : latticePoint (η / 2) (Pi.single μ ((c μ * p : ℕ) : ℤ)) =
        latticePoint η (Pi.single μ ((j * p : ℕ) : ℤ)) := by
      funext i
      by_cases hi : i = μ
      · subst hi; simp [latticePoint, hj]; ring
      · simp [latticePoint, hi]
    rw [ht, probeTest_translateForm, tsum_plaquetteSample_translateForm_sq]
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 hc
    have hr : η / 2 * (((c μ + 1) * p : ℕ) : ℤ) = η * (((j + 1) * p : ℕ) : ℤ) := by
      rw [hj]; push_cast; ring
    rw [hr, probeTest_reflectForm, tsum_plaquetteSample_reflectForm_sq]

/-- The reference cell copies of a probe placed on the mesh have the counting norm of the probe. -/
theorem tsum_plaquetteSample_probeTest_referenceCellForm_sq (p : ℕ) (η : ℝ) (w : ProbeLattice)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (c : Fin 3 → ℕ) :
    ∑' σ, plaquetteSample η (probeTest η (referenceCellForm p η (latticePoint η w) β c)) σ ^ 2 =
      ∑' σ, plaquetteSample η (probeTest η β) σ ^ 2 := by
  rw [referenceCellForm, wallForm, tsum_plaquetteSample_probeTest_wallLayer_half_sq,
    tsum_plaquetteSample_probeTest_wallLayer_half_sq,
    tsum_plaquetteSample_probeTest_wallLayer_half_sq, probeTest_translateForm,
    tsum_plaquetteSample_translateForm_sq]

/-- **The periodized cell samples carry the probe variance** ([VT] `eq:cells-orthogonality` at
`c = c'`): for a smooth probe supported in `‖y - z‖ ≤ r`, placed on the mesh, on a torus of
physical side `nη > 2(r + 2η)`, `‖d â_c‖² = v_η`. -/
theorem normSq_referenceCellSample {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hfit : 2 * (r + η + η) < η * n) (p : ℕ) (w : ProbeLattice) (c : Fin 3 → ℕ) :
    RandomField.normSq (referenceCellSample n p η (latticePoint η w) β c) =
      latticeVariance η β := by
  have hs := wallForm_support (translateForm_support hsupp (latticePoint η w)) p (η / 2) c
  have hs' : ∀ μ ν y, probeTest η (referenceCellForm p η (latticePoint η w) β c) μ ν y ≠ 0 →
      ‖y - wallCentre p (η / 2) c (z + latticePoint η w)‖ ≤ r + η := fun μ ν y hy ↦ by
    by_contra h
    exact hy (probeTest_eq_zero_of_far hs hη.le μ ν (lt_of_not_ge h))
  have hfin := finite_support_plaquetteSample_referenceCellForm hsupp p hη (latticePoint η w) c
  rw [referenceCellSample, periodizedSample_eq hfin,
    normSq_mapDomain_plaquetteSample hs' hη (fun _ ↦ hfit) hfin,
    tsum_plaquetteSample_probeTest_referenceCellForm_sq,
    ← tsum_coboundary_probeSource_sq hβ hsupp hη,
    coboundary_probeSource hη.ne' fun μ ν ↦ (hβ μ ν).continuous]

/-- **The reference norm of the translated Wick products** ([VT] Proposition 5.1, the flux split
L1027–1073): on the reference torus `(ℤ/n)³` with `2L` cells of side `pη/2` per direction, for
`k ∈ {2, 4}`, under `eq:transfer-W3` and if the periodized cell samples have squared norm at most
the probe variance `v_η` (true when the probe fits its cell, `normSq_probeCurvature`),
`|E^af ∏_c (e⁻ᵏ Hₖ(X_c; v_η) - c)| ≤ (Θ_k⁽⁰⁾ + 2e⁶ M_k)^{N_*}`, `N_* = (2L)³`,
`M_k = wickMoment N_* v_η e k + |c|`. -/
theorem abs_integral_prod_referenceWick_le (n p L : ℕ) [NeZero n] (hn : 2 ≤ n) (hL : 5 ≤ L)
    {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) {ρ : ℝ}
    (hρ : |ρ| < 1) (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * n) * Real.log (1 / e) ≤ π ^ 2) (η c : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) {k : ℕ} (hk : k = 2 ∨ k = 4)
    (hv0 : 0 ≤ latticeVariance η β)
    (hvar : ∀ a : Fin 3 → ℕ,
      RandomField.normSq (referenceCellSample n p η v β a) ≤ latticeVariance η β) :
    |∫ F, ∏ a : Fin 3 → Fin (2 * L), (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (RandomField.pairing (referenceCellSample n p η v β fun i ↦ a i) F) - c)
          ∂cubicFieldLaw n w ρ μ q| ≤
      (referenceRoot n p L w ρ μ q η e c v β k +
        2 * e ^ 6 * (wickMoment (8 * (L : ℝ) ^ 3) (latticeVariance η β) e k + |c|)) ^
          ((2 * L) ^ 3) := by
  classical
  -- notation
  set N : ℕ := (2 * L) ^ 3 with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (pow_ne_zero 3 (by omega))
  have hN0 : N ≠ 0 := by omega
  have hNR : (N : ℝ) = 8 * (L : ℝ) ^ 3 := by rw [hNdef]; push_cast; ring
  set vη := latticeVariance η β
  set Mk := wickMoment (8 * (L : ℝ) ^ 3) vη e k + |c| with hMk
  set Θ := referenceRoot n p L w ρ μ q η e c v β k
  set r := 2 * Real.pi / q
  have hr : 0 < r := div_pos (mul_pos two_pos Real.pi_pos) hq
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    have := abs_lt.1 hρ
    nlinarith
  set Mₘ := μ + ρ / 2 * ∑ i, w i
  set ν := chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ Mₘ
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) r
  set Fs := fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single ν 1)) r 1
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_chamberLaw _ _ _ _ _ _ hr pauli_mul_add_pauli_mul hw hρ2
  have hFs : Measurable Fs := measurable_fieldStrength
  set P := ν.map Fs
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hFs.aemeasurable).2 ‹_›
  set X : (Fin 3 → Fin (2 * L)) → (CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 2 → ℝ) → ℝ :=
    fun a F ↦ RandomField.pairing (referenceCellSample n p η v β fun i ↦ a i) F
  set O : (Fin 3 → Fin (2 * L)) → (CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 2 → ℝ) → ℝ :=
    fun a F ↦ e⁻¹ ^ k * scaledHermite k vη (X a F) - c
  have hXm : ∀ a, Measurable (X a) := fun a ↦ RandomField.measurable_pairing _
  -- Gaussian domination and sub-Gaussian cell observables
  have hGD := isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground (n := 2)
    (m := fun _ : Fin 3 ↦ n) isHermitian_pauli pauli_mul_add_pauli_mul hw hw0 hw3 hρ Mₘ hr
    (l := [0, 1, 2]) (by simp) (by norm_num) (fun _ _ ↦ hn)
  have hsub : ∀ a, HasSubgaussianMGF (X a) vη.toNNReal P := by
    intro a
    refine (RandomField.hasSubgaussianMGF_pairing_of_isGaussianDominated hGD _).mono ?_
    rw [← NNReal.coe_le_coe]
    push_cast [Real.coe_toNNReal _ hv0,
      Real.coe_toNNReal _ (RandomField.normSq_nonneg _)]
    linarith [hvar fun i ↦ a i]
  have hvη : ((vη.toNNReal : NNReal) : ℝ) = vη := Real.coe_toNNReal _ hv0
  -- moments of the cell observables
  have hmom : ∀ a, ∫ F, O a F ^ (2 * N) ∂P ≤ Mk ^ (2 * N) := by
    intro a
    rcases hk with rfl | rfl
    · have h2 := (hsub a).integral_wick_two_pow_le hN1 e c
      rw [hvη] at h2
      refine h2.trans (le_of_eq ?_)
      rw [hMk, wickMoment, hNR]
    · have h4 := (hsub a).integral_wick_four_pow_le hN1 e c
      rw [hvη] at h4
      refine h4.trans (le_of_eq ?_)
      rw [hMk, wickMoment, hNR]
  -- integrability through the exponential envelope
  have hexpX : ∀ a (t : ℝ), Integrable (fun F ↦ Real.exp (t * X a F)) P :=
    fun a t ↦ (hsub a).integrable_exp_mul t
  have hintO : ∀ a, Integrable (fun F ↦ O a F ^ (2 * N)) P := by
    intro a
    have hSG : ∀ t : ℝ, Integrable (fun F ↦ Real.exp (t * |X a F|) * 1) P := fun t ↦ by
      simpa using integrable_exp_mul_abs (hexpX a t) (hexpX a (-t))
    have h := integrable_exp_mul_prod_pow_mul_scaledHermite_sub_mul (X := fun _ : Fin (2 * N) ↦ X a)
      (fun _ ↦ (hXm a).aestronglyMeasurable) Finset.univ (fun _ _ F ↦ le_rfl) hSG k vη e⁻¹ c 0
    refine h.congr (Filter.Eventually.of_forall fun F ↦ ?_)
    simp [O, prod_const, card_univ, Fintype.card_fin]
  have hintG : Integrable (fun F ↦ (∏ a, O a F) ^ 2) P := by
    have hSG : ∀ t : ℝ, Integrable (fun F ↦ Real.exp (t * ∑ a, |X a F|) * 1) P := fun t ↦ by
      simpa using integrable_exp_mul_sum_abs Finset.univ (fun a _ ↦ hexpX a) t
    have h := integrable_exp_mul_prod_pow_mul_scaledHermite_sub_mul
      (X := fun ab : (Fin 3 → Fin (2 * L)) × Fin 2 ↦ X ab.1)
      (fun _ ↦ (hXm _).aestronglyMeasurable) Finset.univ
      (fun ab _ F ↦ Finset.single_le_sum (f := fun a ↦ |X a F|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ ab.1)) hSG k vη e⁻¹ c 0
    refine h.congr (Filter.Eventually.of_forall fun F ↦ ?_)
    simp only [zero_mul, Real.exp_zero, one_mul, mul_one]
    rw [← Finset.univ_product_univ, Finset.prod_product, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [O, sq]
  have : Nonempty (Fin (2 * L)) := ⟨⟨0, by omega⟩⟩
  have hOm : ∀ a, Measurable (O a) := fun a ↦
    (((continuous_scaledHermite k vη).measurable.comp (hXm a)).const_mul _).sub_const _
  have hMk0 : 0 ≤ Mk := by
    rcases hk with rfl | rfl <;> · simp only [Mk, wickMoment]; positivity
  have hcard : Fintype.card (Fin 3 → Fin (2 * L)) = N := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  -- Hölder: `∫ (∏ O)² ≤ M^{2N}`
  have hGsq : ∫ F, (∏ a, O a F) ^ 2 ∂P ≤ Mk ^ (2 * N) := by
    have hH := integral_prod_sq_le_prod_integral_pow (μ := P) Finset.univ Finset.univ_nonempty
      (f := O) (fun a _ ↦ (hOm a).aemeasurable)
      (by rw [Finset.card_univ, hcard]; exact fun a _ ↦ hintO a)
    rw [Finset.card_univ, hcard] at hH
    have hpow : ∀ F, (∏ a, O a F) ^ 2 = ∏ a, O a F ^ 2 := fun F ↦ (Finset.prod_pow _ _ _).symm
    simp_rw [hpow]
    refine hH.trans ?_
    have hnn : ∀ a, 0 ≤ ∫ F, O a F ^ (2 * N) ∂P := fun a ↦
      integral_nonneg fun F ↦ (even_two_mul N).pow_nonneg _
    calc ∏ a, (∫ F, O a F ^ (2 * N) ∂P) ^ (1 / (N : ℝ))
        ≤ ∏ _a : Fin 3 → Fin (2 * L), (Mk ^ (2 * N)) ^ (1 / (N : ℝ)) :=
          Finset.prod_le_prod₀ (fun a _ ↦ Real.rpow_nonneg (hnn a) _)
            (fun a _ ↦ Real.rpow_le_rpow (hnn a) (hmom a) (by positivity))
      _ = Mk ^ (2 * N) := by
          rw [prod_const, card_univ, hcard, one_div,
            Real.rpow_inv_natCast_pow ((even_two_mul N).pow_nonneg _) hN0]
  -- the integral on the configurations
  have hGm : Measurable (fun F ↦ ∏ a, O a F) := Finset.measurable_prod _ fun a _ ↦ hOm a
  change |∫ F, ∏ a, O a F ∂P| ≤ (Θ + 2 * e ^ 6 * Mk) ^ N
  rw [integral_map hFs.aemeasurable hGm.aestronglyMeasurable]
  set g : _ → ℝ := fun x ↦ ∏ a, O a (Fs x) with hg
  have hS := measurableSet_zeroFluxSet (m := fun _ : Fin 3 ↦ n) (r := r)
  set Sz := zeroFluxSet (fun _ : Fin 3 ↦ n) r
  have hgsq : Integrable (fun x ↦ g x ^ 2) ν :=
    (integrable_map_measure (hGm.pow_const 2).aestronglyMeasurable hFs.aemeasurable).1 hintG
  have hMemLp : MemLp g 2 ν :=
    (memLp_two_iff_integrable_sq (hGm.comp hFs).aestronglyMeasurable).2 hgsq
  have hsplit := abs_integral_le_abs_setIntegral_add (μ := ν) hS hMemLp
  -- the zero-flux part
  have hzero : |∫ x in Sz, g x ∂ν| ≤ Θ ^ N := by
    rw [setIntegral_eq_measureReal_mul_integral_cond,
      ← zeroFluxLaw_eq_cond (m := fun _ : Fin 3 ↦ n) pauli_mul_add_pauli_mul hw hρ2 Mₘ hr,
      abs_mul, abs_of_nonneg measureReal_nonneg]
    have hI : ∫ x, g x ∂zeroFluxLaw (m := fun _ : Fin 3 ↦ n) pauli w ρ Mₘ r =
        referenceProduct n p L w ρ μ q η e c v β k := by
      rw [referenceProduct, cubicZeroFluxFieldLaw,
        integral_map hFs.aemeasurable hGm.aestronglyMeasurable]
    rw [hI, ← referenceRoot_pow_card n p (by omega) w ρ μ q η e c v β k]
    have h1 : ν.real Sz ≤ 1 := measureReal_le_one
    have h0 : 0 ≤ Θ ^ N := pow_nonneg (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) _
    nlinarith [abs_nonneg (referenceProduct n p L w ρ μ q η e c v β k)]
  -- the nonzero-flux part
  have htail : ν.real Szᶜ ≤ 7 * e ^ (12 * N) := by
    rw [probReal_compl_eq_one_sub hS]
    have hPn := chamberLaw_one_sub_zeroFluxProbability_le_fluxGaussianTail n hn hq
      isHermitian_pauli pauli_mul_add_pauli_mul hw hw0 hw3 hρ Mₘ
    rw [fluxSectorProbability_zero] at hPn
    have h7 := fluxGaussianTail_le_seven_mul_pow (L := L) (n := n) hL hq he he3 hW3
    have hNeq : 12 * (8 * L ^ 3) = 12 * N := by rw [hNdef]; ring
    rw [hNeq] at h7
    exact hPn.trans h7
  have hsqrt_tail : ν.real Szᶜ ^ (1 / 2 : ℝ) ≤ (2 * e ^ 6) ^ N := by
    have h7 : 7 * e ^ (12 * N) ≤ ((2 * e ^ 6) ^ N) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul, show 6 * (N * 2) = 12 * N by ring]
      have h4 : (7 : ℝ) ≤ 2 ^ (N * 2) := by
        have hN4 : 4 ≤ N * 2 := by
          have : 1000 ≤ N := by
            rw [hNdef]
            calc 1000 = (2 * 5) ^ 3 := by norm_num
              _ ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        have : (2 : ℝ) ^ 4 ≤ 2 ^ (N * 2) := pow_le_pow_right₀ (by norm_num) hN4
        linarith
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    calc ν.real Szᶜ ^ (1 / 2 : ℝ) ≤ (((2 * e ^ 6) ^ N) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow measureReal_nonneg (htail.trans h7) (by norm_num)
      _ = (2 * e ^ 6) ^ N := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast (by positivity) two_ne_zero]
  have hsqrt_G : (∫ x, g x ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ Mk ^ N := by
    have hm : ∫ x, g x ^ 2 ∂ν = ∫ F, (∏ a, O a F) ^ 2 ∂P :=
      (integral_map hFs.aemeasurable (hGm.pow_const 2).aestronglyMeasurable).symm
    rw [hm]
    calc (∫ F, (∏ a, O a F) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ (Mk ^ (2 * N)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun F ↦ sq_nonneg _) hGsq (by norm_num)
      _ = Mk ^ N := by
          rw [show 2 * N = N * 2 by ring, pow_mul, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast (pow_nonneg hMk0 _) two_ne_zero]
  have hnonzero : ν.real Szᶜ ^ (1 / 2 : ℝ) * (∫ x, g x ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤
      (2 * e ^ 6 * Mk) ^ N := by
    rw [mul_pow]
    exact mul_le_mul hsqrt_tail hsqrt_G (Real.rpow_nonneg (integral_nonneg fun x ↦ sq_nonneg _)
      _) (by positivity)
  have hΘ0 : 0 ≤ Θ := referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _
  calc |∫ x, g x ∂ν| ≤ Θ ^ N + (2 * e ^ 6 * Mk) ^ N := hsplit.trans (add_le_add hzero hnonzero)
    _ ≤ (Θ + 2 * e ^ 6 * Mk) ^ N := pow_add_pow_le hΘ0 (by positivity) hN0

/-- **The reference norm for a probe that fits the reference torus** ([VT] Proposition 5.1 with
`eq:cells-orthogonality`): for a smooth probe supported in `‖y - z‖ ≤ r`, placed on the mesh
(`v = η w'`), on a torus of physical side `nη > 2(r + 2η)`,
`|E^af ∏_c (e⁻ᵏ Hₖ(X_c; v_η) - c)| ≤ (Θ_k⁽⁰⁾ + 2e⁶ M_k)^{N_*}` with no further hypothesis. -/
theorem abs_integral_prod_referenceWick_le_of_fit (n p L : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hL : 5 ≤ L) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * n) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (hfit : 2 * (r + η + η) < η * n) (w' : ProbeLattice) {k : ℕ} (hk : k = 2 ∨ k = 4) :
    |∫ F, ∏ a : Fin 3 → Fin (2 * L), (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (RandomField.pairing (referenceCellSample n p η (latticePoint η w') β fun i ↦ a i) F) - c)
          ∂cubicFieldLaw n w ρ μ q| ≤
      (referenceRoot n p L w ρ μ q η e c (latticePoint η w') β k +
        2 * e ^ 6 * (wickMoment (8 * (L : ℝ) ^ 3) (latticeVariance η β) e k + |c|)) ^
          ((2 * L) ^ 3) := by
  have hnorm := fun a ↦ normSq_referenceCellSample hβ hsupp hη hfit p w' a
  have hv0 : 0 ≤ latticeVariance η β := (hnorm 0) ▸ RandomField.normSq_nonneg _
  exact abs_integral_prod_referenceWick_le n p L hn hL hw hw0 hw3 hρ μ hq he he3 hW3 η c _ β hk
    hv0 fun a ↦ (hnorm a).le

end AbelianGauge
